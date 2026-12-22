import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs

/-!
# Axiom audit of the whole library

Run from the repository root, after `lake build`: `lake env lean tools/AxiomAudit.lean`.

`#print axioms` in a snippet reports on the theorems that snippet names. A library theorem that no
snippet names has no such report. This script closes that gap: it walks every constant declared in
the modules of the library, collects the axioms its proof or definition rests on, directly or
through other constants, and fails when one of them is not among the three standard axioms of Lean
(`propext`, `Classical.choice`, `Quot.sound`). A proof by `native_decide`, a `sorry` and a project
`axiom` all fail here.

* The modules are the files on disk: `Proofs.lean` and every `.lean` file under `Proofs/`. A file
  that `Proofs.lean` does not reach through its imports is neither built nor audited, so it fails.
* A constant is selected by the module that declares it, not by its name, so private declarations
  and declarations outside any project namespace are included.
* The audit reports which axioms are used. It does not say that a statement means what the page
  says, and it does not check the proofs a second time (docs/adr/0001-verifier-contract.md).
-/

open Lean Elab Command in
run_cmd do
  let env <- getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let outside (c : Name) : CommandElabM (List Name) := do
    return (<- collectAxioms c).toList.filter (fun a => !allowed.contains a)
  -- positive control: a filter that lets `sorryAx` through would make every count below worthless
  if (<- outside ``sorryAx).isEmpty then
    throwError "axiom audit: the filter does not see sorryAx"
  let files := (<- System.FilePath.walkDir "Proofs").filter (fun f => f.extension == some "lean")
  let onDisk : List Name := `Proofs :: files.toList.map fun f =>
    (f.withExtension "").components.foldl (fun n s => Name.str n s) Name.anonymous
  let missing := onDisk.filter (fun m => !env.header.moduleNames.contains m)
  unless files.size > 0 && missing.isEmpty do
    throwError "axiom audit: {files.size} file(s) under Proofs/, not reached by Proofs.lean: {missing}"
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  let mut definitions : Nat := 0
  let mut others : Nat := 0
  let mut bad : Array MessageData := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless onDisk.contains name do continue
    modules := modules + 1
    for c in data.constNames, info in data.constants do
      match info with
      | .thmInfo _ => theorems := theorems + 1
      | .defnInfo _ | .opaqueInfo _ => definitions := definitions + 1
      | _ => others := others + 1
      let extra <- outside c
      unless extra.isEmpty do
        bad := bad.push m!"{name}: {privateToUserName c} rests on {extra}"
  if theorems == 0 then throwError "axiom audit: no theorem found, nothing was audited"
  unless bad.isEmpty do
    throwError "axiom audit: {bad.size} declaration(s) rest on an axiom outside {allowed}:\
      {indentD (MessageData.joinSep bad.toList Format.line)}"
  logInfo m!"axiom audit: {modules} modules, {theorems} theorems, {definitions} definitions and \
    {others} other constants rest on no axiom outside {allowed}"
