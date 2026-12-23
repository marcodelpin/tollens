import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs

/-!
# Axiom audit of the whole library

Run from the repository root, after `lake build`:
`lake env lean $(python3 tools/lean_entry.py AxiomAudit)`. `tools/lean_entry.py` puts the library of
`topics.tsv` in the two lines that name one, `import Proofs` and `let library`.

`#print axioms` in a snippet reports on the theorems that snippet names. A library theorem that no
snippet names has no such report. This script closes that gap: it walks every constant declared in
the modules of the library, collects the axioms its proof or definition rests on, directly or
through other constants, and fails when one of them is not among the three standard axioms of Lean
(`propext`, `Classical.choice`, `Quot.sound`). A proof by `native_decide`, a `sorry` and a project
`axiom` all fail here.

* The modules are those compiled in this repository, whatever their name: the packages under
  `.lake/packages` (this repository too, when another one uses it as its engine) and the Lean
  toolchain are left out. A `.lean` file under `Proofs/` that `Proofs.lean` does not reach through
  its imports is neither built nor audited, so it fails.
* A file that starts with the `module` keyword hides its private declarations from the files that
  import it, this one included, so it fails too.
* A constant is selected by the module that declares it, not by its name, so private declarations
  and declarations outside any project namespace are included.
* The audit reports which axioms are used. It does not say that a statement means what the page
  says, and it does not check the proofs a second time (docs/adr/0001-verifier-contract.md).
-/

open Lean Elab Command in
run_cmd do
  let library : Name := `Proofs
  let env <- getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let outside (c : Name) : CommandElabM (List Name) := do
    return (<- collectAxioms c).toList.filter (fun a => !allowed.contains a)
  -- positive control: a filter that lets `sorryAx` through would make every count below worthless
  if (<- outside ``sorryAx).isEmpty then
    throwError "axiom audit: the filter does not see sorryAx"
  let files := (<- System.FilePath.walkDir library.toString).filter (fun f => f.extension == some "lean")
  let onDisk : List Name := library :: files.toList.map fun f =>
    (f.withExtension "").components.foldl (fun n s => Name.str n s) Name.anonymous
  let missing := onDisk.filter (fun m => !env.header.moduleNames.contains m)
  unless files.size > 0 && missing.isEmpty do
    throwError "axiom audit: {files.size} file(s) under {library}/, not reached by {library}.lean: {missing}"
  -- compiled here: the .olean lies in this repository's build directory, not in a package's
  let compiledHere (m : Name) : IO Bool := do
    let path := (<- findOLean m).toString
    return (path.splitOn "/.lake/build/").length > 1 && (path.splitOn "/.lake/packages/").length == 1
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  let mut definitions : Nat := 0
  let mut others : Nat := 0
  let mut bad : Array MessageData := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (<- compiledHere name) do continue
    if data.isModule then
      throwError "axiom audit: {name} uses the module system, its private declarations are not visible"
    modules := modules + 1
    for c in data.constNames, info in data.constants do
      match info with
      | .thmInfo _ => theorems := theorems + 1
      | .defnInfo _ | .opaqueInfo _ => definitions := definitions + 1
      | _ => others := others + 1
      let extra <- outside c
      unless extra.isEmpty do
        bad := bad.push m!"{name}: {privateToUserName c} rests on {extra}"
  if modules < onDisk.length || theorems == 0 then
    throwError "axiom audit: {modules} modules and {theorems} theorems seen, {onDisk.length} files on disk"
  unless bad.isEmpty do
    throwError "axiom audit: {bad.size} declaration(s) rest on an axiom outside {allowed}:\
      {indentD (MessageData.joinSep bad.toList Format.line)}"
  logInfo m!"axiom audit: {modules} modules, {theorems} theorems, {definitions} definitions and \
    {others} other constants rest on no axiom outside {allowed}"
