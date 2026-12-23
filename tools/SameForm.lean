import Lean.Elab.Command
import Proofs

/-!
# Do two premises counted as one have the same form?

Run from the repository root, after `lake build`:
`lake env lean $(python3 tools/lean_entry.py SameForm)`. `tools/lean_entry.py` puts the library of
`topics.tsv` in the line `import Proofs`.
Without arguments it fails when the committed `tools/same-form.tsv` differs from what the library gives;
with no such file it says that the form is not checked, and passes. `SAME_FORM_OUT=.` writes the file.

The pairs come from the maps (`<topic>/map.tsv`, the column `map` of `topics.tsv`): two rows with one
node id say "these are the same premise". For every two of them Lean reads both ELABORATED statements and
asks whether one becomes the other when its variables are renamed:

* a variable goes to a variable, never to a value (`D <= N` is not `391 <= N`);
* two variables never become one (`D <= N` is not `N <= N`), and one never becomes two;
* the types of the variables agree under the same renaming;
* ONE renaming serves all the pairs of the same two theorems, in the order of the map;
* everything else is equal sign by sign: `H < 8` is not `8 > H`, and a definition is not unfolded.

The words:
* `SAME FORM`: with the renaming, `X=Y, ...`, the variable of the first theorem before the sign.
* `DIFFERENT FORM`: with the first place where the two part.

`SAME FORM` says nothing about the meaning. A premise that is one variable alone (`rejected : Rejected2011`)
has the form of every other such premise: the column `kind` says `bare name` for these, else `statement`.
That the two mean the same is declared by the person who wrote the map (docs/adr/0007-debate-map.md).
-/

open Lean Meta Elab Command

namespace SameForm

/-! ## The statement: premises and conclusion, with the names that tools/Ablation.lean gives them -/

/-- `S.field (S.mk a b)` becomes the field. -/
def reduceFields (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let .const n _ := e.getAppFn | return .done e
    let some i <- getProjectionFnInfo? n | return .done e
    let args := e.getAppArgs
    let some s := args[i.numParams]? | return .done e
    unless s.isAppOf i.ctorName do return .done e
    let some f := s.getAppArgs[i.numParams + i.i]? | return .done e
    return .visit (f.beta (args.extract (i.numParams + 1) args.size)))

partial def conjuncts (e : Expr) : Array Expr :=
  match e.getAppFnArgs with
  | (``And, #[a, b]) => conjuncts a ++ conjuncts b
  | _ => #[e]

structure Parts where
  prems : Array (Prod String Expr) := #[]
  tail : Array Expr := #[]   -- what stands after the last premise with a name: part of the conclusion

/-- A class of Lean itself stays one assumption; the fields of any other structure stand in its place. -/
def ofLean (n : Name) : MetaM Bool := do
  let env <- getEnv
  let some i := env.getModuleIdxFor? n | return false
  return [`Init, `Std, `Lean].any (fun l => l.isPrefixOf env.header.moduleNames[i]!)

/-- Walk the statement, type variables included, and hand over its named parts. -/
partial def withParts {A : Type} (refuted : Bool) (type : Expr) (k : Parts -> MetaM A) : MetaM A := go type {}
where
  finish (p : Parts) (concl : Expr) : MetaM A := do
    k { p with prems := p.prems.push ("conclusion", <- mkForallFVars p.tail concl) }
  go (e : Expr) (p : Parts) : MetaM A := do
    let e := e.consumeMData.headBeta
    let .forallE n d b _ := e |
      let e <- reduceFields e
      if refuted then
        if let (``Not, #[x]) := e.getAppFnArgs then
          let xs := conjuncts x
          let ps := xs.mapIdx fun i x => (s!"(refuted {i + 1} of {xs.size})", x)
          return <- finish { p with prems := p.prems ++ ps } (mkConst ``False)
      return <- finish p e
    let d <- reduceFields d
    if (<- isClass? d).isSome then
      if <- ofLean d.getAppFn.constName! then
        return <- withLocalDecl n .instImplicit d fun x => go (b.instantiate1 x) { p with tail := p.tail.push x }
    if let .const s us := d.getAppFn then
      if isStructure (<- getEnv) s && !(s == ``And || s == ``Iff || s == ``Fin || s == ``Subtype || s == ``PUnit) then
        let ctor := getStructureCtor (<- getEnv) s
        if ctor.numFields > 0 then
          let ps := d.getAppArgs
          let ct <- instantiateForall (ctor.type.instantiateLevelParams ctor.levelParams us) ps
          let e' <- forallBoundedTelescope ct ctor.numFields fun fs _ => do
            mkForallFVars fs (b.instantiate1 (mkAppN (mkConst ctor.name us) (ps ++ fs)))
          return <- go e' p
    withLocalDeclD n d fun x => do
      let named := !(n.hasMacroScopes || n == `a)
      if named && (<- isProp d) then
        go (b.instantiate1 x) { prems := p.prems.push (n.toString (escape := false), d), tail := #[] }
      else go (b.instantiate1 x) { p with tail := p.tail.push x }

/-! ## One statement against another -/

/-- The renaming so far, both ways round, and the variables met by the present pair. -/
structure Ren where
  there : Array (Prod FVarId FVarId) := #[]
  used : Array (Prod FVarId FVarId) := #[]

abbrev M := ExceptT String (StateT Ren MetaM)

def ascii (s : String) : String :=
  -- the dagger marks a name that another variable of the same name hides
  let s := [("\u271d", ""), ("\u2264", "<="), ("\u2265", ">="), ("\u2260", "!="), ("\u00ac", "Not "), ("\u2227", "/\\"), ("\u2228", "\\/"),
    ("\u2192", "->"), ("\u2194", "<->"), ("\u2200", "forall "), ("\u2203", "exists ")].foldl (fun s (a, b) => s.replace a b) s
  let s := " ".intercalate ((s.split Char.isWhitespace).toList.map (fun z => z.toString) |>.filter (fun z => z != ""))
  String.ofList (s.toList.map fun c => if c.val < 128 then c else '?')

def pp (e : Expr) : MetaM String := do
  -- a loose bound variable has no name here
  if e.hasLooseBVars then return "a part under a quantifier" else return s!"`{ascii (toString (<- ppExpr e))}`"

def nameOf (x : FVarId) : MetaM String := return (<- x.getUserName).eraseMacroScopes.toString (escape := false)

def refuse {A : Type} (why : String) : M A := throwThe String why

def differ (a b : Expr) : M Unit := do refuse s!"{<- pp a} against {<- pp b}"

partial def same (a b : Expr) : M Unit := do
  match a.consumeMData, b.consumeMData with
  | .fvar x, .fvar y =>
    let s <- get
    if let some (_, y') := s.there.find? (fun z => z.1 == x) then
      unless y' == y do refuse s!"`{<- nameOf x}` would be both `{<- nameOf y'}` and `{<- nameOf y}`"
    else
      if let some (x', _) := s.there.find? (fun z => z.2 == y) then
        refuse s!"`{<- nameOf x'}` and `{<- nameOf x}` would both be `{<- nameOf y}`"
      tryCatchThe String (same (<- x.getType) (<- y.getType)) fun why => do
        refuse s!"`{<- nameOf x}` and `{<- nameOf y}` are variables of different types: {why}"
      modify fun s => { s with there := s.there.push (x, y) }
    modify fun s => if s.used.any (fun z => z.1 == x) then s else { s with used := s.used.push (x, y) }
  | a@(.fvar _), b => refuse s!"{<- pp a} is a variable and {<- pp b} is not"
  | a, b@(.fvar _) => refuse s!"{<- pp b} is a variable and {<- pp a} is not"
  | a@(.app ..), b@(.app ..) =>
    let (f, xs, g, ys) := (a.getAppFn, a.getAppArgs, b.getAppFn, b.getAppArgs)
    if xs.size != ys.size then differ a b
    match f, g with
    | .const n us, .const m vs => unless n == m && us == vs do differ a b
    | f, g => same f g
    for x in xs, y in ys do same x y
  | .forallE _ d b _, .forallE _ d' b' _
  | .lam _ d b _, .lam _ d' b' _ => same d d'; same b b'
  | .letE _ t v b _, .letE _ t' v' b' _ => same t t'; same v v'; same b b'
  | .proj n i x, .proj n' i' x' => if n == n' && i == i' then same x x' else differ (.proj n i x) (.proj n' i' x')
  | a, b => unless a == b do differ a b

structure Line where
  word : String
  kind : String
  detail : String
  deriving Inhabited

/-- A variable alone, or a variable of variables: its form says nothing. -/
def bare (e : Expr) : Bool := e.consumeMData.getAppFn.isFVar && e.getAppArgs.all (fun x => x.consumeMData.isFVar)

/-- Every pair of parts of the same two theorems, under one renaming. A pair that fails leaves no trace in it. -/
def compareAll (a b : Prod Name Bool) (pairs : Array (Prod String String)) : MetaM (Array Line) := do
  let read (n : Prod Name Bool) : MetaM (Prod Bool Expr) := do
    let i <- getConstInfo n.1
    return (n.2, i.type.instantiateLevelParams i.levelParams (i.levelParams.map fun _ => .zero))
  let part (n : Name) (p : Parts) (s : String) : MetaM Expr := do
    match (p.prems.filter (fun z => z.1 == s)).toList with
    | [(_, e)] => return e
    | [] => throwError "same form: no premise {s} in {n}"
    | _ => throwError "same form: two premises of {n} have the name {s}: a map cannot tell them apart"
  let (ra, ta) <- read a
  let (rb, tb) <- read b
  withParts ra ta fun pa => withParts rb tb fun pb => do
    let mut ren : Ren := {}
    let mut out : Array Line := #[]
    for (x, y) in pairs do
      let ex <- part a.1 pa x
      let ey <- part b.1 pb y
      let (r, new) <- (same ex ey).run { ren with used := #[] }
      match r with
      | .ok _ =>
        ren := new
        let names <- new.used.mapM fun (v, w) => return s!"{<- nameOf v}={<- nameOf w}"
        let detail := if names.isEmpty then "-" else ", ".intercalate names.toList
        let kind := if bare ex then "bare name" else "statement"
        out := out.push { word := "SAME FORM", kind, detail }
      | .error why =>
        let kind := if bare ex && bare ey then "bare name" else "statement"
        out := out.push { word := "DIFFERENT FORM", kind, detail := why }
    return out

/-! ## Fixtures: what the tool must say before its table means anything -/

namespace Fixture

set_option linter.unusedVariables false

theorem two (D N : Nat) (h : D <= N) (k : N < 8) : True := trivial
theorem renamed (A B : Nat) (h : A <= B) (k : B < 8) : True := trivial
theorem crossed (A B : Nat) (h : A <= B) (k : A < 8) : True := trivial
theorem value (N : Nat) (h : 391 <= N) : True := trivial
theorem merged (N : Nat) (h : N <= N) : True := trivial
theorem opposite (H : Nat) (h : 8 <= H) (k : 8 > H) : True := trivial
theorem whole (A B : Int) (h : A <= B) : True := trivial
theorem atoms (p q : Prop) (h : p) (k : p -> Not q) : True := trivial
theorem other_atoms (r s : Prop) (h : r) (k : s -> Not r) : True := trivial
theorem rel {T : Type} (R : T -> T -> Prop) (h : forall x y, R x y) : forall x, R x x := fun x => h x x
theorem rel_same {S : Type} (Q : S -> S -> Prop) (h : forall a b, Q a b) : forall a, Q a a := fun x => h x x
theorem rel_flip {T : Type} (R : T -> T -> Prop) (h : forall x y, R y x) (c : T) : R c c := h c c
theorem rel_at {T : Type} (R : T -> T -> Prop) (c : T) (h : forall x y, R x y) : R c c := h c c
theorem rel_nat (R : Nat -> Nat -> Prop) (h : forall x y, R x y) : forall x, R x x := fun x => h x x

structure Rule (T : Type) where
  Good : T -> T -> Prop
  every : forall x y, Good x y

theorem field {T : Type} (r : Rule T) (x : T) : r.Good x x := r.every x x
theorem not_both (D N : Nat) (h : 9 < D) : Not (D <= N /\ N < 8) := by omega

end Fixture

abbrev F := Prod (Prod Name Name) (List (Prod (Prod String String) (Prod String String)))

def S := "SAME FORM"
def D := "DIFFERENT FORM"

def expected : List F := [
  ((``Fixture.two, ``Fixture.renamed), [(("h", "h"), (S, "D=A, N=B")), (("k", "k"), (S, "N=B"))]),
  -- each pair alone has a renaming, the two together have none
  ((``Fixture.two, ``Fixture.crossed), [(("h", "h"), (S, "D=A, N=B")), (("k", "k"), (D, "`N` would be both `B` and `A`"))]),
  ((``Fixture.two, ``Fixture.crossed), [(("k", "k"), (S, "N=A"))]),
  -- a variable fixed to a value, both ways round
  ((``Fixture.two, ``Fixture.value), [(("h", "h"), (D, "`D` is a variable and `391` is not"))]),
  ((``Fixture.value, ``Fixture.two), [(("h", "h"), (D, "`D` is a variable and `391` is not"))]),
  -- two variables merged into one, both ways round
  ((``Fixture.two, ``Fixture.merged), [(("h", "h"), (D, "`D` and `N` would both be `N`"))]),
  ((``Fixture.merged, ``Fixture.two), [(("h", "h"), (D, "`N` would be both `D` and `N`"))]),
  ((``Fixture.two, ``Fixture.opposite), [(("k", "h"), (D, "`N < 8` against `8 <= H`")), (("k", "k"), (D, "`N < 8` against `8 > H`"))]),
  ((``Fixture.two, ``Fixture.whole), [(("h", "h"), (D, "`Nat` against `Int`"))]),
  ((``Fixture.atoms, ``Fixture.other_atoms), [(("h", "h"), (S, "p=r")), (("k", "k"), (D, "`p` would be both `r` and `s`"))]),
  ((``Fixture.atoms, ``Fixture.two), [(("h", "h"), (D, "`p` is a variable and `D <= N` is not"))]),
  ((``Fixture.rel, ``Fixture.rel_same), [(("h", "h"), (S, "T=S, R=Q")), (("conclusion", "conclusion"), (S, "T=S, R=Q"))]),
  ((``Fixture.rel, ``Fixture.rel_flip), [(("h", "h"), (D, "a part under a quantifier against a part under a quantifier")),
    (("conclusion", "conclusion"), (S, "T=T, R=R"))]),
  -- "for every x" is not "for this c"
  ((``Fixture.rel, ``Fixture.rel_at), [(("h", "h"), (S, "T=T, R=R")), (("conclusion", "conclusion"), (D, "`forall (x : T), R x x` against `R c c`"))]),
  ((``Fixture.rel, ``Fixture.rel_nat), [(("h", "h"), (D, "`T` is a variable and `Nat` is not"))]),
  ((``Fixture.rel, ``Fixture.field), [(("h", "every"), (S, "T=T, R=Good"))]),
  ((``Fixture.two, ``Fixture.not_both), [(("h", "(refuted 1 of 2)"), (S, "D=D, N=N")), (("k", "(refuted 2 of 2)"), (S, "N=N"))]),
  ((`Editorials.Delay.N2_delay_too_long, `Editorials.Delay.N2_delay_acceptable), [(("horizon", "horizon"), (D, "`H < 8` against `8 <= H`"))]),
  ((`Editorials.Delay.N2_delay_too_long, `Editorials.Disagreement.N5_horizon_inconsistent), [(("horizon", "hA"), (S, "H=HA"))])]

end SameForm

open SameForm in
run_cmd liftTermElabM do
  let env <- getEnv
  let mut bad := #[]
  let mut n := 0
  for ((a, b), want) in expected do
    unless env.contains a && env.contains b do
      if [a, b].any (fun z => !env.contains z && env.isNamespace z.getPrefix) then bad := bad.push s!"{a} or {b} is gone, and its namespace is still in the library"
      continue
    let refuted (z : Name) := z == ``Fixture.not_both
    let got <- compareAll (a, refuted a) (b, refuted b) (want.toArray.map (fun z => z.1))
    n := n + want.length
    for (p, w) in want, g in got do
      unless (g.word, g.detail) == w do bad := bad.push s!"{a}, {b}: {p} should be {w}; got {g.word}, {g.detail}"
  let kinds <- compareAll (``Fixture.atoms, false) (``Fixture.other_atoms, false) #[("h", "h"), ("k", "k")]
  unless kinds.map (fun z => z.kind) == #["bare name", "statement"] do bad := bad.push s!"the kinds are {kinds.map (fun z => z.kind)}"
  unless bad.isEmpty do throwError "same form: {bad.size} fixture(s) fail\n{"\n".intercalate bad.toList}"
  logInfo m!"same form: {n} fixtures as expected"

namespace SameForm

def table (path : System.FilePath) : IO (Array (Array String)) := do
  let text := (<- IO.FS.readFile path).replace "\r" ""
  return (((text.splitOn "\n").filter (fun l => l != "")).map (fun l => (l.splitOn "\t").toArray)).toArray

structure Row where
  node : String
  theorem_ : String
  part : String
  deriving Inhabited

def fileName := "tools/same-form.tsv"
def header := "topic\tnode\ttheorem\tpart\tother_theorem\tother_part\tword\tkind\tdetail\n"

/-- The lines of the table for one map: every two rows of one node, the theorem that comes first in the map first. -/
def linesOf (topic path : String) (refuted : String -> Bool) : MetaM (Array String) := do
  let rows <- (<- table path).toList.drop 1 |>.mapM fun l => do
    unless l.size == 5 do throwError "same form: a line of {path} has not five columns: {l}"
    return ({ node := l[0]!, theorem_ := l[1]!, part := l[2]! } : Row)
  let mut order : Array String := #[]
  let mut nodes : Array String := #[]
  for r in rows do
    unless order.contains r.theorem_ do order := order.push r.theorem_
    unless nodes.contains r.node do nodes := nodes.push r.node
  let at_ (t : String) : Nat := (order.findIdx? (fun z => z == t)).getD 0
  let mut pairs : Array (Prod Row Row) := #[]
  for n in nodes do
    let mine := (rows.filter (fun r => r.node == n)).toArray.qsort (fun a b => at_ a.theorem_ < at_ b.theorem_)
    for i in [0:mine.size] do
      for j in [i + 1:mine.size] do
        if mine[i]!.theorem_ == mine[j]!.theorem_ then throwError "same form: {path}: {n} holds two parts of {mine[i]!.theorem_}"
        pairs := pairs.push (mine[i]!, mine[j]!)
  let mut out : Array String := Array.replicate pairs.size ""
  for q in [0:pairs.size] do
    let (a, b) := pairs[q]!
    unless out[q]! == "" do continue
    for t in [a.theorem_, b.theorem_] do
      unless (<- getEnv).contains t.toName do throwError "same form: {path}: no theorem {t} in the library"
    let here := (Array.range pairs.size).filter fun i => pairs[i]!.1.theorem_ == a.theorem_ && pairs[i]!.2.theorem_ == b.theorem_
    let got <- compareAll (a.theorem_.toName, refuted a.theorem_) (b.theorem_.toName, refuted b.theorem_)
      (here.map fun i => (pairs[i]!.1.part, pairs[i]!.2.part))
    for i in here, g in got do
      let (x, y) := pairs[i]!
      out := out.set! i s!"{topic}\t{x.node}\t{x.theorem_}\t{x.part}\t{y.theorem_}\t{y.part}\t{g.word}\t{g.kind}\t{g.detail}\n"
  return out

end SameForm

open SameForm in
run_cmd liftTermElabM do
  let topics <- table "topics.tsv"
  let column := (topics[0]!.findIdx? (fun z => z == "map"))
  let listed <- table "tools/ablation.tsv"
  let refuted (t : String) := listed.any fun l => l[2]? == some "INCONSISTENT" && l[3]? == some t
  let mut lines := #[]
  let mut maps := 0
  for t in topics.toList.drop 1 do
    let some path := column.bind (fun i => t[i]?) | continue
    if path == "-" then continue
    maps := maps + 1
    lines := lines ++ (<- linesOf t[0]! path refuted)
  let text := lines.foldl (fun a b => a ++ b) header
  let count (w : String) := (lines.filter (fun l => (l.splitOn s!"\t{w}\t").length > 1)).size
  logInfo m!"same form: {maps} map(s), {lines.size} declared pair(s): {S} {count S}, {D} {count D}"
  if let some dir <- IO.getEnv "SAME_FORM_OUT" then
    let path := System.FilePath.mk dir / fileName
    if let some d := path.parent then IO.FS.createDirAll d
    IO.FS.writeFile path text
  else if !(<- System.FilePath.pathExists fileName) then
    logInfo m!"same form: no {fileName}: the form of the declared pairs is not checked"
  else unless (<- IO.FS.readFile fileName) == text do
    throwError "same form: {fileName} differs from what the library gives; run with SAME_FORM_OUT=. and read the difference"
