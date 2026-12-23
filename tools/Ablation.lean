import Lean.Elab.Command
import Lean.Elab.Tactic
import Lean.Util.CollectAxioms
import Proofs

/-!
# Is each premise needed, and can the premises stand together?

Run from the repository root, after `lake build`:
`lake env lean $(python3 tools/lean_entry.py Ablation)`. `tools/lean_entry.py` puts the library of
`topics.tsv` in the lines `import Proofs`, `def libraries` and `def adrFolder`.
Without arguments it fails when the committed report differs from what the library gives.
`ABLATION_ONLY=<topic>,A0041` restricts the run to topics or argument ids; `ABLATION_OUT=.` writes
the report: `tools/ablation-report.tsv`, `docs/PREMISES.md`, `docs/PREMISES.it.md`, and `tools/switch-report.tsv`
when a theorem has two premises or more that are IDLE one at a time (see `several`). The theorems come from `tools/ablation.tsv`, never from the text of a verdict.

For each theorem the tool reads the ELABORATED statement, splits it into data, premises and conclusion
(the hypotheses of a quantified conclusion and the fields of a structure included), and asks:

* can all the premises hold together?
* for each premise: can the others hold while the conclusion fails?

It looks for a small finite model: every type variable becomes a type of 1, 2, ... elements, every
predicate a table, every number one of the few numbers near those of the statement. The search is not
trusted: a model counts only when Lean's kernel has accepted a proof that, in that model, the premises
hold (and the conclusion fails).

The words:
* `NEEDED`: a checked model without that premise. The rest does not entail the conclusion.
* `IDLE`: a checked proof of the conclusion without that premise.
* `TOGETHER`: a checked model of all the premises.
* `CONTRADICTORY`: a checked proof that the premises cannot all hold.
* `UNKNOWN`: no model with up to `k` elements per type, no proof found. Nothing follows from it.
* `OUT OF REACH`: the search cannot express the question (all numbers, lists, functions of functions ...).
-/

open Lean Meta Elab Command

namespace Ablation

/-- The library whose theorems are read, and `Proofs`, whose core every library builds on. -/
def libraries : List Name := [`Proofs]

/-- Where the pages written here link to the decision records: beside them, or at the address of the engine. -/
def adrFolder : String := "adr/"

/-- Is the module part of those libraries? -/
def ofLibrary (module : Name) : Bool := libraries.any (fun l => l.isPrefixOf module)

/-- Pairs, spelled in ASCII. -/
scoped infixr:35 " ** " => Prod

/-- Element `i` of the type with `n + 1` elements. -/
def el (n i : Nat) : Fin (n + 1) := Fin.ofNat (n + 1) i

/-- A quantifier over a type that a list exhausts is decided on the list. -/
def decAll {A : Type} (l : List A) (full : forall x, List.Mem x l) (p : A -> Prop)
    (d : forall x, Decidable (p x)) : Decidable (forall x, p x) :=
  @decidable_of_iff _ (forall x, List.Mem x l -> p x)
    (Iff.intro (fun h x => h x (full x)) (fun h x _ => h x)) (@List.decidableBAll A p d l)

def decEx {A : Type} (l : List A) (full : forall x, List.Mem x l) (p : A -> Prop)
    (d : forall x, Decidable (p x)) : Decidable (Exists p) :=
  @decidable_of_iff _ (Exists fun x => And (List.Mem x l) (p x))
    (Iff.intro (fun h => h.elim fun x hx => Exists.intro x hx.2)
      (fun h => h.elim fun x hx => Exists.intro x (And.intro (full x) hx))) (@List.decidableBEx A p d l)

/-- Every yes/no function on a type of `n` elements is tried, element by element. -/
def decFun : (n : Nat) -> (Q : (Fin n -> Bool) -> Prop) -> (forall f, Decidable (Q f)) -> Decidable (forall f, Q f)
  | 0, Q, d => @decidable_of_iff _ (Q fun x => x.elim0)
      (Iff.intro (fun h f => Eq.mp (congrArg Q (funext fun x => x.elim0 : (fun x => x.elim0) = f)) h) (fun h => h _)) (d _)
  | n + 1, Q, d => @decidable_of_iff _
      (And (forall f : Fin n -> Bool, Q (fun x => Fin.cases true f x)) (forall f : Fin n -> Bool, Q (fun x => Fin.cases false f x)))
      (Iff.intro (fun h g => by
          have e : (fun x => Fin.cases (g 0) (fun i => g i.succ) x) = g := by
            funext x; cases x using Fin.cases <;> rfl
          rw [<- e]
          cases g 0
          . exact h.2 _
          . exact h.1 _) (fun h => And.intro (fun _ => h _) (fun _ => h _)))
      (@instDecidableAnd _ _ (decFun n _ fun _ => d _) (decFun n _ fun _ => d _))

/-- A quantifier over the predicates of a type of `n` elements. -/
def decAllPred (n : Nat) (Q : (Fin n -> Prop) -> Prop)
    (d : forall f : Fin n -> Bool, Decidable (Q fun x => f x = true)) : Decidable (forall p, Q p) :=
  @decidable_of_iff _ (forall f : Fin n -> Bool, Q fun x => f x = true)
    (Iff.intro (fun h p => by
      have := h (fun x => @decide (p x) (Classical.propDecidable _))
      simpa using this) (fun h _ => h _)) (decFun n _ d)

def decExPred (n : Nat) (Q : (Fin n -> Prop) -> Prop)
    (d : forall f : Fin n -> Bool, Decidable (Q fun x => f x = true)) : Decidable (Exists Q) :=
  @decidable_of_iff _ (Not (forall p, Not (Q p))) (by simp)
    (@instDecidableNot _ (decAllPred n (fun p => Not (Q p)) fun f => @instDecidableNot _ (d f)))

def decAllProp (Q : Prop -> Prop) (t : Decidable (Q True)) (f : Decidable (Q False)) : Decidable (forall p, Q p) :=
  @decidable_of_iff _ (And (Q True) (Q False))
    (Iff.intro (fun h p => (Classical.em p).elim (fun x => Eq.mpr (congrArg Q (eq_true x)) h.1) (fun x => Eq.mpr (congrArg Q (eq_false x)) h.2))
      (fun h => And.intro (h _) (h _))) (@instDecidableAnd _ _ t f)

def decExProp (Q : Prop -> Prop) (t : Decidable (Q True)) (f : Decidable (Q False)) : Decidable (Exists Q) :=
  @decidable_of_iff _ (Not (forall p, Not (Q p))) (by simp)
    (@instDecidableNot _ (decAllProp (fun p => Not (Q p)) (@instDecidableNot _ t) (@instDecidableNot _ f)))

def decPropEq (p q : Prop) (d : Decidable (Iff p q)) : Decidable (p = q) :=
  @decidable_of_iff _ (Iff p q) (Iff.intro propext iff_of_eq) d

/-! ## Formulas over yes/no cells, and the search -/

inductive F where
  | tt | ff
  | cell (i : Nat) (pos : Bool)
  | all (xs : Array F) (size : Nat)
  | any (xs : Array F) (size : Nat)
  deriving Inhabited

/-- How many nodes, repetitions counted: what a walk through the formula costs. -/
def F.size : F -> Nat
  | .all _ n | .any _ n => n
  | _ => 1

def sizeOf' (xs : Array F) : Nat := xs.foldl (fun n x => n + x.size) 1

def mkAll (xs : Array F) : F := Id.run do
  let mut out := #[]
  for x in xs do
    match x with
    | .tt => pure ()
    | .ff => return .ff
    | .all ys _ => out := out ++ ys
    | x => out := out.push x
  if out.size == 0 then .tt else if h : out.size = 1 then out[0] else .all out (sizeOf' out)

def mkAny (xs : Array F) : F := Id.run do
  let mut out := #[]
  for x in xs do
    match x with
    | .ff => pure ()
    | .tt => return .tt
    | .any ys _ => out := out ++ ys
    | x => out := out.push x
  if out.size == 0 then .ff else if h : out.size = 1 then out[0] else .any out (sizeOf' out)

partial def F.not : F -> F
  | .tt => .ff
  | .ff => .tt
  | .cell i p => .cell i (!p)
  | .all xs _ => mkAny (xs.map F.not)
  | .any xs _ => mkAll (xs.map F.not)

def F.imp (a b : F) : F := mkAny #[a.not, b]
def F.iff (a b : F) : F := mkAll #[a.imp b, b.imp a]

/-- Simplify under a partial assignment (0 no, 1 yes, 2 open), counting the nodes visited. -/
partial def F.simp (asg : ByteArray) : F -> StateM Nat F
  | .cell i p => do
    modify (fun z => z + 1)
    let v := asg.get! i
    return if v == 2 then .cell i p else if (v == 1) == p then .tt else .ff
  | .all xs _ => do
    modify (fun z => z + 1)
    let mut out := #[]
    for x in xs do
      match <- x.simp asg with
      | .tt => pure ()
      | .ff => return .ff
      | .all ys _ => out := out ++ ys
      | y => out := out.push y
    return if out.size == 0 then .tt else if h : out.size = 1 then out[0] else .all out (sizeOf' out)
  | .any xs _ => do
    modify (fun z => z + 1)
    let mut out := #[]
    for x in xs do
      match <- x.simp asg with
      | .ff => pure ()
      | .tt => return .tt
      | .any ys _ => out := out ++ ys
      | y => out := out.push y
    return if out.size == 0 then .ff else if h : out.size = 1 then out[0] else .any out (sizeOf' out)
  | x => return x

partial def F.first : F -> Option (Nat ** Bool)
  | .cell i p => some (i, p)
  | .all xs _ | .any xs _ => xs.findSome? F.first
  | _ => none

inductive Found where
  | model (asg : ByteArray)
  | none
  | budget
  deriving Inhabited

/-- Exhaustive search with forced cells; `budget` bounds the nodes visited. -/
partial def solve (budget : Nat) (asg : ByteArray) (f : F) : StateM Nat Found := do
  if (<- get) > budget then return .budget
  match <- f.simp asg with
  | .ff => return .none
  | .tt => return .model asg
  | g =>
    -- a cell that stands alone among the requirements is forced
    let units := match g with
      | .all xs _ => xs.filterMap fun (x : F) => match x with | .cell i p => some (i, p) | _ => none
      | .cell i p => #[(i, p)]
      | _ => #[]
    if units.size > 0 then
      let mut a := asg
      for (i, p) in units do
        let v : UInt8 := if p then 1 else 0
        if a.get! i == 2 then a := a.set! i v
        else if a.get! i != v then return .none
      solve budget a g
    else
      -- branch inside the shortest alternative
      let pick := match g with
        | .all xs _ => xs.foldl (init := (none : Option F)) fun (b : Option F) (x : F) =>
          match b, x with
          | some (F.any ys _), F.any zs _ => if zs.size < ys.size then some x else b
          | none, _ => some x
          | _, _ => b
        | g => some g
      match pick.bind F.first with
      | none => return .none
      | some (i, p) =>
        match <- solve budget (asg.set! i (if p then 1 else 0)) g with
        | .none => solve budget (asg.set! i (if p then 0 else 1)) g
        | r => return r

/-! ## Domains -/

/-- A finite range of values: the listed elements of a type, the predicates over such types (coded by
    the bits of their table), or a few numbers. -/
inductive Dom where
  | fin (type : Expr) (els : Array Expr)
  | pred (type : Expr) (args : Array Dom)
  | num (type : Expr) (vals : Array Int)
  deriving Inhabited

partial def Dom.size : Dom -> Nat
  | .fin _ els => els.size
  | .pred _ args => 2 ^ (args.foldl (fun n a => n * a.size) 1)
  | .num _ vs => vs.size

def cells (args : Array Dom) : Nat := args.foldl (fun n a => n * a.size) 1

/-- The coordinates of a cell of a table. -/
def coords (args : Array Dom) (i : Nat) : Array Nat := Id.run do
  let mut i := i
  let mut out := #[]
  for a in args.reverse do
    out := out.push (i % a.size); i := i / a.size
  return out.reverse

def outOfReach {A : Type} (why : String) : MetaM A := throwError "out of reach: {why}"

def headName (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => toString n
  | .forallE .. => "a function type"
  | .sort _ => "a quantifier over types"
  | _ => "an unnamed term"

structure Ctx where
  nums : Array Int := #[]

mutual
partial def domOf (c : Ctx) (t : Expr) : MetaM Dom := do
  let t <- whnf t
  match t with
  | .sort l => if l.isZero then return .pred t #[] else outOfReach "a quantifier over types"
  | .forallE .. => forallTelescopeReducing t fun xs r => do
    unless (<- whnf r).isProp do outOfReach "a quantifier or a table over functions"
    let args <- xs.mapM fun x => do
      let d <- inferType x
      if d.hasAnyFVar (fun f => xs.any (fun z => z.fvarId! == f)) then outOfReach "a dependent type"
      domOf c d
    if cells args > 8 then outOfReach "predicates over more than 8 cells"
    return .pred t args
  | _ =>
    if t.isConstOf ``Nat || t.isConstOf ``Int then outOfReach s!"all the numbers of {t}"
    if t.isAppOfArity ``Fin 1 then
      let some n <- (evalNat t.appArg!).run | outOfReach "Fin of a variable"
      if n == 0 || n > 6 then outOfReach s!"Fin {n}"
      return .fin t ((Array.range n).map fun i => mkApp2 (mkConst ``el) (mkRawNatLit (n - 1)) (mkRawNatLit i))
    let .const n _ := t.getAppFn | outOfReach "a variable type"
    let some (.inductInfo i) := (<- getEnv).find? n | outOfReach s!"the type {n}"
    if i.numIndices != 0 || i.numParams != 0 || i.ctors.isEmpty then outOfReach s!"the type {n}"
    for k in i.ctors do
      let some (.ctorInfo k) := (<- getEnv).find? k | outOfReach s!"the type {n}"
      if k.numFields != 0 then outOfReach s!"the type {n}"
    if i.ctors.length > 12 then outOfReach s!"the type {n}"
    return .fin t (i.ctors.toArray.map fun k => mkConst k (t.getAppFn.constLevels!))
end

/-- Element `i` of a domain as a term; a predicate is the list of the cells where it holds. -/
partial def lit : Dom -> Nat -> MetaM Expr
  | .fin _ els, i => return els[i]!
  | .num t vs, i => do
    let v := vs[i]!
    if t.isConstOf ``Nat then return mkNatLit v.toNat else return toExpr v
  | .pred t args, code => do
    if args.isEmpty then return mkConst (if code == 1 then ``True else ``False)
    forallBoundedTelescope t args.size fun xs _ => do
      let mut alts := #[]
      for i in [0:cells args] do
        if code.testBit i then alts := alts.push (<- atCell args xs i)
      mkLambdaFVars xs (alts.foldr (init := none) (fun a b => match b with
        | none => some a | some b => some (mkApp2 (mkConst ``Or) a b)) |>.getD (mkConst ``False))
where
  atCell (args : Array Dom) (xs : Array Expr) (i : Nat) : MetaM Expr := do
    let co := coords args i
    let mut eqs := #[]
    for a in args, x in xs, j in co do eqs := eqs.push (<- same a x j)
    return eqs.pop.foldr (fun a b => mkApp2 (mkConst ``And) a b) eqs.back!
  same (a : Dom) (x : Expr) (j : Nat) : MetaM Expr := do
    match a with
    | .pred t args =>
      if args.isEmpty then
        return if j == 1 then x else mkNot x
      let v <- lit a j
      forallBoundedTelescope t args.size fun ys _ => mkForallFVars ys (mkIff (mkAppN x ys) (mkAppN v ys).headBeta)
    | _ => mkEq x (<- lit a j)

/-- The value of a parameter in every cell: a formula for a predicate, guarded values otherwise. -/
structure Table where
  args : Array Dom
  res : Option Dom          -- none: a predicate
  base : Nat                -- first cell in the assignment

abbrev Vals := Array (Int ** F)

structure Gr where
  ctx : Ctx
  tables : Std.HashMap FVarId Table

def isTrueType (e : Expr) : MetaM Bool := return (<- whnfD (<- inferType e)).isProp

/-- Guarded values are products; past this size the question is given up, not answered. -/
def bounded (vs : Vals) : MetaM Vals := do
  if vs.foldl (fun n v => n + v.2.size) 0 > 100000 then outOfReach "a statement too large once written out"
  return vs

def mergeVals (vs : Vals) : Vals := Id.run do
  let mut keys : Array Int := #[]
  let mut m : Std.HashMap Int (Array F) := {}
  for (v, f) in vs do
    if f matches .ff then continue
    if let some o := m[v]? then m := m.insert v (o.push f)
    else keys := keys.push v; m := m.insert v #[f]
  return keys.map fun k => (k, mkAny m[k]!)

def comb (a b : Vals) (op : Int -> Int -> Int) : Vals :=
  mergeVals (a.flatMap fun (x, f) => b.map fun (y, g) => (op x y, mkAll #[f, g]))

def cmp (a b : Vals) (r : Int -> Int -> Bool) : F :=
  mkAny (a.flatMap fun (x, f) => (b.filter fun (y, _) => r x y).map fun (_, g) => mkAll #[f, g])

/-- A table value of a finite type that stands inside `e`, with nothing bound in it. -/
def innerValue (g : Gr) (e : Expr) : Option (Expr ** Dom) := do
  let isIt (x : Expr) : Bool := match x.getAppFn with
    | .fvar f => match g.tables[f]? with
      | some t => (t.res matches some (.fin ..)) && x.getAppNumArgs == t.args.size && !x.hasLooseBVars
      | none => false
    | _ => false
  let x <- e.find? isIt
  let t <- g.tables[x.getAppFn.fvarId!]?
  return (x, <- t.res)

mutual
/-- `e` is stuck on a value the tables decide: one case for each value. -/
partial def splitOn (g : Gr) (e : Expr) (k : F -> Expr -> MetaM Unit) : MetaM Bool := do
  let some (x, d) := innerValue g e | return false
  if e == x then return false
  for (v, c) in <- vals g d x do
    let l <- lit d v.toNat
    k c (e.replace fun y => if y == x then some l else none)
  return true

/-- A closed statement (its parameters are tables) as a formula over cells. -/
partial def form (g : Gr) (e : Expr) : MetaM F := do
  let f <- form' g e
  if f.size > 100000 then outOfReach "a statement too large once written out"
  return f

partial def form' (g : Gr) (e0 : Expr) : MetaM F := do
  let e := e0.consumeMData.headBeta
  Core.checkSystem "ablation"
  match e.getAppFnArgs with
  | (``True, #[]) => return .tt
  | (``False, #[]) => return .ff
  | (``And, #[a, b]) => return mkAll #[<- form g a, <- form g b]
  | (``Or, #[a, b]) => return mkAny #[<- form g a, <- form g b]
  | (``Not, #[a]) => return (<- form g a).not
  | (``Iff, #[a, b]) => return (<- form g a).iff (<- form g b)
  | (``Exists, #[t, p]) => quant g t (fun x => p.beta #[x]) mkAny
  | (``Eq, #[t, a, b]) => equal g t a b
  | (``Ne, #[t, a, b]) => return (<- equal g t a b).not
  | (``LE.le, #[t, _, a, b]) => order g t a b (fun x y => x <= y) e
  | (``LT.lt, #[t, _, a, b]) => order g t a b (fun x y => x < y) e
  | (``GE.ge, #[t, _, a, b]) => order g t a b (fun x y => x >= y) e
  | (``GT.gt, #[t, _, a, b]) => order g t a b (fun x y => x > y) e
  | (``ite, #[_, c, _, a, b]) => do
    let c <- form g c
    return mkAll #[c.imp (<- form g a), c.not.imp (<- form g b)]
  | _ =>
  match e with
  | .forallE _ d b _ =>
    if <- isTrueType d then
      if b.hasLooseBVars then outOfReach "a statement about a proof"
      return (<- form g d).imp (<- form g b)
    quant g d (fun x => b.instantiate1 x) mkAll
  | _ =>
    if let .fvar f := e.getAppFn then
      if let some t := g.tables[f]? then
        if t.res.isNone && e.getAppNumArgs == t.args.size then
          return mkAny ((<- lookup g t e.getAppArgs).map fun (i, c) => mkAll #[c, .cell (t.base + i) true])
      outOfReach "a parameter of an unsupported type"
    if let some n := e.getAppFn.constName? then
      if (<- getEnv).find? n matches some (.inductInfo _) then outOfReach s!"the inductive predicate {headName e}"
    match <- step? e with
    | some e' => form g e'
    | none =>
      let out <- IO.mkRef #[]
      if <- splitOn g e fun c e' => do let f <- form g e'; out.modify (fun z => z.push (mkAll #[c, f])) then
        return mkAny (<- out.get)
      stuck e

partial def step? (e : Expr) : MetaM (Option Expr) := do
  let e' <- whnfCore e
  if e' != e then return some e'
  unfoldDefinition? e

partial def stuck {A : Type} (e : Expr) : MetaM A := do
  if e.getAppFn.isConst then outOfReach (headName e)
  let shown <- ppExpr e
  outOfReach s!"the term {(toString shown).take 60}"

partial def step (e : Expr) : MetaM Expr := do
  match <- step? e with
  | some e' => return e'
  | none => stuck e

partial def quant (g : Gr) (t : Expr) (body : Expr -> Expr) (k : Array F -> F) : MetaM F := do
  let d <- domOf g.ctx t
  let mut out := #[]
  for i in [0:d.size] do out := out.push (<- form g (body (<- lit d i)))
  return k out

partial def compare (g : Gr) (t a b : Expr) (r : Int -> Int -> Bool) : MetaM F := do
  let a <- number g (t.isConstOf ``Nat) a
  let b <- number g (t.isConstOf ``Nat) b
  let total (v : Vals) := v.foldl (fun n v => n + v.2.size) 0
  if total a * b.size + total b * a.size > 200000 then outOfReach "too many numbers"
  return cmp a b r

partial def order (g : Gr) (t a b : Expr) (r : Int -> Int -> Bool) (e : Expr) : MetaM F := do
  let t <- whnfR t
  if t.isConstOf ``Nat || t.isConstOf ``Int then
    return <- compare g t a b r
  form g (<- step (<- unfoldDefinition? e).get!)

partial def equal (g : Gr) (t a b : Expr) : MetaM F := do
  let t <- whnf t
  if t.isProp then return (<- form g a).iff (<- form g b)
  if t.isConstOf ``Nat || t.isConstOf ``Int then
    return <- compare g t a b (fun x y => x == y)
  if t.isForall then
    -- two functions are equal when they agree on every argument
    let .forallE n d r bi := t | unreachable!
    return <- form g (.forallE n d (mkApp3 (mkConst ``Eq [<- lvl t]) r (.app a (.bvar 0)) (.app b (.bvar 0))) bi)
  let d <- domOf g.ctx t
  return cmp (<- vals g d a) (<- vals g d b) (fun x y => x == y)
where
  lvl (t : Expr) : MetaM Level := forallTelescope t fun _ r => getLevel r

partial def number (g : Gr) (nat : Bool) (e0 : Expr) : MetaM Vals := do
  let e := e0.consumeMData.headBeta
  if let .lit (.natVal n) := e then return #[(Int.ofNat n, .tt)]
  let bin (a b : Expr) (op : Int -> Int -> Int) : MetaM Vals := do
    let a <- number g nat a
    let b <- number g nat b
    if a.size * b.size > 4096 then outOfReach "too many numbers"
    if (a.foldl (fun n v => n + v.2.size) 0) * b.size > 100000 then outOfReach "too many numbers"
    bounded (comb a b op)
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => return #[(Int.ofNat n, .tt)]
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin a b (fun x y => x + y)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => bin a b (fun x y => x * y)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => bin a b (fun x y => if nat && x < y then 0 else x - y)
  | (``Nat.succ, #[a]) => return (<- number g nat a).map fun (v, f) => (v + 1, f)
  | (``Neg.neg, #[_, _, a]) => return (<- number g nat a).map fun (v, f) => (-v, f)
  | (``ite, #[_, c, _, a, b]) => do
    let c <- form g c
    let a <- number g nat a
    let b <- number g nat b
    return mergeVals (a.map (fun (v, f) => (v, mkAll #[c, f])) ++ b.map (fun (v, f) => (v, mkAll #[c.not, f])))
  | _ =>
    if let .fvar f := e.getAppFn then
      if let some t := g.tables[f]? then
        if let some (.num _ vs) := t.res then
          return <- fromTable g t e vs.size (fun j => vs[j]!)
      outOfReach "a parameter of an unsupported type"
    match <- step? e with
    | some e' => number g nat e'
    | none =>
      let out <- IO.mkRef #[]
      if <- splitOn g e fun c e' => do
          for (v, f) in <- number g nat e' do out.modify (fun z => z.push (v, mkAll #[c, f])) then
        return mergeVals (<- out.get)
      stuck e

partial def fromTable (g : Gr) (t : Table) (e : Expr) (n : Nat) (val : Nat -> Int) : MetaM Vals := do
  unless e.getAppNumArgs == t.args.size do outOfReach "a function as a value"
  let at_ <- lookup g t e.getAppArgs
  return mergeVals (at_.flatMap fun (i, c) => (Array.range n).map fun j =>
    (val j, mkAll #[c, .cell (t.base + i * n + j) true]))

/-- Which cell of the table the arguments point at. -/
partial def lookup (g : Gr) (t : Table) (args : Array Expr) : MetaM (Array (Nat ** F)) := do
  let mut acc : Array (Nat ** F) := #[(0, .tt)]
  for d in t.args, a in args do
    let vs <- vals g d a
    acc := acc.flatMap fun (i, f) => vs.map fun (v, h) => (i * d.size + v.toNat, mkAll #[f, h])
    if acc.foldl (fun n (v : Nat ** F) => n + v.2.size) 0 > 100000 then outOfReach "a statement too large once written out"
  return acc.filter fun (_, f) => !(f matches .ff)

/-- The value of a term of a finite domain: guarded positions in the domain. -/
partial def vals (g : Gr) (d : Dom) (e0 : Expr) : MetaM Vals := do
  let e := e0.consumeMData.headBeta
  match d with
  | .num .. => outOfReach "numbers as arguments"
  | .pred _ args =>
    let mut acc : Vals := #[(0, .tt)]
    for i in [0:cells args] do
      let co := coords args i
      let xs <- (args.zip co).mapM fun (a, j) => lit a j
      let c <- form g (e.beta xs)
      acc := acc.flatMap fun (v, f) =>
        #[(v, mkAll #[f, c.not]), (v + Int.ofNat (2 ^ i), mkAll #[f, c])].filter fun (_, f) => !(f matches .ff)
      acc <- bounded acc
    return acc
  | .fin _ els =>
    if let some i := els.findIdx? (fun z => z == e) then return #[(Int.ofNat i, .tt)]
    let two (f : F) : Vals := #[(0, f.not), (1, f)]    -- Bool: false, true
    let bool (a : Expr) : MetaM F := do
      return mkAny ((<- vals g d a).filterMap fun (v, f) => if v == 1 then some f else none)
    match e.getAppFnArgs with
    | (``Decidable.decide, #[p, _]) => return two (<- form g p)
    | (``and, #[a, b]) => return two (mkAll #[<- bool a, <- bool b])
    | (``or, #[a, b]) => return two (mkAny #[<- bool a, <- bool b])
    | (``not, #[a]) => return two (<- bool a).not
    | (``ite, #[_, c, _, a, b]) =>
      let c <- form g c
      return mergeVals ((<- vals g d a).map (fun (v, f) => (v, mkAll #[c, f])) ++
        (<- vals g d b).map (fun (v, f) => (v, mkAll #[c.not, f])))
    | _ =>
      if let .fvar f := e.getAppFn then
        if let some t := g.tables[f]? then
          if let some (.fin ..) := t.res then return <- fromTable g t e els.size Int.ofNat
        outOfReach "a parameter of an unsupported type"
      match <- step? e with
      | some e' => vals g d e'
      | none =>
        let out <- IO.mkRef #[]
        if <- splitOn g e fun c e' => do
            for (v, f) in <- vals g d e' do out.modify (fun z => z.push (v, mkAll #[c, f])) then
          return mergeVals (<- out.get)
        stuck e
end

/-! ## The certificate: a decision procedure built along the statement, run by the kernel -/

/-- The proof that a list of all the constructors is complete. -/
def fullList (t : Expr) (els : Array Expr) : MetaM (Expr ** Expr) := do
  let l <- mkListLit t els.toList
  let x0 <- withLocalDeclD `x t fun x => do
    let goal <- mkFreshExprMVar (<- mkAppM ``List.Mem #[x, l])
    let gs <- if t.isAppOf ``Fin then pure [goal.mvarId!] else
      pure ((<- goal.mvarId!.cases x.fvarId!).toList.map (fun z => z.mvarId))
    for g in gs do
      if t.isAppOf ``Fin then
        let all <- mkDecideProof (<- withLocalDeclD `y t fun y => do
          mkForallFVars #[y] (<- mkAppM ``Membership.mem #[l, y]))
        g.assign (mkApp all x)
      else
        g.withContext do
          let tgt <- instantiateMVars (<- g.getType)
          let mut done := false
          let y := tgt.appFn!.appArg!
          let mut rest := els.toList
          let mut wrap : Expr -> MetaM Expr := pure
          while !done do
            match rest with
            | [] => throwError "constructor not listed"
            | z :: zs =>
              let w := wrap
              if z == y then
                g.assign (<- w (<- mkAppOptM ``List.Mem.head #[t, y, <- mkListLit t zs])); done := true
              else
                wrap := fun p => do w (<- mkAppOptM ``List.Mem.tail #[t, y, z, none, p])
                rest := zs
    mkLambdaFVars #[x] (<- instantiateMVars goal)
  return (l, x0)

mutual
partial def dec (c : Ctx) (p0 : Expr) : MetaM Expr := do
  let p := p0.consumeMData.headBeta
  let k := fun (n : Name) => mkConst n
  match p.getAppFnArgs with
  | (``True, #[]) => return k ``instDecidableTrue
  | (``False, #[]) => return k ``instDecidableFalse
  | (``And, #[a, b]) => return mkApp4 (k ``instDecidableAnd) a b (<- dec c a) (<- dec c b)
  | (``Or, #[a, b]) => return mkApp4 (k ``instDecidableOr) a b (<- dec c a) (<- dec c b)
  | (``Not, #[a]) => return mkApp2 (k ``instDecidableNot) a (<- dec c a)
  | (``Iff, #[a, b]) => return mkApp4 (k ``instDecidableIff) a b (<- dec c a) (<- dec c b)
  | (``Exists, #[t, q]) => over c t q ``decEx ``Nat.decidableExistsFin
  | (``Ne, #[t, a, b]) => dec c (mkNot (<- mkEq a b) |> fun e => if t.isProp then e else e)
  | (``Eq, #[t, a, b]) =>
    let t <- whnf t
    if t.isProp then return mkApp3 (k ``decPropEq) a b (<- dec c (mkIff a b))
    if t.isForall then outOfReach "equality of functions, in the certificate"
    synthInstance (mkApp (k ``Decidable) p)
  | (``ite, #[_, q, _, a, b]) => do
    let _ := (q, a, b); synthInstance (mkApp (k ``Decidable) p)
  | _ =>
  match p with
  | .forallE n d b bi =>
    if <- isTrueType d then
      let dd <- dec c d
      let db <- dec c b
      return <- mkAppOptM ``instDecidableForall #[d, b, dd, db]
    over c d (.lam n d b bi) ``decAll ``Nat.decidableForallFin
  | _ =>
    if let some i <- try pure (some (<- synthInstance (mkApp (k ``Decidable) p))) catch _ => pure none then
      return i
    dec c (<- step p)

partial def over (c : Ctx) (t q : Expr) (lem finLem : Name) : MetaM Expr := do
  let ex := lem == ``decEx
  if let .pred _ args := <- domOf c t then
    if args.isEmpty then
      return mkApp3 (mkConst (if ex then ``decExProp else ``decAllProp)) q
        (<- dec c (q.beta #[mkConst ``True])) (<- dec c (q.beta #[mkConst ``False]))
    if let #[.fin a _] := args then
      if a.isAppOf ``Fin then
        let ds <- withLocalDeclD `f (<- mkArrow a (mkConst ``Bool)) fun f => do
          let holds <- withLocalDeclD `x a fun x => do
            mkLambdaFVars #[x] (<- mkEq (mkApp f x) (mkConst ``true))
          mkLambdaFVars #[f] (<- dec c (q.beta #[holds]))
        return mkApp3 (mkConst (if ex then ``decExPred else ``decAllPred)) a.appArg! q ds
  let d <- domOf c t
  match d with
  | .fin t els =>
    if t.isAppOf ``Fin then
      let ds <- withLocalDeclD `x t fun x => do mkLambdaFVars #[x] (<- dec c (q.beta #[x]))
      return mkApp3 (mkConst finLem) t.appArg! q ds
    let (l, full) <- fullList t els
    -- one decision for each element, so that a definition by cases meets the element it needs
    let byCases <- withLocalDeclD `x t fun x => do
      let motive <- mkLambdaFVars #[x] (mkApp (mkConst ``Decidable) (q.beta #[x]))
      let rec_ := mkConst (t.getAppFn.constName!.str "rec") (.succ .zero :: t.getAppFn.constLevels!)
      mkLambdaFVars #[x] (mkApp (mkAppN (.app rec_ motive) (<- els.mapM fun e => dec c (q.beta #[e]))) x)
    let ds := byCases
    return mkApp5 (mkConst lem) t l full q ds
  | _ => outOfReach "predicates as a domain, in the certificate"
end

/-- Lean's kernel on one declaration, here and now. `addDecl` may check in another thread and only log
    the error: a caller would take a refused proof for an accepted one. The environment is left as it was. -/
def kernel (d : Declaration) : MetaM (Except String Environment) := do
  match (<- getEnv).addDeclCore 0 1000 d none with
  | .ok env => return .ok env
  | .error e => return .error (<- (e.toMessageData {}).toString)

/-- The declaration `Ablation.certificate` of `env` rests on the three standard axioms only. -/
def standard (env : Environment) : MetaM Bool := do
  let ax <- withEnv env (collectAxioms `Ablation.certificate)
  return ax.all [``propext, ``Classical.choice, ``Quot.sound].contains

/-- The kernel accepts a proof of `p` by evaluation, on the three standard axioms only. -/
def certify (c : Ctx) (p : Expr) : MetaM Unit := do
  let d <- instantiateMVars (<- dec c p)
  if p.hasFVar || p.hasMVar || d.hasFVar || d.hasMVar then throwError "open certificate"
  let pr := mkApp3 (mkConst ``of_decide_eq_true) p d
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
  match <- kernel (.thmDecl { name := `Ablation.certificate, levelParams := [], type := p, value := pr }) with
  | .error e => throwError "refused by the kernel: {e}"
  | .ok env => unless <- standard env do throwError "a certificate on another axiom"

/-! ## The statement: data, premises, conclusion -/

structure Prem where
  name : Name
  type : Expr
  binder : Option Nat     -- its place among the binders of the theorem, when it is one of them
  deriving Inhabited

structure Problem where
  params : Array Expr := #[]
  prems : Array Prem := #[]
  concl : Expr := mkConst ``False
  types : Nat := 0        -- how many type variables were met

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

/-- Walk the statement with the type variables replaced by types of the given sizes. For a row whose
    verdict is INCONSISTENT and whose theorem ends in `Not X`, the parts of `X` count as premises. -/
partial def withProblem {A : Type} (sizes : Array Nat) (refuted : Bool) (type : Expr)
    (k : Problem -> MetaM A) : MetaM A := go type 0 0 {}
where
  go (e : Expr) (idx skip : Nat) (p : Problem) : MetaM A := do
    let e := e.consumeMData.headBeta
    let .forallE n d b _ := e |
      let e <- reduceFields e
      if refuted then
        if let (``Not, #[x]) := e.getAppFnArgs then
          let xs := conjuncts x
          let ps := xs.mapIdx fun i x => { name := .mkSimple s!"(refuted {i + 1} of {xs.size})", type := x, binder := none }
          return <- k { p with prems := p.prems ++ ps, concl := mkConst ``False }
      return <- k { p with concl := e }
    let idx' := if skip == 0 then idx + 1 else idx
    let skip' := skip - 1
    let d <- reduceFields d
    let dw <- whnf d
    if let .sort l := dw then
      unless l.isZero do
        let s := sizes[p.types]?.getD 1
        return <- go (b.instantiate1 (mkApp (mkConst ``Fin) (mkNatLit s))) idx' skip' { p with types := p.types + 1 }
    if (<- isClass? d).isSome then
      if let some i <- synthInstance? d then return <- go (b.instantiate1 i) idx' skip' p
    -- a structure: its fields, statements included, stand in its place
    if let .const s us := d.getAppFn then
      if isStructure (<- getEnv) s && !(s == ``And || s == ``Iff || s == ``Fin || s == ``Subtype || s == ``PUnit) then
        let ctor := getStructureCtor (<- getEnv) s
        if ctor.numFields > 0 then
          let ps := d.getAppArgs
          let ct <- instantiateForall (ctor.type.instantiateLevelParams ctor.levelParams us) ps
          let e' <- forallBoundedTelescope ct ctor.numFields fun fs _ => do
            mkForallFVars fs (b.instantiate1 (mkAppN (mkConst ctor.name us) (ps ++ fs)))
          return <- go e' idx' (skip' + ctor.numFields) p
    withLocalDeclD n d fun x => do
      if <- isProp d then
        let about <- match d.getAppFn with
          | .fvar f => pure s!": {(<- f.getUserName).eraseMacroScopes}"
          | _ => pure ""
        let q := { name := if n.hasMacroScopes || n == `a then .mkSimple s!"(unnamed {p.prems.size + 1}{about})" else n, type := d, binder := if skip == 0 then some idx else none }
        go (b.instantiate1 x) idx' skip' { p with prems := p.prems.push q }
      else go (b.instantiate1 x) idx' skip' { p with params := p.params.push x }

/-- The numbers a number variable is tried on: 0, 1, 2 and those of the statement with their neighbours. -/
def numbers (e : Expr) : Array Int := Id.run do
  let mut out : Array Int := #[0, 1, 2]
  let lits := (e.foldConsts #[] fun _ a => a) |> fun (_ : Array Name) => collect e
  for n in lits do
    for v in [n, n - 1, n + 1] do
      if v >= 0 && !out.contains v && out.size < 14 then out := out.push v
  return out
where
  collect (e : Expr) : Array Int := Id.run do
    let mut out := #[]
    let mut todo := [e]
    let mut fuel := 20000
    while fuel > 0 do
      fuel := fuel - 1
      match todo with
      | [] => break
      | x :: r =>
        todo := r
        match x with
        | .lit (.natVal n) => unless out.contains (Int.ofNat n) do out := out.push (Int.ofNat n)
        | .app f a => todo := f :: a :: todo
        | .lam _ d b _ | .forallE _ d b _ => todo := d :: b :: todo
        | .letE _ t v b _ => todo := t :: v :: b :: todo
        | .mdata _ b | .proj _ _ b => todo := b :: todo
        | _ => pure ()
    return out

structure Param where
  x : Expr
  table : Table

/-- A table for each parameter; `rules` says that a cell holding a value holds exactly one. -/
def tablesOf (c : Ctx) (xs : Array Expr) : MetaM (Array Param ** Nat ** Array F ** Bool) := do
  let mut out := #[]
  let mut next := 0
  let mut rules := #[]
  let mut usesNums := false
  for x in xs do
    let (args, res) <- forallTelescopeReducing (<- inferType x) fun ys r => do
      let ds <- ys.mapM fun y => do domOf c (<- inferType y)
      let r <- whnf r
      if r.isProp then return (ds, none)
      if r.isConstOf ``Nat then return (ds, some (Dom.num r c.nums))
      if r.isConstOf ``Int then return (ds, some (Dom.num r (c.nums ++ #[-1, -2])))
      return (ds, some (<- domOf c r))
    let n := cells args
    let m := match res with | none => 1 | some d => d.size
    if n * m > 4096 then outOfReach "a table of more than 4096 cells"
    if let some (.num ..) := res then usesNums := true
    out := out.push { x, table := { args, res, base := next } }
    if res.isSome then
      for i in [0:n] do
        let cs := (Array.range m).map fun j => next + i * m + j
        rules := rules.push (mkAny (cs.map (fun z => F.cell z true)))
        for a in cs do for b in cs do
          if a < b then rules := rules.push (mkAny #[.cell a false, .cell b false])
    next := next + n * m
  return (out, next, rules, usesNums)

/-- The table found, as a term. -/
def termOf (c : Ctx) (p : Param) (asg : ByteArray) : MetaM Expr := do
  let t := p.table
  let type <- inferType p.x
  let n := cells t.args
  match t.res with
  | none =>
    let code := (Array.range n).foldl (fun s i => if asg.get! (t.base + i) == 1 then s + 2 ^ i else s) 0
    lit (.pred type t.args) code
  | some d =>
    let val (i : Nat) : MetaM Expr := do
      let j := (Array.range d.size).findIdx? (fun j => asg.get! (t.base + i * d.size + j) == 1)
      lit d (j.getD 0)
    forallBoundedTelescope type t.args.size fun xs _ => do
      let mut out <- val (n - 1)
      for i in (Array.range (n - 1)).reverse do
        let cond <- lit.atCell t.args xs i
        out <- mkAppOptM ``ite #[none, cond, <- dec c cond, <- val i, out]
      mkLambdaFVars xs out

/-! ## Proofs without a premise -/

def underLimit {A : Type} (beats : Nat) (x : MetaM A) : MetaM A :=
  withTheReader Core.Context (fun c => { c with maxHeartbeats := beats * 1000 }) (withCurrHeartbeats x)

/-- Unfold the definitions of this library, so that a search for a proof sees through them. -/
def openDefs (e : Expr) : MetaM Expr := do
  let env <- getEnv
  Meta.transform e (pre := fun e => do
    let .const n _ := e.getAppFn | return .continue
    let some i := env.getModuleIdxFor? n | return .continue
    unless ofLibrary env.header.moduleNames[i]! do return .continue
    if let some e' <- delta? e then return .visit e'.headBeta
    return .continue)

/-- The kernel accepts `value` as a proof of `type`, on the three standard axioms only. -/
def accept (levels : List Name) (type value : Expr) : MetaM Bool := do
  if type.hasMVar || value.hasMVar || type.hasFVar || value.hasFVar then return false
  match <- kernel (.thmDecl { name := `Ablation.certificate, levelParams := levels, type, value }) with
  | .error _ => return false
  | .ok env => standard env

/-- Look for a proof of the statement without premise `i` (`none`: of a contradiction from all). -/
def proveWithout (info : ConstantInfo) (i : Option Nat) (falsum : Bool) : MetaM (Option String) := do
  forallTelescope info.type fun xs concl => do
    let keep <- match i with
      | none => pure xs
      | some i =>
        let h := xs[i]!
        for x in xs do if (<- inferType x).containsFVar h.fvarId! then return none
        if concl.containsFVar h.fvarId! then return none
        pure (xs.filter (fun z => z != h))
    if let some i := i then
      -- the published proof itself may not use it
      if let some v := info.value? (allowOpaque := true) then
        let body := v.beta xs
        unless body.containsFVar xs[i]!.fvarId! do
          if <- accept info.levelParams (<- mkForallFVars keep concl) (<- mkLambdaFVars keep body) then
            return some "the published proof does not use it"
    let goalType <- mkForallFVars keep (if falsum then mkConst ``False else concl)
    let opened <- openDefs goalType
    let env0 <- getEnv
    let r <- tryCatchRuntimeEx
      (underLimit 8000 do
        -- with no local variables around: the goal is closed, and a tactic must not pick them up
        let m <- withLCtx {} {} (mkFreshExprMVar opened)
        let stx <- `(tactic| (intros; first | omega | grind))
        let (rest, _) <- withLCtx {} {} (Elab.runTactic m.mvarId! stx)
        unless rest.isEmpty do return none
        -- the lemmas a tactic adds on the side are put back in the proof
        let v <- Meta.transform (<- instantiateMVars m) (pre := fun e => do
          let .const n us := e | return .continue
          if env0.contains n then return .continue
          let some x := (<- getConstInfo n).value? (allowOpaque := true) | return .continue
          return .visit (x.instantiateLevelParams (<- getConstInfo n).levelParams us))
        setEnv env0
        if <- accept info.levelParams goalType v then return some "proved without it" else return none)
      (fun _ => return none)
    setEnv env0
    return r

/-! ## One theorem -/

structure Answer where
  premise : String
  word : String
  detail : String
  deriving Inhabited

/-- All size vectors for `t` types whose largest entry is `m`. -/
def sizesUpTo (t m : Nat) : Array (Array Nat) := Id.run do
  let mut out : Array (Array Nat) := #[#[]]
  for _ in [0:t] do out := out.flatMap fun v => (Array.range m).map fun j => v.push (j + 1)
  return out.filter fun v => t == 0 || v.contains m

def reason (e : Exception) : MetaM String := do
  let s <- e.toMessageData.toString
  let s := " ".intercalate (((s.splitOn "\n").map (fun z => z.trimAscii.toString)).filter (fun z => z != ""))
  let s := s.toList.filter (fun ch => ch.val < 128) |> String.ofList
  let r := "out of reach: "
  return if s.startsWith r then (s.drop r.length).toString else (s.take 90).toString

def ablateInfo (info : ConstantInfo) (refuted : Bool) (maxSize budget : Nat) : MetaM (Array Answer ** Nat) := do
  let name := info.name
  let type := info.type.instantiateLevelParams info.levelParams (info.levelParams.map fun _ => .zero)
  let (names, binders, types, falsum) <- withProblem #[] refuted type fun p =>
    return (p.prems.map (fun z => z.name), p.prems.map (fun z => z.binder), p.types, p.concl.isConstOf ``False)
  if names.isEmpty then return (#[], 0)
  let n := names.size
  -- question 0: all together; question i + 1: without premise i, the conclusion false
  let mut found : Array (Option String) := Array.replicate (n + 1) none
  let mut why : Array (Option String) := Array.replicate (n + 1) none
  -- the largest size at which the whole search for a question was made
  let mut done : Array Nat := Array.replicate (n + 1) 0
  let mut cut : Array Bool := Array.replicate (n + 1) false
  let mut usesNums := false
  let ctx : Ctx := { nums := numbers type }
  let mut rejected := 0
  let misread <- IO.mkRef false
  for m in [1:maxSize + 1] do
    if types == 0 && m > 1 then break
    for sizes in sizesUpTo types m do
      if (found.zip cut).all fun (f, c) => f.isSome || c then break
      let (f, w, nums, ok, rej) <- withProblem sizes refuted type fun p => do
        let mut found := found
        let mut why : Array (Option String) := Array.replicate (n + 1) none
        let mut ok := cut
        let mut rej := 0
        try
          let (ps, total, rules, nums) <- tablesOf ctx p.params
          let g : Gr := { ctx, tables := .ofList (ps.toList.map fun p => (p.x.fvarId!, p.table)) }
          let ground (e : Expr) : MetaM (Except String F) :=
            tryCatchRuntimeEx (underLimit 40000 do return .ok (<- form g e))
              (fun e => return .error (<- reason e))
          let fs <- p.prems.mapM fun q => ground q.type
          let cf <- ground p.concl
          for q in [0:n + 1] do
            if found[q]!.isSome || ok[q]! then continue
            let mut parts := rules
            let mut stmt : Array Expr := #[]
            let mut bad : Option String := none
            for j in [0:n] do
              if j + 1 == q then continue
              match fs[j]! with
              | .ok f => parts := parts.push f; stmt := stmt.push p.prems[j]!.type
              | .error r => bad := bad <|> some r
            if q > 0 then
              match cf with
              | .ok f => parts := parts.push f.not; stmt := stmt.push (mkNot p.concl)
              | .error r => bad := bad <|> some r
            if let some r := bad then why := why.set! q (some r); ok := ok.set! q true; continue
            let asg := ByteArray.mk (Array.replicate total 2)
            match (solve budget asg (mkAll parts)).run 0 with
            | (.none, _) => pure ()
            | (.budget, _) => ok := ok.set! q true; why := why.set! q (some "")
            | (.model a, _) =>
              let r <- tryCatchRuntimeEx (underLimit 200000 do
                  let ts <- ps.mapM fun p => termOf ctx p a
                  let all := stmt.pop.foldr (fun a b => mkApp2 (mkConst ``And) a b) (stmt.back?.getD (mkConst ``True))
                  let closed := all.replaceFVars (ps.map (fun z => z.x)) ts
                  if closed.hasFVar then outOfReach "a statement about a proof"
                  certify ctx closed
                  -- the theorem is proved, so the premise left out has to fail in this model: if the kernel
                  -- says it holds, the statement was read wrongly
                  if q > 0 then
                    let out := p.prems[q - 1]!.type.replaceFVars (ps.map (fun z => z.x)) ts
                    let holds <- try certify ctx out; pure true catch _ => pure false
                    if holds then throwError "MISREAD {name}: {p.prems[q - 1]!.name} holds in the model found without it"
                  return none)
                (fun e => return some (<- reason e))
              match r with
              | none => found := found.set! q (some (if sizes.isEmpty then "no type variable" else
                  s!"sizes {", ".intercalate (sizes.toList.map toString)}"))
              | some r =>
                if r.startsWith "MISREAD" then misread.set true
                ok := ok.set! q true; rej := rej + 1; why := why.set! q (some s!"a model found and not certified: {r}")
          return (found, why, nums, ok, rej)
        catch e =>
          let r <- reason e
          return (found, Array.replicate (n + 1) (some r), false, Array.replicate (n + 1) true, rej)
      found := f; usesNums := usesNums || nums; rejected := rejected + rej
      cut := ok
      for q in [0:n + 1] do
        if why[q]!.isNone then why := why.set! q (w[q]!.map fun s => if s == "" || done[q]! > 0 then "" else s)
    for q in [0:n + 1] do unless cut[q]! do done := done.set! q m
  if <- misread.get then throwError "ablation: the statement of {name} was read wrongly"
  -- with no type variable and no number the cases are finitely many: the kernel can go through all of them
  let byCases (q : Nat) : MetaM Bool := do
    if types != 0 || usesNums || cut[q]! || found[q]!.isSome then return false
    withProblem #[] refuted type fun p => do
      let kept := (Array.range n).filterMap fun j => if j + 1 == q then none else some p.prems[j]!.type
      let goal := kept.foldr (fun a b => .forallE `h a b .default) (if q == 0 then mkConst ``False else p.concl)
      if kept.any (fun z => z.hasLooseBVars) then return false
      tryCatchRuntimeEx (underLimit 200000 do certify ctx (<- mkForallFVars p.params goal); return true) (fun _ => return false)
  let open_ (q : Nat) : String ** String :=
    match why[q]! with
    | some "" => if done[q]! == 0 then ("OUT OF REACH", "the search was cut before it ended with one element per type") else ("UNKNOWN", s!"no model with up to {done[q]!} element(s) per type; the search was cut at {done[q]! + 1}")
    | some r => ("OUT OF REACH", r)
    | none => if usesNums then ("OUT OF REACH", "no model with the few numbers tried")
      else ("UNKNOWN", if types == 0 then "no model exists, no proof found" else s!"no model with up to {done[q]!} element(s) per type")
  let mut out := #[]
  let first <- match found[0]! with
    | some s => pure ("TOGETHER", s)
    | none =>
      if falsum then pure ("CONTRADICTORY", "the theorem says so")
      else if <- byCases 0 then pure ("CONTRADICTORY", "proved, case by case")
      else match <- proveWithout info none true with
        | some _ => pure ("CONTRADICTORY", "proved")
        | none => pure (open_ 0)
  out := out.push { premise := "(all together)", word := first.1, detail := first.2 }
  for i in [0:n] do
    let (w, d) <- match found[i + 1]! with
      | some s => pure ("NEEDED", s)
      | none => if <- byCases (i + 1) then pure ("IDLE", "proved, case by case") else match binders[i]! with
        | some b => match <- proveWithout info (some b) false with
          | some r => pure ("IDLE", r)
          | none => pure (open_ (i + 1))
        | none => pure (open_ (i + 1))
    out := out.push { premise := names[i]!.toString (escape := false), word := w, detail := d }
  return (out, rejected)

def ablate (name : Name) (refuted : Bool) (maxSize budget : Nat) : MetaM (Array Answer ** Nat) := do
  ablateInfo (<- getConstInfo name) refuted maxSize budget

/-- The statement without the binders at those places, or `none` when something else speaks of one of them. -/
def dropBinders (info : ConstantInfo) (gone : Array Nat) : MetaM (Option Expr) :=
  forallTelescope info.type fun xs concl => do
    let out := gone.map fun i => xs[i]!
    let keep := xs.filter fun x => !out.contains x
    let speaks (e : Expr) := out.any fun h => e.containsFVar h.fvarId!
    if speaks concl then return none
    for x in keep do if speaks (<- inferType x) then return none
    return some (<- mkForallFVars keep concl)

/-- Two premises that are IDLE one at a time may each do the work of the other. For every set of two or more of
    them, the smaller sets first: does the conclusion follow without them all? The question is put to
    `ablateInfo` as the last premise of the set, in the statement that already lacks the others: it is asked only when
    that statement was proved. A set that contains one with a model has that model, so it is not asked. The words are
    those of one premise: `IDLE` a proof without the whole set, `NEEDED` a model without it. -/
def several (name : Name) (refuted : Bool) (maxSize budget : Nat) (as : Array Answer) : MetaM (Array Answer) := do
  let info <- getConstInfo name
  let type := info.type.instantiateLevelParams info.levelParams (info.levelParams.map fun _ => .zero)
  let binders <- withProblem #[] refuted type fun p => return p.prems.map fun z => (z.name.toString (escape := false), z.binder)
  let idle := binders.filterMap fun (n, b) => match b with
    | some b => if (binders.filter (fun z => z.1 == n)).size == 1 && !n.startsWith "(" &&
        as.any (fun a => a.premise == n && a.word == "IDLE") then some (n, b) else none
    | none => none
  if idle.size < 2 || idle.size > 6 then return #[]
  let mut proved : Array Nat := (Array.range idle.size).map fun i => 2 ^ i
  let mut out := #[]
  for size in [2:idle.size + 1] do
    for code in [1:2 ^ idle.size] do
      let set := (Array.range idle.size).filter code.testBit
      unless set.size == size do continue
      -- every smaller set has to be proved: with one of them open, so is this one
      unless set.all (fun i => proved.contains (code - 2 ^ i)) do continue
      let last := idle[set.back!]!
      let some less <- dropBinders info (set.pop.map fun i => idle[i]!.2) | continue
      let (got, _) <- ablateInfo (.axiomInfo { name, levelParams := info.levelParams, type := less, isUnsafe := false }) refuted maxSize budget
      let some a := got.find? (fun a => a.premise == last.1) | continue
      if a.word == "IDLE" then proved := proved.push code
      out := out.push { a with premise := ", ".intercalate (set.map fun i => idle[i]!.1).toList, detail := a.detail.replace "without it" "without them" }
  return out

/-- The theorem is listed INCONSISTENT and its premises have a model: the list is wrong. -/
def misfiled (verdict : String) (as : Array Answer) : Bool :=
  verdict == "INCONSISTENT" && as.any (fun a => a.word == "TOGETHER")

/-! ## Fixtures: what the tool must say before its counts mean anything -/

namespace Fixture

set_option linter.unusedVariables false

theorem contradictory (p q : Prop) (h1 : p) (h2 : Not p) : q := absurd h1 h2

theorem four {T : Type} (P : T -> Prop)
    (four : exists a b c d : T, Ne a b /\ Ne a c /\ Ne a d /\ Ne b c /\ Ne b d /\ Ne c d)
    (some_ : exists x, P x) : exists x, P x := some_

theorem over_nat (P : Nat -> Prop) (zero : P 0) (step : forall n, P n -> P (n + 1)) : P 3 :=
  step 2 (step 1 (step 0 zero))

theorem idle_unused (p q : Prop) (h : p) (extra : q) : p := h

theorem idle_used (p q : Prop) (h : p) (extra : p /\ q) : p := extra.1

/-- Each of `h` and `again` is idle alone, and one of them is needed. -/
theorem repeated (p q : Prop) (h : p) (again : p) (extra : q) : p := h

theorem idle_all (p q r : Prop) (h : p) (x : q) (y : r) (z : q /\ r) : p := h

structure Rule (T : Type) where
  Good : T -> Prop
  all_good : forall x, Good x

theorem field {T : Type} (r : Rule T) (x : T) : r.Good x := r.all_good x

theorem in_conclusion {T : Type} (P Q : T -> Prop) (rule : forall x, P x -> Q x) : forall x, P x -> Q x := rule

theorem not_both (p q : Prop) (h : p -> Not q) : Not (p /\ q) := fun x => h x.1 x.2

theorem not_both_and_more (p q r : Prop) (h : p -> Not q) : Not (p /\ q /\ r) := fun x => h x.1 x.2.1

theorem has_a_model (p q : Prop) (h1 : p) (h2 : p -> q) : q := h2 h1

/-- A false claim whose decision procedure rests on an axiom made up for this test. -/
def FalseClaim : Prop := 1 = 2
axiom made_up : FalseClaim
instance : Decidable FalseClaim := .isTrue made_up

end Fixture

def expected : List (Name ** Bool ** List (String ** String)) := [
  (``Fixture.contradictory, false, [("(all together)", "CONTRADICTORY")]),
  (``Fixture.four, false, [("(all together)", "UNKNOWN"), ("four", "IDLE"), ("some_", "UNKNOWN")]),
  (``Fixture.over_nat, false, [("(all together)", "OUT OF REACH"), ("zero", "OUT OF REACH"), ("step", "OUT OF REACH")]),
  (``Fixture.idle_unused, false, [("h", "NEEDED"), ("extra", "IDLE")]),
  (``Fixture.idle_used, false, [("h", "IDLE"), ("extra", "IDLE")]),
  (``Fixture.field, false, [("all_good", "NEEDED")]),
  (``Fixture.in_conclusion, false, [("(all together)", "TOGETHER"), ("rule", "NEEDED"), ("(unnamed 2: P)", "NEEDED")]),
  (``Fixture.not_both, true, [("(all together)", "CONTRADICTORY"), ("h", "NEEDED"), ("(refuted 1 of 2)", "NEEDED"),
    ("(refuted 2 of 2)", "NEEDED")]),
  (``Fixture.not_both_and_more, true, [("(all together)", "CONTRADICTORY"), ("h", "NEEDED"), ("(refuted 1 of 3)", "NEEDED"),
    ("(refuted 2 of 3)", "NEEDED"), ("(refuted 3 of 3)", "IDLE")]),
  (``Fixture.has_a_model, true, [("(all together)", "TOGETHER")]),
  (`Classics.Spinoza.spinoza_p7, false, [("(all together)", "TOGETHER"), ("psr", "NEEDED")]),
  (`Classics.Spinoza.spinoza_p14, false, [("has_attribute", "NEEDED")]),
  (`Classics.Spinoza.spinoza_p11, false, [("a7", "IDLE")]),
  (`Editorials.Delay.N2_delay_too_long, false, [("horizon", "NEEDED")]),
  (`Editorials.Delay.N2_delay_acceptable, false, [("horizon", "NEEDED")])]

def expectedSeveral : List (Name ** List (String ** String)) := [
  (``Fixture.repeated, [("h, again", "NEEDED"), ("h, extra", "IDLE"), ("again, extra", "IDLE")]),
  (``Fixture.idle_all, [("x, y", "IDLE"), ("x, z", "IDLE"), ("y, z", "IDLE"), ("x, y, z", "IDLE")]),
  (``Fixture.idle_unused, []),
  (`Editorials.Demand.N4_nuclear_needed, [("demand, solarShort", "IDLE"), ("demand, solarInMix", "IDLE"),
    ("solarShort, solarInMix", "IDLE"), ("demand, solarShort, solarInMix", "IDLE")])]

end Ablation

-- the certificate compares elements: the enumerated types of the library that have no decidable equality get one
run_cmd do
  let env <- getEnv
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless Ablation.ofLibrary name do continue
    for c in data.constNames do
      unless <- liftCoreM (isEnumType c) do continue
      let has <- liftTermElabM do
        let t <- mkConstWithLevelParams c
        return (<- synthInstance? (<- mkAppM ``DecidableEq #[t])).isSome
      unless has do elabCommand (<- `(deriving instance DecidableEq for $(mkIdent c)))

open Ablation in
run_cmd liftTermElabM do
  let mut bad := #[]
  -- a repository holds the theorems of its own topics, so it may lack some of those named above
  let env <- getEnv
  let (here, absent) := expected.partition (fun (n, _) => env.contains n)
  for (n, _) in absent do
    if env.isNamespace n.getPrefix then bad := bad.push s!"{n} is gone, and its namespace is still in the library"
  for (n, refuted, want) in here do
    let (got, _) <- ablate n refuted 3 60000
    for (p, w) in want do
      unless got.any (fun a => a.premise == p && a.word == w) do
        bad := bad.push s!"{n}: {p} should be {w}; got {got.map fun a => (a.premise, a.word, a.detail)}"
  for (n, want) in expectedSeveral do
    unless env.contains n do continue
    let got <- several n false 3 60000 (<- ablate n false 3 60000).1
    unless got.toList.map (fun a => (a.premise, a.word)) == want do
      bad := bad.push s!"{n}: several premises at once should be {want}; got {got.map fun a => (a.premise, a.word, a.detail)}"
  -- a false certificate must be refused, or no word above means anything
  let refused <- try certify {} (<- mkEq (mkNatLit 1) (mkNatLit 2)); pure false catch _ => pure true
  unless refused do bad := bad.push "the kernel accepted a false certificate"
  let refused <- try certify {} (mkConst ``Fixture.FalseClaim); pure false catch _ => pure true
  unless refused do bad := bad.push "a certificate resting on an axiom made up here was accepted"
  -- a theorem listed INCONSISTENT whose premises have a model is in the wrong place in the list
  for (n, verdict, want) in [(``Fixture.has_a_model, "INCONSISTENT", true), (``Fixture.has_a_model, "VALID", false),
      (``Fixture.not_both, "INCONSISTENT", false)] do
    let (as, _) <- ablate n (verdict == "INCONSISTENT") 3 60000
    unless misfiled verdict as == want do bad := bad.push s!"{n} listed {verdict}: misfiled should be {want}"
  unless bad.isEmpty do throwError "ablation: {bad.size} fixture(s) fail\n{"\n".intercalate bad.toList}"
  let left := if absent.isEmpty then "" else s!", {absent.length} not in this library"
  logInfo m!"ablation: {here.length} fixtures as expected{left}"

namespace Ablation

structure Row where
  id : String
  topic : String
  verdict : String
  name : Name

/-- The bounds of the search. -/
def maxSize : Nat := 3
def budget : Nat := 20000

def readRows : IO (Array Row) := do
  let lines := (<- IO.FS.lines "tools/ablation.tsv").toList.drop 1
  let mut out := #[]
  for l in lines do
    match l.splitOn "\t" with
    | [id, topic, verdict, name] => out := out.push { id, topic, verdict, name := name.toName }
    | _ => throw (IO.userError s!"ablation: a line of tools/ablation.tsv has not four columns: {l}")
  return out

/-- The first lines of the report, in English and Italian: coverage, counts per topic, what to look at. -/
def summary (it : Bool) (rows : Array Row) (res : Array (Row ** Array Answer)) : String := Id.run do
  let t (en itl : String) := if it then itl else en
  let mut topics : Array String := #[]
  for r in rows do unless topics.contains r.topic do topics := topics.push r.topic
  let count (sel : Row -> Bool) (whole : Bool) (w : String) : Nat :=
    res.foldl (init := 0) fun n (r, as) => if !sel r then n else
      n + (as.filter fun a => (a.premise == "(all together)") == whole && a.word == w).size
  let total (sel : Row -> Bool) (whole : Bool) : Nat :=
    res.foldl (init := 0) fun n (r, as) => if !sel r then n else
      n + (as.filter fun a => (a.premise == "(all together)") == whole).size
  let all := fun (_ : Row) => true
  let ids := (rows.map (fun z => z.id)).toList.eraseDups.length
  let none_ := (res.filter (fun z => z.2.isEmpty)).size
  let reached := total all false - count all false "OUT OF REACH" - count all false "UNKNOWN"
  let mut o := t "**English** | [Italiano](PREMISES.it.md)\n\n# The premises: needed, idle, together\n\n"
    "[English](PREMISES.md) | **Italiano**\n\n# Le premesse: necessarie, superflue, insieme\n\n"
  o := o ++ t ("Generated by `tools/Ablation.lean`, not edited by hand; every answer is in `tools/ablation-report.tsv`. What the words mean, and what they do not, is in [ADR 0004](" ++ adrFolder ++ "0004-premise-ablation.md).\n\n")
    ("Generato da `tools/Ablation.lean`, non modificato a mano; ogni risposta \u00e8 in `tools/ablation-report.tsv`. Che cosa significano le parole, e che cosa no, \u00e8 in [ADR 0004](" ++ adrFolder ++ "0004-premise-ablation.it.md).\n\n")
  o := o ++ t "## Coverage\n\n" "## Copertura\n\n"
  o := o ++ t s!"{ids} arguments with a theorem cited as VALID or INCONSISTENT, {rows.size} citations of theorems ({none_} with no premise), {total all false} premises. An answer, NEEDED or IDLE, was reached for {reached} premises; for {count all false "UNKNOWN"} none was found, {count all false "OUT OF REACH"} are out of reach.\n\n"
    s!"{ids} argomentazioni con un teorema citato come VALIDO o INCONSISTENTE, {rows.size} citazioni di teoremi ({none_} senza premesse), {total all false} premesse. Una risposta, NEEDED o IDLE, \u00e8 stata raggiunta per {reached} premesse; per {count all false "UNKNOWN"} non \u00e8 stata trovata, {count all false "OUT OF REACH"} sono fuori portata.\n\n"
  o := o ++ t "## Counts\n\nThe first four columns count premises, the other four theorems.\n\n" "## Conteggi\n\nLe prime quattro colonne contano le premesse, le altre quattro i teoremi.\n\n"
  let ws := ["NEEDED", "IDLE", "UNKNOWN", "OUT OF REACH"]
  let vs := ["TOGETHER", "CONTRADICTORY", "UNKNOWN", "OUT OF REACH"]
  o := o ++ s!"| {t "topic" "tema"} | " ++ " | ".intercalate (ws ++ vs) ++ " |\n|---|" ++ String.join (List.replicate 8 "---|") ++ "\n"
  let line (name : String) (sel : Row -> Bool) := s!"| {name} | " ++
    " | ".intercalate (ws.map (fun w => toString (count sel false w)) ++ vs.map (fun w => toString (count sel true w))) ++ " |\n"
  for x in topics do o := o ++ line x (fun z => z.topic == x)
  o := o ++ line (t "total" "totale") all
  let list (sel : Row -> Answer -> Bool) (showP : Bool) : String := Id.run do
    let mut l := ""
    for (r, as) in res do
      for a in as do
        if sel r a then
          l := l ++ s!"- {r.id}, `{r.name}`" ++ (if showP then s!": `{a.premise}`" else "") ++ "\n"
    return if l == "" then t "none\n" "nessuno\n" else l
  o := o ++ t "\n## VALID, and the premises contradict each other\n\nEach has to be read. A theorem about explosion, or a refutation stated as \"the premises imply False\", is meant so; any other would be an empty VALID.\n\n"
    "\n## VALIDO, e le premesse si contraddicono\n\nCiascuno va letto. Un teorema sull'esplosione, o una confutazione enunciata come \"le premesse implicano il falso\", \u00e8 inteso cos\u00ec; ogni altro sarebbe un VALIDO vuoto.\n\n"
  o := o ++ list (fun r a => r.verdict == "VALID" && a.word == "CONTRADICTORY") false
  o := o ++ t "\n## Idle premises\n\nThe conclusion was proved without the premise, the others kept, in classical logic.\n\n"
    "\n## Premesse superflue\n\nLa conclusione \u00e8 stata dimostrata senza la premessa, tenendo le altre, in logica classica.\n\n"
  o := o ++ list (fun _ a => a.word == "IDLE") true
  return o

end Ablation

open Ablation in
run_cmd liftTermElabM do
  let rows <- readRows
  let only := (<- IO.getEnv "ABLATION_ONLY").map (fun z => z.splitOn ",")
  let part := rows.filter fun r => match only with
    | none => true
    | some l => l.contains r.id || l.contains r.topic
  if part.isEmpty then throwError "ablation: no row to read"
  let t0 <- IO.monoMsNow
  let mut res : Array (Row ** Array Answer) := #[]
  let mut open_ := 0
  let mut wrong : Array String := #[]
  let mut sets : String := ""
  let mut asked := 0
  for r in part do
    unless (<- getEnv).contains r.name do throwError "ablation: {r.id}: no theorem {r.name} in the library"
    let (as, rej) <- ablate r.name (r.verdict == "INCONSISTENT") maxSize budget
    open_ := open_ + rej
    if misfiled r.verdict as then wrong := wrong.push s!"{r.id} {r.name}"
    res := res.push (r, as)
    for a in <- several r.name (r.verdict == "INCONSISTENT") maxSize budget as do
      asked := asked + 1
      sets := sets ++ s!"{r.id}\t{r.topic}\t{r.verdict}\t{r.name}\t{a.premise}\t{a.word}\t{a.detail}\n"
  unless wrong.isEmpty do
    throwError "ablation: listed INCONSISTENT in tools/ablation.tsv, and the premises have a model: {", ".intercalate wrong.toList}"
  let mut report := "id\ttopic\tverdict\ttheorem\tpremise\tword\tdetail\n"
  for (r, as) in res do
    let head := s!"{r.id}\t{r.topic}\t{r.verdict}\t{r.name}"
    if as.isEmpty then report := report ++ s!"{head}\t-\tNO PREMISES\t-\n"
    for a in as do report := report ++ s!"{head}\t{a.premise}\t{a.word}\t{a.detail}\n"
  let switches := "tools/switch-report.tsv"
  let mut files := [("tools/ablation-report.tsv", report), ("docs/PREMISES.md", summary false part res),
    ("docs/PREMISES.it.md", summary true part res)]
  -- no such set, no file; a repository that never wrote it is told, and passes: its maps say NOT STUDIED
  if asked > 0 || (<- System.FilePath.pathExists switches) then
    if (<- System.FilePath.pathExists switches) || (<- IO.getEnv "ABLATION_OUT").isSome then
      files := files ++ [(switches, "id\ttopic\tverdict\ttheorem\tpremises\tword\tdetail\n" ++ sets)]
    else logInfo m!"ablation: {asked} set(s) of premises that are IDLE one at a time have an answer, and there is no {switches}"
  let words := ["NEEDED", "IDLE", "TOGETHER", "CONTRADICTORY", "UNKNOWN", "OUT OF REACH"]
  let counts := words.map fun w => s!"{w} {(res.flatMap (fun z => z.2)).filter (fun z => z.word == w) |>.size}"
  logInfo m!"ablation: {part.size} theorems, up to {maxSize} elements per type, {budget} steps per question, \
    {open_} model(s) found and not certified, {(<- IO.monoMsNow) - t0} ms\n{", ".intercalate counts}"
  if let some dir <- IO.getEnv "ABLATION_OUT" then
    for (f, text) in files do
      let path := System.FilePath.mk dir / f
      if let some d := path.parent then IO.FS.createDirAll d
      IO.FS.writeFile path text
  else if only.isNone then
    let mut stale := []
    for (f, text) in files do
      let same <- try pure ((<- IO.FS.readFile f) == text) catch _ => pure false
      unless same do stale := stale ++ [f]
    unless stale.isEmpty do
      throwError "ablation: {stale} differ from what the library gives; run with ABLATION_OUT=. and read the difference"
