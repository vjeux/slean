import Lean

/-!
spec 027 FR47. `whnf` of a definition with more than a thousand parts, after a term that is equal to its value was met as another object, one that has
a copy of each part wherever it stands. The elaborator makes such terms, the type of a `match`'s alternative for one, and so can a program. Lean's
answer is the definition's value with the arguments in it, as large as that is. The object with the copies is far larger, and each step that goes on
with it goes through all of them: in `constantterm/gln` a `match` on such a hypothesis counted 251 million small allocations, in official Lean 173,
and the limit is 200.
-/

open Lean Meta

set_option Elab.async false
set_option maxRecDepth 100000

def Q (n : Nat) : Prop := n = n

/-- `t + t` for `t`, `k` times: one object for each. -/
def doubled (t : Expr) : Nat → Expr
  | 0 => t
  | k + 1 =>
    let t := doubled t k
    mkApp2 (mkConst ``Nat.add) t t
def fact (x : Expr) (k i : Nat) : Expr := mkApp (mkConst ``Q) (doubled (mkApp2 (mkConst ``Nat.add) x (mkRawNatLit i)) k)
/-- `2ʷ` facts under a tree of `∧`: many different parts at the top. -/
def tree (x : Expr) (k : Nat) : (w i : Nat) → Expr
  | 0, i => fact x k i
  | w + 1, i => mkApp2 (mkConst ``And) (tree x k w (2 * i)) (tree x k w (2 * i + 1))
/-- `n` facts and one more, one after the other. -/
def list (x : Expr) (k : Nat) : (n : Nat) → Expr
  | 0 => fact x k 0
  | n + 1 => mkApp2 (mkConst ``And) (fact x k (n + 1)) (list x k n)

/-- `fun x => ∃ a, …` -/
def exists' (p : Expr) : Expr := .lam `x (mkConst ``Nat) (mkApp2 (mkConst ``Exists [1]) (mkConst ``Nat) (.lam `a (mkConst ``Nat) p .default)) .default

run_meta do
  let sum := mkApp2 (mkConst ``Nat.add) (.bvar 0) (.bvar 1)
  for (name, p) in [(`AFew, list sum 5 10), (`InARow, list sum 5 80), (`InATree, tree sum 4 7 1), (`InAWideTree, tree sum 4 10 1)] do
    addDecl (.defnDecl { name, levelParams := [], type := .forallE `x (mkConst ``Nat) (mkSort 0) .default, value := exists' p, hints := .regular 1, safety := .safe })

/-- `e` built again, with a copy of each part wherever it stands. -/
partial def again : Expr → Expr
  | .app f a => .app (again f) (again a)
  | .lam n d b i => .lam n (again d) (again b) i
  | .forallE n d b i => .forallE n (again d) (again b) i
  | .const n us => .const n (us.map id)
  | .lit (.natVal n) => .lit (.natVal n)
  | .fvar x => .fvar ⟨x.name⟩
  | e => e

/-- `Meta` meets the object `e`. -/
def meet (e : Expr) : MetaM Unit := do discard <| isDefEq (← mkFreshExprMVar (← inferType e)) e

def questions : List (String × (Expr → MetaM Expr)) := [
  ("whnf", whnf), ("whnfD", whnfD), ("whnfCore of its value", fun d => do whnfCore (← delta? d).get!),
  ("unfoldDefinition?", fun d => return (← unfoldDefinition? d).get!),
  ("its predicate at a variable", fun d => withLocalDeclD `a (mkConst ``Nat) fun a => do whnf (.app (← whnf d).appArg! a)),
  ("the type of a variable of it", fun d => do withLocalDeclD `h (← whnf d) fun h => inferType h),
  ("the value of a metavariable", fun d => do
    let m ← mkFreshExprMVar (mkSort 0)
    discard <| isDefEq m (← whnf d)
    instantiateMVars m)]

run_meta withLocalDeclD `x (mkConst ``Nat) fun x => do
  for c in [`AFew, `InARow, `InATree, `InAWideTree] do
    let d := mkApp (mkConst c) x
    -- (what `delta?` makes is Lean's own code: the value, with the argument in it)
    let value := (← delta? d).get!
    let size ← value.numObjs
    IO.println s!"{c}: {size} objects, {← (again value).numObjs} with copies"
    for (before, met) in [("nothing", pure ()), ("its predicate", meet (again value.appArg!)), ("it", meet (again value))] do
      met
      for (what, ask) in questions do
        IO.println s!"  {before} met before, {what}: no larger than the value: {decide ((← (← ask d).numObjs) ≤ size)}"

unsafe def sameImpl (a b : Expr) : Bool := ptrEq a b
@[implemented_by sameImpl] opaque same (a b : Expr) : Bool

/-! But an object with copies that the question itself has is the answer's, wherever it is there: the last part of nested pairs, and the value of a
metavariable, which is what stands opposite it. -/
run_meta withLocalDeclD `x (mkConst ``Nat) fun x => do
  let (prop, one) := (mkSort 0, Level.succ .zero)
  for wide in [6, 8] do
    for deep in [0, 1, 5, 20, 80, 300] do
      for before in [false, true] do
        let first := 100000 * (wide + 1) + 1000 * deep + (if before then 500 else 1)
        let copies := again (tree x 4 wide first)
        if before then
          discard <| whnf (mkApp (mkLambda `y .default prop (mkBVar 0)) (again (tree x 4 wide first)))
        let (pairs, _) := (List.range deep).foldl (init := (copies, prop)) fun (pair, type) i =>
          (mkApp4 (mkConst ``Prod.mk [one, one]) prop type (fact x 0 (900000 + i)) pair, mkApp2 (mkConst ``Prod [one, one]) prop type)
        let last := (List.range deep).foldl (fun e _ => mkProj ``Prod 1 e) pairs
        let last ← whnf (mkApp (mkLambda `y .default prop (mkBVar 0)) last)
        let too := if before then ", another met before" else ""
        IO.println s!"2^{wide} facts, the last of {deep + 1}{too}: the question's object {same last copies}"

run_meta withLocalDeclD `x (mkConst ``Nat) fun x => do
  for wide in [3, 7] do
    for deep in [0, 3, 12, 20, 60] do
      -- (a term that nobody has met before: other numbers each time)
      let copies := again (tree x 4 wide (1000 * (deep + 1) + 1))
      let m ← mkFreshExprMVar (mkSort 0)
      let below (e : Expr) := (List.range deep).foldl (fun e i => mkApp2 (mkConst ``And) (fact x 0 (100000 + i)) e) e
      for again' in ["", ", asked again"] do
        let is ← isDefEq (below m) (below copies)
        IO.println s!"2^{wide} facts, below {deep} others{again'}: {is}, the object that stands there {same (← instantiateMVars m) copies}"

/-! And so it is where the question was met before, and an answer has had an equal one without copies since then. -/
run_meta withLocalDeclD `x (mkConst ``Nat) fun x => do
  let (prop, one) := (mkSort 0, Level.succ .zero)
  for c in [`InARow, `InATree, `InAWideTree] do
    for deep in [0, 1, 5, 20, 80] do
      -- (a definition of its own each time, so that nobody has met its value)
      let some (.defnInfo d) := (← getEnv).find? c | throwError "no"
      let name := .num c deep
      let value := d.value.replace fun | .lit (.natVal n) => some (mkRawNatLit (n + 10000 * (deep + 1))) | _ => none
      addDecl (.defnDecl { d with name, value, all := [name] })
      let copies := again (value.beta #[x])
      let (pairs, _) := (List.range deep).foldl (init := (copies, prop)) fun (pair, type) i =>
        (mkApp4 (mkConst ``Prod.mk [one, one]) prop type (fact x 0 (900000 + i)) pair, mkApp2 (mkConst ``Prod [one, one]) prop type)
      let last := (List.range deep).foldl (fun e _ => mkProj ``Prod 1 e) pairs
      let below (e : Expr) := (List.range deep).foldl (fun e i => mkApp2 (mkConst ``And) (fact x 0 (900000 + i)) e) e
      let whole := below copies
      meet pairs
      meet whole
      IO.println s!"{name}: the answer has copies: {decide ((← (← whnf (mkApp (mkConst name) x)).numObjs) > (← value.numObjs))}"
      let last ← whnf (mkApp (mkLambda `y .default prop (mkBVar 0)) last)
      let m ← mkFreshExprMVar prop
      let is ← isDefEq (below m) whole
      IO.println s!"  the last of {deep + 1}: the question's object {same last copies}; below {deep} others: {is}, the object that stands there {same (← instantiateMVars m) copies}"

/-- What `t` counts, in thousands of small allocations. -/
def counts (t : MetaM Unit) : MetaM Nat := do
  let before ← IO.getNumHeartbeats
  t
  return ((← IO.getNumHeartbeats) - before) / 1000

/-! `cases` of a hypothesis, and of the one that comes out of it: each step goes on with the type unfolded. -/
run_meta withLocalDeclD `x (mkConst ``Nat) fun x => do
  for c in [`InARow, `InATree, `InAWideTree] do
    let d := mkApp (mkConst c) x
    withLocalDeclD `h d fun h => do
      let twice : MetaM Unit := do
        let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
        let some s := (← goal.mvarId!.cases h.fvarId!)[0]? | throwError "no case"
        discard <| s.mvarId.cases s.fields[1]!.fvarId!
        discard <| instantiateMVars goal
      let first ← counts twice
      meet (again (← delta? d).get!)
      let second ← counts twice
      IO.println s!"cases, twice, of a hypothesis {c}, after its value was met with copies: counts no more than twice as much: {decide (second ≤ 2 * first + 10)}"
