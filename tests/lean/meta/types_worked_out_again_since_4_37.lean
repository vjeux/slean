-- min-lean: 4.37.0 `Meta.Cache.inferType` is a `BudgetedCache` since then: it has one entry for a hash, and gives up a long comparison
import Lean

/-! Lean 4.37.0 keeps the types of terms in a cache with one entry for each hash, and a look-up compares a key in 64 steps at most, else
it takes the entry out. So a type that it had is worked out again, with new names for the variables of its binders. Two terms that
differ only in the names of their binders have the same hash; and a term that's made anew is another object, compared part by part.

How many names a question takes shows it. -/

open Lean Meta

def names (k : MetaM α) : MetaM Nat := do
  let before := (← getNGen).idx
  discard k
  return (← getNGen).idx - before

/-! Two `match`es with the same alternatives but for the names: each takes the other's types out. -/

def pick : Nat → Nat
  | 0 => 3
  | n + 1 => n

run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => do
    let p := mkApp (mkConst ``pick)
    let q := mkApp (mkConst ``Nat.pred)
    let eq (x y : Expr) := isDefEq x y
    let asked := #[← names (whnf (p a)), ← names (whnf (p b)), ← names (whnf (q a)), ← names (whnf (q b)), ← names (whnf (p a)),
      ← names (whnf (p a)), ← names (whnf (q a)), ← names (whnf (p a))]
    logInfo m!"whnf of pick and Nat.pred by turns: {asked}"
    for (what, x, y) in [("pick a, Nat.pred a", p a, q a), ("pick (pick a), Nat.pred (pick a)", p (p a), q (p a)),
        ("sums with pick alone", mkNatAdd (p a) (p b), mkNatAdd (p a) (p (p b))),
        ("sums with both", mkNatAdd (p a) (q b), mkNatAdd (p a) (q (p b))),
        ("two of the same, stuck", mkNatAdd (p a) (p a), mkNatAdd (q a) (q (p a)))] do
      logInfo m!"isDefEq, {what}: {← names (eq x y)}, then {← names (eq x y)}"
    for tr in [TransparencyMode.all, .instances] do
      withTransparency tr do
        let mut asked := #[]
        for x in [p a, q a, p a, p (p a), q (p a), p (p a)] do asked := asked.push (← names (whnf x))
        logInfo m!"whnf, {repr tr}: {asked}"

/-! The same behind a metavariable, whose reductions are kept for as long as nothing is assigned. -/

run_meta do
  let nat := mkConst ``Nat
  let m ← mkFreshExprMVar nat
  let p := mkApp (mkConst ``pick)
  let q := mkApp (mkConst ``Nat.pred)
  let mut asked := #[]
  for x in [p m, p m, q m, p m, q m, p (q m), q (p m), p (q m)] do asked := asked.push (← names (whnf x))
  logInfo m!"whnf behind a metavariable: {asked}"
  let mut compared := #[]
  for (x, y) in [(p m, q m), (p m, mkNatSucc (q m)), (p (q m), q (p m)), (p m, q m)] do compared := compared.push (← names (isDefEq x y))
  logInfo m!"isDefEq behind a metavariable: {compared}"

/-! A `fun` that `simp` makes anew for each question, with a proof below it, small enough to be compared: its type is found. (A larger one's
is worked out again in Lean; slean finds that, too, and takes a name less.) -/

axiom f : Nat → Nat
axiom c : Nat
@[simp] axiom c_eq : c = 1

def deep : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => mkApp (mkConst ``f) (deep n e)

run_meta do
  let nat := mkConst ``Nat
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  for size in [1, 2, 3, 4, 5, 6, 8] do
    let t := Expr.lam `i nat (deep size (mkConst ``c)) .default
    let mut asked := #[]
    for _ in [0, 1, 2, 3] do asked := asked.push (← names (simp t ctx))
    let (r, _) ← simp t ctx
    let some proof := r.proof? | throwError "no proof"
    logInfo m!"simp, {size} deep: {asked}; the type of the last proof: {← names (inferType proof)}"
