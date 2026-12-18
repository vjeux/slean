import Lean

/-!
spec 036 FR5: `Expr.resolveBinderNameHint` caches its results with `MonadCacheT ExprStructEq`, so a
structurally equal subterm gets the result object of the first one. That sharing is observable in
v4.37: `Meta.Cache.inferType` is a `BudgetedCache`, whose candidate check (`Expr.equalBudgeted`,
budget 64) finishes or not depending on pointer sharing, and a miss mints fresh names. With a
pointer-keyed cache, the terms `simp` rewrote with a `binderNameHint` lemma were less shared. In
Mathlib.Tactic.Module, `mkAddProof`'s well-founded preprocessing (`List.map_unattach`) took 9 more
fresh names than stock, which reordered later declarations' join-point parameters.
-/

open Lean Meta

unsafe def distinct (e : Expr) : Nat := Id.run do
  let mut seen : Std.HashSet USize := {}
  let mut stack := [e]
  while true do
    match stack with
    | [] => break
    | x :: rest =>
      stack := rest
      let p := ptrAddrUnsafe x
      if seen.contains p then continue
      seen := seen.insert p
      match x with
      | .app f a => stack := f :: a :: stack
      | .lam _ t b _ | .forallE _ t b _ => stack := t :: b :: stack
      | .letE _ t v b _ => stack := t :: v :: b :: stack
      | .mdata _ b | .proj _ _ b => stack := b :: stack
      | _ => pure ()
  return seen.size

/-- `binderNameHint x (fun y => y) (Nat.succ x)` under one binder, built afresh from `k` so that two
copies are structurally equal but not the same object. -/
def hinted (k : Nat) : Expr :=
  let nat := mkConst ``Nat
  let l1 := Level.one
  let x := mkBVar 0
  let succ := mkApp (mkConst ``Nat.succ) (if k == 0 then x else mkApp (mkConst ``id [l1]) x)
  mkAppN (mkConst ``binderNameHint [l1, l1, l1])
    #[nat, mkForall `y .default nat nat, nat, x, mkLambda `y .default nat (mkBVar 0), succ]

unsafe def sharing (k : Nat) : CoreM String := do
  let a := hinted k
  let b := hinted k
  let e := mkLambda `x .default (mkConst ``Nat) (mkAppN (mkConst ``Nat.add) #[a, b])
  let r ← e.resolveBinderNameHint
  let .lam _ _ body _ := r | return "not a lambda"
  let args := body.getAppArgs
  return s!"input distinct {distinct e}, result distinct {distinct r}, \
    summands shared {ptrEq args[0]! args[1]!}"

#eval! show CoreM String from sharing 0
#eval! show CoreM String from sharing 1
