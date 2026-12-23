import Lean

/-!
spec 036 FR5: Lean's kernel stores an inductive block's types as they are given, and each constructor's
type as `elim_nested_inductive_fn` rebuilds it (src/kernel/inductive.cpp: its parameters instantiated
with fresh locals one at a time, then abstracted back by `mk_pi`), not a maximally shared copy. The sharing
is observable in v4.37: `Meta.Cache.inferType` is a `BudgetedCache`, whose candidate check
(`Expr.equalBudgeted`, budget 64) finishes or not depending on it.

The terms are made here: those of a command share objects as the elaborator made them, slean's more than
stock's (spec 001 DEC-8).
-/

open Lean Meta Elab Command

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

/-- `T (α : Type) : Nat → Type` with `leaf : α → T α 0` and `node : (Fin n → α) → T α n → T α n → T α (n + 1)`,
declared under `c` from terms that share nothing but what is written once here, or as much as they can. -/
unsafe def sharing (c : Name) (share : Bool) : MetaM String := do
  let given (e : Expr) : Expr := if share then ShareCommon.shareCommon' e else e
  let nat := mkConst ``Nat
  let type := mkSort Level.one
  let app (a n : Expr) := mkApp2 (mkConst c) a n
  let succ (n : Expr) := mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) nat nat nat
    (mkApp2 (mkConst ``instHAdd [.zero]) nat (mkConst ``instAddNat)) n
    (mkApp3 (mkConst ``OfNat.ofNat [.zero]) nat (mkRawNatLit 1) (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 1)))
  let leaf := given <| mkForall `α .implicit type <| mkForall `a .default (.bvar 0) <| app (.bvar 1) (mkRawNatLit 0)
  let fin := mkForall `x .default (mkApp (mkConst ``Fin) (.bvar 0)) (.bvar 2)
  let node := given <| mkForall `α .implicit type <| mkForall `n .implicit nat <| mkForall `f .default fin <|
    mkForall `l .default (app (.bvar 2) (.bvar 1)) <| mkForall `r .default (app (.bvar 3) (.bvar 2)) <|
    app (.bvar 4) (succ (.bvar 3))
  let ctors := [{ name := c ++ `leaf, type := leaf }, { name := c ++ `node, type := node }]
  let ty := given <| mkForall `α .default type <| mkForall `n .default nat type
  addDecl <| .inductDecl [] 1 [{ name := c, type := ty, ctors }] false
  let mut out := #[]
  for (n, t) in [(c, ty), (c ++ `leaf, leaf), (c ++ `node, node)] do
    out := out.push s!"{n}: {distinct (← getConstInfo n).type} of {distinct t}"
  return ", ".intercalate out.toList

#eval! show MetaM String from sharing `T false
#eval! show MetaM String from sharing `U true

/-- An inductive type's stored type is the given term itself. -/
unsafe def storedAsGiven (k : Nat) : MetaM Bool := do
  -- Built from the argument, so the compiler cannot share it as a closed term.
  let nat := if k == 0 then mkConst ``Nat else mkConst ``Int
  let arr := mkForall `a .default nat nat
  let ty := mkForall `f .default arr (mkSort Level.one)
  let ctorTy := mkForall `f .default arr (mkApp (mkConst `MyInd) (.bvar 0))
  let ctor : Constructor := { name := `MyInd.mk, type := ctorTy }
  addDecl <| .inductDecl [] 1 [{ name := `MyInd, type := ty, ctors := [ctor] }] false
  return ptrEq (← getConstInfo `MyInd).type ty

#eval! show MetaM Bool from storedAsGiven 0
