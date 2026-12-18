import Lean

/-!
spec 036 FR5: Lean's kernel stores an inductive block's types as they are given, and each
constructor's type as `elim_nested_inductive_fn` rebuilds it (src/kernel/inductive.cpp: its
parameters instantiated with fresh locals one at a time, then abstracted back by `mk_pi`). It does
not store a maximally shared copy. The sharing is observable in v4.37: `Meta.Cache.inferType` is a
`BudgetedCache`, whose candidate check (`Expr.equalBudgeted`, budget 64) finishes or not depending
on pointer sharing, and a miss mints fresh names. With the checker's maximally shared copies,
`Mathlib.Tactic.Ring.Common`'s `RingCompute` structure took 6 fewer fresh names in its injectivity
theorems, which reordered `Mathlib.Tactic.Ring.eval`'s join-point parameters in its .olean.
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

structure S (α : Type) (β : α → Type) where
  f : (a : α) → β a → β a
  g : ∀ {a : α}, β a → (β a → β a) → β a

inductive T (α : Type) : Nat → Type where
  | leaf : α → T α 0
  | node {n : Nat} : (Fin n → α) → T α n → T α n → T α (n + 1)

/-- The distinct nodes of the stored types of a structure's and an inductive family's type and
constructors, and of the structure's projection. -/
unsafe def sharing : MetaM String := do
  let mut out := #[]
  for n in [``S, ``S.mk, ``S.g, ``T, ``T.leaf, ``T.node] do
    out := out.push s!"{n}: {distinct (← getConstInfo n).type}"
  return ", ".intercalate out.toList

#eval! show MetaM String from sharing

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

/-! The fresh names a structure's command takes (its injectivity theorems included). -/

run_cmd do
  let a ← liftCoreM do return (← getNGen).idx
  elabCommand (← `(structure U (α : Type) (β : α → Type) where
      f : ∀ {a b : α}, β a → β b → β a
      g : (a : α) → (β a → β a) → β a))
  let b ← liftCoreM do return (← getNGen).idx
  logInfo m!"fresh names: {b - a}"
