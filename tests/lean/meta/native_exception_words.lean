import Lean
open Lean Meta

/-! The words of an exception that ends a native question are those of the place where it's thrown (spec 027 FR64): in the
local context there, with every binder that's open, also one that the message doesn't mention (`x_1` where `x` is taken); and at
the transparency there: `rw` checks its motive at `all`, where `A` and `B` are equal, so the message has no reason to show them. -/

set_option linter.unusedVariables false

def A := Nat
def B := Nat
/-- A type whose argument is only shown where the message needs it. -/
def Shown {α : Type} : Type := α
def Boxed {α : Type} {n : Nat} : Type := Fin n
attribute [irreducible] A B

example (f : (n : Nat) → @Boxed (@Shown A) n → Nat) (a b : Nat) (h : a = b) (x : @Boxed (@Shown B) a) : f a x = 0 := by
  rw [h]

/-- What `ask` throws. -/
def thrown (ask : MetaM α) : MetaM Unit := do
  try discard ask; logInfo "nothing" catch ex => logInfo ex.toMessageData

/-- `fun (x : Nat) => (fun (x : Nat) => x) 1 2` -/
def tooMany : Expr :=
  let id := .lam `x (.const ``Nat []) (.bvar 0) .default
  .lam `x (.const ``Nat []) (mkApp2 id (mkNatLit 1) (mkNatLit 2)) .default

/-- `fun (α : Type) [Inhabited α] => let x : α := default; (fun (x : Nat) => x) x` -/
def badArgument : MetaM Expr :=
  withLocalDeclD `α (mkSort 1) fun α => do
  withLocalDecl `i .instImplicit (← mkAppM ``Inhabited #[α]) fun i => do
  withLetDecl `x α (mkApp2 (mkConst ``default [1]) α i) fun x => do
    let id := .lam `x (mkConst ``Nat) (.bvar 0) .default
    mkLambdaFVars #[α, i] (← mkLetFVars #[x] (.app id x) (usedLetOnly := false))

run_meta thrown (inferType tooMany)
run_meta thrown (do check (← badArgument))

set_option pp.safeShadowing false
run_meta thrown (inferType tooMany)
run_meta thrown (isDefEq (.app tooMany (mkNatLit 0)) (← mkFreshExprMVar (mkConst ``Nat)))
run_meta thrown (check tooMany)
run_meta thrown (do check (← badArgument))
-- Under a binder of the question's own, and one of the same name in a `simp`.
run_meta withLocalDeclD `x (mkConst ``Nat) fun _ => thrown (inferType tooMany)
run_meta thrown do
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  simp (.lam `x (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (.app tooMany (.bvar 0)) (mkNatLit 0)) .default) ctx
