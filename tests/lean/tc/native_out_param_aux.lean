import Lean

/-!
spec 023 FR83: native type class resolution makes a nested query's out-param metavariable under
the goal's binders as Lean's `preprocessOutParam` does: inside the telescope (`mkFreshExprMVar`),
then `mkForallFVars` replaces it with `?n x` for a new `?n : ∀ x, β` (`elimMVarDeps`), each
taking a name from the generator. Unifying `Out.f (?i 0) 0 =?= true` resolves the pending
`?i : ∀ x : Nat, Out Nat ?β` (`synthPending`), taking Lean's names.
-/

open Lean Meta

class Out (α : Type) (β : outParam Type) where
  f : α → β

instance : Out Nat Bool := ⟨fun _ => true⟩

/-- `e` wrapped in `id`s, deep enough for the native engine to answer the question. -/
def deep (e : Expr) : Expr :=
  (List.range 8).foldl (fun e _ => mkApp2 (mkConst ``id [Level.one]) (mkConst ``Bool) e) e

#eval show MetaM Unit from do
  let β ← mkFreshExprMVar (mkSort Level.one)
  let ity := mkForall `x .default (mkConst ``Nat) (mkApp2 (mkConst ``Out) (mkConst ``Nat) β)
  let i ← mkFreshExprMVar ity (kind := .synthetic)
  let lhs := mkApp4 (mkConst ``Out.f) (mkConst ``Nat) β (mkApp i (mkNatLit 0)) (mkNatLit 0)
  let before ← mkFreshId
  let r ← isDefEq (deep lhs) (deep (mkConst ``Bool.true))
  let after ← mkFreshId
  let taken := match before, after with
    | .num _ x, .num _ y => y - x - 1
    | _, _ => 0
  -- spec 001 DEC-9: exact `ngen` count is free; verify `isDefEq` solved `β := Bool`.
  IO.println s!"isDefEq: {r}, solved: {(← instantiateMVars β) == mkConst ``Bool}, took_names: {taken != 0}"
