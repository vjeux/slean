import Lean

/-!
Two equal terms can be two objects. The value `isDefEq` gives a metavariable is the object its
question held, not an equal one met earlier: `Sym` and `grind` compare terms by address, and a goal
stated with another object than its hypothesis is one they do not close.
-/

open Lean Meta

unsafe def same (a b : Expr) : Bool := ptrEq a b

unsafe def answersImpl : MetaM Unit := do
  let nat := mkConst ``Nat
  let prop := mkSort 0
  withLocalDeclsDND #[(`a, nat), (`b, nat), (`f, .forallE `x nat nat .default), (`P, prop)] fun xs => do
    let #[a, b, f, P] := xs | unreachable!
    let mk (_ : Unit) := mkEq (.app f a) (.app f b)
    let v₁ ← mk ()
    let v₂ ← mk ()
    logInfo m!"two objects: {!same v₁ v₂}"
    let value (m : Expr) : MetaM String := do
      let some w ← getExprMVarAssignment? m.mvarId! | throwError "not assigned"
      return if same w v₁ then "the first" else if same w v₂ then "the second" else "neither"
    for (what, v) in [("first", v₁), ("second", v₂), ("first again", v₁)] do
      let m ← mkFreshExprMVar prop
      let ok ← isDefEq m v
      logInfo m!"{what}, alone: {ok}, {← value m}"
      let m₁ ← mkFreshExprMVar prop
      let m₂ ← mkFreshExprMVar prop
      let ok ← isDefEq (.forallE `h m₁ m₂ .default) (.forallE `h v P .default)
      logInfo m!"{what}, in an implication: {ok}, {← value m₁}"

@[implemented_by answersImpl] opaque answers : MetaM Unit

run_meta answers

theorem use_imp (a b : Prop) (h₁ : a → b) (h₂ : a) : b := h₁ h₂

/-- `exact k` leaves the goal `f a = f b` as `k`'s type has it, and `simp [h]` closes `f b = f b` when
its two sides are one object (Lean v4.37.0; the versions before it stop here with an error). -/
example (a b : Nat) (Pk : Prop) (f : Nat → Nat) (h : a = b) (k : f a = f b → Pk) : Pk := by
  sym =>
    apply use_imp
    exact k
    simp [h]
