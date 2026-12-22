import Lean

/-!
spec 023 FR83: a pending instance resolved inside an `isDefEq` that fails files its answer in
Meta's cache as Lean's does: `checkpointDefEq` restores the environment, so the entry leaves the
persistent tier and stays in the transient one. Resolving `C Nat ⟨2⟩` tries `instC`, whose
unification resolves `B Nat` pending and then fails; a later declaration's search (`C Nat ⟨1⟩`)
resolves `B Nat` pending again (taking the generator's names), as in Lean, instead of finding it
filed.
-/

open Lean Meta

class A (α : Type) where
  a : Nat

class B (α : Type) extends A α where
  b : Nat

class C (α : Type) [A α] : Prop

instance instC {α : Type} [B α] : C α := ⟨⟩

instance instBNat : B Nat := { a := 1, b := 2 }

/-- `C Nat ⟨a⟩`. -/
def cNat (a : Expr) : Expr :=
  mkApp2 (mkConst ``C) (mkConst ``Nat) (mkApp2 (mkConst ``A.mk) (mkConst ``Nat) a)

/-- `0 + n`. -/
def zeroAdd (n : Nat) : Expr :=
  mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
    (mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat)) (mkNatLit 0) (mkNatLit n)

/-- The names resolving `type` takes from the generator, and whether it found an instance. -/
def names (type : Expr) : MetaM (Nat × Bool) := do
  let before ← mkFreshId
  let r ← synthInstance? type
  let after ← mkFreshId
  match before, after with
  | .num _ a, .num _ b => return (b - a - 1, r.isSome)
  | _, _ => throwError "unexpected names {before} {after}"

#eval show MetaM Unit from do IO.println s!"first: {← names (cNat (mkNatLit 2))}"

#eval show MetaM Unit from do IO.println s!"second: {← names (cNat (mkNatLit 1))}"
