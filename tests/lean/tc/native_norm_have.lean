import Lean

/-!
spec 023 FR83: a nondependent `let` (a `have`) among the variables of a query's local instances is
a plain hypothesis to `SynthNorm.normalizeContext?` (`LocalDecl.value?`), which normalizes the
query's context; the native search's nested queries are normalized the same way. Under
`have h : D 0`, resolving `C Nat ⟨1⟩` resolves `B Nat` pending and files it under the `SynthNorm`
key, which a later declaration's search (`C Nat ⟨0 + 1⟩`) under its own `have` finds, as Lean's
does.
-/

open Lean Meta

class A (α : Type) where
  a : Nat

class B (α : Type) extends A α where
  b : Nat

class C (α : Type) [A α] : Prop

class D (n : Nat) : Prop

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

/-- Under `have h : D 0`, `k`. -/
def withHaveD (k : MetaM Unit) : MetaM Unit := do
  let d := mkApp (mkConst ``D) (mkNatLit 0)
  withLetDecl `h d (mkApp (mkConst ``D.mk) (mkNatLit 0)) (nondep := true) fun _ => k

#eval show MetaM Unit from withHaveD do IO.println s!"first: {← names (cNat (mkNatLit 1))}"

#eval show MetaM Unit from withHaveD do IO.println s!"second: {← names (cNat (zeroAdd 1))}"
