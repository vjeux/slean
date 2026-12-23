import Lean
open Lean Meta
/-!
spec 027 FR66: a type class query whose answer has universe metavariables checks it (`applyAbstractResult?`), and Meta
keeps no type of a term with metavariables: each telescope that `check` opens takes names of the generator's, and so
does each inference inside it, of a `fun`, a `∀`, a `let` and an application of one. Eight classes, each asked again
once its answer is known, and `check`, `inferType` and `isTypeCorrect` of the answer.
-/
universe u v
class Fn (α : Type) (β : Type v) (f : α → α) where x : Nat
instance instFn (f : Nat → Nat) : Fn Nat PUnit.{v+1} f := ⟨0⟩
class Fp (β : Type v) (p : Prop) where x : Nat
instance instFp (p : Prop) : Fp PUnit.{v+1} p := ⟨0⟩
class C1 (α : Type) where y : Nat
instance [Fn Nat PUnit.{v+1} fun x => x + 1] : C1 Nat := ⟨0⟩
class C2 (α : Type) where y : Nat
instance [Fn Nat PUnit.{v+1} fun x => (fun y => y + 1) x] : C2 Nat := ⟨0⟩
class C3 (α : Type) where y : Nat
instance [Fn Nat PUnit.{v+1} fun x => (fun (_ : PUnit.{v+1}) => x + 1) PUnit.unit] : C3 Nat := ⟨0⟩
class C4 (α : Type) where y : Nat
instance [Fn Nat PUnit.{v+1} fun x => let y := x + 1; y + 1] : C4 Nat := ⟨0⟩
class C5 (α : Type) where y : Nat
instance [Fn Nat PUnit.{v+1} fun x => (let _z := PUnit.unit.{v+1}; fun y => y + 1) x] : C5 Nat := ⟨0⟩
class C6 (α : Type) where y : Nat
instance [Fp PUnit.{v+1} (∀ x : Nat, ∀ _y : PUnit.{v+1}, x = x)] : C6 Nat := ⟨0⟩
class C7 (α : Type) where y : Nat
instance [Fp PUnit.{v+1} ((∀ x : Nat, x = x) ∧ ∀ _y : PUnit.{v+1}, True)] [C6 Nat] : C7 Nat := ⟨0⟩
class C8 (α : Type) where y : Nat
instance [Fp PUnit.{v+1} (((fun (_ : PUnit.{v+1}) (a b : Nat) => a = b) PUnit.unit) 1 1)] : C8 Nat := ⟨0⟩

def names (x : MetaM α) : MetaM (α × Nat) := do
  let i := (← getNGen).idx
  let a ← x
  return (a, (← getNGen).idx - i)

def query (c : Name) : MetaM Unit := do
  logInfo (← asked c)
where asked (c : Name) : MetaM String := do
  let ty := mkApp (mkConst c) (mkConst ``Nat)
  let s ← saveState
  let r ← trySynthInstance ty
  let some r := r.toOption | s.restore; return s!"{c}: none"
  let (_, n2) ← names (trySynthInstance ty)
  let (_, c1) ← names (check r)
  let (_, c2) ← names (check r)
  let (_, t) ← names (inferType r)
  let (b, i) ← names (isTypeCorrect r)
  s.restore
  return s!"{c}: asked again {n2} names; check {c1}, again {c2}; inferType {t}; isTypeCorrect {b} {i}"

run_meta query ``C1
run_meta query ``C2
run_meta query ``C3
run_meta query ``C4
run_meta query ``C5
run_meta query ``C6
run_meta query ``C7
run_meta query ``C8
