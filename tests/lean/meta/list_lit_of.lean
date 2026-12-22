import Lean
open Lean Meta

/-! getListLitOf? and getArrayLitOf? against Lean: list and array literals whose elements a
recognizer reads (Nat literals), an element it rejects, a non-literal tail, and mdata around the
term. -/

def natRec (e : Expr) : MetaM (Option Nat) := return (← getNatValue? e)

#eval show MetaM Unit from do
  let l ← mkListLit (mkConst ``Nat) [mkNatLit 1, mkNatLit 2, mkNatLit 3]
  IO.println s!"{← getListLitOf? l natRec}"
  IO.println s!"{← getListLitOf? (mkAnnotation `foo l) natRec}"
  let a ← mkArrayLit (mkConst ``Nat) [mkNatLit 4, mkNatLit 5]
  IO.println s!"{← getArrayLitOf? a natRec}"
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let l2 ← mkListLit (mkConst ``Nat) [mkNatLit 1, x]
    IO.println s!"{← getListLitOf? l2 natRec}"
    let tail ← mkAppM ``List.cons #[mkNatLit 1, ← mkAppM ``List.replicate #[mkNatLit 2, x]]
    IO.println s!"{← getListLitOf? tail natRec}"
  IO.println s!"{← getArrayLitOf? l natRec}"
