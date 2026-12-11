import Lean
open Lean Meta

/-!
spec 027 FR5: the Meta recognizers ported in slean-meta (Offset's `evalNat` and `isOffset?`,
LitValues' `getNatValue?`, AppBuilder's `mkOfEqTrue`) match as Lean's compiled `match_expr`
does, so an annotated function prefix such as `([mdata] Nat.succ) 2` (Mathlib's patterns carry
`_patWithRef` annotations on their heads) matches `Nat.succ 2`, and an annotated discriminant is
cleaned. The results print slean's matching.
-/

def nat : Expr := mkConst ``Nat
def lit (n : Nat) : Expr := mkRawNatLit n
def md (e : Expr) : Expr := mkMData {} e
def two : Expr := mkApp3 (mkConst ``OfNat.ofNat [0]) nat (lit 2) (mkApp (mkConst ``instOfNatNat) (lit 2))
def instAdd : Expr := mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat)

def showOffset (e : Expr) : MetaM Unit := do
  match ← (isOffset? e).run with
  | some (s, k) => IO.println s!"offset {s} + {k}"
  | none => IO.println "no offset"

#eval show MetaM Unit from do
  -- `([mdata] Nat.succ) 2` and `[mdata] (Nat.succ 2)`.
  let succ2 := mkApp (md (mkConst ``Nat.succ)) two
  IO.println s!"{← (evalNat succ2).run}"
  IO.println s!"{← (evalNat (md (mkApp (mkConst ``Nat.succ) two))).run}"
  showOffset succ2
  -- `([mdata] (HAdd.hAdd Nat Nat Nat inst x)) 2`: an annotated function prefix.
  let x := mkConst ``Nat.zero
  showOffset (mkApp (md (mkApp5 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat instAdd x)) two)
  -- An annotated `OfNat.ofNat` head.
  let five := mkApp3 (md (mkConst ``OfNat.ofNat [0])) nat (lit 5) (mkApp (mkConst ``instOfNatNat) (lit 5))
  IO.println s!"{← getNatValue? five} {← (evalNat five).run}"
  -- `mkOfEqTrue (([mdata] eq_true) p h)` is `h`.
  let p := mkConst ``True
  let h := mkConst ``True.intro
  IO.println s!"{← mkOfEqTrue (mkApp2 (md (mkConst ``eq_true)) p h)}"
