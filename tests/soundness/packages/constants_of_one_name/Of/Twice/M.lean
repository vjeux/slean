module
import all Of.Twice.V1
meta import Lean
open Lean Meta
/-! A value that comes out of the proof of `acc`, and what it is. -/
public theorem rec_is {a : Nat} (h : Acc (fun (a b : Nat) => a < b) a) :
    @Acc.rec Nat (fun a b => a < b) (fun _ _ => Nat) (fun x _ _ => x) a h = a := by cases h; rfl
run_meta do
  let nat := mkConst ``Nat
  let one := mkConst `one
  let lt' (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat) a b
  let lt := Expr.lam `a nat (.lam `b nat (lt' (.bvar 1) (.bvar 0)) .default) .default
  let motive := Expr.lam `x nat (.lam `h (mkApp3 (mkConst ``Acc [1]) nat lt (.bvar 0)) nat .default) .default
  let minor ← do
    let hty := Expr.forallE `y nat (.forallE `r (lt' (.bvar 0) (.bvar 1)) (mkApp3 (mkConst ``Acc [1]) nat lt (.bvar 1)) .default) .default
    let ihty := Expr.forallE `y nat (.forallE `r (lt' (.bvar 0) (.bvar 2)) nat .default) .default
    pure (Expr.lam `x nat (.lam `h hty (.lam `ih ihty (.bvar 2) .default) .default) .default)
  let v := mkAppN (mkConst ``Acc.rec [1, 1]) #[nat, lt, motive, minor, one, mkConst `acc]
  addDecl (.defnDecl { name := `val, levelParams := [], type := nat, value := v, hints := .abbrev, safety := .safe }) (forceExpose := true)
  let type := mkApp3 (mkConst ``Eq [1]) nat (mkConst `val) (mkRawNatLit 1)
  addDecl (.thmDecl { name := `val_is, levelParams := [], type, value := mkApp2 (mkConst `rec_is) one (mkConst `acc) })
