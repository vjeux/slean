module
import Of.Stated.One
meta import Lean
open Lean Meta
/-! A theorem whose statement names what importers don't get. -/
run_meta do
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `one) (mkRawNatLit 1)
  addDecl (.thmDecl { name := `t, levelParams := [], type, value := mkConst `one_eq })
