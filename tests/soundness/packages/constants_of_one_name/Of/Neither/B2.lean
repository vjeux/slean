module
import Of.Neither.A2
meta import Lean
open Lean Meta
run_meta do
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `one) (mkRawNatLit 1)
  addDecl (.thmDecl { name := `t2, levelParams := [], type := .forallE `h type (mkConst ``False) .default, value := mkConst `one_isnt })
