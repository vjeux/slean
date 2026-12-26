module
import Of.Neither.A1
meta import Lean
open Lean Meta
run_meta do
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `one) (mkRawNatLit 1)
  addDecl (.thmDecl { name := `t1, levelParams := [], type, value := mkConst `one_is })
