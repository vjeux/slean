module
import Of.Alike.A1
meta import Lean
open Lean Meta
run_meta do
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `alike) (mkRawNatLit 1)
  addDecl (.thmDecl { name := `alike_one, levelParams := [], type, value := mkConst `alike_is })
