module
import all Of.Twice.V2
public import Of.Twice.M
meta import Lean
-- says: (kernel) 'acc' can be two constants: the module Of.Twice.M names one that it doesn't hand on, and the module Of.Twice.V2 has one. If it's the same one, `public import` the module that declares it in Of.Twice.M
open Lean Meta
/-! `acc` is `Of.Twice.V2`'s here, and `val` was made with `Of.Twice.V1`'s. -/
run_meta do
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `val) (mkRawNatLit 2)
  addDecl (.thmDecl { name := `val_two, levelParams := [], type, value := mkApp2 (mkConst `rec_is) (mkConst `one) (mkConst `acc) })
theorem bad : False := absurd (val_is.symm.trans val_two) (by decide)
