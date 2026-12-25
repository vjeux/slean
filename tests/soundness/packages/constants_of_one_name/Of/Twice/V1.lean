module
import Of.Twice.W1
meta import Lean
open Lean Meta
/-! a theorem that two modules have, word for word: its `one` is another one in each -/
meta def lt' (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) a b
run_meta do
  let nat := mkConst ``Nat
  let one := mkConst `one
  let lt := Expr.lam `a nat (.lam `b nat (lt' (.bvar 1) (.bvar 0)) .default) .default
  let type := mkApp3 (mkConst ``Acc [1]) nat lt one
  let wf := mkProj ``WellFoundedRelation 1 (mkConst ``Nat.lt_wfRel)
  let v ← withLocalDeclD `y nat fun y => withLocalDeclD `h (lt' y one) fun h => do
    mkLambdaFVars #[y, h] (mkApp4 (mkConst ``WellFounded.apply [1]) nat (mkProj ``WellFoundedRelation 0 (mkConst ``Nat.lt_wfRel)) wf y)
  addDecl (.thmDecl { name := `acc, levelParams := [], type := type, value := mkApp4 (mkConst ``Acc.intro [1]) nat lt one v })
  -- what `one` is here, by a name of this module's own
  let eq (n : Expr) := mkApp3 (mkConst ``Eq [1]) nat one n
  addDecl (.thmDecl { name := `is1, levelParams := [], type := eq (mkRawNatLit 1), value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit 1) })
