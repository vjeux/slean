import Lean
open Lean

/-!
spec 001 FR1: `Expr.hasSorry`, `hasSyntheticSorry` and `hasNonSyntheticSorry` on
terms with shared subterms reached twice (the search visits a subterm that may be shared once, as
`lean_find_expr` does, and tests constants, bound variables and sorts without its visited set),
and the `declaration uses 'sorry'` warning of `addDecl`.
-/

def synth : Expr := mkApp2 (mkConst ``sorryAx [Level.one]) (mkConst ``Nat) (mkConst ``Bool.true)
def nonSynth : Expr := mkApp2 (mkConst ``sorryAx [Level.one]) (mkConst ``Nat) (mkConst ``Bool.false)

def report (tag : String) (e : Expr) : IO Unit := do
  IO.println s!"{tag}: hasSorry {e.hasSorry}"
  IO.println s!"{tag}: hasSyntheticSorry {e.hasSyntheticSorry}"
  IO.println s!"{tag}: hasNonSyntheticSorry {e.hasNonSyntheticSorry}"

#eval show IO Unit from do
  let nat := mkConst ``Nat
  let add := mkConst ``Nat.add
  -- a subterm without sorry, shared by two arguments, then a sorry after it
  let s := mkApp (mkConst ``Nat.succ) (mkApp2 add (mkNatLit 1) (mkBVar 0))
  report "shared-then-sorry" (mkLambda `x .default nat (mkApp3 (mkConst ``ite) (mkApp2 add s s) s nonSynth))
  -- the sorry inside the shared subterm
  let t := mkApp (mkConst ``Nat.succ) (mkApp2 add synth (mkNatLit 2))
  report "sorry-in-shared" (mkApp2 add t t)
  -- both kinds, behind binders, a let, a projection and metadata
  let u := mkApp2 add synth nonSynth
  report "binders" (mkForall `y .default (mkApp2 add u u) (mkLet `z nat u (mkProj ``Prod 0 (mkMData {} u))))
  -- no sorry, shared subterms everywhere
  let v := mkApp2 add (mkNatLit 3) (mkNatLit 4)
  let w := mkApp2 add v v
  report "none" (mkApp2 add w (mkApp2 add w (mkSort Level.zero)))
  report "const" (mkConst ``sorryAx [Level.one])

theorem uses_sorry : 1 + 1 = 2 := sorry
