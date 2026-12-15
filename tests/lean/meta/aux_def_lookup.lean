import Lean
open Lean Meta

/-! spec 001 FR1: the declaration-keyed extension lookups Meta's `whnfCore` makes for every
definition-headed application (`isAuxDef`: `isAuxRecursor`, a `TagDeclarationExtension`, and
`isNoConfusion`), on imported declarations (their module's sorted entries) and on declarations of
this file (the extension's state), answered as Lean answers them, and `whnfCore` unfolding an aux
recursor of each kind. slean reads both through slean-env's own `getState` and `getModuleEntries`,
lent, instead of crossing lean-calls. -/

inductive Color where
  | red | green | blue

structure Pt where
  x : Nat
  y : Nat

#eval show MetaM Unit from do
  let env ← getEnv
  for n in [``Nat.casesOn, ``Nat.recOn, ``Nat.brecOn, ``Nat.below, ``Nat.rec, ``Nat.add,
      ``Color.casesOn, ``Color.recOn, ``Color.rec, ``Color.ctorIdx, ``Pt.casesOn, ``Pt.recOn,
      ``Pt.x, ``Eq.ndrec, ``List.casesOn, ``Option.recOn] do
    IO.println s!"{n}: auxRecursor {isAuxRecursor env n}, noConfusion {isNoConfusion env n}"
  for n in [``Nat.noConfusion, ``Color.noConfusion, ``Pt.noConfusion, ``Color.noConfusionType,
      ``List.noConfusion, ``Pt.mk] do
    IO.println s!"{n}: noConfusion {isNoConfusion env n}, auxRecursor {isAuxRecursor env n}"

-- `whnfCore` unfolds an aux recursor's application (imported and local), and leaves a
-- non-auxiliary definition's alone.
#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let motive := mkLambda `x .default (mkConst ``Color) nat
  let e1 := mkAppN (mkConst ``Color.casesOn [1]) #[motive, mkConst ``Color.green,
    mkNatLit 1, mkNatLit 2, mkNatLit 3]
  IO.println s!"{← ppExpr (← whnfCore e1)}"
  let nmotive := mkLambda `x .default nat nat
  let e2 := mkAppN (mkConst ``Nat.casesOn [1]) #[nmotive, mkNatLit 0, mkNatLit 5,
    mkLambda `n .default nat (mkNatLit 6)]
  IO.println s!"{← ppExpr (← whnfCore e2)}"
  let pmotive := mkLambda `p .default (mkConst ``Pt) nat
  let pt := mkAppN (mkConst ``Pt.mk) #[mkNatLit 7, mkNatLit 8]
  let e3 := mkAppN (mkConst ``Pt.casesOn [1]) #[pmotive, pt,
    mkLambda `a .default nat (mkLambda `b .default nat (mkBVar 0))]
  IO.println s!"{← ppExpr (← whnfCore e3)}"
  let e4 := mkAppN (mkConst ``Nat.add) #[mkNatLit 2, mkNatLit 3]
  IO.println s!"{← ppExpr (← whnfCore e4)}"
