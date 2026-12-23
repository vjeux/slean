import Lean

/-!
spec 027 FR20: Meta's `isDefEq` caches are keyed by the whole configuration, `canUnfoldAtMatcher`'s
included (`Config.canUnfoldPredicateConfig`): what the reduction of a matcher found equal by
unfolding a `[match_pattern]` definition is not equal outside it, where the definition is
`[irreducible]`. The output is reference Lean's.
-/

open Lean Meta

@[irreducible, match_pattern] def one' : Nat := 1
axiom X : Nat → Type
inductive T where | a | b

def m (n : T) : Nat := match n with | .a => 5 | .b => 6

set_option backward.isDefEq.lazyWhnfCore false
set_option backward.isDefEq.respectTransparency false

run_meta do
  let nat := mkConst ``Nat
  let one := mkNatLit 1
  let o' := mkConst ``one'
  withLocalDeclD `h (mkApp3 (mkConst ``Eq [1]) nat o' one) fun h => do
  withLocalDeclD `x (mkApp (mkConst ``X) one) fun x => do
  withLocalDeclD `f (← mkArrow nat (← mkArrow (mkApp (mkConst ``X) one) nat)) fun f => do
    let motive := mkLambda `x .default nat
      (mkLambda `_h .default (mkApp3 (mkConst ``Eq [1]) nat o' (mkBVar 0)) (mkConst ``T))
    let cast := mkAppN (mkConst ``Eq.rec [1, 1]) #[nat, o', motive, mkConst ``T.a, one, h]
    let some v := (← getConstInfo ``m).value? | return
    let mtch := v.beta #[cast]
    for t in [TransparencyMode.reducible, .instances, .implicit, .default] do
      withTransparency t do
        let mv ← mkFreshExprMVar (mkApp (mkConst ``X) o')
        logInfo m!"{repr t}: {← isDefEq mv x}"
        let mv ← mkFreshExprMVar (mkApp (mkConst ``X) o')
        logInfo m!"after the match: {← isDefEq (mkApp2 f mtch mv) (mkApp2 f (mkNatLit 5) x)}"
