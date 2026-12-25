import Lean
open Lean Meta
/-!
spec 002 FR36: `match` is printed by going under the binders of each alternative. Where one isn't a function written out, Lean asks for the type of its
first argument before it looks whether there's exactly one: what isn't a function at all is reported as an index past the array's end, and the term is
said not to print.
-/
def f (n : Nat) (m : Nat) : Nat := match n, m with | 0, 0 => 1 | k+1, 0 => k | k, _ => k
def g (o : Option Nat) : Nat := match h : o with | none => 0 | some x => have : o = some x := h; x
def l (xs : List Nat) (h : xs ≠ []) : Nat := match h' : xs, h with | x :: _, _ => x
#print f
#print g
#print l
def show' (e : Expr) : MetaM String := do try toString <$> ppExpr e catch e => e.toMessageData.toString
run_meta do
  let nat := mkConst ``Nat
  let motive := mkLambda `n .default nat (mkLambda `m .default nat nat)
  let app (alts : List Expr) := mkAppN (mkConst ``f.match_1 [1]) (#[motive, toExpr 1, toExpr 2] ++ alts.toArray)
  let unit := mkLambda `u .default (mkConst ``Unit) (toExpr 1)
  let one := mkLambda `k .default nat (.bvar 0)
  let two := mkLambda `k .default nat (mkLambda `m .default nat (.bvar 0))
  for (what, alts) in [("right", [unit, one, two]), ("a number for a function of one", [unit, toExpr 5, two]), ("a number for a function of two", [unit, one, toExpr 5]),
      ("functions by name", [mkConst ``Nat.succ, mkConst ``Nat.succ, mkConst ``Nat.add]), ("a function of one for one of two", [unit, one, mkConst ``Nat.succ]),
      ("a thunk by name", [mkApp3 (mkConst ``Function.const [1, 1]) nat (mkConst ``Unit) (toExpr 1), one, two]), ("a function that gives one", [unit, one, mkLambda `k .default nat (mkConst ``Nat.succ)]),
      ("a type", [mkSort 1, mkSort 1, mkSort 1]), ("two alternatives", [unit, one]), ("one argument more", [unit, one, two, toExpr 7])] do
    IO.println s!"{what}: {← show' (app alts)}"
    IO.println s!"  {← withOptions (pp.match.set · false) (ppExpr (app alts))}"
-- a match whose alternatives take `h :`
run_meta do
  let info ← getConstInfo ``g
  let v := info.value!
  let alt := mkLambda `z .default (mkConst ``Nat) (mkConst ``Nat.succ)
  for (what, by') in [("a number", toExpr 5), ("a function by name", mkConst ``Nat.succ), ("one that gives a function", alt)] do
    let v := v.replace fun e => if e.isAppOf ``g.match_1 && e.getAppNumArgs == 4 then some (mkAppN e.getAppFn (e.getAppArgs.set! 3 by')) else none
    IO.println s!"{what} for `some`: {← show' v}"
