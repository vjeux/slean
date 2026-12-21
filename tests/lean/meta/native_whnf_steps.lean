import Lean

/-!
spec 027 FR42: Meta's `unfoldDefinition?`, `reduceMatcher?`, `reduceRecMatcher?`, `reduceProj?`
and `checkedAssign` answered natively, as reference Lean answers them (and `reduceNat?`): smart unfolding
keeps a `have` a `have`; `reduceMatcher?` tells a reduced alternative, a stuck matcher (its term
Meta's, the alternatives' variables the telescope's own), a term that is no matcher application
and a partial application apart; `checkedAssign` refuses a value that mentions the
metavariable and assigns another. Positive control: before the stuck term was built as Meta
builds it, a stuck matcher declined as a term the encoding cannot express, and before
`mapLetDecl`'s `nondep` was kept the unfolding printed `let`.
-/

open Lean Meta Elab Command

def s (i j : Nat) : Nat :=
  let z :=
    match j with
    | Nat.zero => i
    | Nat.succ j => s i j
  have w := z
  w + w

def f : Nat → Bool
  | 0 => true
  | _ + 1 => false

structure P where
  a : Nat
  b : Nat

def showRMR : ReduceMatcherResult → MetaM MessageData
  | .reduced e => return m!"reduced {e}"
  | .stuck e => return m!"stuck {e.getAppFn.isFVar}"
  | .notMatcher => return m!"notMatcher"
  | .partialApp => return m!"partialApp"

elab "#steps" : command => runTermElabM fun _ => do
  -- `unfoldDefinition?`: smart unfolding keeps a `have` a `have`.
  let i ← mkFreshExprMVar (mkConst ``Nat)
  let e := mkApp2 (mkConst ``s) (toExpr (3 : Nat)) (mkNatLit 2)
  logInfo m!"{← unfoldDefinition? e}"
  logInfo m!"{← unfoldDefinition? (mkConst ``f)}"
  logInfo m!"{(← unfoldDefinition? (mkConst ``Nat.add)).isSome}"
  -- `reduceMatcher?`: reduced, stuck, not a matcher, partial.
  let m := mkConst ``f.match_1 [Level.one]
  let motive := mkLambda `x .default (mkConst ``Nat) (mkConst ``Bool)
  let alts := #[mkLambda `u .default (mkConst ``Unit) (mkConst ``Bool.true),
    mkLambda `n .default (mkConst ``Nat) (mkConst ``Bool.false)]
  logInfo (← showRMR (← reduceMatcher? (mkAppN m (#[motive, mkNatLit 0] ++ alts))))
  logInfo (← showRMR (← reduceMatcher? (mkAppN m (#[motive, i] ++ alts))))
  logInfo (← showRMR (← reduceMatcher? (mkConst ``Nat.zero)))
  logInfo (← showRMR (← reduceMatcher? (mkAppN m #[motive, mkNatLit 0])))
  -- `reduceRecMatcher?`, `reduceProj?`, `reduceNat?`.
  logInfo m!"{← reduceRecMatcher? (mkAppN m (#[motive, mkNatLit 5] ++ alts))}"
  let p := mkApp2 (mkConst ``P.mk) (mkNatLit 1) (mkNatLit 2)
  logInfo m!"{← reduceProj? (mkProj ``P 1 p)}"
  logInfo m!"{← reduceProj? (mkProj ``P 1 i)}"
  logInfo m!"{← reduceNat? (mkApp2 (mkConst ``Nat.add) (mkNatLit 2) (mkNatLit 3))}"
  -- `checkedAssign`: a value that mentions the metavariable is refused; another is assigned.
  let j ← mkFreshExprMVar (mkConst ``Nat)
  logInfo m!"{← j.mvarId!.checkedAssign (mkApp2 (mkConst ``Nat.add) j (mkNatLit 1))}"
  logInfo m!"{← j.mvarId!.checkedAssign (mkNatLit 7)} {← instantiateMVars j}"

#steps
