import Lean
set_option linter.unusedVariables false
open Lean Meta

/-! spec 004 FR3 (meta-match batch 21): `MatcherApp.transform` over a stateful monad
(`StateT (List String) MetaM`, so the generic entry runs): the callbacks' state threads through
the telescopes, in the matcher's and the splitter's branch, with and without equalities. -/

def f (n : Nat) (b : Bool) : Nat :=
  match n, b with
  | 0, true => 1
  | k+1, false => k
  | _, _ => 7

def g (xs : List Nat) : Nat :=
  match h : xs with
  | [] => 0
  | x :: _ => x + 1

def visit (decl : Name) (useSplitter addEqualities : Bool) : MetaM Unit := do
  let some ci := (← getEnv).find? decl | throwError "no {decl}"
  let some v := ci.value? | throwError "no value"
  lambdaTelescope v fun _ body => do
    let some ma ← matchMatcherApp? body | throwError "not a matcher application"
    let x : StateT (List String) MetaM MatcherApp := ma.transform
      (useSplitter := useSplitter) (addEqualities := addEqualities)
      (onParams := fun e => do modify (· ++ [s!"param"]); pure e)
      (onMotive := fun xs body => do modify (· ++ [s!"motive {xs.size}"]); pure body)
      (onAlt := fun i ty fvars alt => do
        let ty ← instantiateMVars ty
        modify (· ++ [s!"alt {i}: {fvars.args.size} args, {fvars.fields.size} fields, \
          {fvars.extraEqs.size} eqs"])
        pure alt)
      (onRemaining := fun rs => do modify (· ++ [s!"remaining {rs.size}"]); pure rs)
    let (ma', log) ← x.run []
    IO.println s!"{decl} splitter={useSplitter} eqs={addEqualities}: {log}"
    IO.println s!"  {ma'.matcherName}, {ma'.alts.size} alts, {ma'.remaining.size} remaining"
    let e ← instantiateMVars ma'.toExpr
    check e
    IO.println s!"  {← ppExpr (← inferType e)}"

#eval visit ``f false false
#eval visit ``f false true
#eval visit ``f true false
#eval visit ``f true true
#eval visit ``g false false
#eval visit ``g true true
