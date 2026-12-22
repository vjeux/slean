import Lean
import Zero.A
open Lean Meta Elab Command

run_cmd liftTermElabM do
  for k in [0:6] do
    let n : Name := .num (.str `Victim "\x00") k
    let t ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
    let v ← withLocalDeclD `x (mkConst ``Nat) fun x => do
      mkLambdaFVars #[x] (← mkAppM ``HAdd.hAdd #[x, mkNatLit (1000 + k)])
    addAndCompile (.defnDecl { name := n, levelParams := [], type := t, value := v, hints := .opaque, safety := .safe })

elab "vic% " k:num : term => return mkConst (.num (.str `Victim "\x00") k.getNat)
