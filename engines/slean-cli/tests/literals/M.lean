module
public import Lean
meta import N
open Lean Meta Elab Term Tactic

meta unsafe def elabMOptsUnsafe (stx : Syntax) : TermElabM MOpts := do
  let e ← withoutErrToSorry do
    let e ← elabTermEnsuringType stx (mkConst ``MOpts)
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  evalExpr' MOpts ``MOpts e

@[implemented_by elabMOptsUnsafe] meta opaque elabMOpts (stx : Syntax) : TermElabM MOpts

meta unsafe def tellUnsafe (o : MOpts) : String :=
  let is_small (x : NonScalar) : Bool := ptrAddrUnsafe x % 2 == 1
  s!"the number is a small one: {is_small (unsafeCast o.a)}; the text is an object: {!is_small (unsafeCast o.s)}"

@[implemented_by tellUnsafe] meta opaque tell (o : MOpts) : String

elab "mopts " o:term : tactic => do
  logInfo m!"{tell (← elabMOpts o)}"
  evalTactic (← `(tactic| trivial))
