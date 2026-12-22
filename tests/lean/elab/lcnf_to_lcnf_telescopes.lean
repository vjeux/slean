import Lean

/-!
spec 002 FR16: ToLCNF's etaExpandN and countProofOverApp called from Lean through `evalConst`.
countProofOverApp counts the proofs among the motive body's leading binders, stopping at the
first non-proof and capped by maxArgs. etaExpandN wraps `Nat.add` in two lambdas (and returns
its argument unchanged for 0).
-/

open Lean Meta Compiler LCNF

def nat : Expr := .const ``Nat []

#eval show MetaM Unit from do
  let count ← unsafe evalConst (Expr → Nat → MetaM Nat) (mkPrivateNameCore `Lean.Compiler.LCNF.ToLCNF `Lean.Compiler.LCNF.ToLCNF.countProofOverApp)
  let one ← mkEq (mkNatLit 1) (mkNatLit 1)
  let two ← mkEq (mkNatLit 2) (mkNatLit 2)
  let motive : Expr := .lam `n nat (.forallE `h one (.forallE `h₂ two (.forallE `x nat nat .default) .default) .default) .default
  IO.println s!"countProofOverApp: {← count motive 5} {← count motive 1} {← count (.lam `n nat nat .default) 3}"

/-- etaExpandN's action, run through ToLCNF.run (both private, as is ToLCNF.M's context): the
action is passed as the object `run` applies. -/
unsafe def etaTest (run eta : NonScalar) : CoreM Unit := do
  let run : Unit → Expr → NonScalar → CompilerM Expr := unsafeCast run
  let eta : Expr → Nat → NonScalar := unsafeCast eta
  let add : Expr := .const ``Nat.add []
  let ty ← Meta.MetaM.run' (Meta.inferType add)
  let r ← (do
    let e₂ ← run () ty (eta add 2)
    let e₀ ← run () ty (eta add 0)
    return (e₂, e₀) : CompilerM _).run
  IO.println s!"etaExpandN 2: {r.1}"
  IO.println s!"etaExpandN 0: {r.2}"

#eval show CoreM Unit from do
  let get (n : Name) : CoreM NonScalar := unsafe evalConst NonScalar (mkPrivateNameCore `Lean.Compiler.LCNF.ToLCNF n)
  unsafe etaTest (← get `Lean.Compiler.LCNF.ToLCNF.run) (← get `Lean.Compiler.LCNF.ToLCNF.etaExpandN)
