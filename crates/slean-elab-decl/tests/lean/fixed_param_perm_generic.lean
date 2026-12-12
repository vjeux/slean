import Lean
-- env: SLEAN_RUST=none
-- env: SLEAN_RUST=all
/-!
Differential test of `Lean.Elab.FixedParamPerm.forallTelescope`, generic over
`[MonadControlT MetaM n] [Monad n]`, ported as `perm_forall_telescope_generic`
(crates/slean-elab/src/pre_definition/fixed_params.rs). Each `SleanElabDecl` declaration is a Rust
entry point (crates/slean-elab-decl/src/selftest.rs): the plain one runs the port on the caller's
dictionaries, the `Orig` one calls the generic compiled symbol through lean-calls (Lean's compiled
code under `SLEAN_RUST=none`, the generated entry otherwise). A direct call would be specialized at
its call site, so only these reach the generic code. Both run from the same state in `TermElabM`
and in `StateRefT Nat MetaM`, bringing the fixed parameters of a function type into scope in the
permutation's order, and must agree on what the continuation sees (the variables' names and
types, in order) or on the exception.
spec 022 FR10: generic code through dictionaries.
-/
open Lean Elab Command Meta

namespace SleanElabDecl
@[extern "l_SleanElabDecl_forallTelescope"]
opaque forallTelescope {n : Type → Type} {α : Type} [MonadControlT MetaM n] [Monad n]
    (perm : FixedParamPerm) (type : Expr) (k : Array Expr → n α) : n α := k #[]
@[extern "l_SleanElabDecl_forallTelescopeOrig"]
opaque forallTelescopeOrig {n : Type → Type} {α : Type} [MonadControlT MetaM n] [Monad n]
    (perm : FixedParamPerm) (type : Expr) (k : Array Expr → n α) : n α := k #[]
end SleanElabDecl

/-- Runs `run true` (the port) and `run false` (the original) from the same state; their results
or exceptions must agree. -/
def same (what : String) (run : Bool → CommandElabM String) : CommandElabM Bool := do
  let s ← get
  let go (port : Bool) : CommandElabM String := do
    try run port catch e => pure s!"error {← e.toMessageData.toString}"
  let a ← go true
  set s
  let b ← go false
  set s
  if a == b then return true
  IO.println s!"{what}:\n  port: {a}\n  orig: {b}"
  return false

/-- The variables the continuation sees: their user names and types. -/
def descVars {n : Type → Type} [Monad n] [MonadLiftT MetaM n] (xs : Array Expr) : n String := do
  let parts ← xs.mapM fun x => do
    let ty ← (inferType x : MetaM Expr)
    let name ← (x.fvarId!.getUserName : MetaM Name)
    let f ← (ppExpr ty : MetaM Format)
    return s!"{name} : {f}"
  return s!"{parts.toList}"

/-- `(a : Nat) → (b : Bool) → (c : Nat) → (d : Fin c) → Nat`. -/
def type1 : Expr :=
  .forallE `a (.const ``Nat []) (.forallE `b (.const ``Bool [])
    (.forallE `c (.const ``Nat []) (.forallE `d (mkApp (.const ``Fin []) (.bvar 0))
      (.const ``Nat []) .default) .default) .default) .default

def perms : List FixedParamPerm := [
  #[],
  #[some 0],
  #[none, some 0],
  #[some 1, none, some 0],
  #[some 0, some 1, some 2, none],
  #[some 0, none, some 1, some 2],
  #[none, none, none, none],
  #[some 2, some 1, some 0]]

def tests : CommandElabM Bool := do
  let mut ok := true
  for perm in perms do
    ok := (← same s!"TermElabM {perm}" fun port => liftTermElabM do
      if port then SleanElabDecl.forallTelescope perm type1 descVars
      else SleanElabDecl.forallTelescopeOrig perm type1 descVars) && ok
    -- the same through `StateRefT Nat MetaM`: other dictionaries, the state threaded through
    ok := (← same s!"StateRefT {perm}" fun port => liftTermElabM do
      let k (xs : Array Expr) : StateRefT Nat MetaM String := do
        modify (· + xs.size)
        descVars xs
      let (r, n) ← ((if port then SleanElabDecl.forallTelescope perm type1 k
        else SleanElabDecl.forallTelescopeOrig perm type1 k).run 10 : MetaM (String × Nat))
      return s!"{r} {n}") && ok
  return ok

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let ctx : Command.Context :=
    { fileName := "<elab-decl-selftest>", fileMap := default, snap? := none, cancelTk? := none }
  let r ← ((tests ctx).run' (Command.mkState env {} {})).toIO'
  match r with
  | .ok ok =>
    IO.println (if ok then "ok" else "FAILED")
    return if ok then 0 else 1
  | .error e =>
    IO.println s!"FAILED: exception {← e.toMessageData.toString}"
    return 1
