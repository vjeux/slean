import Lean
/-!
spec 023 FR50: `Lean.Elab.FixedParamPerm.forallTelescope`, generic over `[MonadControlT MetaM n]
[Monad n]`, run through the caller's dictionaries: it brings the fixed parameters of a function type
into scope in the permutation's order. A call of it in this file is specialized, so it is taken by its
name (`evalConst`). slean has no port of it: its code is compiled from Lean's definition. It runs in
`TermElabM` and in `StateRefT Nat MetaM`, and prints what the continuation sees (the variables' names
and types, in order) or the exception.
-/
open Lean Elab Command Meta

universe u
/-- The compiled code of the constant `c`, whose value is `f`. -/
unsafe def codeUnsafe {β : Type u} (f : β) (env : Environment) (c : Name) : β :=
  match env.evalConst NonScalar {} c (checkMeta := false) with
  | .ok g => unsafeCast g
  | .error e => @panic β ⟨f⟩ e
@[implemented_by codeUnsafe]
def code {β : Type u} (f : β) (_env : Environment) (_c : Name) : β := f
macro "compiled% " env:ident f:ident : term => `(@code _ @$f $env ``$f)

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

def show' (what : String) (x : TermElabM String) : TermElabM Unit := do
  let r ← try x catch e => pure s!"error {← e.toMessageData.toString}"
  IO.println s!"{what}: {r}"

run_cmd liftTermElabM do
  let env ← getEnv
  for perm in perms do
    let forallTelescope := compiled% env FixedParamPerm.forallTelescope
    show' s!"TermElabM {perm}" do forallTelescope perm type1 descVars
    -- the same through `StateRefT Nat MetaM`: other dictionaries, the state threaded through
    let forallTelescope := compiled% env FixedParamPerm.forallTelescope
    show' s!"StateRefT {perm}" do
      let k (xs : Array Expr) : StateRefT Nat MetaM String := do
        modify (· + xs.size)
        descVars xs
      let (r, n) ← ((forallTelescope perm type1 k).run 10 : MetaM (String × Nat))
      return s!"{r} {n}"
