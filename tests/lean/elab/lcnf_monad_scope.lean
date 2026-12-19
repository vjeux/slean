import Lean

/-!
spec 002 FR16: MonadScope's and ScopeM's monad-generic declarations called from Lean through
`evalConst`, so the generic compiled entries run instead of an inlined copy. Each value is read
as `NonScalar` and cast to the monomorphic instance of the declaration's type, with `Unit` where
an erased argument (the monad, the result type) is passed. Covered: the two instances
(instMonadScopeScopeTOfMonad for `ScopeT IO`, instMonadScopeOfMonadLiftOfMonadFunctor for
`StateT Nat (ScopeT IO)`); inScope, withFVar, withParams and withNewScope over both; and
ScopeM.withNewScope and ScopeM.withBackTrackingScope over ScopeM, whose scope comes back afterwards.
-/

open Lean Compiler LCNF

def fv (n : Nat) : FVarId := { name := .num `_uniq n }

abbrev M := ScopeT IO
abbrev N := StateT Nat (ScopeT IO)

unsafe def scopeTTest (instScopeT instLift inScope withFVar withNewScope withParams : NonScalar) : IO Unit := do
  let instScopeT : Unit → Monad IO → MonadScope M := unsafeCast instScopeT
  let instLift : Unit → Unit → MonadLift M N → MonadFunctor M N → MonadScope M → MonadScope N := unsafeCast instLift
  let inScopeM : Unit → MonadScope M → Monad M → FVarId → M Bool := unsafeCast inScope
  let inScopeN : Unit → MonadScope N → Monad N → FVarId → N Bool := unsafeCast inScope
  let withFVarM : Unit → Unit → MonadScope M → Monad M → FVarId → M Bool → M Bool := unsafeCast withFVar
  let withFVarN : Unit → Unit → MonadScope N → Monad N → FVarId → N Bool → N Bool := unsafeCast withFVar
  let withNewScopeM : Unit → Unit → MonadScope M → Monad M → M Bool → M Bool := unsafeCast withNewScope
  let withNewScopeN : Unit → Unit → MonadScope N → Monad N → N Bool → N Bool := unsafeCast withNewScope
  let withParamsM : Unit → Purity → Unit → MonadScope M → Monad M → Array (Param .pure) → M Bool → M Bool := unsafeCast withParams
  let sM : MonadScope M := instScopeT () inferInstance
  let sN : MonadScope N := instLift () () inferInstance inferInstance sM
  let s : Scope := ({} : FVarIdSet).insert (fv 1)
  let a ← (inScopeM () sM inferInstance (fv 1)).run s
  let b ← (inScopeM () sM inferInstance (fv 2)).run s
  let c ← (withFVarM () () sM inferInstance (fv 2) (inScopeM () sM inferInstance (fv 2))).run s
  let d ← (withNewScopeM () () sM inferInstance (inScopeM () sM inferInstance (fv 1))).run s
  let p : Param .pure := { fvarId := fv 5, binderName := `p, type := .const ``Nat [], borrow := false }
  let e ← (withParamsM () .pure () sM inferInstance #[p] (inScopeM () sM inferInstance (fv 5))).run s
  let f : Bool × Nat ← ((withFVarN () () sN inferInstance (fv 3) (inScopeN () sN inferInstance (fv 3))).run 0).run s
  let g : Bool × Nat ← ((withNewScopeN () () sN inferInstance (inScopeN () sN inferInstance (fv 1))).run 0).run s
  let h : Bool × Nat ← ((inScopeN () sN inferInstance (fv 1)).run 0).run s
  IO.println s!"ScopeT: inScope {a} {b}, withFVar {c}, withNewScope {d}, withParams {e}"
  IO.println s!"StateT over ScopeT: withFVar {f.1}, withNewScope {g.1}, inScope {h.1}"

unsafe def scopeMTest (withNew backTracking : NonScalar) : CoreM Unit := do
  let scopeWithNew : Unit → Unit → MonadLiftT ScopeM ScopeM → Monad ScopeM → MonadFinally ScopeM → ScopeM Bool → ScopeM Bool := unsafeCast withNew
  let scopeBackTracking : Unit → Unit → MonadLiftT ScopeM ScopeM → Monad ScopeM → MonadFinally ScopeM → ScopeM Bool → ScopeM Bool := unsafeCast backTracking
  let r ← (do
    let (r, _) ← StateRefT'.run (do
        ScopeM.addToScope (fv 1)
        let inside ← scopeWithNew () () inferInstance inferInstance inferInstance (ScopeM.isInScope (fv 1))
        let after ← ScopeM.isInScope (fv 1)
        let added ← scopeBackTracking () () inferInstance inferInstance inferInstance (do ScopeM.addToScope (fv 2); ScopeM.isInScope (fv 2))
        let restored ← ScopeM.isInScope (fv 2)
        return (inside, after, added, restored)) ({} : FVarIdSet)
    return r : CompilerM _).run
  IO.println s!"ScopeM.withNewScope: inside {r.1}, after {r.2.1}"
  IO.println s!"ScopeM.withBackTrackingScope: added inside {r.2.2.1}, still there after {r.2.2.2}"

#eval show CoreM Unit from do
  let get (n : Name) : CoreM NonScalar := unsafe evalConst NonScalar n
  let i1 ← get ``Lean.Compiler.LCNF.instMonadScopeScopeTOfMonad
  let i2 ← get ``Lean.Compiler.LCNF.instMonadScopeOfMonadLiftOfMonadFunctor
  let i3 ← get ``Lean.Compiler.LCNF.inScope
  let i4 ← get ``Lean.Compiler.LCNF.withFVar
  let i5 ← get ``Lean.Compiler.LCNF.withNewScope
  let i6 ← get ``Lean.Compiler.LCNF.withParams
  unsafe scopeTTest i1 i2 i3 i4 i5 i6
  let j1 ← get ``Lean.Compiler.LCNF.ScopeM.withNewScope
  let j2 ← get ``Lean.Compiler.LCNF.ScopeM.withBackTrackingScope
  unsafe scopeMTest j1 j2
