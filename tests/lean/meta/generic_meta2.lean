import Lean
open Lean Meta Elab Term

/-! More of Meta.Basic's monad-generic combinators through their compiled generic entries (fetched
with `evalConst`, applied at TermElabM with the dictionaries): the transparency family,
withConfig(WithKey), withoutProofIrrelevance, withAssignableSyntheticOpaque, (full)approxDefEq,
withTrackingZetaDelta, withFreshCache, savingCache, withCanUnfold(AtMatcher)Pred,
withIncSynthPending, withInTypeClassResolution, map{,1,2,3}MetaM, mapError, prependError,
orelseMergeErrors and liftMetaM. -/

def getFn (α : Type) (name : Name) : TermElabM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

def ctl : NonScalar := unsafe unsafeCast (inferInstance : MonadControlT MetaM TermElabM)
def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad TermElabM)
def lift : NonScalar := unsafe unsafeCast (inferInstance : MonadLiftT MetaM TermElabM)

abbrev T := TermElabM String
abbrev G (β : Type) := Unit → NonScalar → NonScalar → Unit → β

def info : MetaM String := do
  let c ← getConfig
  let ctx ← read
  return s!"{repr (← getTransparency)} pi {c.proofIrrelevance} aso {c.assignSyntheticOpaque} \
    fo {c.foApprox} ctxA {c.ctxApprox} qp {c.quasiPatternApprox} const {c.constApprox} \
    pending {ctx.synthPendingDepth} tc {ctx.inTypeClassResolution} \
    pred {ctx.customCanUnfoldPredicate?.isSome} zeta {ctx.trackZetaDelta} \
    matcher {c.canUnfoldPredicateConfig.toBool} key {ctx.keyedConfig.key}"

/-- How many types the inference cache holds. It is a map without a way to ask for that (`BudgetedCache`, a
structure of the map alone). -/
unsafe def cacheSizeImpl : MetaM Nat := do
  let cache : PersistentHashMap ExprConfigCacheKey Expr := unsafeCast (← get).cache.inferType
  return cache.foldl (fun n _ _ => n + 1) 0
@[implemented_by cacheSizeImpl] opaque cacheSize : MetaM Nat

#eval show TermElabM Unit from do
  let withTransparency' ← getFn (G (TransparencyMode → T → T)) ``withTransparency
  let withAtLeast' ← getFn (G (TransparencyMode → T → T)) ``withAtLeastTransparency
  for n in [``withDefault, ``withReducible, ``withReducibleAndInstances, ``withImplicit,
      ``withoutProofIrrelevance, ``withAssignableSyntheticOpaque, ``approxDefEq,
      ``fullApproxDefEq, ``withTrackingZetaDelta, ``withCanUnfoldAtMatcherPred,
      ``withIncSynthPending, ``withInTypeClassResolution] do
    let f ← getFn (G (T → T)) n
    IO.println s!"{n}: {← f () ctl mon () info}"
  IO.println (← withTransparency' () ctl mon () .all info)
  IO.println (← withReducible (withAtLeast' () ctl mon () .instances info))
  IO.println (← withAtLeast' () ctl mon () .instances info)
  let withConfig' ← getFn (G ((Config → Config) → T → T)) ``withConfig
  IO.println (← withConfig' () ctl mon () (fun c => { c with foApprox := true, transparency := .reducible }) info)
  let withConfigWithKey' ← getFn (G (ConfigWithKey → T → T)) ``withConfigWithKey
  let ck := ({ (← getConfig) with constApprox := true } : Config).toConfigWithKey
  IO.println (← withConfigWithKey' () ctl mon () ck info)
  let withCanUnfoldPred' ← getFn (G ((Config → ConstantInfo → CoreM Bool) → T → T)) ``withCanUnfoldPred
  IO.println (← withCanUnfoldPred' () ctl mon () (fun _ _ => return false) info)
  -- caches
  let withFreshCache' ← getFn (G (T → T)) ``withFreshCache
  let savingCache' ← getFn (G (T → T)) ``savingCache
  discard <| inferType (mkApp (mkConst ``Nat.succ) (mkNatLit 1))
  let before ← cacheSize
  IO.println (← withFreshCache' () ctl mon () do
    let inside ← cacheSize
    discard <| inferType (mkApp (mkConst ``Nat.succ) (mkNatLit 2))
    return s!"fresh: before {decide (before > 0)}, inside {inside}, after infer {← cacheSize}")
  IO.println s!"after withFreshCache: {(← cacheSize) == before}"
  IO.println (← savingCache' () ctl mon () do
    discard <| inferType (mkApp (mkConst ``Nat.succ) (mkNatLit 3))
    return s!"saving: inside {(← cacheSize) == before + 1}")
  IO.println s!"after savingCache: {(← cacheSize) == before}"
  -- mapMetaM and friends with Lean wrappers
  let mapMetaM' ← getFn (Unit → NonScalar → NonScalar → NonScalar → Unit → T → T) ``mapMetaM
  let red : NonScalar := unsafe unsafeCast (@fun (α : Type) (x : MetaM α) => withReducible x)
  IO.println (← mapMetaM' () ctl mon red () info)
  let map1MetaM' ← getFn (Unit → Unit → NonScalar → NonScalar → NonScalar → Unit → (Expr → T) → T) ``map1MetaM
  let w1 : NonScalar := unsafe unsafeCast (@fun (α : Type) (k : Expr → MetaM α) =>
    withLocalDeclD `p (mkConst ``Nat) k)
  IO.println (← map1MetaM' () () ctl mon w1 () fun p => return s!"map1: {← p.fvarId!.getUserName}")
  let map2MetaM' ← getFn (Unit → Unit → Unit → NonScalar → NonScalar → NonScalar → Unit → (Array Expr → Expr → T) → T) ``map2MetaM
  let w2 : NonScalar := unsafe unsafeCast (@fun (α : Type) (k : Array Expr → Expr → MetaM α) =>
    forallTelescope (mkForall `q .default (mkConst ``Nat) (mkConst ``Bool)) k)
  IO.println (← map2MetaM' () () () ctl mon w2 () fun xs b => return s!"map2: {xs.size} {← ppExpr b}")
  let map3MetaM' ← getFn (Unit → Unit → Unit → Unit → NonScalar → NonScalar → NonScalar → Unit → (Nat → Nat → Nat → T) → T) ``map3MetaM
  let w3 : NonScalar := unsafe unsafeCast (@fun (α : Type) (k : Nat → Nat → Nat → MetaM α) => k 1 2 3)
  IO.println (← map3MetaM' () () () () ctl mon w3 () fun a b c => return s!"map3: {a + b + c}")
  -- errors
  let mapError' ← getFn (Unit → Unit → NonScalar → NonScalar → T → (MessageData → MessageData) → T) ``mapError
  try discard <| mapError' () () ctl mon (throwError "inner") (fun m => m!"mapped: {m}")
  catch e => IO.println s!"{← e.toMessageData.toString}"
  let prependError' ← getFn (Unit → Unit → NonScalar → NonScalar → MessageData → T → T) ``prependError
  try discard <| prependError' () () ctl mon m!"context:" (throwError "inner2")
  catch e => IO.println s!"{← e.toMessageData.toString}"
  IO.println (← prependError' () () ctl mon m!"unused" (return "no error"))
  let orelse' ← getFn (Unit → Unit → NonScalar → NonScalar → T → T → (Syntax → Syntax → Syntax) → (MessageData → MessageData → MessageData) → T) ``orelseMergeErrors
  let m ← mkFreshExprMVar (mkConst ``Nat)
  IO.println (← orelse' () () ctl mon (do m.mvarId!.assign (mkNatLit 1); throwError "first")
    (do return s!"second ran, mvar assigned: {← m.mvarId!.isAssigned}") (fun a _ => a) (fun a b => a ++ m!" | " ++ b))
  try discard <| orelse' () () ctl mon (throwError "e1") (throwError "e2") (fun a _ => a) (fun a b => a ++ m!" | " ++ b)
  catch e => IO.println s!"{← e.toMessageData.toString}"
  let liftMetaM' ← getFn (Unit → Unit → NonScalar → MetaM String → T) ``liftMetaM
  IO.println (← liftMetaM' () () lift (return "lifted"))
