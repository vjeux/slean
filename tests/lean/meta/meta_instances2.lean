import Lean
open Lean Meta

/-! MetaM's Monad, Alternative and AddMessageContext instance objects against Lean, through
generic functions fetched with `evalConst` and applied to the instances: Functor/Applicative
fields (map, seq, seqLeft, seqRight), `failure` (the "failed" error), `orElse`, and
`addMessageContext` (the message rendered in the current context). -/

def useFunctor {m : Type → Type} [Monad m] (x : m Nat) : m Nat := do
  let a ← (· + 1) <$> x
  let b ← (fun p q => p * q) <$> x <*> x
  let c ← x <* x
  let d ← x *> x
  pure (a + b + c + d)

def useAlt {m : Type → Type} [Alternative m] (x : m Nat) : m Nat := failure <|> x

def useFailure {m : Type → Type} [Alternative m] : m Nat := failure

def useCtx {m : Type → Type} [AddMessageContext m] (msg : MessageData) : m MessageData := addMessageContext msg

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

#eval show MetaM Unit from do
  let mon : NonScalar := unsafe unsafeCast (inferInstance : Monad MetaM)
  let alt : NonScalar := unsafe unsafeCast (inferInstance : Alternative MetaM)
  let ctx : NonScalar := unsafe unsafeCast (inferInstance : AddMessageContext MetaM)
  let f ← getFn (Unit → NonScalar → MetaM Nat → MetaM Nat) ``useFunctor
  IO.println s!"functor: {← f () mon (do IO.println "run"; pure 3)}"
  let a ← getFn (Unit → NonScalar → MetaM Nat → MetaM Nat) ``useAlt
  IO.println s!"orElse: {← a () alt (pure 7)}"
  let fl ← getFn (Unit → NonScalar → MetaM Nat) ``useFailure
  try IO.println s!"no exception {← fl () alt}"
  catch e => IO.println s!"failure: {← e.toMessageData.toString}"
  let c ← getFn (Unit → NonScalar → MessageData → MetaM MessageData) ``useCtx
  withLocalDeclD `h (mkConst ``Nat) fun h => do
    let msg ← c () ctx m!"term {h} : {mkConst ``Nat}"
    IO.println s!"ctx: {← msg.toString}"
