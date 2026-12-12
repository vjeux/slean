import Lean
open Lean Meta

/-! MetaM's and SimpM's hand-written instances against Lean: `default : MetaM α` and
`default : SimpM α` throw the default exception, and MetaM's `Monad` instance (its `pure` and
`bind` functions, reached through a generic function fetched with `evalConst` and applied to the
instance) sequences actions and passes an exception through. -/

def twice {m : Type → Type} [Monad m] (x : m Nat) : m Nat := do
  let a ← x
  let b ← x
  pure (a + b)

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

#eval show MetaM Unit from do
  try
    let n : Nat ← default
    IO.println s!"no exception {n}"
  catch e => IO.println s!"MetaM default: {← e.toMessageData.toString} {e.isRuntime} {e.getRef.isMissing}"
  let tw ← getFn (Unit → NonScalar → MetaM Nat → MetaM Nat) ``twice
  let mon : NonScalar := unsafe unsafeCast (inferInstance : Monad MetaM)
  let r ← tw () mon (do IO.println "step"; pure 21)
  IO.println s!"twice: {r}"
  try
    let r ← tw () mon (throwError "boom")
    IO.println s!"no exception {r}"
  catch e => IO.println s!"twice error: {← e.toMessageData.toString}"
  let ctx ← Simp.mkContext
  try
    let (n, _) ← (default : SimpM Nat).run ctx
    IO.println s!"no exception {n}"
  catch e => IO.println s!"SimpM default: {← e.toMessageData.toString} {e.getRef.isMissing}"
