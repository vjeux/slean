import Lean
open Lean

@[extern "counted_count"] opaque count : IO UInt32
@[extern "counted_seen"] opaque seen (x : UInt32) : UInt32
@[extern "counted_read"] opaque readInC : IO String

/-- What the package's C code counted when this module was initialized. -/
initialize first : UInt32 ← count
initialize told : String ← readInC

/-- An extension whose imported state is made of it. -/
initialize ext : SimplePersistentEnvExtension Nat (Nat × String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => (s.1 + n, s.2)
    addImportedFn := fun es => (es.foldl (fun a e => e.foldl (· + ·) a) first.toNat, told)
  }

/-- The state is `s`. -/
def state (s : Nat × String) : CoreM Unit := do
  unless ext.getState (← getEnv) == s do throwError "{ext.getState (← getEnv)}, and not {s}"
