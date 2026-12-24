import Lean

/-!
spec 023 FR95: a definition at which Lean's compiler comes to a limit is `noncomputable`, as any other that it can't
compile, and in a `noncomputable section` nothing is said of it. `compileDecls` catches a limit's error, as no other
`catch` in `CoreM` does: Lean declares it above the instance with that rule.
-/

/-- As Mathlib's `ZMod`. -/
def Modulo : Nat → Type
  | 0 => Int
  | n + 1 => Fin (n + 1)

/-- Only the compiler unfolds it, one level each, and has 8192. -/
@[irreducible] def pieces : Nat := 2 ^ 10000

def Piece := Modulo pieces

noncomputable section

def one (x : Piece) : Option Piece := some x
def lengths (xs : List Piece) : List (Nat × Piece) := xs.map fun x => (xs.length, x)
def uses (xs : List Piece) : Nat := (lengths xs).length

end

/-! Outside of such a section it's said. -/

def said (x : Piece) : Option Piece := some x

/-! What a compilation leaves that came to a limit: the state before it (`List.map` is specialized before the depth's
limit), and that the definition is `noncomputable`. With more, the next one does what the first would have. -/

noncomputable def squares (xs : List Nat) : List Nat := xs.map fun x => x * x

open Lean Elab Command

def compiled (n : Name) (heartbeats depth : Nat) (logErrors : Bool) : CommandElabM Unit := liftCoreM do
  let says ← tryCatchRuntimeEx
    (do
      withOptions (fun o => maxRecDepth.set (Elab.async.set o false) depth) do
        withTheReader Core.Context ({ · with maxHeartbeats := heartbeats }) <| withCurrHeartbeats <|
          compileDecls #[n] logErrors
      return "nothing")
    fun e => return if e.isMaxRecDepth then "too deep" else if e.isMaxHeartbeat then "too long" else "another error"
  let env ← getEnv
  let made := (IR.getDecls env).map (·.name.toString) |>.filter fun m => (m.splitOn n.toString).length > 1
  logInfo m!"it says: {says}; noncomputable: {isNoncomputable env n}\nmade: {made}"

run_cmd compiled ``squares 1 512 false
run_cmd compiled ``squares 1 512 true
run_cmd compiled ``squares 0 512 true
run_cmd compiled ``lengths 0 512 false
run_cmd compiled ``lengths 0 512 true
run_cmd compiled ``lengths 0 40000 true
