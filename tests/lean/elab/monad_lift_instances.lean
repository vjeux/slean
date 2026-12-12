import Lean
/-!
spec 021 FR16: `MonadLog` and `MonadInfoTree` through a `MonadLift`
(`instMonadLogOfMonadLift`, `instMonadInfoTreeOfMonadLift`), as interpreted code builds them for a
`ReaderT` over `CoreM`: every field lifted, `logMessage` and `modifyInfoState` through the lift.
-/
open Lean Elab

abbrev MyM := ReaderT Nat CoreM

def viaLift : MyM Unit := do
  logInfo m!"a message logged through the lift, reader value {← read}"
  logWarning "a warning through the lift"
  IO.println s!"hasErrors: {← MonadLog.hasErrors}"
  let before := (← getInfoState).trees.size
  modifyInfoState fun s => { s with enabled := true }
  IO.println s!"info trees: {before}, enabled: {(← getInfoState).enabled}"

#eval show CoreM Unit from viaLift.run 7
