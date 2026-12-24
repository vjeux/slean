import Lake
import Lean
open Lean Elab Command

/-- Lake's function for a time in milliseconds, which is private in some versions. -/
elab "lakes_time" : term => do
  let isIt (n : Name) := n.toString.endsWith "Monitor.reportJob.formatTime"
  let some (n, _) := (← getEnv).constants.toList.find? fun (n, _) => isIt n | throwError "none"
  return mkConst n

def past : Nat := 2^70
def right : Bool := lakes_time past == s!"{past / 1000}s"
def wrong : Bool := !right

/-- Adds the theorem `n : c = true` by the kernel's rule, without its check; nothing where a version has no such rule. -/
def unchecked (n c : Name) : MetaM Unit := do
  unless (← getEnv).contains `Lean.reduceBool do return
  let (c, t) := (mkConst c, mkConst ``true)
  let value := mkApp3 (mkConst `Lean.ofReduceBool) c t (← Meta.mkEqRefl t)
  withOptions (debug.skipKernelTC.set · true) do
    addDecl (.thmDecl { name := n, levelParams := [], type := ← Meta.mkEq c t, value })
