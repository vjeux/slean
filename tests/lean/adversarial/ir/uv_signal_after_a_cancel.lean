-- min-lean: 4.36.0 (before, a signal that comes after a one-shot's `cancel` ends stock Lean's process)
-- executable-on: linux macos (it asks for a signal that Windows has none of, in its last line, and its build ends there)
import Std.Internal.UV
/-! A signal that comes while nobody waits for it, a one-shot's `next` having been cancelled: the next `next` gets it
(stock's src/runtime/uv/signal.cpp). `uv_timers_signals` has the case where somebody waits again already. -/
open Std.Internal.UV
def now : IO Nat := IO.monoMsNow
/-- whether the promise is resolved within `ms` -/
def within (ms : Nat) {α : Type} [Nonempty α] (p : IO.Promise α) : IO Bool := do
  let t0 ← now
  while (← now) < t0 + ms do
    if ← IO.hasFinished p.result? then return true
    IO.sleep 1
  IO.hasFinished p.result?
def st {α : Type} [Nonempty α] (p : IO.Promise α) : IO String := do
  if ← IO.hasFinished p.result? then return s!"finished {(← IO.wait p.result?).isSome}" else return "pending"
/-- Sends this process the signal that Lean knows by the number `n`, Linux's: by its name, as macOS has other numbers for the two. -/
def signal (n : Nat) : IO Unit := do
  let name := if n == 10 then "USR1" else if n == 12 then "USR2" else toString n
  discard <| IO.Process.output { cmd := "/bin/sh", args := #["-c", s!"kill -{name} {← IO.Process.getPID}"] }
def main : IO Unit := do
  for repeating in [false, true] do
    let s ← Signal.mk 10 repeating
    let p ← s.next
    s.cancel
    signal 10
    IO.sleep 50
    IO.println s!"repeating {repeating}, after a cancel: {← st p}, the next: {← within 2000 (← s.next)}"
    s.stop

#eval main
