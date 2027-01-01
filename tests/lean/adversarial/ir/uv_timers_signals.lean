-- executable-on: linux macos (it asks for signals that Windows has none of, in its last line, and its build ends there)
import Std.Internal.UV
/-! Timers and signals of the event loop (stock's src/runtime/uv/timer.cpp, signal.cpp and event_loop.cpp over libuv):
`next`, `reset`, `cancel` and `stop` in each state, one-shot and repeating, continuations on the loop's thread that
use the timer, dropped timers, every signal number Lean names and some it does not, and a signal between two waits. -/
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
def attempt {α : Type} (what : String) (act : IO α) (f : α → IO String) : IO Unit := do
  match ← act.toBaseIO with
  | .ok a => IO.println s!"{what}: {← f a}"
  | .error e => IO.println s!"{what}: error {e}"
def main : IO Unit := do
  IO.println s!"alive {← Loop.alive}"
  attempt "configure" (Loop.configure { accumulateIdleTime := true, blockSigProfSignal := true }) fun _ => pure "()"
  -- a timer
  for timeout in [0, 5] do
    let t ← Timer.mk timeout false
    let p ← t.next
    let p' ← t.next
    IO.println s!"one shot {timeout}: {← within 2000 p} {← st p} {← st p'}"
    let p'' ← t.next
    IO.println s!"  again: {← st p''}"
    t.reset; t.stop; t.cancel
    IO.println s!"  after stop: {← st (← t.next)}"
  -- one that is stopped, one that is cancelled, before their time
  let t ← Timer.mk 100000 false
  let p ← t.next
  IO.println s!"alive {← Loop.alive}"
  t.stop
  IO.println s!"stopped: {← st p}, next: {← within 20 (← t.next)}"
  let t ← Timer.mk 100000 false
  let p ← t.next
  t.cancel
  IO.println s!"cancelled: {← st p}, next: {← within 20 (← t.next)}"
  t.stop
  -- (the loop counts from when it last looked at the clock, which may be some time ago on a busy machine: stock Lean's timer of 30 ms came within 25 there)
  let t ← Timer.mk 300 false
  let _ ← t.next
  t.cancel
  let t0 ← now
  let p ← t.next
  IO.println s!"started again after a cancel: {← within 2000 p} {decide ((← now) - t0 ≥ 100)}"
  -- reset before a start does nothing; after one, starts over
  let t ← Timer.mk 1000 false
  t.reset
  let t0 ← now
  let p ← t.next
  IO.sleep 300
  t.reset
  IO.println s!"reset: {← within 2000 p} {decide ((← now) - t0 ≥ 1150)}"
  -- a repeating one
  for timeout in [0, 7] do
    let t ← Timer.mk timeout true
    let t0 ← now
    let p ← t.next
    IO.println s!"repeating {timeout}: first at once {← within 1000 p} {decide ((← now) - t0 < 2000)}"
    let mut n := 0
    for _ in [0 : 5] do
      let p ← t.next
      if ← within 1000 p then n := n + 1
    IO.println s!"  five more: {n}"
    t.reset
    let p ← t.next
    -- (of one of 0 ms, stock Lean 4.33.1 loses the tick in one of 16 runs)
    if timeout > 0 then IO.println s!"  after a reset: {← within 1000 p}"
    t.stop
    IO.println s!"  stopped: {← within 30 (← t.next)}"
    t.reset
    IO.println s!"  stopped, reset: {← within 30 (← t.next)}"
  -- one whose second tick never comes
  let t ← Timer.mk 100000 true
  IO.println s!"slow: {← within 2000 (← t.next)}"
  let p ← t.next
  let q ← t.next
  t.cancel
  IO.println s!"  cancelled: {← st p} {← st q}"
  let p ← t.next
  t.reset
  IO.println s!"  next, reset: {← within 20 p}"
  t.stop
  IO.println s!"  stopped: {← st p}"
  -- continuations on the loop's thread that use the timer
  let t ← Timer.mk 1 true
  let r ← IO.mkRef 0
  let done ← IO.Promise.new (α := Unit)
  let rec tick (k : Nat) : BaseIO Unit := do
    match k with
    | 0 => (t.stop).toBaseIO *> done.resolve ()
    | k + 1 =>
      r.modify (· + 1)
      match ← (t.next).toBaseIO with
      | .ok p => BaseIO.chainTask p.result? (fun _ => tick k) (sync := true)
      | .error _ => done.resolve ()
  tick 10
  IO.println s!"chained: {← within 5000 done} {← r.get}"
  -- a dropped timer
  let p ← do
    let t ← Timer.mk 20 false
    t.next
  IO.println s!"a dropped timer's promise: {← within 1000 p} {← st p}"
  let p ← do
    let t ← Timer.mk 100000 false
    let p ← t.next
    t.stop
    pure p
  IO.println s!"stopped and dropped: {← st p}"
  -- signals
  for n in [(0 : Int32), 4, 7, 8, 9, 11, 13, 16, 19, 30, 32, 64, -1, 1000] do
    attempt s!"signal {n}" (do (← Signal.mk n false).next) fun _ => pure "a promise"
  for (n, k) in [((10 : Int32), 10), (12, 12), (1, 1), (2, 2), (15, 15), (17, 17), (28, 28), (20, 20), (14, 14), (23, 23), (29, 29), (31, 31), (5, 5), (3, 3), (6, 6), (24, 24), (25, 25), (26, 26), (27, 27), (18, 18), (21, 21), (22, 22)] do
    let s ← Signal.mk n false
    let p ← s.next
    signal k
    let ok ← within 2000 p
    let v ← if ok then toString <$> IO.wait p.result? else pure "-"
    IO.println s!"one shot {n}: {ok} {v}, again {← st (← s.next)}"
    s.stop
  let s ← Signal.mk 10 true
  let p ← s.next
  signal 10
  IO.println s!"repeating: {← within 2000 p}"
  signal 10
  IO.sleep 50
  IO.println s!"one between two waits: {← within 2000 (← s.next)}"
  IO.println s!"none since: {← within 50 (← s.next)}"
  let p ← s.next
  s.cancel
  signal 10
  IO.sleep 50
  IO.println s!"after a cancel: {← st p}, next {← within 2000 (← s.next)}"
  s.stop
  IO.println s!"stopped: {← within 50 (← s.next)}"
  -- several waiters of one signal
  let mut ss := #[]
  for i in [0 : 6] do
    let s ← Signal.mk 12 (i % 2 == 0)
    ss := ss.push (s, ← s.next)
  signal 12
  for (_, p) in ss do IO.println s!"waiter: {← within 2000 p}"
  for (s, _) in ss do s.stop
  let s ← Signal.mk 10 false
  let p ← s.next
  s.cancel
  -- (before v4.36.0 nothing waits for the signal any more, and it would end the process)
  let q ← s.next
  signal 10
  IO.println s!"one shot after a cancel: {← st p} {← within 2000 q}"
  -- nothing is left once the loop's thread has closed what was dropped: until then it counts as alive
  let t0 ← now
  while (← Loop.alive) && (← now) < t0 + 5000 do IO.sleep 1
  IO.println s!"alive {← Loop.alive}"

#eval main
