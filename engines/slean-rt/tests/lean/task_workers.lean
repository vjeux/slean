/-! spec 010 FR110: how many workers Lean's runtime has made decides which tasks run at once. It makes one for a queued task only if none
of those it has is idle at that moment, and one that was woken counts as idle until it has the lock. So where one end sets several tasks
free, some may stay queued though more workers may run, until another task ends; and a program can go by that.

Each case is a process of its own, since the workers that were made stay. What's printed is what the case shows, and stays the same however
slow the machine is: what must happen is waited for, up to a minute. -/

/-- Waits for `ok`, in a loop, `ms` at most: whether it came. -/
def comes (ok : IO Bool) (ms : Nat := 60000) : IO Bool := do
  let t0 ← IO.monoMsNow
  let mut is := ← ok
  while !is && (← IO.monoMsNow) < t0 + ms do
    IO.sleep 1
    is ← ok
  return is

/-- `r` says so from now on. -/
def says (r : IO.Ref Bool) : BaseIO Unit := r.modify fun _ => true

/-- `n` workers are there, and idle: as many tasks have met, and all have ended. -/
def warm (n : Nat) : IO Unit := do
  let met ← IO.mkRef 0
  let all ← (List.range n).mapM fun _ => IO.asTask do
    met.modify (· + 1)
    discard <| comes (return (← met.get) ≥ n)
  for t in all do discard <| IO.wait t
  IO.sleep 100

/-- One end, on a worker, sets `n` tasks free, each of which waits until `m` of them run: how many do, when nothing moves any more. -/
def oneEnd (n : Nat) : IO Nat := do
  let (gate, run, over) := (← IO.mkRef false, ← IO.mkRef 0, ← IO.mkRef false)
  let first ← IO.asTask (discard <| comes gate.get)
  let all ← (List.range n).mapM fun _ => IO.mapTask (t := first) fun _ => do
    run.modify (· + 1)
    discard <| comes over.get
  says gate
  discard <| comes (return (← run.get) > 0)
  IO.sleep 500
  let at_once ← run.get
  says over
  for t in all do discard <| IO.wait t
  return at_once

/-- Four may run: `ready` of them are there before one end sets four free. -/
def readyBefore (ready : Nat) : IO Unit := do
  warm ready
  IO.println s!"{ready} workers before, four set free: {← oneEnd 4} run at once"

/-- Three may run, two are there, and one end sets three free: the third stays queued. So `h`, queued later, of the highest priority, gets
the third worker, and the others, which wait for what it does, end. -/
def higherGetsThePlace : IO Unit := do
  warm 2
  let (gate, f, run) := (← IO.mkRef false, ← IO.mkRef false, ← IO.mkRef 0)
  let first ← IO.asTask (discard <| comes gate.get)
  let all ← (List.range 3).mapM fun _ => IO.mapTask (t := first) fun _ => do
    run.modify (· + 1)
    comes f.get 5000
  says gate
  discard <| comes (return (← run.get) ≥ 2)
  IO.sleep 500
  let before ← run.get
  let h ← IO.asTask (prio := .max) (says f)
  let mut ok := true
  for t in all do ok := (← IO.ofExcept (← IO.wait t)) && ok
  discard <| IO.wait h
  IO.println s!"{before} of three run, and with the higher one they {if ok then "end" else "HANG"}"

/-- Two may run, and both are there. One waits for another task, so three may; and one end sets two free, for which none is made, as one is
idle. -/
def whoWaitsMakesRoom : IO Unit := do
  warm 2
  let never ← IO.Promise.new (α := Unit)
  let waits ← IO.asTask do discard <| IO.wait never.result?
  IO.sleep 500
  let (gate, f, run) := (← IO.mkRef false, ← IO.mkRef false, ← IO.mkRef 0)
  let first ← IO.asTask (prio := .dedicated) (discard <| comes gate.get)
  let all ← (List.range 2).mapM fun _ => IO.mapTask (t := first) fun _ => do
    run.modify (· + 1)
    comes f.get 5000
  says gate
  discard <| comes (return (← run.get) ≥ 1)
  IO.sleep 500
  let before ← run.get
  let h ← IO.asTask (prio := .max) (says f)
  let mut ok := true
  for t in all do ok := (← IO.ofExcept (← IO.wait t)) && ok
  discard <| IO.wait h
  never.resolve ()
  discard <| IO.wait waits
  IO.println s!"{before} of two run beside one that waits, and with the higher one they {if ok then "end" else "HANG"}"

/-- A `sync` task that waits for another one (Lean says that it shouldn't) keeps its place: as many as may run, less one, run beside it. -/
def syncKeepsItsPlace : IO Unit := do
  let gate ← IO.Promise.new (α := Nat)
  let (go, run, over) := (← IO.mkRef false, ← IO.mkRef 0, ← IO.mkRef false)
  let first ← IO.asTask (discard <| comes go.get)
  let waits ← IO.mapTask (t := first) (sync := true) fun _ => return gate.result!.get
  says go
  IO.sleep 500
  let all ← (List.range 4).mapM fun _ => IO.asTask do
    run.modify (· + 1)
    discard <| comes over.get
  IO.sleep 500
  let beside ← run.get
  says over
  gate.resolve 5
  for t in all do discard <| IO.wait t
  IO.println s!"{beside} run beside a `sync` one that waits, which gets {← IO.ofExcept (← IO.wait waits)}"

def cases : List (Nat × IO Unit) :=
  (List.range 5).map (fun n => (4, readyBefore n)) ++
    [(3, higherGetsThePlace), (2, whoWaitsMakesRoom), (1, syncKeepsItsPlace), (3, syncKeepsItsPlace)]

def main (args : List String) : IO UInt32 := do
  if let some n := args.head? then
    cases[n.toNat!]!.2
    return 0
  for (workers, _) in cases, n in [0:cases.length] do
    let out ← IO.Process.output
      { cmd := (← IO.appPath).toString, args := #[toString n], env := #[("LEAN_NUM_THREADS", some (toString workers))] }
    IO.print s!"{workers} may run: {out.stdout}"
    if out.exitCode != 0 then IO.println s!"it ended with {out.exitCode}"
  return 0
