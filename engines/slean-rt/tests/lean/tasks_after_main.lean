/-! spec 010 FR110, FR114: what's queued once `main` has returned. From then on Lean's runtime makes no worker any more, and each one that finds nothing to do leaves for good. So a
task that's queued later runs only when another one of the queue ends, on that one's worker; and if none runs any more it never does. A program that waits for it hangs then, with
stock Lean as well as here.

Each case is a process of its own, with two workers that have both been there before `main` returns. One that hangs is ended five seconds after it has begun to wait. -/

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

/-- Both workers are there, and idle. -/
def warm : IO Unit := do
  let met ← IO.mkRef 0
  let both ← (List.range 2).mapM fun _ => IO.asTask do
    met.modify (· + 1)
    while (← met.get) < 2 do IO.sleep 1
  for t in both do discard <| IO.wait t

/-- Queues a task, waits for it if it `waits`, and ends. -/
def queues (waits : Bool) : IO Unit := do
  let t ← IO.asTask (say "what was queued runs")
  if waits then
    say "it waits"
    discard <| IO.wait t
  say "it ends"

/-- Long after `main` has returned a task with a thread of its own queues one. -/
def fromAThreadOfItsOwn (waits : Bool) : IO Unit := do
  warm
  discard <| IO.asTask (prio := .dedicated) do
    IO.sleep 2000
    queues waits
    IO.sleep 500

/-- The same while a task of the queue runs for longer than that: its worker looks at the queue once more. -/
def whileOneIsBusy : IO Unit := do
  warm
  let goesOn ← IO.mkRef false
  discard <| IO.asTask do
    while !(← goesOn.get) do IO.sleep 1
    IO.sleep 500
    say "the busy one ends"
  discard <| IO.asTask (prio := .dedicated) do
    IO.sleep 2000
    goesOn.set true
    queues true

/-- A task of the queue does it: its own worker runs what it has queued, if it doesn't wait for that. -/
def fromTheQueue (waits : Bool) : IO Unit := do
  warm
  discard <| IO.asTask do
    IO.sleep 2000
    queues waits

/-- `main` returns while both workers have a task and a third one is queued. That one gets no worker of its own: it begins once one of the two has ended. Another task waits for it in a
loop, so nothing goes on if the other one `ends` only after that. -/
def queuedBefore (ends : Bool) : IO Unit := do
  warm
  let has ← IO.mkRef false
  let run ← IO.mkRef 0
  let untilMainHasReturned := do
    run.modify (· + 1)
    while !(← IO.checkCanceled) do IO.sleep 1
  let untilItHas := do while !(← has.get) do IO.sleep 1
  discard <| IO.asTask do
    untilMainHasReturned
    say "it waits"
    untilItHas
    say "it ends"
  discard <| IO.asTask do
    untilMainHasReturned
    if ends then IO.sleep 1000 else untilItHas
    say "the other one ends"
  while (← run.get) < 2 do IO.sleep 1
  discard <| IO.asTask do
    say "what was queued runs"
    has.set true

def cases : List (String × IO Unit) :=
  [("a task with a thread of its own queues one", fromAThreadOfItsOwn false), ("a task with a thread of its own queues one and waits for it", fromAThreadOfItsOwn true),
    ("the same while a task of the queue runs", whileOneIsBusy), ("a task of the queue queues one", fromTheQueue false),
    ("a task of the queue queues one and waits for it", fromTheQueue true),
    ("one was queued before, while two of the queue run", queuedBefore true),
    ("one was queued before, and the two that run wait for it", queuedBefore false)]

/-- What the child says until it's over, or is ended. -/
partial def reads (out : IO.FS.Handle) (told : String → IO Unit) : IO Unit := do
  let l ← out.getLine
  if !l.isEmpty then
    told l
    reads out told

/-- What the case `n` says, and whether it ends. -/
def runs (n : Nat) : IO String := do
  let child ← IO.Process.spawn
    { cmd := (← IO.appPath).toString, args := #[toString n], env := #[("LEAN_NUM_THREADS", some "2")], stdout := .piped }
  let said ← IO.mkRef ""
  let waits ← IO.mkRef false
  let reader ← IO.asTask (prio := .dedicated) <| reads child.stdout fun l => do
    said.modify (· ++ s!"  {l}")
    if l == "it waits\n" then waits.set true
  -- in hundredths of a second: how long it has waited, and a minute for all else
  let mut waited := 0
  let mut all := 0
  let mut ended := none
  while ended.isNone && waited < 500 && all < 6000 do
    IO.sleep 10
    all := all + 1
    if ← waits.get then waited := waited + 1
    ended ← child.tryWait
  if ended.isNone then
    child.kill
    discard <| child.wait
  discard <| IO.wait reader
  let how := match ended with
    | some 0 => "ends"
    | some c => s!"ends with {c}"
    | none => "hangs"
  return (← said.get) ++ s!"  the process {how}\n"

def main (args : List String) : IO UInt32 := do
  if let some n := args.head? then
    cases[n.toNat!]!.2
    return 0
  let all ← (List.range cases.length).mapM fun n => IO.asTask (prio := .dedicated) (runs n)
  for (name, _) in cases, t in all do
    IO.print s!"`main` has returned, and {name}:\n{← IO.ofExcept (← IO.wait t)}"
  return 0
