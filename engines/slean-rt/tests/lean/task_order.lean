/-! spec 010 FR107: with one worker the order in which official Lean runs tasks is fixed by the program, and slean's runtime runs them in the same one.

Each round makes a random tree of tasks: `sync` or not, of any priority, `map` or `bind`, with promises, and with tasks that make more tasks,
cancel some, ask for their states or resolve a promise when they run. One end sets the tree free, and each task writes its number down as it runs
(10,000 more if it's canceled; 20,000 and more says which state it found). What's printed is that order. The first hundred rounds are printed as they
are, and of those after them a hash for each hundred.

The program starts itself with one worker, since that number is the process's. -/

abbrev T := Task (Except IO.Error Unit)

structure World where
  gen : IO.Ref StdGen
  order : IO.Ref (Array Nat)
  next : IO.Ref Nat
  all : IO.Ref (Array T)
  promises : IO.Ref (Array (IO.Promise (Except IO.Error Unit)))
  over : IO.Promise (Except IO.Error Unit)


def pick (w : World) (n : Nat) : IO Nat := w.gen.modifyGet fun g => randNat g 0 (n - 1)
def number (w : World) : IO Nat := w.next.modifyGet fun n => (n, n + 1)
def keep (w : World) (t : T) : IO T := do w.all.modify (·.push t); return t

mutual
/-- What a task does: it writes itself down, and makes more or resolves a promise. -/
partial def body (w : World) (n depth : Nat) : IO Unit := do
  w.order.modify (·.push (if ← IO.checkCanceled then n + 10000 else n))
  match ← pick w 9 with
  | 3 => let ts ← w.all.get; IO.cancel ts[← pick w ts.size]!
  | 4 | 5 =>
    let ts ← w.all.get
    let i ← pick w ts.size
    let state := match ← IO.getTaskState ts[i]! with | .waiting => 0 | .running => 1 | .finished => 2
    w.order.modify (·.push (20000 + 10 * i + state))
  | 0 => if depth > 0 then let _ ← child w none (depth - 1)
  | 1 => if depth > 0 then
      let t ← child w none (depth - 1)
      let _ ← child w (some t) (depth - 1)
  | 2 => if let some p := (← w.promises.modifyGet fun ps => (ps.back?, ps.pop)) then p.resolve (.ok ())
  | _ => pure ()
/-- A task: of its own, or one that waits for `of`. -/
partial def child (w : World) (of : Option T) (depth : Nat) : IO T := do
  let n ← number w
  let prio := Task.Priority.default + (← pick w 3)
  let sync := (← pick w 2) == 0
  match of with
  | none => keep w (← IO.asTask (prio := prio) (body w n depth))
  | some t => match ← pick w 4 with
    | 0 =>
      -- a `bind`, whose inner task may be new, over or a promise's
      let kind ← pick w 3
      let inner : Option (IO.Promise (Except IO.Error Unit)) ← match kind with
        | 2 => do let p ← IO.Promise.new; w.promises.modify (·.push p); pure (some p)
        | _ => pure none
      keep w (← IO.bindTask (prio := prio) (sync := sync) t fun _ => do
        body w n depth
        match kind, inner with
        | 0, _ => child w none (depth - 1)
        | 1, _ => return Task.pure (.ok ())
        | _, some p => return p.result!
        | _, _ => return Task.pure (.ok ()))
    | _ => keep w (← IO.mapTask (prio := prio) (sync := sync) (t := t) fun _ => body w n depth)
end

/-- A tree below `t`. -/
partial def tree (w : World) (t : T) (size : Nat) : IO Unit := do
  let mut ts := #[t]
  for _ in [0:size] do
    let of := ts[← pick w ts.size]!
    ts := ts.push (← child w (some of) 2)
    if (← pick w 5) == 0 then
      let p ← IO.Promise.new
      w.promises.modify (·.push p)
      ts := ts.push p.result!

/-- Queued behind all others. When nothing new was written the last twenty times (the second half of a `bind` runs without a word), it resolves
one promise more; at the end, `over`. -/
partial def last (w : World) (seen quiet : Nat) : IO Unit := do
  let now := (← w.order.get).size
  let mut quiet := if now == seen then quiet + 1 else 0
  if quiet == 20 then
    quiet := 0
    match ← w.promises.modifyGet fun ps => (ps.back?, ps.pop) with
    | some p => w.order.modify (·.push 1000); p.resolve (.ok ())
    | none => w.over.resolve (.ok ()); return
  let _ ← IO.asTask (last w now quiet)

def round (seed : Nat) : IO (Array Nat) := do
  let w : World := ⟨← IO.mkRef (mkStdGen seed), ← IO.mkRef #[], ← IO.mkRef 0, ← IO.mkRef #[], ← IO.mkRef #[], ← IO.Promise.new⟩
  let gate ← IO.mkRef false
  let g : T ← IO.asTask do while !(← gate.get) do pure ()
  tree w g (3 + seed % 14)
  -- (the first one runs before what `g` sets free)
  let _ ← IO.asTask (last w 0 0)
  gate.modify fun _ => true
  let _ ← IO.wait w.over.result!
  w.order.get

/-- The rounds from `a` to `b`: each as it is, or a hash of all of them. -/
def rounds (a b : Nat) : IO Unit := do
  let mut h : UInt64 := 7
  for seed in [a:b] do
    let order ← round seed
    if a == 0 then IO.println s!"{seed}: {order}"
    h := order.foldl (init := mixHash h seed.toUInt64) fun h n => mixHash h n.toUInt64
  if a != 0 then IO.println s!"{a} to {b - 1}: {h}"

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    let its ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["one worker"], env := #[("LEAN_NUM_THREADS", some "1")] }
    return ← its.wait
  for i in [0:30] do rounds (100 * i) (100 * i + 100)
  return 0
