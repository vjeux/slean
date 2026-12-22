/-!
Adversarial IR test (spec 006 FR16, spec 010 FR17, FR26, FR36, FR39, FR53): values that many threads hold at once.
The runtime counts an object's references without atomic instructions while one thread holds it, with them
once two may, and not at all for a value that is never freed. A count that goes wrong lets a thread
write in place what another one reads, frees a value in use, or frees none ever.

Values are made on one thread and given to 64, which change them, each for itself, while the maker reads them.
Each thread's result must be what one thread alone makes of the same value, the maker's value must stay as it
was, and the memory of a hundred rounds must not add up.
-/

/-! A value of every kind that is changed in place: arrays, arrays in arrays, bytes, strings, structures,
trees and closures. -/

inductive Tree where
  | leaf
  | node (l : Tree) (k : Nat) (v : String) (r : Tree)
  deriving Nonempty
@[noinline] def Tree.insert (t : Tree) (k : Nat) (v : String) : Tree :=
  match t with
  | .leaf => .node .leaf k v .leaf
  | .node l k' v' r =>
    if k < k' then .node (l.insert k v) k' v' r
    else if k' < k then .node l k' v' (r.insert k v)
    else .node l k (v' ++ v) r
def Tree.code : Tree → UInt64
  | .leaf => 7
  | .node l k v r => mixHash (mixHash l.code (hash k)) (mixHash (hash v) r.code)

structure World where
  nums : Array Nat
  rows : Array (Array Nat)
  bytes : ByteArray
  text : String
  tree : Tree
  pair : List (Nat × String)
  big : Array Nat
  step : Nat → Nat
  deriving Nonempty

@[noinline] def mk (n : Nat) : World where
  nums := Array.range n
  rows := (Array.range 16).map fun i => Array.range (i + n / 16)
  bytes := ⟨(Array.range n).map (·.toUInt8)⟩
  text := String.join ((List.range (n / 8)).map toString)
  tree := (List.range 40).foldl (fun t k => t.insert (k * 7 % 41) (toString k)) .leaf
  pair := (List.range 30).map fun i => (i, toString i)
  big := (Array.range 20).map fun i => 2 ^ (70 + i)
  step := fun i => i * 3 + n

def World.code (w : World) : UInt64 :=
  let a := mixHash (hash w.nums) (hash w.rows)
  let b := mixHash (hash w.bytes.data) (hash w.text)
  let c := mixHash w.tree.code (hash w.pair)
  mixHash (mixHash a b) (mixHash c (mixHash (hash w.big) (hash (w.step 5))))

/-- What thread `t` makes of the value: each field changed, some of it many times. -/
@[noinline] def change (w : World) (t : Nat) : World := Id.run do
  let mut w := w
  for i in [0:40] do
    let k := (t * 31 + i * 17) % 1000
    w := { w with nums := (w.nums.setIfInBounds k (k + t)).push i }
    w := { w with rows := w.rows.modify (k % 16) (·.push t) }
    w := { w with bytes := (w.bytes.set! (k % w.bytes.size) t.toUInt8).push i.toUInt8 }
    w := { w with text := w.text.push (Char.ofNat (97 + (t + i) % 26)) }
    w := { w with tree := w.tree.insert (k % 41) "x" }
    w := { w with big := w.big.modify (k % 20) (· + t) }
    if i % 8 == 0 then w := { w with pair := (t, w.text.take 3 |>.toString) :: w.pair.tail }
  return { w with step := fun i => w.step i + t }

/-! The places a shared value comes from. -/

/-- A constant: never freed. -/
def constant : World := mk 500
/-- 0, which the compiler doesn't know: it makes a constant, never freed, of what depends on nothing. -/
@[noinline] def offset (_ : Unit) : Nat := 0
/-- A constant that is made when it is first asked for, by many threads at once. -/
def later : Thunk World := Thunk.mk fun u => mk (700 + offset u)
def later2 : Thunk World := Thunk.mk fun u => mk (650 + offset u)
/-- `w`, which the runtime is told never to free. -/
unsafe def keepUnsafe (w : World) : BaseIO World := Runtime.markPersistent w
@[implemented_by keepUnsafe] def keep (w : World) : BaseIO World := pure w
/-- What a task made. -/
def made (n : Nat) : Task World := Task.spawn fun _ => mk n

def threads : Nat := 64

/-- 64 threads change `get ()`, which gives each of them the same value, while this one reads it. -/
@[noinline] def round (name : String) (get : Unit → World) (alone : World) : IO Unit := do
  let before := (get ()).code
  let tasks := (List.range threads).map fun t =>
    Task.spawn (prio := .dedicated) fun _ => ((change (get ()) t).code, (get ()).code)
  let mut same := true
  for _ in [0:20] do
    if (get ()).code != before then same := false
  let results := tasks.map Task.get
  let expected := (List.range threads).map fun t => (change alone t).code
  let unchanged := same && results.all (·.2 == before) && (get ()).code == before && alone.code == before
  IO.println s!"{name}: each as alone: {results.map (·.1) == expected}, unchanged: {unchanged}, \
    of {results.length} results {(results.map (·.1)).eraseDups.length} differ"

/-- Takes and drops a reference to every part of the value, many times. -/
@[noinline] def hold (w : World) (times : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [0:times] do
    let held := #[(w.nums, w.rows), (w.big, w.rows)]
    let texts := [w.text, w.text]
    n := n + held.size + texts.length + (held.getD (i % 2) (#[], #[])).2.size + (w.rows.getD (i % 16) #[]).size
  return n

/-- 64 threads ask for a value that is made when it is first asked for, at once, and all count its parts'
references for a while. -/
def atOnce (name : String) (get : Unit → World) (alone : World) : IO Unit := do
  let start ← IO.Promise.new
  let tasks := (List.range threads).map fun t =>
    start.result!.map (prio := .dedicated) fun () =>
      let held := hold (get ()) 20000
      ((get ()).code, if held == 0 then 0 else (change (get ()) t).code)
  start.resolve ()
  let results := tasks.map Task.get
  let expected := (List.range threads).map fun t => (alone.code, (change alone t).code)
  IO.println s!"{name}, by all at once: {results == expected}"

/-- One reference that 64 threads read, change and write back: every one of their pushes is there, once, and
an array one of them read before the pushes that follow stays as it was. -/
def reference : IO Unit := do
  let r ← IO.mkRef (#[] : Array (Nat × String))
  let tasks ← (List.range threads).mapM fun t => IO.asTask (prio := .dedicated) do
    let mut held := #[]
    let mut sizes := #[]
    for i in [0:200] do
      r.modify (·.push (t * 1000 + i, toString i))
      if i % 50 == 0 then
        let now ← r.get
        unless now.contains (t * 1000 + i, toString i) do throw <| .userError "a push was lost"
        held := held.push now
        sizes := sizes.push now.size
        -- each of its elements is held by several threads at once, for a while
        for _ in [0:20] do
          let own := now.foldl (init := #[]) fun own x => own.push x
          unless own.size == now.size do throw <| .userError "an element was lost"
    unless held.map Array.size == sizes do throw <| .userError "an array read before has grown"
  for t in tasks do
    if let .error e := t.get then IO.println s!"error: {e}"
  let all ← r.get
  -- each thread's pushes are there, in their order
  let inOrder := (List.range threads).all fun t =>
    all.filter (·.1 / 1000 == t) == (Array.range 200).map fun i => (t * 1000 + i, toString i)
  IO.println s!"a reference: {all.size} pushes, each thread's in order: {inOrder}"

/-- The memory of this process's own, in megabytes; 0 where the system has no such file. -/
def memory : IO Nat := do
  let file : System.FilePath := "/proc/self/status"
  unless ← file.pathExists do return 0
  let status ← IO.FS.lines file
  let some line := status.find? (·.startsWith "RssAnon:") | return 0
  return ((line.splitOn " ").filterMap (·.trimAscii.toString.toNat?)).headD 0 / 1024

/-- A hundred rounds of a value of 16 MB, of which each of 64 threads changes one of its 64 parts. Kept, the
values would take 1.6 GB in the end, and so would the threads' own parts; half of that is the bound. (What an
allocator holds on to for its threads differs from Lean to Lean and with the machine's load: tens of MB.) -/
def rounds : IO Unit := do
  let before ← memory
  for i in [0:100] do
    let parts := (Array.range threads).map fun p => Array.replicate 32768 (p + i)
    let tasks := (List.range threads).map fun t => Task.spawn (prio := .dedicated) fun _ =>
      let own := (parts[t]!).setIfInBounds t 0
      own.size + own[t]! + own[t + 1]!
    let sum := (tasks.map Task.get).foldl (· + ·) 0
    -- every size, a 0 and what the round filled part `t` with
    unless sum == threads * 32768 + threads * (threads - 1) / 2 + threads * i do
      IO.println s!"round {i}: {sum}"
  let after ← memory
  IO.println s!"a hundred rounds: the memory stays: {decide (after < before + 800)}"

def main : IO Unit := do
  let offset ← (← IO.mkRef 0).get
  let mk (n : Nat) : World := mk (n + offset)
  round "a constant" (fun _ => constant) (mk 500)
  round "a constant made late" (fun _ => later.get) (mk 700)
  atOnce "a constant made late" (fun _ => later2.get) (mk 650)
  let thunk := Thunk.mk fun _ => mk 750
  atOnce "a value made late" (fun _ => thunk.get) (mk 750)
  let w := mk 900
  round "a value" (fun _ => w) (mk 900)
  let t := made (600 + offset)
  round "a task's value" (fun _ => t.get) (mk 600)
  let promise ← IO.Promise.new
  let _ ← IO.asTask (promise.resolve (mk 550))
  round "a promise's value" (fun _ => promise.result!.get) (mk 550)
  let kept ← keep (mk 800)
  round "a value marked as never freed" (fun _ => kept) (mk 800)
  reference
  rounds

#eval main
