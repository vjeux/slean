/-!
Adversarial IR test (spec 006 FR16, spec 015 FR126, spec 048 FR22): `g.set! i (g[i]!.push v)`. While the row is changed, `g` holds it, too, so in stock Lean whoever changes it makes a
copy. Where nobody else holds `g`, compiled code writes a 0 into the slot before that, and the row is changed in place. Each function here does that on some of its ways, and is given rows
that are its own alone, rows of which somebody keeps one, an array that somebody keeps, an array that holds one row many times over, and indices past its end, those that are no machine word
among them. What was kept must stay as it was. Then those where the slot must stay as it is: it's read again before it's written, or never written.
-/

abbrev Grid := Array (Array Nat)

def Grid.show (g : Grid) : String := toString g

/-- One that nobody knows here: it changes a row, gives it back, or gives another one. -/
@[noinline] def change (r : Array Nat) (v : Nat) : Array Nat :=
  if v % 5 == 0 then r else if v % 5 == 1 then r.push v else if v % 5 == 2 then r.pop else if v % 5 == 3 then #[v, r.size] else r.set! (v % (r.size + 1)) v
@[noinline] def look (r : @& Array Nat) : Nat := r.foldl (· + ·) r.size

/-! ## The slot is emptied -/

@[noinline] def cell (g : Grid) (i j v : Nat) : Grid := g.set! i (g[i]!.set! j v)
@[noinline] def named (g : Grid) (i j v : Nat) : Grid := Id.run do
  let mut g := g
  let mut row := g[i]!
  row := row.set! j v
  row := row.push (look row)
  g := g.set! i row
  return g
@[noinline] def bySomebody (g : Grid) (i j v : Nat) : Grid := g.set! i (change (change g[i]! v) j)
@[noinline] def byAClosure (f : Array Nat → Array Nat) (g : Grid) (i : Nat) : Grid := g.set! i (f g[i]!)
/-- On one way the row is changed, on another put back, and on a third nothing is written. -/
@[noinline] def onSomeWays (g : Grid) (i j v : Nat) : Grid := Id.run do
  let mut g := g
  let mut row := g[i]!
  if v % 3 == 0 then return g
  if v % 3 == 1 then row := row.push v
  g := g.set! i row
  return g
/-- Its neighbours are read before it's changed. -/
@[noinline] def fromNeighbours (g : Grid) (i j _v : Nat) : Grid := g.set! (i + 1) (g[i + 1]!.set! j (g[i]![j]! + g[i + 2]![j + 1]! + 1))
@[noinline] def two (g : Grid) (i j v : Nat) : Grid := Id.run do
  let mut g := g
  g := g.set! i (g[i]!.push v)
  g := g.set! j (g[j]!.push (v + 1))
  return g
@[noinline] def within (g : Grid) (i : Nat) (h : i < g.size) (v : Nat) : Grid := g.set i (g[i].push v)
@[noinline] def orNothing (g : Grid) (i v : Nat) : Grid := match g[i]? with
  | some row => g.set! i (row.push v)
  | none => g.push #[v]
@[noinline] def orEmpty (g : Grid) (i v : Nat) : Grid := g.set! i ((g.getD i #[]).push v)
/-- Round after round, over all rows and what's in them. -/
@[noinline] def rounds (g : Grid) (n : Nat) : Grid := Id.run do
  let mut g := g
  for k in [0:n] do
    let i := k % g.size
    g := g.set! i (g[i]!.push k)
    if k % 7 == 3 then g := g.set! i (g[i]!.map (· % 100))
    for j in [0:g[i]!.size] do
      if j % 3 == k % 3 then g := g.set! i (g[i]!.set! j (g[i]![j]! + j))
  return g

structure Entry where
  hits : Nat
  names : Array String
  label : String
  deriving Inhabited
def Entry.show (e : Entry) : String := s!"⟨{e.hits} {e.names} {e.label}⟩"
@[noinline] def hit (a : Array Entry) (i : Nat) (s : String) : Array Entry := a.set! i { a[i]! with names := a[i]!.names.push s, hits := a[i]!.hits + 1 }
@[noinline] def relabel (a : Array Entry) (i : Nat) (s : String) : Array Entry := a.set! i { a[i]! with label := a[i]!.label ++ s }
@[noinline] def text (a : Array String) (i : Nat) (s : String) : Array String := a.set! i (a[i]! ++ s |>.push '.')
@[noinline] def bytes (a : Array ByteArray) (i : Nat) (b : UInt8) : Array ByteArray := a.set! i ((a[i]!.push b).set! 0 b)
@[noinline] def tree (a : Array (List Nat)) (i v : Nat) : Array (List Nat) := a.set! i (a[i]!.map (· + v))

/-! What's no object is used on both sides of the place: a float, a word, a truth value, another array and an index into it. -/

structure Point where
  x : Float
  v : Float
  near : Array Nat
  deriving Inhabited
def Point.show (p : Point) : String := s!"⟨{p.x} {p.v} {p.near}⟩"
@[noinline] def moved (ps : Array Point) (i : Nat) (by' : Float) : Array Point := ps.set! i { ps[i]! with v := ps[i]!.v + by' }
@[noinline] def hashed (a : Array (Array UInt64)) (i : Nat) (h : UInt64) : Array (Array UInt64) := a.set! i ((a[i]!.push 1).push (h * h))
@[noinline] def fromOther (g : Grid) (o : Array Nat) (i j : Nat) (b : Bool) : Grid :=
  g.set! i (let row := g[i]!.push o[j]!; if b then row.push o[j + 1]! else row)

/-! In a state: the array is a field of a structure that's its own, and other fields are read and written, too. -/

structure State where
  grid : Grid
  steps : Nat
  log : Array Nat
def State.show (s : State) : String := s!"[{s.grid.show} {s.steps} {s.log}]"
@[noinline] def step (i j v : Nat) : StateM State Nat := do
  let s ← get
  set { s with grid := s.grid.set! i (s.grid[i]!.set! j v), steps := s.steps + 1 }
  modify fun s => { s with log := s.log.push v, grid := s.grid.set! j (change s.grid[j]! v) }
  return (← get).steps
@[noinline] def fails (i j v : Nat) : StateT State (ExceptT String IO) Unit := do
  let s ← get
  let row := s.grid[i]!
  if row.size < j then throw s!"no {j}"
  set { s with grid := s.grid.set! i (row.set! j v) }
  if v % 4 == 0 then throw s!"after {v}"
  modify fun s => { s with steps := s.steps + v }

/-! ## The slot stays -/

@[noinline] def readAgain (g : Grid) (i _j v : Nat) : Grid :=
  let row := change g[i]! v
  let was := look g[i]!
  g.set! i (row.push was)
@[noinline] def kept (g : Grid) (i j v : Nat) : Grid × Grid := (g.set! i (g[i]!.set! j v), g)
@[noinline] def another (g : Grid) (i j v : Nat) : Grid := g.set! j (g[i]!.push v)
@[noinline] def lent (g : @& Grid) (i _j v : Nat) : Array Nat × Nat := (g[i]!.push v, g.size)
@[noinline] def never (g : Grid) (i _j v : Nat) : Array Nat := g[i]!.push v

/-! ## Who is given what -/

def fresh (n : Nat) : Grid := (Array.range 5).map fun i => (Array.range (i + n)).map (· * (i + 1))

/-- `f`, given each of those. -/
def each (n : Nat) (what : String) (f : Grid → Nat → Nat → Nat → String) : IO Unit := do
  let whole := fresh n
  let row := (fresh n)[2]!
  let same := Array.replicate 4 (Array.range (n + 2))
  for v in [0:7] do
    let (i, j) := (v % 3, (v * 2 + n) % 3)
    let mine := f (fresh n) i j v
    let its := f whole i j v
    let one := f ((fresh n).set! i row) i j v
    let all := f same i j v
    let again := f (Array.replicate 4 (Array.range (n + 2 + v))) i j v
    IO.println s!"{what} {v}: {mine}\n  {its}\n  {one}\n  {all}\n  {again}"
    if whole != fresh n || row != (fresh n)[2]! || same != Array.replicate 4 (Array.range (n + 2)) then
      IO.println s!"CHANGED {whole} {row} {same}"

def all (n : Nat) : IO Unit := do
  let each := each n
  each "cell" fun g i j v => (cell g i j v).show
  each "named" fun g i j v => (named g i j v).show
  each "by somebody" fun g i j v => (bySomebody g i j v).show
  let count ← IO.mkRef 0
  each "by a closure" fun g i j v => (byAClosure (·.push j |>.set! 0 v) g i).show ++ (byAClosure (fun r => r ++ r.map (· + v)) (g.push #[]) i).show
  each "it keeps the row" fun g i _ v => let f := byAClosure fun r => (Array.replicate 2 r).flatten.push v; (f (f g i) i).show
  each "on some ways" fun g i j v => (onSomeWays g i j v).show
  each "from neighbours" fun g i j v => (fromNeighbours g i j v).show
  each "two" fun g i j v => (two g i j v).show
  each "two of one" fun g i _ v => (two g i i v).show
  each "within" fun g i _ v => if h : i < g.size then (within g i h v).show else "none"
  each "or nothing" fun g i j v => (orNothing (orNothing g i v) (j * 4) v).show
  each "or empty" fun g i _ v => (orEmpty g i v).show
  each "rounds" fun g _ _ v => (rounds g (v * 3)).show
  each "from another" fun g i j v => (fromOther g #[v, 7, j, 9] i j (v % 2 == 0)).show
  each "in a state" fun g i j v => let (a, s) := (step i j v).run { grid := g, steps := v, log := #[] }; s!"{a} {s.show}"
  each "in a state that somebody keeps" fun g i j v =>
    let s : State := { grid := g, steps := v, log := #[] }
    let (_, t) := (step i j v).run s; s!"{t.show} {s.show}"
  each "read again" fun g i j v => (readAgain g i j v).show
  each "kept" fun g i j v => let (a, b) := kept g i j v; a.show ++ b.show
  each "another" fun g i j v => (another g i j v).show
  each "lent" fun g i j v => toString (lent g i j v)
  each "never written" fun g i j v => toString (never g i j v)
  let e : Entry := { hits := n, names := #["a"], label := "x" }
  let entries := #[e, { e with label := "y" }, e]
  for i in [0:3] do
    let a := relabel (hit (hit entries i "b") i "c") i "z"
    let b := hit (relabel #[{ e with names := #["d"] }, e, e] i "w") i "v"
    IO.println s!"entries: {a.map (·.show)} {b.map (·.show)} {entries.map (·.show)}"
    let words := #["a", "bc", toString n]
    IO.println s!"texts: {text (text words i "-") i "+"} {words}"
    let raw := #[⟨#[1, 2]⟩, ⟨#[3]⟩, ByteArray.empty.push 7]
    IO.println s!"bytes: {(bytes (bytes raw i 9) i 8).map (·.data)} {raw.map (·.data)}"
    let lists := #[[1, 2], [3], [n]]
    IO.println s!"lists: {tree (tree lists i 1) i 2} {lists}"
    let points := #[⟨1, 0.5, #[n]⟩, default, { x := 2, v := -1, near := #[1] }]
    IO.println s!"points: {(moved (moved points i 0.25) i 4).map (·.show)} {points.map (·.show)}"
    let hashes : Array (Array UInt64) := #[#[1, 2], #[], #[n.toUInt64]]
    IO.println s!"hashes: {hashed (hashed hashes i 3) i 0xffffffff} {hashes}"
  for v in [0:6] do
    let s : State := { grid := fresh 2, steps := 0, log := #[] }
    let run := fun (s : State) => ((fails (v % 3) v v).run s).run
    match ← run s with
    | .ok (_, t) => IO.println s!"done {t.show} {s.show}"
    | .error e => IO.println s!"failed: {e} {s.show}"
    count.modify (· + 1)
  -- long enough for a loop to be compiled while it runs
  let g := rounds (fresh (n + 1)) 5000
  IO.println s!"{hash (toString g)} {g.map (·.size)} {← count.get}"
  let mut g := fresh n
  let mut last := g
  for k in [0:4000] do
    g := cell g (k % 5) (k % (n + 3)) k
    g := bySomebody g (k % 4) (k % 3) k
    if k % 1000 == 999 then last := g
  IO.println s!"{g.show} {last.show}"
  -- rows that threads share
  let shared := fresh 6
  let tasks := (List.range 8).map fun i => Task.spawn fun _ => (List.range 80).foldl (fun h k => mixHash h (hash (cell (two shared (k % 4) i k) (k % 5) i k))) 7
  let here := (List.range 80).foldl (fun h k => mixHash h (hash (cell shared (k % 5) 1 k))) 7
  IO.println s!"tasks: {tasks.map Task.get} {here} {shared}"
  let t := Task.spawn fun _ => fresh 3
  IO.println s!"a task's: {cell t.get 1 1 9} {two (Task.spawn fun _ => fresh 2).get 0 1 9} {t.get}"

/-- Past the array's end: nothing is written, and each panic is said once. -/
def past : IO Unit := do
  let g := fresh 2
  for i in [5, 2 ^ 63, 2 ^ 64, 2 ^ 200] do
    IO.println s!"{cell (fresh 2) i 0 1} {named g i 0 1} {orNothing (fresh 1) i 3} {orEmpty g i 4} {rounds (cell g i 1 2) 3}"
    IO.println s!"{(hit #[default] i "x").map (·.show)} {text #["a"] i "b"}"
  IO.println s!"{cell g 1 9 3} {fromNeighbours g 3 0 0} {g}"

/-- `main` with these arguments in a process of its own, where a panic says no backtrace, whose addresses differ from run to run. -/
def inChild (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args, env := #[("LEAN_BACKTRACE", "0")] }
  IO.print s!"exit code {out.exitCode}\n{out.stderr}{out.stdout}"

def main (args : List String) : IO Unit := do
  match args with
  | ["past"] => past
  | "all" :: more => all (more.length + 2)
  | _ => for what in ["all", "past"] do inChild #[what]

#eval show IO Unit from do
  unless (← IO.getEnv "LEAN_BACKTRACE") == some "0" do
    for what in ["all", "past"] do inChild #["--run", "slots_emptied.lean", what]

