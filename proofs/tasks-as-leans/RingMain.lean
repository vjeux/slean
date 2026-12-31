import Search.Ring
open Tasks Small Ring

/-! Small programs with the ring (`Search/Ring.lean`) and with official Lean's manager: whether the ring hangs where that never does, ends with another memory, lets a task run before the value that it reads is there, loses a slot, or whether somebody
who's at something with the queue can only go on once a thread comes for what's claimed. It ends with 1 if it does as it is, or if one of the controls doesn't.
For whoever changes the queue, `0 1 3 600000`: 15 minutes of processors, up to 2 GB. -/

/-- Whether it ends a process, which isn't here. -/
partial def exits : List Op → Bool := fun l => l.any fun
  | .exit | .joined | .goesOn _ => true
  | .spawn _ _ c | .map _ _ _ c => exits c
  | _ => false

/-- `g` of each program, as many at a time as there are processors. -/
def each {α : Type} (ps : List (String × Nat × List Op)) (g : Nat → List Op → α) : List (String × Nat × List Op × α) :=
  (ps.map fun (name, n, p) => (name, n, p, Task.spawn fun _ => g n p)).map fun (name, n, p, t) => (name, n, p, t.get)

/-- Programs by chance about the queue: `m` steps of a code that has the variables below `vars`; those in `own` are its own to drop: nobody else has them. -/
partial def some2 : (deep m : Nat) → (vars : Nat) → (own proms : List Nat) → (refs : Nat) → UInt64 → List Op × Nat × Nat × UInt64
  | _, 0, vars, _, _, refs, g => ([], vars, refs, g)
  | deep, m + 1, vars, own, proms, refs, g => Id.run do
    let (what, g) := rand g 23
    let (x, g) := rand g (max vars 1)
    let (r, g) := rand g (refs + 1)
    let (k, g) := rand g 8
    let (o, g) := rand g (max own.length 1)
    let kind : Kind := match k with | 0 => .dedicated | 1 => .sync | 2 | 3 => .queued 8 | _ => .queued 0
    let plain : Kind := match k with | 0 => .dedicated | 2 | 3 => .queued 8 | _ => .queued 0
    let mut (op, h, vars', refs', own', proms') := (Op.set refs, g, vars, refs + 1, own, proms)
    if what < 7 && 0 < deep then
      let (n, g1) := rand g 3
      -- (what it starts may name what's there, so that isn't its own to drop any more, unless the code is empty)
      let (code, _, r1, g2) := some2 (deep - 1) n vars [] proms (refs + 1) g1
      op := .spawn vars plain code; h := g2; vars' := vars + 1; refs' := max r1 (refs + 1); own' := vars :: if code.isEmpty then own else []
    else if what < 11 && 0 < vars then
      let (n, g1) := rand g 3
      let (code, _, r1, g2) := some2 (deep - 1) n vars [] proms (refs + 1) g1
      op := .map vars x kind code; h := g2; vars' := vars + 1; refs' := max r1 (refs + 1); own' := vars :: if code.isEmpty then own.filter (· != x) else []
    else if what < 14 && !own.isEmpty then
      let y := own.getD o 0
      op := .drop y; own' := own.filter (· != y); refs' := refs
    else if what = 14 && 0 < vars then op := .begun x; refs' := refs
    else if what = 15 && 0 < vars then op := .wait x; refs' := refs
    else if what = 16 && 0 < vars then op := .sees x; refs' := refs
    else if what = 17 then op := .until_ r; refs' := refs
    else if what = 18 then op := .promise vars; vars' := vars + 1; refs' := refs; proms' := vars :: proms
    else if what = 20 && 0 < vars then op := .isOver x; refs' := refs
    else if what = 21 && 0 < vars then op := .notOver x; refs' := refs
    else if what = 22 && 0 < vars then op := .notBegun x; refs' := refs
    else if what = 19 && !proms.isEmpty then op := .resolve (proms.getD (x % proms.length) 0); refs' := refs
    let (rest, v, r, h') := some2 deep m vars' own' proms' refs' h
    -- (nobody names what's gone)
    return (op :: rest, v, r, h')

/-- Whether a program names something after it has dropped it. -/
partial def names (x : Nat) : List Op → Bool := fun l => l.any fun
  | .map _ y _ c => y == x || names x c
  | .spawn _ _ c => names x c
  | .bind _ y _ z => y == x || z == x
  | .resolve y | .wait y | .waitAny y | .sees y | .begun y | .notBegun y | .isOver y | .notOver y | .drop y => y == x
  | _ => false
partial def fair : List Op → Bool
  | [] => true
  | .drop x :: l => !names x l && fair l
  | .spawn _ _ c :: l | .map _ _ _ c :: l => fair c && fair l
  | _ :: l => fair l

/-- One by itself, one with a task before it that has a worker until the main thread is through, and one where it has that for good. -/
def chance2 (i len : Nat) : List Op :=
  let p := (some2 2 len 0 [] [] 1 (UInt64.ofNat (i * 2654435761 + 777))).1
  match i % 3 with
  | 0 => p
  | 1 => .spawn 90 (.queued 0) [.until_ 90] :: p ++ [.set 90]
  | _ => .spawn 90 (.queued 0) [.forever] :: p

/-- Programs by chance about who makes a worker: some workers are idle, one or two tasks set several free at once, and the main thread queues some beside that. Each says that it runs, and most of them stay for good. -/
def bursts (i : Nat) : List Op := Id.run do
  let mut g : UInt64 := UInt64.ofNat (i * 2654435761 + 4242)
  let mut ops : List Op := []
  let (idle, g1) := rand g 3; g := g1
  -- (as many at once, so that so many workers are made)
  let mut before : List Op := (List.range idle).map fun k => .spawn (50 + k) (.queued 0) [.until_ 50]
  if idle > 0 then before := before ++ [.set 50] ++ (List.range idle).map fun k => .sees (50 + k)
  let (sources, g1) := rand g 2; g := g1
  let mut x := 1
  for k in List.range (sources + 1) do
    ops := ops ++ [.spawn (60 + k) .dedicated [.until_ 9]]
    let (n, g1) := rand g 3; g := g1
    for _ in List.range (n + 1) do
      let (kind, g1) := rand g 6; g := g1
      let (stays, g2) := rand g 4; g := g2
      ops := ops ++ [.map x (60 + k) (if kind = 0 then .queued 8 else .queued 0) (if stays = 0 then [.set x] else [.set x, .forever])]
      x := x + 1
  ops := ops ++ [.set 9]
  let (more, g1) := rand g 3; g := g1
  for _ in List.range more do
    let (stays, g1) := rand g 4; g := g1
    ops := ops ++ [.spawn x (.queued 0) (if stays = 0 then [.set x] else [.set x, .forever])]
    x := x + 1
  let (drops, g1) := rand g 3; g := g1
  if drops = 0 && more > 0 then ops := ops ++ [.drop (x - 1)]
  return before ++ ops ++ [.forever]

/-- Programs by chance about places that come back: as many tasks as there are workers, or one less, wait for a promise each, and others run in their places and end, some of them with tasks that they set free, while the main thread gives the promises their values and queues one more. -/
def backs (i n : Nat) : List Op := Id.run do
  let mut g : UInt64 := UInt64.ofNat (i * 2654435761 + 991)
  let (less, g1) := rand g 4; g := g1
  let waits := if less = 0 && 1 < n then n - 1 else n
  -- (what each does once it goes on: it stays for good, until some task has run, or it ends)
  let mut before : List Op := (List.range waits).map fun k => .promise (20 + k)
  let mut (tasks, x) := (([] : List Op), 1)
  let (two, g1) := rand g 2; g := g1
  for k in List.range (two + 2) do
    tasks := tasks ++ [.spawn (60 + k) (.queued 0) [.until_ 9]]
    let (free, g1) := rand g 5; g := g1
    for _ in List.range (free - 2) do
      let (stays, g1) := rand g 3; g := g1
      tasks := tasks ++ [.map x (60 + k) (.queued 0) (if stays = 0 then [.set x, .forever] else [.set x])]
      x := x + 1
  for k in List.range waits do
    let (then_, g1) := rand g 4; g := g1
    let (r, g2) := rand g x; g := g2
    before := before ++ [.spawn k (.queued 0) (.wait (20 + k) :: if then_ = 0 then [] else if then_ = 1 then [.forever] else [.until_ (max r 1)])]
  let mut ops := before ++ tasks ++ [.set 9]
  for k in List.range waits do
    let (first, g1) := rand g 3; g := g1
    let (e, g2) := rand g (two + 2); g := g2
    if first = 0 then ops := ops ++ [.wait (60 + e)]
    ops := ops ++ [.resolve (20 + k)]
  let (more, g1) := rand g 3; g := g1
  if more = 0 then ops := ops ++ [.spawn 50 (.queued 0) [.set 50]]
  let (r, _) := rand g x
  return ops ++ (if r = 0 then [.forever] else [.until_ r])

/-- (With `++` Lean looks for the types of all programs below at once, for more than a minute.) -/
def andThen (a b : List Op) : List Op := a ++ b

/-- What the pages name, each once with `n` workers of which all but one are busy for good. `k`: somebody else drops a queued task just then. -/
def byHand : List (String × (Nat → List Op)) := [
  -- the next one runs by the time that an end is seen, though somebody kills another one
  ("end beside a killer, begun", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .spawn 2 (.queued 0) [.set 8], .spawn 3 (.queued 0) [], .spawn 4 .dedicated [.drop 3], .set 9, .sees 1, .begun 2]),
  ("end beside a killer, urgent, begun", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .spawn 2 (.queued 8) [.set 8], .spawn 3 (.queued 8) [], .spawn 4 .dedicated [.drop 3], .set 9, .sees 1, .begun 2]),
  ("frees one beside a killer", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 (.queued 0) [.set 8], .spawn 3 (.queued 0) [], .spawn 4 .dedicated [.drop 3], .set 9, .sees 1, .begun 2]),
  ("frees both kinds beside a killer", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 (.queued 0) [.set 8], .map 5 1 (.queued 8) [.set 7], .spawn 3 (.queued 0) [.set 6], .spawn 4 .dedicated [.drop 3], .set 9, .sees 1, .begun 5]),
  ("frees both kinds, one of them killed", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 (.queued 0) [.set 8], .map 5 1 (.queued 8) [.set 7], .set 9, .drop 2, .wait 5]),
  ("frees both kinds, the other one killed", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 (.queued 0) [.set 8], .map 5 1 (.queued 8) [.set 7], .set 9, .drop 5, .wait 2]),
  ("two of three killed", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .spawn 2 (.queued 0) [.set 2], .spawn 3 (.queued 0) [.set 3], .spawn 5 (.queued 0) [.set 5], .set 9, .drop 2, .drop 3, .wait 5]),
  ("killed, and one queued after it", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .spawn 2 (.queued 0) [.set 2], .set 9, .drop 2, .spawn 3 (.queued 0) [.set 3], .wait 3]),
  ("a task that's set free runs: its maker's end is seen", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 (.queued 0) [.set 8], .set 9, .until_ 8, .isOver 1]),
  ("the same of an urgent one", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 (.queued 8) [.set 8], .map 3 1 (.queued 0) [.set 7], .set 9, .until_ 8, .isOver 1]),
  ("the same of a sync one, and one before it", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 .sync [.set 8], .map 3 1 (.queued 0) [.set 7], .set 9, .until_ 8, .isOver 1, .until_ 7]),
  ("one that's set free runs: its maker's end is seen, task", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 (.queued 0) [.set 8], .set 9, .begun 2, .isOver 1]),
  ("one that's set free runs: its maker's end is seen, urgent", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 (.queued 8) [.set 8], .set 9, .begun 2, .isOver 1]),
  ("one that's set free runs: its maker's end is seen, sync", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 .sync [.set 8], .set 9, .begun 2, .isOver 1]),
  ("one that's set free runs: its maker's end is seen, both kinds", fun n => andThen (busy n) [.spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 8) [.set 8], .map 3 1 (.queued 0) [.set 7], .set 9, .begun 2, .isOver 1]),
  ("the next one's over, and the one before it isn't", fun n => if n ≠ 1 then [] else [.spawn 0 (.queued 0) [.set 2], .spawn 1 (.queued 0) [], .sees 1, .isOver 0]),
  ("queued before an end, and runs after what that sets free", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .map 2 1 (.queued 0) [.set 8], .set 9, .spawn 3 (.queued 0) [.set 7], .notOver 1, .set 5, .until_ 7, .until_ 8]),
  ("two in a row, the first one waits for the second", fun n => if n < 2 then [] else andThen (busy (n - 1)) [.spawn 1 (.queued 0) [.until_ 8], .spawn 2 (.queued 0) [.set 8], .wait 1]),
  ("a killed one's worker, and one more", fun n => if n < 2 then [] else andThen (busy (n - 1)) [.spawn 1 (.queued 0) [.set 1], .drop 1, .spawn 2 (.queued 0) [.until_ 8], .spawn 3 (.queued 0) [.set 8], .wait 2]),
  ("asked while one before it is killed", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .spawn 2 (.queued 0) [.set 2], .spawn 3 (.queued 0) [.until_ 7], .set 9, .spawn 4 .dedicated [.drop 2], .begun 3, .set 6, .set 7]),
  ("killed while its maker is at its end", fun n => andThen (busy n) [.spawn 0 (.queued 0) [.set 2, .set 3], .spawn 1 (.queued 0) [], .map 2 0 (.queued 0) [.set 6], .drop 2, .sees 1]),
  ("killed while others queue", fun n => andThen (busy n) [.spawn 0 (.queued 8) [.spawn 0 (.queued 0) [], .drop 0], .set 4, .spawn 1 (.queued 0) [.set 6], .drop 1]),
  ("an urgent one killed before its maker has put it into the list", fun n => andThen (busy n) [.spawn 0 (.queued 0) [.set 2], .map 1 0 .dedicated [.sees 0], .spawn 4 (.queued 0) [.map 4 1 (.queued 8) [.set 7], .drop 4]]),
  ("the same, and somebody waits for it to run", fun n => andThen (busy n) [.spawn 1 .dedicated [.set 2], .spawn 4 (.queued 0) [.map 4 1 (.queued 8) [.set 7], .drop 4], .until_ 7]),
  ("queued beside one who wants to kill a task that's been claimed", fun n => if n < 2 then [] else andThen (busy (n - 1)) [.spawn 1 (.queued 0) [.until_ 8], .spawn 4 .dedicated [.drop 1], .spawn 2 (.queued 0) [.set 8], .until_ 8]),
  ("the same, and an idle worker is there", fun n => if n < 2 then [] else andThen (busy (n - 1)) [.spawn 5 (.queued 0) [], .wait 5, .spawn 1 (.queued 0) [.until_ 8], .spawn 4 .dedicated [.drop 1], .spawn 2 (.queued 0) [.set 8], .until_ 8]),
  ("an urgent one beside one who wants to kill", fun n => if n < 2 then [] else andThen (busy (n - 1)) [.spawn 1 (.queued 0) [.until_ 8], .spawn 4 .dedicated [.drop 1], .spawn 2 (.queued 8) [.set 8], .until_ 8]),
  ("a killed one that would have stayed", fun n => if n < 2 then [] else andThen (busy (n - 1)) [.spawn 5 (.queued 0) [], .wait 5, .spawn 1 (.queued 0) [.forever], .spawn 4 .dedicated [.drop 1], .spawn 2 (.queued 0) [.set 2, .until_ 3], .spawn 3 (.queued 0) [.until_ 2, .set 3], .until_ 3]),
  ("waits beside one who wants to kill", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .spawn 2 (.queued 0) [.set 2], .spawn 3 (.queued 0) [.set 8], .spawn 6 .dedicated [.drop 2], .spawn 7 .dedicated [.wait 1], .set 9, .until_ 8]),
  ("a worker waits beside one who kills", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.spawn 2 (.queued 0) [.set 2], .spawn 3 (.queued 0) [.set 8], .spawn 6 .dedicated [.drop 2], .wait 3, .set 4], .until_ 4]),
  ("both kinds, and one queued behind them", fun n => andThen (busy n) [.spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 0) [.set 8], .map 3 1 (.queued 8) [.set 7], .set 9, .spawn 5 (.queued 0) [.set 5], .until_ 8, .until_ 5]),
  ("both kinds twice", fun n => andThen (busy n) [.spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 0) [.set 8], .map 3 1 (.queued 8) [.set 7], .spawn 4 .dedicated [.until_ 9], .map 5 4 (.queued 0) [.set 5], .map 6 4 (.queued 8) [.set 6], .set 9, .until_ 8, .until_ 5]),
  ("both kinds beside a killer", fun n => andThen (busy n) [.spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 0) [.set 8], .map 3 1 (.queued 8) [.set 7], .spawn 5 (.queued 0) [.set 5], .spawn 4 .dedicated [.drop 5], .set 9, .until_ 8]),
  ("an ordinary one and then an urgent one, queued while an end is under way", fun n => andThen (busy n) [.spawn 0 (.queued 0) [.spawn 0 (.queued 0) [], .map 1 0 (.queued 0) [.set 4]], .notOver 0,
    .spawn 1 (.queued 0) [.until_ 3], .map 2 0 (.queued 8) [.set 8], .until_ 8, .until_ 4]),
  ("the same, shorter", fun n => andThen (busy n) [.spawn 0 (.queued 0) [], .map 1 0 (.queued 0) [.set 4], .spawn 2 (.queued 0) [.until_ 3], .spawn 3 (.queued 8) [.set 8], .until_ 8, .until_ 4]),
  ("an end that has drawn a place, and an urgent one of somebody who ends meanwhile", fun n => andThen (busy n) [.set 1, .spawn 0 (.queued 0) [], .map 1 0 (.queued 0) [.map 1 0 .dedicated [.spawn 3 (.queued 8) [.spawn 4 (.queued 8) [.set 9]]], .wait 1],
    .spawn 2 (.queued 8) [.map 2 1 (.queued 0) [.set 13]], .until_ 9, .until_ 13]),
  ("two ends and one who queues", fun n => andThen (busy n) [.spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 0) [.set 2], .spawn 3 (.queued 0) [], .map 4 3 (.queued 0) [.set 4], .set 9, .spawn 5 (.queued 0) [.set 5], .until_ 2, .until_ 4, .until_ 5]),
  ("a worker's end beside one who queues, with none to run", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.set 1], .spawn 2 (.queued 0) [.set 2], .wait 2]),
  ("ends while others come back from waiting", fun n => andThen (busy n) [.spawn 1 .dedicated [.until_ 9], .spawn 2 (.queued 0) [.wait 1, .set 2], .spawn 3 (.queued 0) [.wait 1, .set 3], .set 9, .spawn 4 (.queued 0) [.set 4], .until_ 2, .until_ 3, .until_ 4]),
  -- one that's killed while its maker draws new places, and somebody who asks for one behind it
  ("killed while its maker draws new places, and one behind it is killed", fun n => andThen (busy n) [.spawn 0 (.queued 0) [.forever], .spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 0) [.set 2], .spawn 3 .dedicated [.drop 2], .set 9,
    .spawn 4 (.queued 0) [.set 4], .drop 4]),
  ("the same, and one behind it is asked for", fun n => andThen (busy n) [.spawn 0 (.queued 0) [.forever], .spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 0) [.set 2], .spawn 3 .dedicated [.drop 2], .set 9,
    .spawn 4 (.queued 0) [.set 4], .notBegun 4]),
  ("the same, and one behind it runs in the end", fun n => andThen (busy n) [.spawn 0 (.queued 0) [.until_ 8], .spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 0) [.set 2], .spawn 3 .dedicated [.drop 2], .set 9,
    .spawn 4 (.queued 0) [.set 4], .set 8, .until_ 4]),
  ("two set free, one of them killed while new places are drawn, and one behind them killed", fun n => if n = 3 then [] else andThen (busy n) [.spawn 0 (.queued 0) [.forever], .spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 0) [.set 2], .map 5 1 (.queued 0) [.set 5],
    .spawn 3 .dedicated [.drop 2], .set 9, .spawn 4 (.queued 0) [.set 4], .drop 4]),
  ("killed while its maker draws new places beside another end's", fun n => if n = 3 then [] else andThen (busy n) [.spawn 0 (.queued 0) [.until_ 8], .spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 0) [.set 2], .spawn 6 .dedicated [.until_ 9], .map 5 6 (.queued 0) [.set 5],
    .spawn 3 .dedicated [.drop 2], .set 9, .set 8, .until_ 5]),
  ("a worker's end sets it free, and it's killed while new places are drawn", fun n => andThen (busy n) [.spawn 1 (.queued 0) [], .map 2 1 (.queued 0) [.set 2], .spawn 3 .dedicated [.drop 2], .spawn 4 (.queued 0) [.set 4], .until_ 4]),
  ("an end gives up a place that somebody has drawn", fun n => andThen (busy n) [.spawn 1 .dedicated [], .map 2 1 (.queued 0) [.set 2], .spawn 4 (.queued 0) [.set 4], .drop 4, .until_ 2]),
  ("the same, and one more is queued", fun n => andThen (busy n) [.spawn 1 .dedicated [], .map 2 1 (.queued 0) [.set 2], .spawn 4 (.queued 0) [.set 4], .drop 4, .spawn 5 (.queued 0) [.set 5], .until_ 2, .until_ 5]),
  ("two ends give up places that somebody has drawn", fun n => if n = 3 then [] else andThen (busy n) [.spawn 1 .dedicated [], .map 2 1 (.queued 0) [.set 2], .spawn 3 .dedicated [], .map 5 3 (.queued 0) [.set 5], .spawn 4 (.queued 0) [.set 4], .drop 4, .until_ 2, .until_ 5]),
  -- one worker is idle, more may be made; somebody sets two free at once, and that makes no worker, while another one queues
  ("two set free at once beside an end, with one idle worker", fun _ => [.spawn 0 (.queued 0) [], .wait 0, .spawn 1 .dedicated [.until_ 9], .map 2 1 (.queued 0) [.set 2, .forever], .spawn 3 .dedicated [.until_ 9], .map 4 3 (.queued 0) [.set 4, .forever],
    .map 5 3 (.queued 0) [.set 5, .forever], .set 9, .forever]),
  ("two set free at once beside one who queues, with one idle worker", fun _ => [.spawn 0 (.queued 0) [], .wait 0, .spawn 3 .dedicated [.until_ 9], .map 4 3 (.queued 0) [.set 4, .forever],
    .map 5 3 (.queued 0) [.set 5, .forever], .set 9, .spawn 2 (.queued 0) [.set 2, .forever], .forever]),
  ("one set free beside two at once, seen from outside", fun _ => [.spawn 0 (.queued 0) [], .wait 0, .spawn 1 .dedicated [.until_ 9], .map 4 1 (.queued 0) [.set 4, .forever], .map 5 1 (.queued 0) [.set 5, .forever], .set 9, .spawn 2 (.queued 0) [.set 2, .forever],
    .spawn 3 (.queued 0) [.set 3, .forever], .forever]),
  ("three at once beside one, with one idle worker", fun _ => [.spawn 0 (.queued 0) [], .wait 0, .spawn 3 .dedicated [.until_ 9], .map 4 3 (.queued 0) [.set 4, .forever], .map 5 3 (.queued 0) [.set 5, .forever], .map 6 3 (.queued 0) [.set 6, .forever],
    .set 9, .spawn 2 (.queued 0) [.set 2, .forever], .forever]),
  ("two at once, alone, with one idle worker", fun _ => [.spawn 0 (.queued 0) [], .wait 0, .spawn 3 .dedicated [.until_ 9], .map 4 3 (.queued 0) [.set 4, .forever], .map 5 3 (.queued 0) [.set 5, .forever], .set 9, .forever]),
  ("two at once, and then one more", fun _ => [.spawn 0 (.queued 0) [], .wait 0, .spawn 3 .dedicated [.until_ 9], .map 4 3 (.queued 0) [.set 4, .forever], .map 5 3 (.queued 0) [.set 5, .forever], .set 9, .sees 3, .spawn 2 (.queued 0) [.set 2, .forever], .forever]),
  -- more may begin than are idle: one that's queued by itself has the idle worker, and two at once have one made for each of them after that
  ("one takes the idle worker, and then two at once", fun n => if n ≠ 3 then [] else [.spawn 0 (.queued 0) [], .wait 0, .spawn 1 (.queued 0) [.set 1, .forever], .spawn 3 .dedicated [], .map 4 3 (.queued 0) [.set 4, .forever], .map 5 3 (.queued 0) [.set 5, .forever], .until_ 1, .until_ 4, .until_ 5]),
  -- an end sets one free where none is idle, and Lean's runtime makes a worker for that one: so once both tasks have ended two are idle, and both of two that come at once begin
  ("an end sets one free, and later there are two at once", fun n => if n = 1 then [] else [.promise 3, .map 4 3 (.queued 0) [.set 4, .forever], .map 5 3 (.queued 0) [.set 5, .forever], .spawn 0 (.queued 0) [.until_ 9], .map 1 0 (.queued 0) [], .set 9, .wait 1, .resolve 3, .until_ 4, .until_ 5]),
  ("one beside an end that sets one free, and one that ends", fun n => if n = 1 then [] else [.spawn 0 (.queued 0) [], .wait 0, .spawn 1 (.queued 0) [], .map 2 1 (.queued 0) [.set 2, .forever], .spawn 3 (.queued 0) [.set 3], .spawn 4 (.queued 0) [.set 4, .forever], .until_ 2, .until_ 3, .until_ 4]),
  -- two tasks wait, and stay after that until 4 has run; two others run in their places and end, and the second one sets 4 free
  ("places go back to those who waited, beside two ends", fun n => if n ≠ 2 then [] else [.promise 20, .promise 21, .spawn 0 (.queued 0) [.wait 20, .until_ 7], .spawn 1 (.queued 0) [.wait 21, .until_ 7],
    .spawn 2 (.queued 0) [.until_ 9], .spawn 3 (.queued 0) [.until_ 9], .map 4 3 (.queued 0) [.set 7], .set 9, .wait 3, .resolve 20, .resolve 21, .until_ 7]),
  -- one task has waited, both have ended: more than one worker is idle, and two urgent ones come at once
  ("two urgent ones at once, after one that has waited and another one have ended", fun n => if n ≠ 2 then [] else [.promise 20, .spawn 0 (.queued 0) [.wait 20], .spawn 1 (.queued 0) [.until_ 9], .spawn 3 .dedicated [.until_ 8],
    .map 4 3 (.queued 8) [.set 4, .forever], .map 5 3 (.queued 8) [.set 5, .forever], .resolve 20, .wait 0, .set 9, .wait 1, .set 8, .until_ 4, .until_ 5]),
  ("two workers end beside each other, and one that's queued is killed", fun n => if n = 1 then [] else (List.range (n - 2)).map (fun i => .spawn (100 + i) (.queued 0) [.forever]) ++ [.spawn 0 (.queued 0) [.until_ 9], .spawn 1 (.queued 0) [.until_ 9], .spawn 2 (.queued 0) [.set 2],
    .spawn 3 (.queued 0) [.set 3], .spawn 4 (.queued 0) [.set 4], .spawn 5 .dedicated [.drop 3], .set 9, .until_ 2, .until_ 4]),
  ("two kill beside each other", fun n => andThen (busy n) [.spawn 1 (.queued 0) [.until_ 9], .spawn 2 (.queued 0) [.set 2], .spawn 3 (.queued 0) [.set 3], .spawn 5 (.queued 0) [.set 5], .set 9, .spawn 4 .dedicated [.drop 2], .drop 3, .wait 5])]

def programs (from_ count len : Nat) (ns : List Nat) (two : Bool) : List (String × Nat × List Op) :=
  (if from_ = 0 then ((byHand.flatMap fun (name, p) => (if name.endsWith "idle worker" || name.startsWith "two at once" || name.startsWith "one set free beside two" then [1, 2, 3, 4] else [1, 2, 3]).map fun n => (name, n, p n)) ++ all.flatMap fun (name, p) => [1, 2].map fun n => (name, n, p n)) ++ [1, 2, 3].map fun k => (s!"all at once, {k} made", 3, allAtOnce 3 k) else []) ++
  (List.range count).flatMap fun i => ns.map fun n => (s!"chance {from_ + i}", n, if two then chance2 (from_ + i) len else chance (from_ + i) len)

partial def drops : List Op → Bool := fun l => l.any fun
  | .drop _ => true
  | .spawn _ _ c => drops c
  | .map _ _ _ c => drops c
  | _ => false

def forms : List (String × Form) := [
  ("as it is", {}),
  ("with 2 slots", { slots := 2 }),
  ("control: closed only where all places are taken, and an end takes one off that isn't there, and puts it back", { takesFirst := true }),
  ("control: whoever opens the word doesn't work out how many are idle", { keepsIdle := true }),
  ("control: closed also where fewer are idle than may begin", { closesShort := true }),
  ("control: an addition to an open word counts", { countsVoid := true }),
  ("control: whoever takes the lock leaves the word closed", { staysClosed := true }),
  ("control: a worker is made for each that waits", { makesAll := true }),
  ("control: the slots before the value", { slotsFirst := true }),
  ("control: a task isn't over until its value is there, for whoever looks", { notOverEarly := true }),
  ("control: a task's state: the word is read before it's asked whether any is gone", { wordFirst := true }),
  ("control: whoever draws asks whether anything is gone before that", { asksFirst := true }),
  ("control: what's claimed is drawn by the thread that comes for it", { drawsLate := true }),
  ("control: the other word is closed though something is queued", { freeBesideQueued := true }),
  ("control: one that's queued by itself takes no idle worker", { beginsKeepsIdle := true }),
  ("control: an end that sets one free where none is idle counts no worker", { endsKeepsIdle := true })]

def main (args : List String) : IO UInt32 := do
  let arg (i d : Nat) := (args[i]?.bind String.toNat?).getD d
  let (from_, count, len, most) := (arg 0 0, arg 1 100, arg 2 4, arg 3 200000)
  let only := args[4]?
  let ps := (if args.contains "bursts" then (List.range count).flatMap fun i => [2, 3, 4].map fun n => (s!"burst {from_ + i}", n, bursts (from_ + i))
    else if args.contains "backs" then (List.range count).flatMap fun i => [1, 2].map fun n => (s!"back {from_ + i}", n, backs (from_ + i) n)
    else programs from_ count len (if args[5]? == some "one" then [1] else [1, 2, 3]) true).filter fun (_, _, p) => !exits p && fair p
  let t ← IO.monoMsNow
  let off := each ps fun n p => (Small.ends (·.mem) key over officialNexts (official n p) 120000).bind fun e => (Small.stays (·.mem) key over officialNexts (official n p) 120000).map fun l => (e, l)
  IO.println s!"{ps.length} programs, {(ps.filter fun (_, _, p) => drops p).length} of them with a drop; official Lean's: {(off.filterMap (·.2.2.2.map (·.1.1))).sum} states, {(off.filter (·.2.2.2.isNone)).length} too large, {(off.filter fun x => x.2.2.2.any (·.1.2.1 != 0)).length} can hang ({(← IO.monoMsNow) - t} ms)"
  let mut code := 0
  for (name, f) in forms do
    if let some o := only then if o != "" && (name.splitOn o).length < 2 then continue
    let t ← IO.monoMsNow
    let rs := each ps fun n p => Ring.ends f (start f n p) most
    let judged := (rs.zip off).filterMap fun ((pn, n, p, r), _, _, _, o) => match r, o with
      | some r, some ((_, bad', last'), stays') =>
        some (pn, n, p, r.all, if r.bad then some "wrong" else if r.leaves then some "loses a slot" else if bad' = 0 && r.hang ≠ 0 then some s!"hangs ({r.hang} of {r.all})" else if r.needs ≠ 0 then some s!"needs a thread that's yet to come ({r.needs} of {r.all})"
          else if let some m := r.stays.find? (!stays'.contains ·) then some s!"hangs with {m}, official Lean with {stays'.take 6}"
          else (r.memories.find? (!last'.contains ·)).map fun m => s!"ends with {m}, official Lean with {last'.take 6}")
      | _, _ => none
    let bad := judged.filter (·.2.2.2.2.isSome)
    if args.contains "names" then for (pn, n, _, _, w) in bad do IO.println s!"    {pn}, {n}: {w.getD ""}"
    IO.println s!"{name}: {(judged.map (·.2.2.2.1)).sum} states, {rs.length - judged.length} not judged; WRONG {bad.length} ({(bad.filter fun x => x.2.2.2.2.any (·.startsWith "hangs")).length} hang) ({(← IO.monoMsNow) - t} ms)"
    let size (p : List Op) := (repr p).pretty.length
    if let some (pn, n, p, _, some w) := (bad.mergeSort fun a b => size a.2.2.1 ≤ size b.2.2.1).head? then IO.println s!"    {pn}, {n} workers: {w}\n      {(repr p).pretty (width := 400)}"
    let isControl := name.startsWith "control"
    if !isControl && !bad.isEmpty || isControl && from_ = 0 && bad.isEmpty then code := 1
  return code
