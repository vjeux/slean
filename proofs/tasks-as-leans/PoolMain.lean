import Search.Small
import Search.Pool
open Tasks Small Pool

/-! Small programs with the workers' pool (`Search/Pool.lean`): whether anything is left lying, and whether anybody goes round and round. It ends with 1 if so as it is, or if one of the controls does nothing wrong.
`FROM COUNT MOST [FORM [state] [sizes]]`: with `FROM` = 0 those written by hand, and `COUNT` by chance, with at most `MOST` states each. For whoever changes the pool, `0 200 100000`: 16 minutes of processors, up to 4 GB; `0 1000 200000` takes
two hours of them. -/

/-- Programs by chance: each task is queued once, by `main`, by one before it, or at the end of one; and in between some wait for others, each in one of the three ways. -/
def someProg (i : Nat) : Prog := Id.run do
  let mut g : UInt64 := UInt64.ofNat (i * 2654435761 + 31337)
  let (n, g1) := rand g 4; g := g1
  let n := n + 2
  let (two, g1) := rand g 2; g := g1
  let (seats, g1) := rand g 3; g := g1
  let (m0, g1) := rand g 3; g := g1
  let (m1, g1) := rand g 3; g := g1
  let mut tasks : Array Pool.Task := .replicate n {}
  let mut main : List Pool.Op := []
  for t in List.range n do
    let (q, g1) := rand g (two + 1); g := g1
    tasks := tasks.modify t fun x => { x with queue := q }
    let (who, g1) := rand g (t + 1); g := g1
    let (how, g2) := rand g 3; g := g2
    if who = 0 then main := main ++ [.queue t]
    else if how = 0 then tasks := tasks.modify (who - 1) fun x => { x with frees := x.frees ++ [t] }
    else tasks := tasks.modify (who - 1) fun x => { x with ops := x.ops ++ [.queue t] }
  for t in List.range n do
    let (k, g1) := rand g 3; g := g1
    for _ in List.range k do
      let (what, g1) := rand g 8; g := g1
      let (u, g2) := rand g n; g := g2
      let (pos, g3) := rand g ((tasks[t]!).ops.length + 1); g := g3
      let op : Pool.Op := match what with
        | 0 | 1 => .until_ u
        | 2 | 3 => .wait u
        | 4 => .lends (if u % 2 = 0 then .place else .seat) u
        | 5 => .lends .nothing u
        | _ => .forever
      -- (it goes on for ever at its end alone)
      if u ≠ t then
        tasks := tasks.modify t fun x => if op == .forever then { x with ops := x.ops ++ [op] } else { x with ops := x.ops.take pos ++ [op] ++ x.ops.drop pos }
  -- some wait for a promise
  let (promises, g1) := rand g 3; g := g1
  for k in List.range promises do
    tasks := tasks.push {}
    let (t, g1) := rand g n; g := g1
    let (pos, g2) := rand g ((tasks[t]!).ops.length + 1); g := g2
    let (who, g3) := rand g (n + 1); g := g3
    tasks := tasks.modify t fun x => { x with ops := x.ops.take pos ++ [.wait (n + k)] ++ x.ops.drop pos }
    if who = 0 || who - 1 = t then main := main ++ [.resolve (n + k)] else
      let (pos, g1) := rand g ((tasks[who - 1]!).ops.length + 1); g := g1
      tasks := tasks.modify (who - 1) fun x => { x with ops := x.ops.take pos ++ [.resolve (n + k)] ++ x.ops.drop pos }
  -- all workers are told something, and the process ends
  let (what, g1) := rand g 6; g := g1
  if what < 2 then
    let (pos, g1) := rand g (main.length + 1); g := g1
    main := main.take pos ++ [.tells (what = 0)] ++ main.drop pos
  let (shuts, g1) := rand g 6; g := g1
  if shuts < 2 && two = 0 then main := main ++ [.shut (shuts = 0)]
  if shuts < 3 && two = 1 then
    let (pos, g1) := rand g (main.length + 1); g := g1
    main := main.take pos ++ [.leaves 1] ++ main.drop pos
  return { main, tasks, seats := seats + 1, most := if two = 0 then #[m0 + 1] else #[m0 + 1, m1 + 1] }

/-- What the pages name. -/
def byHand : List (String × Prog) := [
  ("a task queues another one and goes on for ever", { main := [.queue 0], tasks := #[{ ops := [.queue 1, .forever] }, {}] }),
  ("a chain, each of whose tasks waits until the next one runs", { main := [.queue 0], tasks := #[{ ops := [.queue 1, .until_ 1] }, { ops := [.queue 2, .until_ 2] }, { ops := [.queue 3, .until_ 3] }, {}] }),
  -- the last seat is taken by one that comes back from a wait, just before a worker is there for a claim; and another one has relied on that worker for what's in its pocket
  ("the last seat is taken while one is on its way", { main := [.queue 0, .queue 1, .queue 2], tasks := #[{ ops := [.queue 3, .forever] }, { queue := 1, ops := [.wait 2, .forever] }, { queue := 1 }, {}, {}], most := #[3, 3] }),
  -- what lay in a worker's pocket is put among the claims by the worker itself, whose task keeps its seat while slean's own code waits in it
  ("slean's own code waits for what its task has queued, and gives up no seat", { main := [.queue 0], tasks := #[{ ops := [.queue 1, .lends .nothing 1] }, {}] }),
  ("the same beside one that ends", { main := [.queue 2, .queue 0], tasks := #[{ ops := [.queue 1, .lends .nothing 1] }, {}, {}] }),
  ("the same, and it gives its seat up, but not its place", { main := [.queue 2, .queue 0], tasks := #[{ ops := [.queue 1, .lends .seat 1] }, {}, {}] }),
  ("the same, and it gives both up", { main := [.queue 2, .queue 0], tasks := #[{ ops := [.queue 1, .lends .place 1] }, {}, {}] }),
  -- one waits twice and comes back each time, so more run than there are seats; one that has ended its task has a claim in its pocket, and goes on with that; and somebody comes for the claim that began as the first one waited again, and has to have a seat for it
  ("a claim beside one that has come back twice, and one that goes on", { main := [.queue 0, .queue 1, .resolve 5], tasks := #[{ ops := [.wait 4, .queue 3, .wait 5, .forever] }, { ops := [.queue 2, .resolve 4] }, { ops := [.forever] }, {}, {}, {}] }),
  -- three have come back from waits, so more run than there are seats
  ("more run than there are seats", { main := [.queue 0, .queue 1], tasks := #[{ ops := [.wait 2, .queue 3, .until_ 3] }, { ops := [.queue 2, .until_ 3] }, {}, {}], seats := 2, most := #[2] }),
  -- one comes for the first of them, and by the time that it has it the other one lies in the pocket: both of these tasks go on for ever
  ("a task queues two, the first of which goes on for ever as it does itself", { main := [.queue 0], tasks := #[{ ops := [.queue 1, .queue 2, .forever] }, { ops := [.forever] }, {}], seats := 3, most := #[3] }),
  ("a worker is told something while another one relies on it", { main := [.queue 2, .queue 0, .tells false], tasks := #[{ ops := [.queue 1, .forever] }, {}, {}] }),
  ("a session ends, whose task has the only seat, and one of another session waits for that", { main := [.queue 0, .until_ 0, .queue 1, .leaves 1], tasks := #[{ queue := 1, ops := [.forever] }, {}], seats := 1, most := #[1, 1] }),
  ("a session ends while something of its lies in a pocket", { main := [.queue 0, .queue 2, .leaves 1], tasks := #[{ queue := 1, ops := [.queue 1, .forever] }, { queue := 1 }, {}], most := #[1, 2] }),
  -- the second one waits, and has no pocket then; it gets one again while somebody is on his way for what the first one has queued, and puts there what it queues
  ("one comes back from a wait while another one is asked for, and relies on that one", { main := [.queue 0, .resolve 3], tasks := #[{ ops := [.queue 1, .queue 2, .forever] }, { ops := [.wait 3, .queue 4, .forever] }, { ops := [.forever] }, {}, {}], seats := 4, most := #[4] }),
  -- one looks on beside the chain, for good; meanwhile the second one goes on after a wait, gets a pocket, and puts there what it lets begin, which relies on that one
  ("one comes back from a wait beside a chain without an end", { main := [.queue 0, .queue 1, .resolve 3], tasks := #[{ ops := [.chain] }, { ops := [.wait 3, .queue 2, .forever] }, {}, {}], seats := 4, most := #[4] }),
  ("an end sets two free", { main := [.queue 0], tasks := #[{ frees := [1, 2] }, { ops := [.until_ 2] }, { ops := [.until_ 1] }] }),
  ("two ends set two free each", { main := [.queue 0, .queue 1], tasks := #[{ frees := [2, 3] }, { frees := [4] }, { ops := [.until_ 3] }, { ops := [.until_ 2] }, {}], seats := 2, most := #[2] })]

/-- Some of these, and the process ends once all of them are queued. (With the others there would be too many states.) -/
def withAnEnd : List (String × Prog) := byHand.flatMap fun (name, p) => if p.most.size ≠ 1 || p.main.length > 2 || p.tasks.size > 3 then [] else
  [true, false].map fun b => (name ++ if b then "; the process ends, and what's queued begins" else "; the process ends", { p with main := p.main ++ [.shut b] })

def forms : List (String × Form) := [
  ("as it is", {}),
  ("the system refuses a thread now and then", { refuses := 2 }),
  ("control: who finds no seat beside a full pocket goes round and lets it be", { goesRound := true }),
  ("control: whoever gives up no seat asks nobody", { lendsInSilence := true }),
  ("control: who has come and runs a claim looks nowhere before that", { runsBlind := true }),
  ("control: who has come and lies down looks nowhere before that", { liesDownBlind := true }),
  ("control: who has come and was told something looks nowhere", { isToldBlind := true }),
  ("control: where a thread is refused, the pockets are emptied before that's said", { saysLate := true, refuses := 1 }),
  ("control: whoever puts something into its pocket asks nobody", { asksNobody := true }),
  ("control: whoever ends a session asks nobody who comes for its seats", { letsGoInSilence := true }),
  ("control: a worker that finds nothing as the process ends looks into no pocket before it leaves", { leavesPockets := true }),
  ("control: one that lies on the list and was told something meanwhile forgets the pocket", { forgetsIfTold := true }),
  ("control: who has come goes by how many pockets there were when it was asked for", { countsEarly := true }),
  ("control: who looks on goes by how many pockets there were when it began", { looksAtTheseOnly := true }),
  ("nobody asks for its turn where a claim waits for a seat", { neverAsks := true }),
  ("control: the same, and pockets are counted as claims", { neverAsks := true, countsPockets := true })]

/-- `g` of each program, as many at a time as there are processors. -/
def each {α : Type} (ps : List (String × Prog)) (g : String → Prog → α) : List (String × Prog × α) :=
  (ps.map fun (n, p) => (n, p, _root_.Task.spawn fun _ => g n p)).map fun (n, p, t) => (n, p, t.get)

def main (args : List String) : IO UInt32 := do
  let arg (i d : Nat) := (args[i]?.bind String.toNat?).getD d
  let (from_, count, most) := (arg 0 0, arg 1 100, arg 2 100000)
  let only := args[3]?
  let ps := (if from_ = 0 then byHand ++ withAnEnd else []) ++ (List.range count).map fun i => (s!"chance {from_ + i}", someProg (from_ + i))
  let size (p : Prog) := (repr p).pretty.length
  let mut code := 0
  for (name, f) in forms do
    if let some o := only then if (name.splitOn o).length < 2 then continue
    let t ← IO.monoMsNow
    let rs := each ps fun n p => Pool.search p f (if n.startsWith "chance" then most else max most 800000)
    if args.contains "sizes" then for (n, _, r) in rs do if !n.startsWith "chance" then IO.println s!"    {(r.map (·.all)).elim "too many" toString}: {n}"
    let judged : List (String × Prog × Pool.Found) := rs.filterMap fun (n, p, r) => r.map fun r => (n, p, r)
    let bad := judged.filter fun x => x.2.2.left.isSome || x.2.2.rounds.isSome
    IO.println s!"{name}: {rs.length} programs, {(judged.map (·.2.2.all)).sum} states, {rs.length - judged.length} not judged; WRONG {bad.length} ({(bad.filter (·.2.2.left.isSome)).length} leave something, {(bad.filter (·.2.2.rounds.isSome)).length} go round) ({(← IO.monoMsNow) - t} ms)"
    if let some (n, p, r) := (bad.mergeSort fun a b => size a.2.1 ≤ size b.2.1).head? then
      IO.println s!"    {n}: {(r.left.map (·.1)).getD "somebody goes round and round"}\n      {(repr p).pretty (width := 400)}"
      if args.contains "state" then IO.println s!"      {(repr (r.left.map (·.2))).pretty (width := 400)}\n      {(repr r.rounds).pretty (width := 400)}"
    let isControl := name.startsWith "control"
    if !isControl && !bad.isEmpty || isControl && from_ = 0 && bad.isEmpty then code := 1
    -- (one of those written by hand that has more states than are looked at says nothing)
    for (n, _, r) in rs do if name = "as it is" && r.isNone && !n.startsWith "chance" then
      IO.println s!"    not judged: {n}"
      code := 1
  return code
