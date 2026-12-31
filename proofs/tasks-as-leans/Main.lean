import Search.Follows
import Search.Places
open Tasks Small

/-!
# All that can happen to small programs, with either manager

Nothing here is a proof. It's for whoever changes one of the two models: before the proofs are repaired it says within minutes which program goes wrong, and how. `lake build tasks`, then
`.lake/build/bin/tasks` with one of these. Each takes the programs of `Small.all`, or with `FROM COUNT LENGTH` as many by chance; it ends with 1 if something is wrong.

* `ends`: whether slean's manager can hang where official Lean's never does, or end with another memory. To see that the search finds such a thing the same is asked of slean's with one worker
  more than official Lean's: there it has to be so somewhere;
* `follows`: whether official Lean gets, by its own steps, from the state that slean's stands for to the one after each step of slean's;
* `places`: whether what the proofs take as so in every state is so;
* `way NAME WORKERS`, or `way NUMBER LENGTH WORKERS` for one by chance: a shortest way of slean's to a state that's wrong by `ends`.
-/

/-- With so many workers official Lean hangs in these, if it goes that way: a task waits for one that's queued after the last worker has left; somebody goes on only if a task has begun, and
it hasn't; or a worker is slow to begin, and the next one isn't made. -/
def mayHang : List (String × List Nat) := [("late, waits", [1, 2]), ("late, nested", [1, 2]), ("own, asked", [1, 2]), ("own, asked, two", [1, 2]), ("made, left empty", [2]),
  ("all at once, 2 made", [3])]

def programs : List String → List (String × Nat × List Op)
  | [from_, count, len] => (List.range count.toNat!).flatMap fun i => [1, 2, 3].map fun n => (s!"chance {from_.toNat! + i}", n, chance (from_.toNat! + i) len.toNat!)
  | _ => (all.flatMap fun (name, p) => [1, 2].map fun n => (name, n, p n)) ++ [1, 2, 3].map fun k => (s!"all at once, {k} made", 3, allAtOnce 3 k)

/-- `f` of each program, on 64 threads. -/
def each {α : Type} (ps : List (String × Nat × List Op)) (f : Nat → List Op → α) : List (String × Nat × α) :=
  ((List.range 64).map fun k => Task.spawn (prio := .dedicated) fun _ => (ps.zipIdx.filter (·.2 % 64 = k)).map fun ((name, n, p), _) => (name, n, f n p)).flatMap (·.get)

def officialEnds (n : Nat) (p : List Op) (most : Nat) := ends (·.mem) key over officialNexts (official n p) most
def sleanEnds (n : Nat) (p : List Op) (most : Nat) := ends (·.s.mem) keyRing overRing nexts (slean n p) most

/-- What slean's manager does and official Lean's can't: hang where that never does, or end with another memory. -/
def differs : Option (Nat × Nat × List Mem) → Option (Nat × Nat × List Mem) → Option String
  | some (_, bad, last), some (_, bad', last') =>
    if bad = 0 && bad' ≠ 0 then some s!"hangs ({bad'})" else (last'.find? (!last.contains ·)).map fun m => s!"ends with {m}"
  | _, _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  | "ends" :: by_ =>
    let found := each (programs by_) fun n p =>
      let o := officialEnds n p 300000
      (o.map (·.2.1 != 0), sleanEnds n p 1000000 |>.map (·.1), differs o (sleanEnds n p 1000000), differs o (sleanEnds (n + 1) p 20000))
    let big := found.filter fun (_, _, o, l, _) => o.isNone || l.isNone
    let bad := found.filterMap fun (name, n, _, _, d, _) => d.map fun d => s!"{name}, {n}: {d}"
    let control := found.filterMap fun (name, n, _, _, _, d) => d.map fun d => s!"{name}, {n}: {d}"
    let hangs := found.filter fun (name, n, o, _) => o.any (· != mayHang.any fun (w, ns) => w = name && ns.contains n)
    IO.println s!"{found.length} programs, {big.length} of them too big; slean's {(found.filterMap (·.2.2.2.1)).sum} states"
    IO.println s!"slean's does what official Lean's can't in {bad.length} {bad.take 5}"
    IO.println s!"with a worker more in {control.length} {control.take 2}"
    if by_.isEmpty then IO.println s!"official Lean hangs, or doesn't, against `mayHang` in {hangs.length} {hangs.map fun (name, n, _) => (name, n)}"
    return if !bad.isEmpty || control.isEmpty || by_.isEmpty && !hangs.isEmpty then 1 else 0
  | "follows" :: by_ =>
    let found := each (programs by_) fun n p => follows n p 3000
    let done := found.filterMap fun (name, n, r) => r.map (name, n, ·)
    let bad := done.filter fun (_, _, _, b, _) => b ≠ 0
    for (name, n, _, _, _, f) in bad.take 2 do
      if let some (x, y, z) := f then IO.println s!"{name}, {n}\n  {x}\n  {y}\n  {z}"
    IO.println s!"{found.length} programs, {found.length - done.length} of them too big: {(done.map (·.2.2.1)).sum} steps, {(done.map (·.2.2.2.1)).sum} not followed, in {bad.length} programs; {
      done.foldl (fun m (_, _, _, _, l, _) => max m l) 0} of official Lean's at most for one"
    return if bad.isEmpty then 0 else 1
  | "places" :: by_ =>
    let found := each (programs by_) fun n p => fines n p 3000
    let bad := found.flatMap fun (name, n, _, b) => b.map fun x => (x, s!"{name}, {n}")
    IO.println s!"{found.length} programs, {(found.map (·.2.2.1)).sum} states"
    for k in (bad.map (·.1)).eraseDups do
      let of_ := bad.filter (·.1 = k)
      IO.println s!"{k}: {of_.length}, {(of_.take 3).map (·.2)}"
    return if bad.isEmpty then 0 else 1
  | "way" :: which =>
    let program : Option (Nat × List Op) := match which with
      | [name, n] => ((programs []).find? fun x => x.1 = name && x.2.1 = n.toNat!).map (·.2)
      | [i, len, n] => some (n.toNat!, chance i.toNat! len.toNat!)
      | _ => none
    let some (n, p) := program | IO.println "no such program"; return 1
    let some (_, stuck, last) := officialEnds n p 300000 | IO.println "too big for official Lean's model"; return 1
    let some (states, before) := reach keyRing overRing nexts (slean n p) 1000000 | IO.println "too big for slean's model"; return 1
    let good := canEnd (states.map fun (r, _) => overRing r) before
    let some i := (List.range states.size).find? fun i => states[i]?.any (fun (r, _) => overRing r && !last.contains r.s.mem) || stuck = 0 && !good[i]! | IO.println "nothing is wrong"; return 0
    let mut (out, at_) := ([], some i)
    while let some j := at_ do
      let some (r, from_) := states[j]? | break
      let s := r.s
      let by_ := match from_.map (·.2) with
        | some (.thread i) => s!"thread {i}" | some .back => "back" | some (.gives i) => s!"{i} takes its place back" | none => "start"
      let threads := (List.range (s.nextTask + 1)).filterMap fun i => (s.threads i).map fun h => (i, h.frames.map fun
        | .runs t l => s!"runs {t}: {(l.ops.head?.map fun o => (repr o).pretty.take 60).getD "its end"}" | .hands r => s!"hands on {r}" | .looked t t1 _ => s!"{t} got {t1}"
        | .adds t t1 => s!"{t} waits for {t1} now" | .starts t => s!"{t} starts", if h.lends then "lends" else "", if h.told then "told" else "")
      out := s!"{by_}: memory {s.mem} queue {[8, 0].map s.queue} queued {r.c.queued} above {r.c.above} idle {r.c.idle} places {r.c.places}\n    {threads}" :: out
      at_ := from_.map (·.1)
    for l in out do IO.println l
    return 1
  | _ => IO.println "`ends`, `follows` or `places`, each with `FROM COUNT LENGTH` or without; `way NAME WORKERS`; `way NUMBER LENGTH WORKERS`"; return 1
