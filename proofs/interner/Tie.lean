import Run
open Interner

/-! `tie TRACE`: what the interner of slean did, one call after another, done again by the model, which has to answer the same and to
leave the same in memory: each id's name, each slot of each table, `table` and `len`. The names are numbers here. -/

abbrev S := Sys Nat

/-- The same state, its functions as arrays: each write leaves one more function around the last. -/
def compact (s : S) : S :=
  let M := s.mem
  let cells := Array.ofFn (n := M.len + 1) fun i => M.cell i
  let ready := Array.ofFn (n := M.len + 1) fun i => M.ready i
  let k := M.cur + 1
  let tabs := Array.ofFn (n := k + 1) fun k => M.tab k
  let curT := Array.ofFn (n := k + 1) fun k => M.curT k
  let slots := Array.ofFn (n := k + 1) fun k => if (M.tab k).isSome then Array.ofFn (n := size k) fun p => M.slot k p else #[]
  let slotT := Array.ofFn (n := k + 1) fun k => if (M.tab k).isSome then Array.ofFn (n := size k) fun p => M.slotT k p else #[]
  { s with mem := { M with
      cell := fun i => (cells[i]?).join, ready := fun i => (ready[i]?).getD 0, tab := fun k => (tabs[k]?).join
      curT := fun k => (curT[k]?).getD 0, slot := fun k p => ((slots[k]?).bind (·[p]?)).getD 0
      slotT := fun k p => ((slotT[k]?).bind (·[p]?)).getD 0 } }

/-- Runs a call of thread `t` to its end. -/
partial def run (hash : Nat → UInt64) (s : S) (t : Nat) : S := match next hash s t with
  | none => s
  | some s' => let T := s'.thr t; run hash { s' with thr := upd s.thr t T } t

/-- Thread `t` calls `c` (`Step.call`), having learnt all that thread `u` knows (`Step.hear`). -/
def start (s : S) (u t : Nat) (c : Call Nat) : S :=
  let b := max (s.thr t).bound (s.thr u).bound
  let T : Thread Nat := { pc := .load c, bound := b, start := b }
  { s with thr := upd s.thr t T }

def nat! (w : String) : IO Nat := match w.toNat? with
  | some n => return n
  | none => throw (.userError s!"no number: {w}")

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: tie TRACE")
  let lines := (← IO.FS.readFile file).splitOn "\n"
  let mut hashes : Array UInt64 := #[]
  let mut s : S := {}
  let mut (calls, wrong, hits, misses, last) := (0, 0, 0, 0, 0)
  let mut (names, slots, compared) := (#[], 0, false)
  for l in lines do
    match (l.splitOn " ").filter (· != "") with
    | "hash" :: hs => for h in hs do hashes := hashes.push (← nat! h).toUInt64
    | ["at", k, len] =>
      compared := true
      let (k, len) := (← nat! k, ← nat! len)
      if k != s.mem.cur || len != s.mem.len || names.size != len || (List.range (k + 2)).any (fun j => (s.mem.tab j).isSome != (j ≤ k)) then
        wrong := wrong + 1
        IO.println s!"DIFFERENT: slean is at table {k} with {len} names, the model at {s.mem.cur} with {s.mem.len}"
      for (n, id) in names.toList.zip (List.range len) do
        if (s.mem.cell id).map (·.1) != some n then
          wrong := wrong + 1
          if wrong ≤ 8 then IO.println s!"DIFFERENT name of {id}: slean {n}, the model {repr ((s.mem.cell id).map (·.1))}"
    | [op, n, r] =>
      let hs := hashes
      let hash := fun n : Nat => hs.getD n 0
      let n ← nat! n
      let t := calls % 8
      -- (each call is another thread's than the one before)
      s := run hash (start s last t (if op == "intern" then .intern n false else .interned ⟨hash n, fun m => decide (m = n)⟩)) t
      -- the eight threads' states as they are, without what they were
      let ts := (Array.range 8).map s.thr
      s := { s with thr := fun u => ts.getD u {} }
      let mine := match s.log.head? with
        | some (.gave _ id _) => s!"{id}"
        | some (.found _ _ _ (some id)) => s!"{id}"
        | some (.found _ _ _ none) => "none"
        | none => "nothing"
      if op != "intern" then if mine == "none" then misses := misses + 1 else hits := hits + 1
      calls := calls + 1
      last := t
      if mine != r then
        wrong := wrong + 1
        if wrong ≤ 8 then IO.println s!"DIFFERENT call {calls}, {op} {n}: slean {r}, the model {mine}"
      if calls % 200 == 0 then s := compact s
    | "names" :: ns => for n in ns do names := names.push (← nat! n)
    | "table" :: k :: es =>
      s := compact s
      let k ← nat! k
      if (s.mem.tab k).isNone then wrong := wrong + 1; IO.println s!"DIFFERENT: the model has no table {k}"
      if es.length != size k then wrong := wrong + 1; IO.println s!"DIFFERENT: table {k} has {es.length} slots, {size k} in the model"
      for (e, p) in es.zip (List.range (size k)) do
        slots := slots + 1
        if (← nat! e).toUInt64 != s.mem.slot k p then
          wrong := wrong + 1
          if wrong ≤ 8 then IO.println s!"DIFFERENT slot {p} of table {k}: slean {e}, the model {s.mem.slot k p}"
    | [] => pure ()
    | w => throw (.userError s!"what is this? {w.take 3}")
  unless compared do throw (.userError "the memory was not compared")
  IO.println s!"{calls} calls ({hits} found and {misses} not found by `interned`), {names.size} names, {slots} slots compared; {wrong} differ"
  return if wrong == 0 then 0 else 1
