import LoopReading
open Own

/-- What was compared of the loops' check: how many answers, how many were yes, how many slean was right to refuse although
this check says yes (the kind of damage is one it says it can't see), how many both refuse and slean a step earlier (it compares
more of two instructions, and their types), and how many differ, in the answer or in the reason. -/
structure Loops where
  asked : Nat := 0
  yes : Nat := 0
  beyond : Nat := 0
  earlier : Nat := 0
  differ : Nat := 0

/-- Compares slean's answer `l` (`<what was done to the copy>: <answer>`) with this check's. -/
def Loops.compare (t : Loops) (l mine : String) : IO Loops := do
  let (what, own) := match l.splitOn ": " with
    | w :: rest => (w, ": ".intercalate rest)
    | [] => ("", "")
  let t := { t with asked := t.asked + 1, yes := t.yes + if mine == "yes" then 1 else 0 }
  if own == mine then return t
  if own.startsWith "no" && mine == "yes" && what.endsWith "(beyond the proof)" then return { t with beyond := t.beyond + 1 }
  if own.startsWith "no" && mine.startsWith "no" && (what.endsWith "another type" || what.endsWith "(beyond the proof)" ||
      own == "no different instructions" || own == "no counted without asking what it is") then return { t with earlier := t.earlier + 1 }
  if t.differ < 8 then IO.println s!"DIFFERENT loop check, {what}: slean {own}, Lean {mine}"
  return { t with differ := t.differ + 1 }

/-- Reads functions, each followed by what slean's first check says of it, and by what its second says beside the
function before (`was`) and the cells said to wait at join points (`waits`); compares that with what these say. Of a function
that slean refuses for a promise put in on purpose, the states come next that hold without it (`with`): this check has to
refuse it with them. -/
def main (as : List String) : IO UInt32 := do
  let mut n := 0; let mut yes := 0; let mut no := 0; let mut skip := 0; let mut diff := 0
  let mut sames := 0; let mut same1 := 0; let mut both := 0; let mut diff2 := 0
  let mut refused := 0; let mut otherwise := 0; let mut said := ""
  let mut loops : Loops := {}; let mut shapes : List String := []; let mut alone : List String := []; let mut copy : Option IrOwnership.Fn := none
  let mut was : Option IrOwnership.Fn := none; let mut J : List (Nat × List Nat) := []; let mut last : Option IrOwnership.Fn := none; let mut lastYes := false
  for f in as do
    let h ← IO.FS.Handle.mk f .read
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      let l := (l.dropEndWhile (· == '\n')).toString
      if l.startsWith "was " then
        match IrOwnership.pFn.run ((l.drop 4).toString.splitOn " ") with
        | .ok (g, _) => was := some g
        | .error e => IO.println s!"unreadable: {e}"; return 1
      else if l.startsWith "shapes" then shapes := (l.splitOn " ").drop 1
      else if l.startsWith "alone" then alone := (l.splitOn " ").drop 1
      else if l.startsWith "loop " then
        match IrOwnership.pFn.run ((l.drop 5).toString.splitOn " ") with
        | .ok (g, _) => copy := some g
        | .error e => IO.println s!"unreadable: {e}"; return 1
      else if l.startsWith "says " then
        let some old := was | IO.println "nothing before"; return 1
        let some new := copy | IO.println "no copy"; return 1
        loops ← loops.compare (l.drop 5).toString (loopVerdict old new shapes alone)
      else if l.startsWith "with " then
        let some g := last | IO.println "nothing before"; return 1
        match Dump.fn g, Cert.states.run ((l.drop 5).toString.splitOn " ") with
        | some fn, .ok (S, []) => match certified fn S with
          | .error e =>
            refused := refused + 1
            if "no " ++ e != said then otherwise := otherwise + 1
          | .ok () =>
            diff := diff + 1
            if diff ≤ 8 then IO.println s!"DIFFERENT {g.name}, promises put in: slean {said.take 400}, Lean yes"
        | _, _ => IO.println s!"unreadable states: {l.take 80}"; return 1
      else if l.startsWith "waits " then
        let ws := (l.splitOn " ").filterMap (·.toNat?)
        let mut out := []; let mut rest := ws.drop 1
        while !rest.isEmpty do
          let k := rest[1]!
          out := (rest[0]!, (rest.drop 2).take k) :: out
          rest := rest.drop (2 + k)
        J := out
      else if l.startsWith "same " then
        let some old := was | IO.println "nothing before"; return 1
        let some new := last | IO.println "nothing after"; return 1
        sames := sames + 1
        let m := second J old new
        if m then same1 := same1 + 1
        if m && lastYes then both := both + 1
        if l != (if m then "same yes" else "same no") then
          diff2 := diff2 + 1
          if diff2 ≤ 8 then IO.println s!"DIFFERENT second check: slean {l}, Lean {m}, waiting {J}"
      else
        let own := ((← h.getLine).dropEndWhile (· == '\n')).toString
        if !own.startsWith "own " then IO.println s!"no verdict of slean's: {l.take 80}"; return 1
        match IrOwnership.pFn.run (l.splitOn " ") with
        | .error e => IO.println s!"unreadable: {e}"; return 1
        | .ok (g, _) =>
          n := n + 1
          let own := (own.drop 4).toString
          said := own
          let v := verdict g own
          last := some g; lastYes := v == "yes"
          if v == "yes" then yes := yes + 1 else if v == "no" then no := no + 1 else skip := skip + 1
          if own.startsWith "yes" && v != "yes" then
            diff := diff + 1
            if diff ≤ 8 then IO.println s!"DIFFERENT {g.name}\n  slean: {own.take 400}\n  Lean:  {v.take 400}"
  IO.println s!"{n} functions: {yes} yes, {no} no, {skip} not in the proof; {diff} differ"
  if refused > 0 then IO.println s!"promises: {refused} refused by both, {otherwise} with another reason"
  if sames > 0 then IO.println s!"second check: {sames} asked, {same1} yes, {both} with a yes of both; {diff2} differ"
  if loops.asked > 0 then
    IO.println s!"loop check: {loops.asked} asked, {loops.yes} yes, {loops.beyond} refused by slean alone, {loops.earlier} earlier; {loops.differ} differ"
  return if diff == 0 && diff2 == 0 && loops.differ == 0 && (yes > 0 || loops.yes > 0) then 0 else 1
