import LoopReading
import InlineReading
import TakeReading
import UnmadeReading
open Own

/-- What was compared of the comparison of two codes: how many answers, how many were yes, how many slean was right to refuse although
this check says yes (the kind of damage is one it says it can't see, or slean counts the steps of all ways together, or the code reads a number
back that it hasn't boxed itself), how many both refuse and slean a step earlier (it compares more of two instructions, and their types), and
how many differ, in the answer or in the reason. -/
structure Changes where
  asked : Nat := 0
  yes : Nat := 0
  beyond : Nat := 0
  earlier : Nat := 0
  differ : Nat := 0

/-- Compares slean's answer `l` (`<what was done to the function>: <answer>`) with this check's; `anothers`: whether one of the codes
`readsAnothers`. -/
def Changes.compare (t : Changes) (name l mine : String) (anothers : Bool) : IO Changes := do
  let (what, own) := match l.splitOn ": " with
    | w :: rest => (w, ": ".intercalate rest)
    | [] => ("", "")
  let t := { t with asked := t.asked + 1, yes := t.yes + if mine == "yes" then 1 else 0 }
  if own == mine then return t
  if own.startsWith "no" && mine == "yes" && (what.endsWith "(beyond the proof)" || own == "no too long" || anothers) then
    return { t with beyond := t.beyond + 1 }
  if own.startsWith "no" && mine.startsWith "no" && (what.endsWith "another type" || what.endsWith "(beyond the proof)" ||
      own == "no different instructions" || own == "no counted without asking what it is" || own.startsWith "no a case takes" || own == "no too long" || anothers) then
    return { t with earlier := t.earlier + 1 }
  if t.differ < 8 then IO.println s!"DIFFERENT {name}, {what}: slean {own}, Lean {mine}"
  return { t with differ := t.differ + 1 }

/-- What was compared of a check that says yes or no: how many answers, how many were yes, how many slean refuses that this check has to
accept (they differ in what this one doesn't read) or may accept, and how many differ. -/
structure Answers where
  asked : Nat := 0
  yes : Nat := 0
  beyond : Nat := 0
  differ : Nat := 0

/-- Compares slean's answer `l` (`<what was done to the copy>: <answer>`) with this check's. `may`: whether this one may accept what slean refuses so. -/
def Answers.compare (t : Answers) (check name l mine : String) (may : String → String → Bool) : IO Answers := do
  let (what, own) := match l.splitOn ": " with
    | w :: rest => (w, ": ".intercalate rest)
    | [] => ("", "")
  let t := { t with asked := t.asked + 1, yes := t.yes + if own == "yes" then 1 else 0 }
  if own.startsWith "no" then
    if own.endsWith "(beyond the proof)" then
      if mine == "yes" then return { t with beyond := t.beyond + 1 }
    else if mine.startsWith "no" then return t
    else if mine == "yes" && may what own then return { t with beyond := t.beyond + 1 }
  else if mine == "yes" then return t
  if t.differ < 8 then IO.println s!"DIFFERENT {check}, {name}, {what}: slean {own}, Lean {mine}"
  return { t with differ := t.differ + 1 }

/-- Of inlining: a number bound twice, a join point declared at another place. -/
def mayInline (what own : String) : Bool := own.endsWith "is bound twice" || what.endsWith "after the join point that follows it"

/-- Of fields taken out: what slean's first check refuses, which reads more, and types, which this one doesn't read. -/
def mayTake (what own : String) : Bool :=
  own.startsWith "no by the first check: " || (own == "no other code than before" && (what.endsWith "another type" || what.endsWith "(beyond the proof)"))

/-- Of closures that aren't made: types, which this check doesn't read. -/
def mayUnmake (what own : String) : Bool := what.endsWith "another type" || what.endsWith "(beyond the proof)" || own.endsWith "isn't called like a closure"

/-- Reads functions, each followed by what slean's first check says of it, and by what its second says beside the
function before (`was`) and the cells said to wait at join points (`waits`); compares that with what these say. The same of what its
comparison of two codes says of a function (`new`) beside the one before. Of a function
that slean refuses for a promise put in on purpose, the states come next that hold without it (`with`): this check has to
refuse it with them. -/
def main (as : List String) : IO UInt32 := do
  let mut n := 0; let mut yes := 0; let mut no := 0; let mut skip := 0; let mut diff := 0
  let mut sames := 0; let mut same1 := 0; let mut both := 0; let mut diff2 := 0
  let mut refused := 0; let mut otherwise := 0; let mut said := ""; let mut seconds := 0; let mut withSeconds := 0
  let mut changes : Changes := {}; let mut shapes : Option (List String) := none; let mut gr : Granted := {}
  let mut meets : List String := []; let mut now : Option IrOwnership.Fn := none
  let mut inlines : Answers := {}; let mut takes : Answers := {}; let mut unmakes : Answers := {}; let mut copy : Option IrOwnership.Fn := none; let mut callees : List IrOwnership.Fn := []; let mut told := ""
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
      else if l.startsWith "shapes" then shapes := some ((l.splitOn " ").drop 1)
      else if l == "change" then shapes := none
      else if l.startsWith "alone" then gr := { gr with cs := (l.splitOn " ").drop 1 }
      else if l.startsWith "unseeing" then gr := { gr with blind := (l.splitOn " ").drop 1 }
      else if l.startsWith "new " then
        match IrOwnership.pFn.run ((l.drop 4).toString.splitOn " ") with
        | .ok (g, _) => now := some g
        | .error e => IO.println s!"unreadable: {e}"; return 1
      else if l.startsWith "meets " then meets := (l.splitOn " ").drop 1
      else if l.startsWith "says " then
        let some old := was | IO.println "nothing before"; return 1
        let some new := now | IO.println "nothing after"; return 1
        let anothers := readsAnothers old || readsAnothers new
        changes ← changes.compare old.name (l.drop 5).toString (changeVerdict old new shapes meets gr) anothers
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
      else if l.startsWith "before " || l.startsWith "callee " then
        let own := (((← h.getLine).dropEndWhile (· == '\n')).drop 4).toString
        match IrOwnership.pFn.run ((l.drop 7).toString.splitOn " ") with
        | .ok (g, _) =>
          if l.startsWith "before " then was := some g; callees := [] else callees := g :: callees
          -- (what the theorem asks of the program before: the first check says yes to it)
          n := n + 1
          let v := verdict g own
          if v == "yes" then yes := yes + 1 else if v == "no" then no := no + 1 else skip := skip + 1
          if own.startsWith "yes" && v != "yes" then
            diff := diff + 1
            if diff ≤ 8 then IO.println s!"DIFFERENT {g.name}\n  slean: {own.take 400}\n  Lean:  {v.take 400}"
        | .error e => IO.println s!"unreadable: {e}"; return 1
      else if l.startsWith "after " then
        match IrOwnership.pFn.run ((l.drop 6).toString.splitOn " ") with
        | .ok (g, _) => copy := some g
        | .error e => IO.println s!"unreadable: {e}"; return 1
      else if l.startsWith "cert " then told := (l.drop 5).toString
      else if l.startsWith "inline " then
        let some old := was | IO.println "nothing before"; return 1
        let some new := copy | IO.println "nothing after"; return 1
        -- (refused undamaged, it has no certificate)
        if told != "none" then inlines ← inlines.compare "inlining check" old.name (l.drop 7).toString (Inlining.verdict old new callees told) mayInline
      else if l.startsWith "took " then told := (l.drop 5).toString
      else if l.startsWith "take " then
        let some old := was | IO.println "nothing before"; return 1
        let some new := copy | IO.println "nothing after"; return 1
        takes ← takes.compare "check of fields taken out" old.name (l.drop 5).toString (Taking.verdict old new told) mayTake
      else if l.startsWith "unmade " then told := (l.drop 7).toString
      else if l.startsWith "unmake " then
        let some old := was | IO.println "nothing before"; return 1
        let some new := copy | IO.println "nothing after"; return 1
        unmakes ← unmakes.compare "check of closures that aren't made" old.name (l.drop 7).toString (Unmaking.verdict old new told) mayUnmake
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
          if v == "yes" && !g.once.isEmpty then seconds := seconds + g.once.length; withSeconds := withSeconds + 1
          if own.startsWith "yes" && v != "yes" then
            diff := diff + 1
            if diff ≤ 8 then IO.println s!"DIFFERENT {g.name}\n  slean: {own.take 400}\n  Lean:  {v.take 400}"
  IO.println s!"{n} functions: {yes} yes, {no} no, {skip} not in the proof; {diff} differ"
  if seconds > 0 then IO.println s!"second forms: {seconds} calls in {withSeconds} functions"
  if refused > 0 then IO.println s!"promises: {refused} refused by both, {otherwise} with another reason"
  if sames > 0 then IO.println s!"second check: {sames} asked, {same1} yes, {both} with a yes of both; {diff2} differ"
  if changes.asked > 0 then
    IO.println s!"changed code: {changes.asked} asked, {changes.yes} yes, {changes.beyond} refused by slean alone, {changes.earlier} earlier; {changes.differ} differ"
  if inlines.asked > 0 then
    IO.println s!"inlining check: {inlines.asked} asked, {inlines.yes} yes, {inlines.beyond} refused by slean alone; {inlines.differ} differ"
  if takes.asked > 0 then
    IO.println s!"fields taken out: {takes.asked} asked, {takes.yes} yes, {takes.beyond} refused by slean alone; {takes.differ} differ"
  if unmakes.asked > 0 then
    IO.println s!"closures not made: {unmakes.asked} asked, {unmakes.yes} yes, {unmakes.beyond} refused by slean alone; {unmakes.differ} differ"
  return if diff == 0 && diff2 == 0 && changes.differ == 0 && inlines.differ == 0 && takes.differ == 0 && unmakes.differ == 0 && (yes > 0 || changes.yes > 0 || inlines.yes > 0) then 0 else 1
