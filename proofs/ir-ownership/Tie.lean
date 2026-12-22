import Reading
open Own

/-- Reads functions, each followed by what slean's first check says of it, and by what its second says beside the
function before (`was`) and the cells said to wait at join points (`waits`); compares that with what these say. -/
def main (as : List String) : IO UInt32 := do
  let mut n := 0; let mut yes := 0; let mut no := 0; let mut skip := 0; let mut diff := 0
  let mut sames := 0; let mut same1 := 0; let mut both := 0; let mut diff2 := 0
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
          let v := verdict g
          last := some g; lastYes := v.startsWith "yes"
          if v.startsWith "yes" then yes := yes + 1 else if v.startsWith "no" then no := no + 1 else skip := skip + 1
          if own != "own " ++ v then
            diff := diff + 1
            if diff ≤ 8 then IO.println s!"DIFFERENT {g.name}\n  slean: {(own.drop 4).toString.take 400}\n  Lean:  {v.take 400}"
  IO.println s!"{n} functions: {yes} yes, {no} no, {skip} not in the proof; {diff} differ"
  if sames > 0 then IO.println s!"second check: {sames} asked, {same1} yes, {both} with a yes of both; {diff2} differ"
  return if diff == 0 && diff2 == 0 && yes > 0 then 0 else 1
