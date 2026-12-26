import Lcnf.Damage
import Lcnf.Checked
import Lcnf.Exists
import Lcnf.Held

open Lcnf Lcnf.Read

structure Tally where
  same : Nat := 0
  right : Nat := 0
  wrong : Array (String × String × String) := #[]
  /-- By what `simp` did: how many blocks, and how many of them compare. -/
  kinds : Std.HashMap String (Nat × Nat) := {}
  why : Std.HashMap String Nat := {}
  /-- Steps whose two codes differ as they're written and are read as the same, by pass: nothing proves that they may be. -/
  read : Std.HashMap String Nat := {}
  /-- Functions without code, before and after: nothing to compare. -/
  skipped : Nat := 0
  most : Nat := 0
  /-- Of the steps that compare, by pass: how many did so only once the old code had looks at what types say, and which. -/
  looks : Std.HashMap String Nat := {}
  looked : Array String := #[]
  /-- The runs of a pass that's proved, by pass: how many steps change something, how many of these are what the proved pass makes, how many functions
  the pass made, and how many of these have the code that the proved pass gives them. -/
  proved : Std.HashMap String (Nat × Nat × Nat × Nat) := {}
  /-- And what isn't as the proved pass makes it. -/
  other : Array String := #[]

/-- By the code as this block has it: whether the new code does all that the old code does; if not, why; how much work it was; and which looks at what
types say the old code had then. -/
def checkAs (left : Nat) (loud : Bool) (b : Block) : Bool × String × Nat × List (String × Var) := Id.run do
  let tables := b.without.foldl (fun t w => (t.without w).toOption.getD t) b.tables
  let from_ (loud : Bool) (tb : Tables) : St tb := { left, copies := b.origins, called := b.called, looks := b.looks, insts := b.insts, loud }
  -- once more with what the types say of the variables where that was missing, and all of it with the old code's calls as they are
  let go (b : Block) (tables : Tables) (from_ : St tables) : EStateM.Result String (St tables) Unit × List (String × Var) := Id.run do
    let mut r := (discard <| compare tables b.old.1 b.old.2 b.new.1 b.new.2).run from_
    let mut xs : Std.HashSet Var := {}
    let mut cs : Std.HashSet Glob := {}
    for _ in [0:20] do
      match r with
      | .ok .. => break
      | .error _ st =>
        if st.asked.toList.all xs.contains && st.wanted.toList.all cs.contains then break
        xs := st.asked.fold (·.insert ·) xs
        cs := st.wanted.fold (·.insert ·) cs
        r := (discard <| compare tables b.old.1 (b.typed xs cs) b.new.1 b.new.2).run from_
    return (r, if xs.isEmpty && cs.isEmpty then [] else b.looked tables xs cs)
  let first := from_ loud tables
  let (r, looked) : EStateM.Result String (St tables) Unit × List (String × Var) := match go b tables first with
    | (.error e st, l) => if tables.loops.isEmpty then (.error e st, l) else go b tables { first with shut := true }
    | r => r
  match r with
  | .ok _ st => return (true, "", left - st.left, looked)
  | .error e st => return (false, e, left - st.left, [])

/-- The same, and if it doesn't compare, once more with every type taken for nothing. -/
def check (left : Nat) (loud : Bool) (b : Block) : Bool × String × Nat × List (String × Var) :=
  let tables := b.tables
  let is c := tables.ctor.contains c || tables.zero == some c || tables.succ == some c
  if let some c := (b.body.fold (fun l _ f => f.2.matched l) (b.old.2.matched [])).find? (!is ·) then
    (false, s!"a match on {b.names[c]?.getD "?"}, which is no constructor here", 0, []) else
  -- (tables that no program can be as they say would make a yes say nothing)
  if !tables.good then (false, "tables that contradict themselves", 0, []) else
  let r := checkAs left loud b
  if r.1 then r else match b.byTypes with
    | Option.none => r
    | some c =>
      if c.old.1 == c.new.1 && c.old.2 == c.new.2 then (true, "", r.2.2.1, [("type", 0)]) else
      if !c.tables.good then r else
      let r' := checkAs left loud c
      if r'.1 then (true, "", r'.2.2.1, ("type", 0) :: r'.2.2.2) else r

def one (left : Nat) (loud : Option Nat) (file : String) (s : Tally) (b : Block) : Tally := Id.run do
  if b.old.1 == b.new.1 && b.old.2 == b.new.2 then
    return { s with same := s.same + 1, read := if b.differs then s.read.alter b.pass fun o => some (o.getD 0 + 1) else s.read }
  let (ok, why, used, looked) := check left (loud == some (s.same + s.right + s.wrong.size)) b
  let mut kinds := s.kinds.alter s!"PASS {b.pass}" fun o => let (n, k) := o.getD (0, 0); some (n + 1, if ok then k + 1 else k)
  for (w, _) in b.did do
    kinds := kinds.alter w fun o => let (n, k) := o.getD (0, 0); some (n + 1, if ok then k + 1 else k)
  let most := max s.most used
  let mut looks := s.looks
  if !looked.isEmpty then
    for k in "any" :: (looked.map (·.1)).eraseDups do looks := looks.alter s!"{b.pass} {k}" fun o => some (o.getD 0 + 1)
  let said := if looked.isEmpty then s.looked else
    s.looked.push s!"{file} {s.same + s.right + s.wrong.size} {b.phase} {b.pass} {b.name}: {", ".intercalate (looked.map fun (k, x) => if k == "type" then "types are nothing" else s!"{k} x{x}")}"
  if ok then return { s with right := s.right + 1, kinds, most, looks, looked := said }
  else return { s with wrong := s.wrong.push (file, s!"{s.same + s.right + s.wrong.size} {b.pass} {b.name}", s!"{why}; size {b.old.2.size}; {" ".intercalate (b.did.toList.map (·.1))}"), kinds, most, why := s.why.alter why fun o => some (o.getD 0 + 1) }

/-- The passes that are written in Lean and proved, each held against slean's. -/
def heldTo : List (String × (Array Block → Array Held.Said × List String)) := [("extractClosed", Held.run)]

def held (file : String) (s : Tally) (bs : Array Block) : Tally := Id.run do
  let bs := bs.filter fun b => !b.skipped
  let some (pass, run) := heldTo.find? fun (p, _) => bs[0]?.any (·.pass == p) | return s
  let (said, nobodys) := run bs
  let mut (steps, same, made, code) := s.proved.getD pass (0, 0, 0, 0)
  let mut other := s.other
  for (b, r) in bs.zip said do
    let changed := b.differs
    if changed then steps := steps + 1
    match r.why with
    | some w => other := other.push s!"{file} {pass} {b.name}: {w}"
    | Option.none => if changed then same := same + 1
    made := made + r.taken; code := code + r.held
  for f in nobodys do other := other.push s!"{file} {pass} {f}: nobody's"
  return { s with proved := s.proved.insert pass (steps, same, made, code), other }

def Tally.add (a b : Tally) : Tally :=
  { proved := b.proved.fold (fun m w (n, k, l, h) => m.alter w fun o => let (x, y, z, u) := o.getD (0, 0, 0, 0); some (x + n, y + k, z + l, u + h)) a.proved
    other := a.other ++ b.other, same := a.same + b.same, right := a.right + b.right, wrong := a.wrong ++ b.wrong, skipped := a.skipped + b.skipped, looked := a.looked ++ b.looked, read := b.read.fold (fun m w n => m.alter w fun o => some (o.getD 0 + n)) a.read,
    looks := b.looks.fold (fun m w n => m.alter w fun o => some (o.getD 0 + n)) a.looks, most := max a.most b.most
    kinds := b.kinds.fold (fun m w (n, k) => m.alter w fun o => let (x, y) := o.getD (0, 0); some (x + n, y + k)) a.kinds
    why := b.why.fold (fun m w n => m.alter w fun o => some (o.getD 0 + n)) a.why }

def run (left : Nat) (without : List String) (loud : Option Nat) (file : System.FilePath) : IO Tally := do
  match runs (text (← IO.FS.readBinFile file)) with
  | .error e => throw <| IO.userError s!"{file}: {e}"
  | .ok rs =>
    let mut s : Tally := {}
    for r in rs do s := held (file.fileStem.getD "?") s r
    for b in rs.flatten do
      let b := { b with without }
      if !b.said then throw <| IO.userError s!"{file}: a step that doesn't say what it did"
      if b.skipped then s := { s with skipped := s.skipped + 1 }; continue
      let t ← IO.monoMsNow
      if loud == some (s.same + s.right + s.wrong.size) then IO.eprintln b.show
      s := one left loud (file.fileStem.getD "?") s b
      let u ← IO.monoMsNow
      if u - t > 300 then IO.eprintln s!"{file.fileStem.getD "?"} {s.same + s.right + s.wrong.size - 1} {b.name}: {u - t} ms"
    return s

/-- `times` damaged copies of each step's new code: how many there were, how many of them compare all the same, and which. -/
def damage (left times : Nat) (file : System.FilePath) : IO (Nat × Array String) := do
  let mut n := 0
  let mut yes := #[]
  let mut at_ := 0
  for ls in (steps (text (← IO.FS.readBinFile file))).extract 1 1000000 do
    if ls.any (·.startsWith "change ") then
      if let .ok b := block ls then
        if !(b.old.1 == b.new.1 && b.old.2 == b.new.2) && (check left false b).1 then
          let (n0, y0) := (n, yes.size)
          for k in [0:times] do
            if let some (ls', what) := damaged ls (hash s!"{file.fileStem} {at_} {k}") then
              if let .ok c := block ls' then
                -- (one that changes nothing that's used is none)
                if (cleaned {} c.new.2).1 == (cleaned {} b.new.2).1 then continue
                n := n + 1
                if (check left false c).1 then yes := yes.push s!"{file.fileStem.getD "?"} {at_} {b.pass} {b.name}: {what}"
          -- (a step of which most damaged copies compare: perhaps the comparison says nothing there)
          if times > 4 && 2 * (yes.size - y0) > n - n0 then yes := yes.push s!"MOST {file.fileStem.getD "?"} {at_} {b.pass} {b.name}: {yes.size - y0} of {n - n0}"
    at_ := at_ + 1
  return (n, yes)

/-- Each step with `unreachable` for its new code. Where that compares, the old code gives nothing by what's taken for granted, so any new code would:
a yes there says nothing. How many steps there were, how many of them compare all the same, and which. -/
def empty (left : Nat) (file : System.FilePath) : IO (Nat × Array String) := do
  let mut n := 0
  let mut yes := #[]
  let mut at_ := 0
  for b in ← IO.ofExcept (blocks (text (← IO.FS.readBinFile file))) do
    if !b.skipped && !(b.old.1 == b.new.1 && b.old.2 == b.new.2) then
      n := n + 1
      let (ok, _, _, looked) := check left false { b with new := (b.new.1, .unreach), body := b.body.erase b.self, lines := [] }
      if ok then yes := yes.push s!"{file.fileStem.getD "?"} {at_} {b.pass} {b.name}: {" ".intercalate (looked.map (·.1)).eraseDups}"
    if !b.skipped then at_ := at_ + 1
  return (n, yes)

/-- Each step with `unreachable` for one end of its new code. Where that compares, the check has found that the old code gives nothing on that way: then
it says nothing there about any new code. How many ends there were, how many of them compare all the same, and which. -/
def ends (left most : Nat) (without : List String) (file : System.FilePath) : IO (Nat × Array String) := do
  let mut n := 0
  let mut yes := #[]
  let mut at_ := 0
  for b in ← IO.ofExcept (blocks (text (← IO.FS.readBinFile file))) do
    let b := { b with without }
    if !b.skipped && !(b.old.1 == b.new.1 && b.old.2 == b.new.2) then
      if (check left false b).1 then
        let mut i := 0
        let whole := (cleaned {} b.new.2).1
        for c in b.new.2.ends.take most do
          -- (an end of something that nobody uses is none)
          if (cleaned {} c).1 == whole then i := i + 1; continue
          n := n + 1
          let (ok, _, _, looked) := check left false { b with new := (b.new.1, c), body := if b.body.contains b.self then b.body.insert b.self (b.new.1, c) else b.body, lines := [] }
          if ok then yes := yes.push s!"{file.fileStem.getD "?"} {at_} {i} {b.phase} {b.pass} {b.name}: {" ".intercalate (looked.map (·.1)).eraseDups} {if b.old.2.dead then "dead-in-old" else if b.body.fold (fun r _ c => r || c.2.dead) false then "dead-in-a-body" else "NOWHERE-DEAD"}"
          i := i + 1
    if !b.skipped then at_ := at_ + 1
  return (n, yes)

def main (args : List String) : IO UInt32 := do
  if let "ends" :: dir :: without := args then
    let mut n := 0
    let mut yes := #[]
    for t in ← ((← System.FilePath.walkDir dir).filter (·.extension == some "dump")).mapM fun f => IO.asTask (ends 1500 6 without f) do
      let (m, l) ← IO.ofExcept t.get
      n := n + m; yes := yes ++ l
    for l in yes do IO.println l
    IO.println s!"ends: {n}; of these say yes to `unreachable`: {yes.size}"
    return 0
  if let ["empty", dir] := args then
    let mut n := 0
    let mut yes := #[]
    for t in ← ((← System.FilePath.walkDir dir).filter (·.extension == some "dump")).mapM fun f => IO.asTask (empty 100000 f) do
      let (m, l) ← IO.ofExcept t.get
      n := n + m; yes := yes ++ l
    for l in yes do IO.println l
    IO.println s!"steps: {n}; of these say yes to `unreachable`: {yes.size}"
    return 0
  if let ["damaged", file, at_, k] := args then
    let f : System.FilePath := file
    let some ls := (steps (text (← IO.FS.readBinFile f))).extract 1 1000000 |>.toList[at_.toNat!]? | throw <| IO.userError "no such step"
    let some (ls', what) := damaged ls (hash s!"{f.fileStem} {at_.toNat!} {k.toNat!}") | throw <| IO.userError "nothing to damage"
    let b ← IO.ofExcept (block ls'); let a ← IO.ofExcept (block ls)
    IO.println s!"{what}\n== the step\n{a.show}\n== damaged\n{b.show}"
    return 0
  if let ["damage", times, dir] := args then
    let files := (← System.FilePath.walkDir dir).filter (·.extension == some "dump")
    let mut n := 0
    let mut yes := #[]
    for t in ← files.mapM fun f => IO.asTask (damage 20000 (times.toNat?.getD 1) f) do
      let (m, l) ← IO.ofExcept t.get
      n := n + m; yes := yes ++ l
    for l in yes do IO.println l
    IO.println s!"damaged: {n}; of these compare all the same: {yes.size}"
    return 0
  -- `without=NAME`: a step may not rest on that
  let without := args.filterMap fun a => if a.startsWith "without=" then some (a.drop 8).toString else Option.none
  for w in without do discard <| IO.ofExcept (({ names := 0, ctor := {}, body := {}, zero := Option.none, succ := Option.none } : Tables).without w)
  let args := args.filter fun a => !a.startsWith "without="
  -- `lcnf DIRECTORY`, or `lcnf WORK (BLOCK|-) FILES-OR-DIRECTORIES`
  let left := (args.head?.bind (·.toNat?)).getD 100000
  let loud := args[1]?.bind (·.toNat?)
  let mut files := #[]
  for a in if args.length = 1 then args else args.drop 2 do
    if ← System.FilePath.isDir a then files := files ++ (← System.FilePath.walkDir a).filter (·.extension == some "dump")
    else files := files.push ⟨a⟩
  let ts ← files.mapM fun f => IO.asTask (run left without loud f)
  let mut s : Tally := {}
  for t in ts do s := s.add (← IO.ofExcept t.get)
  if s.same + s.right + s.wrong.size = 0 then throw <| IO.userError "no step to compare"
  for (f, n, w) in s.wrong do IO.println s!"{f} {n}: {w}"
  IO.println s!"the same: {s.same}; compared: {s.right}; not: {s.wrong.size}; without code: {s.skipped}; most work: {s.most}"
  for (w, n) in s.why.toArray.qsort (·.2 > ·.2) do IO.println s!"  {n} {w}"
  for (w, n, k) in s.kinds.toArray.qsort (·.2.1 > ·.2.1) do if !w.startsWith "PASS" then IO.println s!"  {k} of {n} {w}"
  -- how many steps of each pass changed something, and how many of these compare
  for (w, n, k) in s.kinds.toArray.qsort (·.2.1 > ·.2.1) do if w.startsWith "PASS " then IO.println s!"pass {w.drop 5} {n} {k}"
  -- of these, how many compare only once the old code has looks at what types say
  for (w, _) in s.kinds.toArray.qsort (·.2.1 > ·.2.1) do
    if w.startsWith "PASS " then IO.println s!"looks {w.drop 5} any {s.looks.getD s!"{w.drop 5} any" 0}"
  -- the passes that are proved: how many steps changed something, how many are as the proved pass makes them, and how many functions with their code
  for (w, n, k, l, h) in s.proved.toArray.qsort (·.1 < ·.1) do IO.println s!"proved {w} {n} {k} {l} {h}"
  for w in s.other do IO.println s!"NOT AS THE PROVED PASS MAKES IT: {w}"
  -- and how many more were read as the same
  let passes := (s.kinds.toList.filterMap fun (w, _) => if w.startsWith "PASS " then some (w.drop 5).toString else Option.none) ++ s.read.toList.map (·.1)
  for w in passes.eraseDups do IO.println s!"read {w} {s.read.getD w 0}"
  for (w, n) in s.looks.toArray.qsort (·.2 > ·.2) do if !w.endsWith " any" then IO.println s!"looks {w} {n}"
  if files.size = 1 then for l in s.looked do IO.println s!"look {l}"
  return 0
