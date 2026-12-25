import Lean
/-
Numbers that Lean's functions only compare with how many things there are: an index, an end, how many to take, how
often to go on. slean reads such a number as a machine word, and one that no word holds as "past them all". So each function
is asked at the ends of what it's given and around the ends of a word, where a number that's cut could be the last index,
or one added to it 0. (Those of the formatter and of substrings: `numbers_past_a_word`.)
-/
open Lean Elab Term
/-- Lean's private `n` of the module `m`. -/
elab "private% " m:ident n:ident : term => do
  let n := mkPrivateNameCore m.getId n.getId
  return mkConst n (← Meta.mkFreshLevelMVars (← getConstInfo n).numLevelParams)

/-- Numbers around the ends of what is asked, and of a word. -/
def ns : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 2^31, 2^32, 2^62, 2^63 - 1, 2^63, 2^63 + 1, 2^64 - 1, 2^64, 2^64 + 1, 2^64 + 4, 2^65, 2^128]

def pairs : List (Nat × Nat) := ns.flatMap fun a => ns.map (a, ·)

/-- What `f` says of all the numbers, each answer once with those that it's for. -/
def ask {α β : Type} [Inhabited α] [BEq β] [Repr α] [Repr β] (what : String) (of : List α) (f : α → β) : IO Unit := do
  let mut said : Array (β × Array α) := #[]
  for a in of do
    let b := f a
    match said.findIdx? (·.1 == b) with
    | some i => said := said.modify i fun (b, as) => (b, as.push a)
    | none => said := said.push (b, #[a])
  IO.println s!"{what}:"
  for (b, as) in said do
    IO.println s!"  {(repr b).pretty 200}: {as.size}, from {repr as[0]!} to {repr as.back!}, {hash (toString (repr as))}"

def abcd := #["a", "b", "c", "d"]

def arrays : IO Unit := do
  ask "foldl" pairs fun (a, b) => abcd.foldl (· ++ ·) "" a b
  ask "foldlM" pairs fun (a, b) => (abcd.foldlM (m := StateM Nat) (fun s x => do modify (· + 1); pure (s ++ x)) "" a b).run 0 |> Id.run
  ask "foldr" pairs fun (a, b) => abcd.foldr (· ++ ·) "" a b
  ask "any" pairs fun (a, b) => abcd.any (· == "c") a b
  ask "all" pairs fun (a, b) => abcd.all (· < "c") a b
  ask "toSubarray" pairs fun (a, b) => let s := abcd.toSubarray a b; (s.start, s.stop, s.toArray)
  ask "a subarray's parts" pairs fun (a, b) =>
    let s := abcd.toSubarray 1 4
    ((s.drop a).toArray, (s.take b).toArray, ((s.drop a).take b).toArray)
  ask "a subarray at a place" ns fun a => (abcd.toSubarray 1 4)[a]?
  ask "extract" pairs fun (a, b) => abcd.extract a b
  ask "shrink, take, drop" ns fun a => (abcd.shrink a, abcd.take a, abcd.drop a)
  ask "at" ns fun a => (abcd[a]?, abcd.getD a "none", abcd.set! 0 "x" |>.setIfInBounds a "y")
  ask "eraseIdxIfInBounds, insertIdxIfInBounds" ns fun a => (abcd.eraseIdxIfInBounds a, abcd.insertIdxIfInBounds a "x")
  ask "swapIfInBounds" pairs fun (a, b) => abcd.swapIfInBounds a b
  -- (past a word Lean itself ends, "out of memory")
  ask "a byte array's parts" (pairs.filter fun (a, b) => a < 2 ^ 64 && b < 2 ^ 64) fun (a, b) =>
    ("abcd".toUTF8.extract a b).toList

def lists : IO Unit := do
  let l := abcd.toList
  ask "at" ns fun a => (l[a]?, l.getD a "none", l.set a "x")
  ask "take, drop" ns fun a => (l.take a, l.drop a, l.splitAt a)
  ask "takeRight" ns fun a => (l.rotateLeft a, l.rotateRight a)
  ask "eraseIdx, insertIdx" ns fun a => (l.eraseIdx a, l.insertIdx a "x")
  ask "extract" pairs fun (a, b) => l.extract a b

def strings : IO Unit := do
  let s := "aé€𝔸 b"
  ask "drop, take" ns fun a => ((s.drop a).copy, (s.take a).copy, (s.dropEnd a).copy, (s.takeEnd a).copy)
  let t := (s.drop 1).dropEnd 1
  ask "a place in a slice" (List.range 14 ++ ns) fun a => (⟨a⟩ : String.Pos.Raw).isValidForSlice t
  -- (Lean goes there one by one)
  ask "the largest place up to" (List.range 20) fun a =>
    ((s.toSlice.posLE ⟨a⟩).offset.byteIdx, (t.posLE ⟨a⟩).offset.byteIdx)
  ask "so many before the end" ns fun a => (s.toSlice.endPos.prevn a).offset.byteIdx
  ask "so many after the start" ns fun a => (s.toSlice.startPos.nextn a).offset.byteIdx
  ask "pushn" [0, 1, 2, 3, 7] fun a => (s.pushn 'x' a, s.pushn 'é' a)
  ask "removeLeadingSpaces" ["", "a", " a", "  a\n b\n   c", "\n a", "\t a\n  b", " \n  a", "  a\n\n  b\n c"]
    String.removeLeadingSpaces
  ask "a character at a place" (List.range 14 ++ ns) fun a => String.Pos.Raw.get? s ⟨a⟩

/-- The loops themselves, from any place on. -/
unsafe def loops : IO Unit := do
  ask "mapMono" ns fun a =>
    let step (x : String) : StateM Nat String := do modify (· + 1); pure (if x == "c" then x else x ++ "!")
    ((private% Init.Data.Array.BasicAux mapMonoMImp.go) step a abcd).run 0 |> Id.run
  ask "the head of a tree's parts" ns fun a =>
    let info := SourceInfo.synthetic ⟨3⟩ ⟨4⟩
    ((private% Init.Prelude Lean.Syntax.getHeadInfo?.loop) #[.missing, .node .none `k #[], .atom info "a", .atom .none "b"] a).isSome
  ask "the end of a tree's parts" ns fun a =>
    let info := SourceInfo.synthetic ⟨3⟩ ⟨4⟩
    ((private% Init.Prelude Lean.Syntax.getTailPos?.loop) false #[.atom info "a", .missing, .atom info "b", .missing] a).map (·.byteIdx)

def tasks : IO Unit := do
  for p in ns do
    let t := Task.spawn (prio := p) fun _ => p + 1
    unless t.get == p + 1 do IO.println s!"a task of priority {p}"
    let t := t.map (prio := p) (· + 1)
    unless t.get == p + 2 do IO.println s!"a mapped task of priority {p}"
  let ts := [Task.pure 7, Task.pure 8]
  IO.println s!"{← IO.waitAny ts}"

unsafe def main : IO Unit := do
  arrays
  lists
  strings
  loops
  tasks

#eval main
