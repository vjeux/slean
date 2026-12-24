/-!
spec 027 FR47, FR70: Meta's `inferType` cache compares two terms with a budget of 64 steps since v4.37.0 (`BudgetedCache`), and a part that
is one object in both costs nothing of it. A constant's type or value is one object in Lean; slean's engine makes one, and another
one once its arena starts afresh, as after a kernel check on another thread. The entry was taken out then, the type worked out again,
and each variable opened on the way took a name: the names after it had other numbers, and doc strings and compiled code go by these.
So a declaration is elaborated in a child process with `SLEAN_DEBUG=drop-native-caches`, where the arena starts afresh at every
question, and says after each step how many names it has taken. The numbers are the same as without it, and official Lean's.
-/

def src : String := "import Lean
open Lean Elab Tactic Meta
elab \"names \" s:str : tactic => do logInfo m!\"{s.getString} {(← getNGen).idx}\"

inductive Step (s : String.Slice) where
  | rejected (startPos endPos : s.Pos)
  | matched (startPos endPos : s.Pos)

class Pattern {ρ : Type} (pat : ρ) where
  skip : (s : String.Slice) → (h : s.isEmpty = false) → Option s.Pos

structure Searcher {ρ : Type} (pat : ρ) (s : String.Slice) where
  currPos : s.Pos

instance (s : String.Slice) [Pattern pat] : Std.Iterator (Searcher pat s) Id (Step s) where
  IsPlausibleStep it
    | .yield it' (.rejected p₁ p₂) => ∃ (h : it.internalState.currPos ≠ s.endPos),
      Pattern.skip pat (s.sliceFrom it.internalState.currPos) (by names \"a\"; simpa; names \"b\") = none ∧
      p₁ = it.internalState.currPos ∧ p₂ = it.internalState.currPos.next h ∧
      it'.internalState.currPos = it.internalState.currPos.next h
    | .yield it' (.matched p₁ p₂) => ∃ (h : it.internalState.currPos ≠ s.endPos), ∃ pos,
      Pattern.skip pat (s.sliceFrom it.internalState.currPos) (by simpa) = some pos ∧
      p₁ = it.internalState.currPos ∧ p₂ = String.Slice.Pos.ofSliceFrom pos ∧
      it'.internalState.currPos = String.Slice.Pos.ofSliceFrom pos
    | .done => it.internalState.currPos = s.endPos
    | .skip _ => False
  step it :=
    if h : it.internalState.currPos = s.endPos then
      pure (.deflate ⟨.done, by names \"c\"; simp [h]; names \"d\"⟩)
    else
      match h' : Pattern.skip pat (s.sliceFrom it.internalState.currPos) (by simpa) with
      | some pos =>
        pure (.deflate ⟨.yield ⟨⟨String.Slice.Pos.ofSliceFrom pos⟩⟩
          (.matched it.internalState.currPos (String.Slice.Pos.ofSliceFrom pos)), by names \"e\"; simp [h, h']; names \"f\"⟩)
      | none =>
        pure (.deflate ⟨.yield ⟨⟨it.internalState.currPos.next h⟩⟩
          (.rejected it.internalState.currPos (it.internalState.currPos.next h)), by names \"g\"; simp [h, h']; names \"h\"⟩)

theorem moves (s : String.Slice) [Pattern pat] (it it' : Std.IterM (α := Searcher pat s) Id (Step s))
    (h : it'.IsPlausibleSuccessorOf it) : it.internalState.currPos ≠ s.endPos := by
  names \"0\"
  obtain ⟨step, h, h'⟩ := h
  names \"1\"
  match step with
  | .yield it'' (.rejected p₁ p₂) =>
    names \"2\"
    obtain ⟨n, k⟩ := h'
    names \"3\"
    exact n
  | .yield it'' (.matched p₁ p₂) =>
    names \"4\"
    obtain ⟨n, pos, ⟨-, -, -, h'⟩⟩ := h'
    names \"5\"
    exact n
  | .skip it'' =>
    names \"6\"
    exact h'.elim
  names \"7\"
"

def run (debug : Option String) : IO String := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString, args := #["Names.lean"], env := #[("SLEAN_DEBUG", debug)] }
  return s!"exit {out.exitCode}\n{out.stdout}"

#eval show IO Unit from do
  IO.FS.writeFile "Names.lean" src
  let (usual, afresh) := (← run none, ← run "drop-native-caches")
  IO.print afresh
  IO.println s!"as without it: {afresh == usual}"
