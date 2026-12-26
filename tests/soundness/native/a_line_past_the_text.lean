module
import all Lean.Server.FileWorker.SemanticHighlighting
import all Lean.Syntax
import Lean
open Lean Server FileWorker

/-! spec 002 FR35, of the versions before Lean 4.36, which has no `splitStr` any more: where a line of a file begins past the end of its
text, the piece of a token before that line ends one byte before the line, as `String.Pos.Raw.prev` says; slean up to 1.12.0 ended it
with the text. An editor's files have no such lines, but a proof can name one. The two values that come from `partial` functions are
the same in both. -/

/-- A text of two bytes whose one line is said to begin at 100. -/
def file : FileMap := { source := "ab", positions := #[⟨100⟩] }
def token : Syntax := Syntax.ofRange ⟨⟨1⟩, ⟨100⟩⟩

theorem line : (file.toPosition ⟨1⟩).line = 0 := by native_decide
def isRange (o : Option Syntax.Range) : Bool := match o with | some ⟨⟨a⟩, ⟨b⟩⟩ => a == 1 && b == 100 | none => false
theorem isRange_some {o : Option Syntax.Range} (h : isRange o = true) : o = some ⟨⟨1⟩, ⟨100⟩⟩ := by
  unfold isRange at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · contradiction
theorem range : token.getRange? = some ⟨⟨1⟩, ⟨100⟩⟩ := isRange_some (by native_decide)

/-- What the definition gives for any syntax of that range. -/
theorem piece (s : Syntax) (h : s.getRange? = some ⟨⟨1⟩, ⟨100⟩⟩) : splitStr file s = #[Syntax.ofRange ⟨⟨1⟩, ⟨99⟩⟩] := by
  unfold splitStr
  simp only [h]
  have hl : (file.toPosition ⟨1⟩).line = 0 := line
  have hs : file.positions.size = 1 := rfl
  have hp : String.Pos.Raw.prev file.source (file.positions[0]'(by decide)) = ⟨99⟩ := by decide +kernel
  have hg : ¬ (file.positions[0]'(by decide) > (⟨100⟩ : String.Pos.Raw)) := by decide +kernel
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have hr : List.range' (file.toPosition ⟨1⟩).line (Std.Legacy.Range.size [(file.toPosition ⟨1⟩).line:file.positions.size]) 1 = [0] := by
    simp [Std.Legacy.Range.size, hl, hs]
  simp only [hr]
  simp [ForIn'.forIn', List.forIn', List.forIn'.loop, Id.run, pure, bind]
  rfl

/-- The end of a piece. -/
def stop : Syntax → Nat | .atom (.synthetic _ e _) _ => e.byteIdx | _ => 0
#eval (splitStr file token).toList.map stop
theorem is : (splitStr file token).toList.map stop = [99] := by rw [piece token range]; rfl
theorem other : (splitStr file token).toList.map stop ≠ [99] := by native_decide
theorem no : False := other is
#print axioms no
