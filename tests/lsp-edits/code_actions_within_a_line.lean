-- spec 043 FR24: the code actions of what stands in the middle of a line, below an edit: what a hole is, by an action of the
-- file's own (a `panic!` in it says its line), an unknown name's, and a `#guard_msgs`'. Lean gives a hole's and a name's only
-- where the asked range meets them.
import Lean
open Lean Elab Command Meta Server

/-- At a hole: what it is. -/
@[hole_code_action] def fill : CodeAction.HoleCodeAction := fun params _ ctx info => do
  let doc ← RequestM.readDoc
  let some r := info.stx.getRange? | return #[]
  let r := doc.meta.text.utf8RangeToLspRange r
  let what := (Lean.instantiateMVarsCore ctx.mctx info.expr).1
  let edit := .ofTextEdit doc.versionedIdentifier { range := r, newText := toString what }
  return #[{ eager := { title := "fill it", kind? := "quickfix", edit? := some edit } }]

theorem edited : 1 = 1 := by
  rfl

namespace N
def zzyzxInside := 1
end N

/- α𝔸 -/ example : Nat := (fun (x : Nat) (_ : x = panic! "a line") => x) _ rfl
/- α𝔸 -/ example (h : 1 = 2) : ∃ n : Nat, n = n := by exact ⟨?_, rfl⟩
/- α𝔸 -/ example : Nat := 1 + zzyzxInside

/-- info: 3 -/
#guard_msgs in #eval 1 + 1

#check edited
-- lsp-edits: next version
-- spec 043 FR24: the code actions of what stands in the middle of a line, below an edit: what a hole is, by an action of the
-- file's own (a `panic!` in it says its line), an unknown name's, and a `#guard_msgs`'. Lean gives a hole's and a name's only
-- where the asked range meets them.
import Lean
open Lean Elab Command Meta Server

/-- At a hole: what it is. -/
@[hole_code_action] def fill : CodeAction.HoleCodeAction := fun params _ ctx info => do
  let doc ← RequestM.readDoc
  let some r := info.stx.getRange? | return #[]
  let r := doc.meta.text.utf8RangeToLspRange r
  let what := (Lean.instantiateMVarsCore ctx.mctx info.expr).1
  let edit := .ofTextEdit doc.versionedIdentifier { range := r, newText := toString what }
  return #[{ eager := { title := "fill it", kind? := "quickfix", edit? := some edit } }]

theorem edited : 1 = 1 := by
  skip
  rfl

namespace N
def zzyzxInside := 1
end N

/- α𝔸 -/ example : Nat := (fun (x : Nat) (_ : x = panic! "a line") => x) _ rfl
/- α𝔸 -/ example (h : 1 = 2) : ∃ n : Nat, n = n := by exact ⟨?_, rfl⟩
/- α𝔸 -/ example : Nat := 1 + zzyzxInside

/-- info: 3 -/
#guard_msgs in #eval 1 + 1

#check edited
-- lsp-edits: next version
-- spec 043 FR24: the code actions of what stands in the middle of a line, below an edit: what a hole is, by an action of the
-- file's own (a `panic!` in it says its line), an unknown name's, and a `#guard_msgs`'. Lean gives a hole's and a name's only
-- where the asked range meets them.
import Lean
open Lean Elab Command Meta Server

/-- At a hole: what it is. -/
@[hole_code_action] def fill : CodeAction.HoleCodeAction := fun params _ ctx info => do
  let doc ← RequestM.readDoc
  let some r := info.stx.getRange? | return #[]
  let r := doc.meta.text.utf8RangeToLspRange r
  let what := (Lean.instantiateMVarsCore ctx.mctx info.expr).1
  let edit := .ofTextEdit doc.versionedIdentifier { range := r, newText := toString what }
  return #[{ eager := { title := "fill it", kind? := "quickfix", edit? := some edit } }]

theorem edited : 1 = 1 := by
  skip
  skip
  skip
  rfl

namespace N
def zzyzxInside := 1
end N

/- α𝔸 -/ example : Nat := (fun (x : Nat) (_ : x = panic! "a line") => x) _ rfl
/- α𝔸 -/ example (h : 1 = 2) : ∃ n : Nat, n = n := by exact ⟨?_, rfl⟩
/- α𝔸 -/ example : Nat := 1 + zzyzxInside

/-- info: 3 -/
#guard_msgs in #eval 1 + 1

#check edited
-- lsp-edits: next version
-- spec 043 FR24: the code actions of what stands in the middle of a line, below an edit: what a hole is, by an action of the
-- file's own (a `panic!` in it says its line), an unknown name's, and a `#guard_msgs`'. Lean gives a hole's and a name's only
-- where the asked range meets them.
import Lean
open Lean Elab Command Meta Server

/-- At a hole: what it is. -/
@[hole_code_action] def fill : CodeAction.HoleCodeAction := fun params _ ctx info => do
  let doc ← RequestM.readDoc
  let some r := info.stx.getRange? | return #[]
  let r := doc.meta.text.utf8RangeToLspRange r
  let what := (Lean.instantiateMVarsCore ctx.mctx info.expr).1
  let edit := .ofTextEdit doc.versionedIdentifier { range := r, newText := toString what }
  return #[{ eager := { title := "fill it", kind? := "quickfix", edit? := some edit } }]

theorem edited : 1 = 1 := by
  skip; rfl

namespace N
def zzyzxInside := 1
end N

/- α𝔸 -/ example : Nat := (fun (x : Nat) (_ : x = panic! "a line") => x) _ rfl
/- α𝔸 -/ example (h : 1 = 2) : ∃ n : Nat, n = n := by exact ⟨?_, rfl⟩
/- α𝔸 -/ example : Nat := 1 + zzyzxInside

/-- info: 3 -/
#guard_msgs in #eval 1 + 1

#check edited
