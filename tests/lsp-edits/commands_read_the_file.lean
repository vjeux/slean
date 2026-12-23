import Lean
-- spec 043 FR23: commands that read the file's text, how many lines it has, and where its lines begin. After an edit above
-- them they say what stock Lean says, which reads the text there is now.
open Lean Elab Command

theorem edited (n : Nat) : n + 0 = n := by simp

run_cmd logInfo m!"{((← getFileMap).lineStart 10).byteIdx} {(← getFileMap).getLastLine} {((← getFileMap).toPosition ⟨40⟩).line}"

run_cmd logInfo m!"{(← getFileMap).source.length}"

elab "text " : command => do
  let map ← getFileMap
  logInfo m!"{(map.source.splitOn "simp").length} {map.positions.size} {map.positions[2]!} {map.source.extract ⟨0⟩ ⟨20⟩}"
text

theorem late (n : Nat) : n + 0 = n := by
  have : True := by
    trivial
  rfl

-- the last command
run_cmd logInfo m!"lines {(← getFileMap).positions.size}"
-- lsp-edits: next version
import Lean
-- spec 043 FR23: commands that read the file's text, how many lines it has, and where its lines begin. After an edit above
-- them they say what stock Lean says, which reads the text there is now.
open Lean Elab Command

theorem edited (n : Nat) : n + 0 = n := by simp only [Nat.add_zero]

run_cmd logInfo m!"{((← getFileMap).lineStart 10).byteIdx} {(← getFileMap).getLastLine} {((← getFileMap).toPosition ⟨40⟩).line}"

run_cmd logInfo m!"{(← getFileMap).source.length}"

elab "text " : command => do
  let map ← getFileMap
  logInfo m!"{(map.source.splitOn "simp").length} {map.positions.size} {map.positions[2]!} {map.source.extract ⟨0⟩ ⟨20⟩}"
text

theorem late (n : Nat) : n + 0 = n := by
  have : True := by
    trivial
  rfl

-- the last command
run_cmd logInfo m!"lines {(← getFileMap).positions.size}"
-- lsp-edits: next version
import Lean
-- spec 043 FR23: commands that read the file's text, how many lines it has, and where its lines begin. After an edit above
-- them they say what stock Lean says, which reads the text there is now.
open Lean Elab Command

theorem edited (n : Nat) : n + 0 = n := by simp

-- lines that weren't there
-- more of them

run_cmd logInfo m!"{((← getFileMap).lineStart 10).byteIdx} {(← getFileMap).getLastLine} {((← getFileMap).toPosition ⟨40⟩).line}"

run_cmd logInfo m!"{(← getFileMap).source.length}"

elab "text " : command => do
  let map ← getFileMap
  logInfo m!"{(map.source.splitOn "simp").length} {map.positions.size} {map.positions[2]!} {map.source.extract ⟨0⟩ ⟨20⟩}"
text

theorem late (n : Nat) : n + 0 = n := by
  have : True := by
    trivial
  rfl

-- the last command
run_cmd logInfo m!"lines {(← getFileMap).positions.size}"
-- lsp-edits: next version
import Lean
-- spec 043 FR23: commands that read the file's text, how many lines it has, and where its lines begin. After an edit above
-- them they say what stock Lean says, which reads the text there is now.
open Lean Elab Command

initialize addLinter { run := fun stx => do
  let some id := (stx.find? (·.isOfKind ``Parser.Command.declId)).map (·[0]) | return
  logInfoAt id m!"in {(← getFileMap).positions.size} lines" }

theorem edited (n : Nat) : n + 0 = n := by simp

run_cmd logInfo m!"{((← getFileMap).lineStart 10).byteIdx} {(← getFileMap).getLastLine} {((← getFileMap).toPosition ⟨40⟩).line}"

run_cmd logInfo m!"{(← getFileMap).source.length}"

elab "text " : command => do
  let map ← getFileMap
  logInfo m!"{(map.source.splitOn "simp").length} {map.positions.size} {map.positions[2]!} {map.source.extract ⟨0⟩ ⟨20⟩}"
text

theorem late (n : Nat) : n + 0 = n := by
  have : True := by
    trivial
  rfl

-- the last command
run_cmd logInfo m!"lines {(← getFileMap).positions.size}"
-- lsp-edits: next version
import Lean
-- spec 043 FR23: commands that read the file's text, how many lines it has, and where its lines begin. After an edit above
-- them they say what stock Lean says, which reads the text there is now.
open Lean Elab Command

initialize addLinter { run := fun stx => do
  let some id := (stx.find? (·.isOfKind ``Parser.Command.declId)).map (·[0]) | return
  logInfoAt id m!"in {(← getFileMap).positions.size} lines" }

theorem edited (n : Nat) : n + 0 = n := by (simp)

run_cmd logInfo m!"{((← getFileMap).lineStart 10).byteIdx} {(← getFileMap).getLastLine} {((← getFileMap).toPosition ⟨40⟩).line}"

run_cmd logInfo m!"{(← getFileMap).source.length}"

elab "text " : command => do
  let map ← getFileMap
  logInfo m!"{(map.source.splitOn "simp").length} {map.positions.size} {map.positions[2]!} {map.source.extract ⟨0⟩ ⟨20⟩}"
text

theorem late (n : Nat) : n + 0 = n := by
  have : True := by
    trivial
  rfl

-- the last command
run_cmd logInfo m!"lines {(← getFileMap).positions.size}"
-- lsp-edits: next version
import Lean
-- spec 043 FR23: commands that read the file's text, how many lines it has, and where its lines begin. After an edit above
-- them they say what stock Lean says, which reads the text there is now.
open Lean Elab Command

theorem edited (n : Nat) : n + 0 = n := by simp

run_cmd logInfo m!"{((← getFileMap).lineStart 10).byteIdx} {(← getFileMap).getLastLine} {((← getFileMap).toPosition ⟨40⟩).line}"

run_cmd logInfo m!"{(← getFileMap).source.length}"

elab "text " : command => do
  let map ← getFileMap
  logInfo m!"{(map.source.splitOn "simp").length} {map.positions.size} {map.positions[2]!} {map.source.extract ⟨0⟩ ⟨20⟩}"
text

theorem late (n : Nat) : n + 0 = n := by
  have : True := by
    trivial
  rfl

-- the last command
run_cmd logInfo m!"lines {(← getFileMap).positions.size}"
