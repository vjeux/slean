-- lsp-edits: module KeptBehindAPlace
import Lean
open Lean Elab Command

/-- How many constants the proof of `n` names in `env`. -/
def names (env : Environment) (n : Name) : Nat :=
  match env.find? n with
  | some (.thmInfo i) => i.value.foldConsts 0 fun _ n => n + 1
  | _ => 1000

/-- It begins as what a syntax says of where it stands. -/
structure Noted where
  leading : Substring.Raw
  pos : String.Pos.Raw
  trailing : Substring.Raw
  endPos : String.Pos.Raw
  env : Environment

/-- It begins as a declaration's range. -/
structure Ranged where
  pos : Position
  charUtf16 : Nat
  endPos : Position
  endCharUtf16 : Nat
  env : Environment

initialize noted : EnvExtension (Option Noted) ← registerEnvExtension (pure none)
initialize ranged : EnvExtension (Option Ranged) ← registerEnvExtension (pure none)

elab "keep_noted" : command => do
  let env ← getEnv
  modifyEnv (noted.setState · (some ⟨"a".toRawSubstring, 0, "b".toRawSubstring, ⟨1⟩, env⟩))
elab "ask_noted " n:ident : command => do
  let some it := noted.getState (← getEnv) | throwError "none"
  logInfo m!"{names it.env n.getId}"
elab "keep_ranged" : command => do
  let env ← getEnv
  modifyEnv (ranged.setState · (some ⟨⟨1, 0⟩, 0, ⟨1, 1⟩, 1, env⟩))
elab "ask_ranged " n:ident : command => do
  let some it := ranged.getState (← getEnv) | throwError "none"
  logInfo m!"{names it.env n.getId}"
-- lsp-edits: first version
import KeptBehindAPlace
-- spec 043 FR28: a structure of a program's that begins as one of Lean's that says where something stands, and has an
-- environment behind that. The command that keeps it is elaborated again after an edit above it.
theorem one (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_noted
ask_noted one
theorem two (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_ranged
ask_ranged two
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptBehindAPlace
-- spec 043 FR28: a structure of a program's that begins as one of Lean's that says where something stands, and has an
-- environment behind that. The command that keeps it is elaborated again after an edit above it.
theorem one (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_noted
ask_noted one
theorem two (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_ranged
ask_ranged two
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptBehindAPlace
-- spec 043 FR28: a structure of a program's that begins as one of Lean's that says where something stands, and has an
-- environment behind that. The command that keeps it is elaborated again after an edit above it.
theorem one (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_noted
ask_noted one
theorem two (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_ranged
ask_ranged two
theorem last (n : Nat) : n + 0 = n := rfl
