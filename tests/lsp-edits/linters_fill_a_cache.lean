-- lsp-edits: module Cached
import Lean
open Lean Elab Command

/-- How many arguments the constants met so far take: a cache, as linters keep them. -/
initialize arities : IO.Ref (NameMap Nat) ← IO.mkRef {}

def arityOf (n : Name) : CoreM Nat := do
  if let some k := (← arities.get).find? n then return k
  let k := (← getConstInfo n).type.getForallArity
  arities.modify (·.insert n k)
  return k

/-- Says how many arguments a declaration takes, and Lean's `Nat.add`, which every declaration asks the cache for. -/
initialize addLinter { run := fun stx => do
  let some id := (stx.find? (·.isOfKind ``Parser.Command.declId)).map (·[0]) | return
  liftCoreM do logInfoAt id m!"{id}: {← arityOf id.getId}, {.ofConstName ``Nat.add}: {← arityOf ``Nat.add}" }
-- lsp-edits: first version
import Cached
-- spec 043 FR21: a linter's cache, a reference, is filled while the file is opened. The commands below an edit are given
-- back, and only their linters run again: their messages, hovers and definitions are at the new text's positions.

theorem edited (a : Nat) (h : a = 1) : 1 = a := by simp [h]

/-- The value. -/
def value : Nat := 5

section
variable (n : Nat)

theorem uses_value (h : n = value) : n = 5 := by simp [h, value]

theorem uses_theorem (h : n = value) : n + 0 = 5 := by
  have := uses_value n h
  omega
end

example : value = 5 := rfl
-- lsp-edits: next version, spliced
import Cached
-- spec 043 FR21: a linter's cache, a reference, is filled while the file is opened. The commands below an edit are given
-- back, and only their linters run again: their messages, hovers and definitions are at the new text's positions.

theorem edited (a : Nat) (h : a = 1) : 1 = a := by (simp [h])

/-- The value. -/
def value : Nat := 5

section
variable (n : Nat)

theorem uses_value (h : n = value) : n = 5 := by simp [h, value]

theorem uses_theorem (h : n = value) : n + 0 = 5 := by
  have := uses_value n h
  omega
end

example : value = 5 := rfl
-- lsp-edits: next version, spliced
import Cached
-- spec 043 FR21: a linter's cache, a reference, is filled while the file is opened. The commands below an edit are given
-- back, and only their linters run again: their messages, hovers and definitions are at the new text's positions.

theorem edited (a : Nat) (h : a = 1) : 1 = a := by
  simp [h]

/-- The value. -/
def value : Nat := 5

section
variable (n : Nat)

theorem uses_value (h : n = value) : n = 5 := by simp [h, value]

theorem uses_theorem (h : n = value) : n + 0 = 5 := by
  have := uses_value n h
  omega
end

example : value = 5 := rfl
-- lsp-edits: next version, spliced
import Cached
-- spec 043 FR21: a linter's cache, a reference, is filled while the file is opened. The commands below an edit are given
-- back, and only their linters run again: their messages, hovers and definitions are at the new text's positions.

theorem edited (a : Nat) (h : a = 1) : 1 = a := by
  -- lines
  simp [h]

/-- The value. -/
def value : Nat := 5

section
variable (n : Nat)

theorem uses_value (h : n = value) : n = 5 := by simp [h, value]

theorem uses_theorem (h : n = value) : n + 0 = 5 := by
  have := uses_value n h
  omega
end

example : value = 5 := rfl
-- lsp-edits: next version
import Cached
-- spec 043 FR21: a linter's cache, a reference, is filled while the file is opened. The commands below an edit are given
-- back, and only their linters run again: their messages, hovers and definitions are at the new text's positions.

theorem edited (a : Nat) (h : a = 1) : 1 = a := by
  -- lines
  simp [h]

/-- The value. -/
def value : Nat := 4 + 1

section
variable (n : Nat)

theorem uses_value (h : n = value) : n = 5 := by simp [h, value]

theorem uses_theorem (h : n = value) : n + 0 = 5 := by
  have := uses_value n h
  omega
end

example : value = 5 := rfl
-- lsp-edits: next version, spliced
import Cached
-- spec 043 FR21: a linter's cache, a reference, is filled while the file is opened. The commands below an edit are given
-- back, and only their linters run again: their messages, hovers and definitions are at the new text's positions.

theorem edited (a : Nat) (h : a = 1) : 1 = a := by
  simp [h]

/-- The value. -/
def value : Nat := 4 + 1

section
variable (n : Nat)

theorem uses_value (h : n = value) : n = 5 := by simp [h, value]

theorem uses_theorem (h : n = value) : n + 0 = 5 := by
  have := uses_value n h
  omega
end

example : value = 5 := rfl
-- lsp-edits: next version
import Cached
-- spec 043 FR21: a linter's cache, a reference, is filled while the file is opened. The commands below an edit are given
-- back, and only their linters run again: their messages, hovers and definitions are at the new text's positions.

theorem edited (a : Nat) (h : a = 1) : 1 = a := by simp [h]

/-- The value. -/
def value : Nat := 5

section
variable (n : Nat)

theorem uses_value (h : n = value) : n = 5 := by simp [h, value]

theorem uses_theorem (h : n = value) : n + 0 = 5 := by
  have := uses_value n h
  omega
end

example : value = 5 := rfl
