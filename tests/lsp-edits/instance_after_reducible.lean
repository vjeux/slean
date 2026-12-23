-- spec 023 FR38: an answer type class resolution kept is dropped when a definition it rests on gets
-- another reducibility. Only the attribute's line is edited: the commands before it, whose proof left
-- the instance unfound (or found it), are kept.
class Good (α : Type) : Prop where
  good : True
instance goodNat : Good Nat := ⟨trivial⟩
def f (_α : Type) (n : Nat) : Nat := n
theorem f_eq (α : Type) [Good α] (n : Nat) : f α n = n := rfl

set_option allowUnsafeReducibility true

def D := Nat
def first (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by first | simp only [f_eq, and_true] | (simp only [and_true]; rfl)⟩
def second (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by simp only [f_eq, and_true]; try rfl⟩
-- no attribute
theorem third (n : Nat) : f D n = n := by simp only [f_eq]
theorem fourth (n : Nat) (h : f D n = 1) : n = 1 := by simp_all only [f_eq]
-- lsp-edits: next version
-- spec 023 FR38: an answer type class resolution kept is dropped when a definition it rests on gets
-- another reducibility. Only the attribute's line is edited: the commands before it, whose proof left
-- the instance unfound (or found it), are kept.
class Good (α : Type) : Prop where
  good : True
instance goodNat : Good Nat := ⟨trivial⟩
def f (_α : Type) (n : Nat) : Nat := n
theorem f_eq (α : Type) [Good α] (n : Nat) : f α n = n := rfl

set_option allowUnsafeReducibility true

def D := Nat
def first (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by first | simp only [f_eq, and_true] | (simp only [and_true]; rfl)⟩
def second (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by simp only [f_eq, and_true]; try rfl⟩
attribute [reducible] D
theorem third (n : Nat) : f D n = n := by simp only [f_eq]
theorem fourth (n : Nat) (h : f D n = 1) : n = 1 := by simp_all only [f_eq]
-- lsp-edits: next version
-- spec 023 FR38: an answer type class resolution kept is dropped when a definition it rests on gets
-- another reducibility. Only the attribute's line is edited: the commands before it, whose proof left
-- the instance unfound (or found it), are kept.
class Good (α : Type) : Prop where
  good : True
instance goodNat : Good Nat := ⟨trivial⟩
def f (_α : Type) (n : Nat) : Nat := n
theorem f_eq (α : Type) [Good α] (n : Nat) : f α n = n := rfl

set_option allowUnsafeReducibility true

def D := Nat
def first (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by first | simp only [f_eq, and_true] | (simp only [and_true]; rfl)⟩
def second (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by simp only [f_eq, and_true]; try rfl⟩
-- no attribute
theorem third (n : Nat) : f D n = n := by simp only [f_eq]
theorem fourth (n : Nat) (h : f D n = 1) : n = 1 := by simp_all only [f_eq]
-- lsp-edits: next version
-- spec 023 FR38: an answer type class resolution kept is dropped when a definition it rests on gets
-- another reducibility. Only the attribute's line is edited: the commands before it, whose proof left
-- the instance unfound (or found it), are kept.
class Good (α : Type) : Prop where
  good : True
instance goodNat : Good Nat := ⟨trivial⟩
def f (_α : Type) (n : Nat) : Nat := n
theorem f_eq (α : Type) [Good α] (n : Nat) : f α n = n := rfl

set_option allowUnsafeReducibility true

def D := Nat
def first (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by first | simp only [f_eq, and_true] | (simp only [and_true]; rfl)⟩
def second (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by simp only [f_eq, and_true]; try rfl⟩
attribute [irreducible] D
theorem third (n : Nat) : f D n = n := by simp only [f_eq]
theorem fourth (n : Nat) (h : f D n = 1) : n = 1 := by simp_all only [f_eq]
-- lsp-edits: next version
-- spec 023 FR38: an answer type class resolution kept is dropped when a definition it rests on gets
-- another reducibility. Only the attribute's line is edited: the commands before it, whose proof left
-- the instance unfound (or found it), are kept.
class Good (α : Type) : Prop where
  good : True
instance goodNat : Good Nat := ⟨trivial⟩
def f (_α : Type) (n : Nat) : Nat := n
theorem f_eq (α : Type) [Good α] (n : Nat) : f α n = n := rfl

set_option allowUnsafeReducibility true

def D := Nat
def first (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by first | simp only [f_eq, and_true] | (simp only [and_true]; rfl)⟩
def second (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by simp only [f_eq, and_true]; try rfl⟩
attribute [reducible] D
theorem third (n : Nat) : f D n = n := by simp only [f_eq]
theorem fourth (n : Nat) (h : f D n = 1) : n = 1 := by simp_all only [f_eq]
-- lsp-edits: next version
-- spec 023 FR38: an answer type class resolution kept is dropped when a definition it rests on gets
-- another reducibility. Only the attribute's line is edited: the commands before it, whose proof left
-- the instance unfound (or found it), are kept.
class Good (α : Type) : Prop where
  good : True
instance goodNat : Good Nat := ⟨trivial⟩
def f (_α : Type) (n : Nat) : Nat := n
theorem f_eq (α : Type) [Good α] (n : Nat) : f α n = n := rfl

set_option allowUnsafeReducibility true

@[reducible] def D := Nat
def first (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by first | simp only [f_eq, and_true] | (simp only [and_true]; rfl)⟩
def second (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by simp only [f_eq, and_true]; try rfl⟩
-- no attribute
theorem third (n : Nat) : f D n = n := by simp only [f_eq]
theorem fourth (n : Nat) (h : f D n = 1) : n = 1 := by simp_all only [f_eq]
-- lsp-edits: next version
-- spec 023 FR38: an answer type class resolution kept is dropped when a definition it rests on gets
-- another reducibility. Only the attribute's line is edited: the commands before it, whose proof left
-- the instance unfound (or found it), are kept.
class Good (α : Type) : Prop where
  good : True
instance goodNat : Good Nat := ⟨trivial⟩
def f (_α : Type) (n : Nat) : Nat := n
theorem f_eq (α : Type) [Good α] (n : Nat) : f α n = n := rfl

set_option allowUnsafeReducibility true

@[reducible] def D := Nat
def first (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by first | simp only [f_eq, and_true] | (simp only [and_true]; rfl)⟩
def second (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by simp only [f_eq, and_true]; try rfl⟩
attribute [semireducible] D
theorem third (n : Nat) : f D n = n := by simp only [f_eq]
theorem fourth (n : Nat) (h : f D n = 1) : n = 1 := by simp_all only [f_eq]
-- lsp-edits: next version
-- spec 023 FR38: an answer type class resolution kept is dropped when a definition it rests on gets
-- another reducibility. Only the attribute's line is edited: the commands before it, whose proof left
-- the instance unfound (or found it), are kept.
class Good (α : Type) : Prop where
  good : True
instance goodNat : Good Nat := ⟨trivial⟩
def f (_α : Type) (n : Nat) : Nat := n
theorem f_eq (α : Type) [Good α] (n : Nat) : f α n = n := rfl

set_option allowUnsafeReducibility true

@[reducible] def D := Nat
def first (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by first | simp only [f_eq, and_true] | (simp only [and_true]; rfl)⟩
def second (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by simp only [f_eq, and_true]; try rfl⟩
attribute [irreducible] D
theorem third (n : Nat) : f D n = n := by simp only [f_eq]
theorem fourth (n : Nat) (h : f D n = 1) : n = 1 := by simp_all only [f_eq]
-- lsp-edits: next version
-- spec 023 FR38: an answer type class resolution kept is dropped when a definition it rests on gets
-- another reducibility. Only the attribute's line is edited: the commands before it, whose proof left
-- the instance unfound (or found it), are kept.
class Good (α : Type) : Prop where
  good : True
instance goodNat : Good Nat := ⟨trivial⟩
def f (_α : Type) (n : Nat) : Nat := n
theorem f_eq (α : Type) [Good α] (n : Nat) : f α n = n := rfl

set_option allowUnsafeReducibility true

@[reducible] def D := Nat
def first (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by first | simp only [f_eq, and_true] | (simp only [and_true]; rfl)⟩
def second (n : Nat) : { m : Nat // f D m = m ∧ True } := ⟨n, by simp only [f_eq, and_true]; try rfl⟩
-- no attribute
theorem third (n : Nat) : f D n = n := by simp only [f_eq]
theorem fourth (n : Nat) (h : f D n = 1) : n = 1 := by simp_all only [f_eq]
