-- spec 043 FR37, FR24: letters that are typed above other tactics. Where they don't parse, the parser gives up in the middle of a line further down, and the
-- next command begins there: `variable`, whose binders move with it. What stands below is given back, and a variable's name still leads to its binder.
def f (n : Nat) : Nat := n
section
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
-- What the commands below take.
variable (c : Nat) [NeZero c] {d : Nat}
theorem behind (h : c = d) : f c = f d := by
  skip
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
theorem positive : 0 < f c := by simpa using Nat.pos_of_neZero c
end
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37, FR24: letters that are typed above other tactics. Where they don't parse, the parser gives up in the middle of a line further down, and the
-- next command begins there: `variable`, whose binders move with it. What stands below is given back, and a variable's name still leads to its binder.
def f (n : Nat) : Nat := n
section
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  s
  simp [h]
-- What the commands below take.
variable (c : Nat) [NeZero c] {d : Nat}
theorem behind (h : c = d) : f c = f d := by
  skip
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
theorem positive : 0 < f c := by simpa using Nat.pos_of_neZero c
end
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 6
-- spec 043 FR37, FR24: letters that are typed above other tactics. Where they don't parse, the parser gives up in the middle of a line further down, and the
-- next command begins there: `variable`, whose binders move with it. What stands below is given back, and a variable's name still leads to its binder.
def f (n : Nat) : Nat := n
section
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  si
  simp [h]
-- What the commands below take.
variable (c : Nat) [NeZero c] {d : Nat}
theorem behind (h : c = d) : f c = f d := by
  skip
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
theorem positive : 0 < f c := by simpa using Nat.pos_of_neZero c
end
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 6
-- spec 043 FR37, FR24: letters that are typed above other tactics. Where they don't parse, the parser gives up in the middle of a line further down, and the
-- next command begins there: `variable`, whose binders move with it. What stands below is given back, and a variable's name still leads to its binder.
def f (n : Nat) : Nat := n
section
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  sim
  simp [h]
-- What the commands below take.
variable (c : Nat) [NeZero c] {d : Nat}
theorem behind (h : c = d) : f c = f d := by
  skip
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
theorem positive : 0 < f c := by simpa using Nat.pos_of_neZero c
end
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 6
-- spec 043 FR37, FR24: letters that are typed above other tactics. Where they don't parse, the parser gives up in the middle of a line further down, and the
-- next command begins there: `variable`, whose binders move with it. What stands below is given back, and a variable's name still leads to its binder.
def f (n : Nat) : Nat := n
section
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [
  skip <;> simp [h]
-- What the commands below take.
variable (c : Nat) [NeZero c] {d : Nat}
theorem behind (h : c = d) : f c = f d := by
  skip
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
theorem positive : 0 < f c := by simpa using Nat.pos_of_neZero c
end
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 7
-- spec 043 FR37, FR24: letters that are typed above other tactics. Where they don't parse, the parser gives up in the middle of a line further down, and the
-- next command begins there: `variable`, whose binders move with it. What stands below is given back, and a variable's name still leads to its binder.
def f (n : Nat) : Nat := n
section
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [h
  skip <;> simp [h]
-- What the commands below take.
variable (c : Nat) [NeZero c] {d : Nat}
theorem behind (h : c = d) : f c = f d := by
  skip
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
theorem positive : 0 < f c := by simpa using Nat.pos_of_neZero c
end
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 7
-- spec 043 FR37, FR24: letters that are typed above other tactics. Where they don't parse, the parser gives up in the middle of a line further down, and the
-- next command begins there: `variable`, whose binders move with it. What stands below is given back, and a variable's name still leads to its binder.
def f (n : Nat) : Nat := n
section
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [h, f
  skip <;> simp [h]
-- What the commands below take.
variable (c : Nat) [NeZero c] {d : Nat}
theorem behind (h : c = d) : f c = f d := by
  skip
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
theorem positive : 0 < f c := by simpa using Nat.pos_of_neZero c
end
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37, FR24: letters that are typed above other tactics. Where they don't parse, the parser gives up in the middle of a line further down, and the
-- next command begins there: `variable`, whose binders move with it. What stands below is given back, and a variable's name still leads to its binder.
def f (n : Nat) : Nat := n
section
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [h, f]
  skip <;> simp [h]
-- What the commands below take.
variable (c : Nat) [NeZero c] {d : Nat}
theorem behind (h : c = d) : f c = f d := by
  skip
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
theorem positive : 0 < f c := by simpa using Nat.pos_of_neZero c
end
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version, spliced 7
-- spec 043 FR37, FR24: letters that are typed above other tactics. Where they don't parse, the parser gives up in the middle of a line further down, and the
-- next command begins there: `variable`, whose binders move with it. What stands below is given back, and a variable's name still leads to its binder.
def f (n : Nat) : Nat := n
section
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  first | rfl |

  skip <;> simp [h]
-- What the commands below take.
variable (c : Nat) [NeZero c] {d : Nat}
theorem behind (h : c = d) : f c = f d := by
  skip
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
theorem positive : 0 < f c := by simpa using Nat.pos_of_neZero c
end
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37, FR24: letters that are typed above other tactics. Where they don't parse, the parser gives up in the middle of a line further down, and the
-- next command begins there: `variable`, whose binders move with it. What stands below is given back, and a variable's name still leads to its binder.
def f (n : Nat) : Nat := n
section
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  first | rfl | s

  skip <;> simp [h]
-- What the commands below take.
variable (c : Nat) [NeZero c] {d : Nat}
theorem behind (h : c = d) : f c = f d := by
  skip
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
theorem positive : 0 < f c := by simpa using Nat.pos_of_neZero c
end
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
-- lsp-edits: next version
-- spec 043 FR37, FR24: letters that are typed above other tactics. Where they don't parse, the parser gives up in the middle of a line further down, and the
-- next command begins there: `variable`, whose binders move with it. What stands below is given back, and a variable's name still leads to its binder.
def f (n : Nat) : Nat := n
section
theorem first (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
-- What the commands below take.
variable (c : Nat) [NeZero c] {d : Nat}
theorem behind (h : c = d) : f c = f d := by
  skip
  simp [h]
@[simp] theorem marked (a : Nat) : f a = a := rfl
theorem positive : 0 < f c := by simpa using Nat.pos_of_neZero c
end
theorem last (a b : Nat) (h : a = b) : f a = f b := by
  simp [h]
#print axioms last
