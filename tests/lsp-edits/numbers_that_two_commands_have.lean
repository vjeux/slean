-- spec 043 FR38: an example takes more fresh names than before, or fewer. The commands below it are given back with the numbers that their variables had, and by now the
-- example's own have the same, or those of another command: all uses of each are its own, also once they were given back twice, and once one of them is edited itself.
section
variable (n : Nat) (hn : 0 < n)
example (v0 v1 : Nat) (h : v0 = v1) : v1 = v0 := h.symm
theorem of_two (m k : Nat) (h : m = k) : k = m := h.symm
theorem by_steps (a b : Nat) (h : a = b) : b = a := by
  have turned := h
  exact turned.symm
def sum : Nat → Nat → Nat
  | x, y => x + y
include hn in
theorem not_zero : n ≠ 0 := by
  intro h
  omega
end
example (p q : Nat) : p + q = q + p := by
  induction p with
  | zero => omega
  | succ n ih => omega
structure Pair where
  first : Nat
  second : Nat
def Pair.swap (p : Pair) : Pair :=
  let ⟨one, two⟩ := p
  { first := two, second := one }
-- lsp-edits: next version, spliced
-- spec 043 FR38: an example takes more fresh names than before, or fewer. The commands below it are given back with the numbers that their variables had, and by now the
-- example's own have the same, or those of another command: all uses of each are its own, also once they were given back twice, and once one of them is edited itself.
section
variable (n : Nat) (hn : 0 < n)
example (v0 v1 v2 v3 v4 v5 v6 : Nat) (h : v0 = v1) (g : v1 = v2) : v2 + v3 + v4 + v5 + v6 = v0 + v3 + v4 + v5 + v6 := by
  have both := h.trans g
  rw [both]
theorem of_two (m k : Nat) (h : m = k) : k = m := h.symm
theorem by_steps (a b : Nat) (h : a = b) : b = a := by
  have turned := h
  exact turned.symm
def sum : Nat → Nat → Nat
  | x, y => x + y
include hn in
theorem not_zero : n ≠ 0 := by
  intro h
  omega
end
example (p q : Nat) : p + q = q + p := by
  induction p with
  | zero => omega
  | succ n ih => omega
structure Pair where
  first : Nat
  second : Nat
def Pair.swap (p : Pair) : Pair :=
  let ⟨one, two⟩ := p
  { first := two, second := one }
-- lsp-edits: next version, spliced
-- spec 043 FR38: an example takes more fresh names than before, or fewer. The commands below it are given back with the numbers that their variables had, and by now the
-- example's own have the same, or those of another command: all uses of each are its own, also once they were given back twice, and once one of them is edited itself.
section
variable (n : Nat) (hn : 0 < n)
example (v0 : Nat) : v0 = v0 := by
  rw [Nat.add_zero v0 |>.symm]
theorem of_two (m k : Nat) (h : m = k) : k = m := h.symm
theorem by_steps (a b : Nat) (h : a = b) : b = a := by
  have turned := h
  exact turned.symm
def sum : Nat → Nat → Nat
  | x, y => x + y
include hn in
theorem not_zero : n ≠ 0 := by
  intro h
  omega
end
example (p q : Nat) : p + q = q + p := by
  induction p with
  | zero => omega
  | succ n ih => omega
structure Pair where
  first : Nat
  second : Nat
def Pair.swap (p : Pair) : Pair :=
  let ⟨one, two⟩ := p
  { first := two, second := one }
-- lsp-edits: next version, spliced
-- spec 043 FR38: an example takes more fresh names than before, or fewer. The commands below it are given back with the numbers that their variables had, and by now the
-- example's own have the same, or those of another command: all uses of each are its own, also once they were given back twice, and once one of them is edited itself.
section
variable (n : Nat) (hn : 0 < n)

example (v0 v1 v2 v3 : Nat) (h : v0 = v1) : v1 + v2 + v3 = v0 + v2 + v3 := by
  have turned := h
  rw [turned]
theorem of_two (m k : Nat) (h : m = k) : k = m := h.symm
theorem by_steps (a b : Nat) (h : a = b) : b = a := by
  have turned := h
  exact turned.symm
def sum : Nat → Nat → Nat
  | x, y => x + y
include hn in
theorem not_zero : n ≠ 0 := by
  intro h
  omega
end
example (p q : Nat) : p + q = q + p := by
  induction p with
  | zero => omega
  | succ n ih => omega
structure Pair where
  first : Nat
  second : Nat
def Pair.swap (p : Pair) : Pair :=
  let ⟨one, two⟩ := p
  { first := two, second := one }
-- lsp-edits: next version, spliced
-- spec 043 FR38: an example takes more fresh names than before, or fewer. The commands below it are given back with the numbers that their variables had, and by now the
-- example's own have the same, or those of another command: all uses of each are its own, also once they were given back twice, and once one of them is edited itself.
section
variable (n : Nat) (hn : 0 < n)

example (v0 v1 v2 v3 : Nat) (h : v0 = v1) : v1 + v2 + v3 = v0 + v2 + v3 := by
  have turned := h
  rw [turned]
theorem of_two (m k : Nat) (h : m = k) : k = m := h.symm
theorem by_steps (a b : Nat) (h : a = b) : b = a := by
  have turned := h
  exact turned.symm
def sum : Nat → Nat → Nat
  | x, y => x + y
include hn in
theorem not_zero : n ≠ 0 := by
  intro is_zero
  have other := hn
  rw [is_zero] at other
  omega
end
example (p q : Nat) : p + q = q + p := by
  induction p with
  | zero => omega
  | succ n ih => omega
structure Pair where
  first : Nat
  second : Nat
def Pair.swap (p : Pair) : Pair :=
  let ⟨one, two⟩ := p
  { first := two, second := one }
