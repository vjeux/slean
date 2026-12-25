-- spec 043 FR24: `panic!`, `unreachable!` and `assert!` write the line that they stand on into the term. An edit above
-- that moves the lines has such a definition elaborated again; one that doesn't leaves it as it is.
theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp hq

def panics (n : Nat) : Nat := if n = 0 then panic! "zero" else n
def is_unreachable (n : Nat) : Nat := if n = 0 then unreachable! else n
def asserts (n : Nat) : Nat :=
  assert! n > 1
  n

theorem says_it (n : Nat) (h : n ≠ 0) : panics n = n := by simp [panics, h]
-- incr-edits: next version (spliced)
-- spec 043 FR24: `panic!`, `unreachable!` and `assert!` write the line that they stand on into the term. An edit above
-- that moves the lines has such a definition elaborated again; one that doesn't leaves it as it is.
theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro (id hp) hq

def panics (n : Nat) : Nat := if n = 0 then panic! "zero" else n
def is_unreachable (n : Nat) : Nat := if n = 0 then unreachable! else n
def asserts (n : Nat) : Nat :=
  assert! n > 1
  n

theorem says_it (n : Nat) (h : n ≠ 0) : panics n = n := by simp [panics, h]
-- incr-edits: next version (declined)
-- spec 043 FR24: `panic!`, `unreachable!` and `assert!` write the line that they stand on into the term. An edit above
-- that moves the lines has such a definition elaborated again; one that doesn't leaves it as it is.
theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro
  hp
  hq

def panics (n : Nat) : Nat := if n = 0 then panic! "zero" else n
def is_unreachable (n : Nat) : Nat := if n = 0 then unreachable! else n
def asserts (n : Nat) : Nat :=
  assert! n > 1
  n

theorem says_it (n : Nat) (h : n ≠ 0) : panics n = n := by simp [panics, h]
-- incr-edits: next version (spliced)
-- spec 043 FR24: `panic!`, `unreachable!` and `assert!` write the line that they stand on into the term. An edit above
-- that moves the lines has such a definition elaborated again; one that doesn't leaves it as it is.
theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro
  (id hp)
  hq

def panics (n : Nat) : Nat := if n = 0 then panic! "zero" else n
def is_unreachable (n : Nat) : Nat := if n = 0 then unreachable! else n
def asserts (n : Nat) : Nat :=
  assert! n > 1
  n

theorem says_it (n : Nat) (h : n ≠ 0) : panics n = n := by simp [panics, h]
-- incr-edits: next version (declined)
-- spec 043 FR24: `panic!`, `unreachable!` and `assert!` write the line that they stand on into the term. An edit above
-- that moves the lines has such a definition elaborated again; one that doesn't leaves it as it is.
theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp hq

def panics (n : Nat) : Nat := if n = 0 then panic! "zero" else n
def is_unreachable (n : Nat) : Nat := if n = 0 then unreachable! else n
def asserts (n : Nat) : Nat :=
  assert! n > 1
  n

theorem says_it (n : Nat) (h : n ≠ 0) : panics n = n := by simp [panics, h]
