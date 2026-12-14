-- spec 030 FR18: a proof's `match` makes a matcher (`t.match_1`), with its reducibility and
-- inlining; made `sorry`, the proof makes none. Matcher infos, reducibility and inlining are read
-- by name (`getMatcherInfo?`, `getReducibilityStatusCore`, `EnumAttributes.getValue` and
-- `setValue`), so the later commands, which make and read matchers of their own, are not
-- elaborated again.
def g : Nat → Nat
  | 0 => 1
  | n + 1 => n

theorem t (n : Nat) : g (n + 1) = n := by
  match n with
  | 0 => rfl
  | k + 1 => rfl

def h (x : Option Nat) : Nat :=
  match x with
  | some y => y
  | none => 0

example : h (some 3) = 3 := rfl
-- daemon-check: next version, answered fast
-- spec 030 FR18: a proof's `match` makes a matcher (`t.match_1`), with its reducibility and
-- inlining; made `sorry`, the proof makes none. Matcher infos, reducibility and inlining are read
-- by name (`getMatcherInfo?`, `getReducibilityStatusCore`, `EnumAttributes.getValue` and
-- `setValue`), so the later commands, which make and read matchers of their own, are not
-- elaborated again.
def g : Nat → Nat
  | 0 => 1
  | n + 1 => n

theorem t (n : Nat) : g (n + 1) = n := by
  sorry

def h (x : Option Nat) : Nat :=
  match x with
  | some y => y
  | none => 0

example : h (some 3) = 3 := rfl
