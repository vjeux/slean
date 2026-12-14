-- spec 030 FR18: a proof's `simp [f]` realizes `f`'s equation lemmas, whose entries in the tag
-- extensions (`protectedExt`, `auxRecExt`, …) and `backward.defeq` a realization writes outside the
-- command's recording; made `sorry`, the proof realizes none. The states tell which keys differ
-- (none but the lemmas'), so the later commands, which read none of them, are not elaborated again.
def f : Nat → List Nat
  | 0 => []
  | n + 1 => n :: f n

theorem t (n : Nat) : (f (n + 1)).length = (f n).length + 1 := by
  simp [f]

theorem u : (f 3).length = (f 2).length + 1 := t 2

#check u
-- daemon-check: next version, answered fast
-- spec 030 FR18: a proof's `simp [f]` realizes `f`'s equation lemmas, whose entries in the tag
-- extensions (`protectedExt`, `auxRecExt`, …) and `backward.defeq` a realization writes outside the
-- command's recording; made `sorry`, the proof realizes none. The states tell which keys differ
-- (none but the lemmas'), so the later commands, which read none of them, are not elaborated again.
def f : Nat → List Nat
  | 0 => []
  | n + 1 => n :: f n

theorem t (n : Nat) : (f (n + 1)).length = (f n).length + 1 := by
  sorry

theorem u : (f 3).length = (f 2).length + 1 := t 2

#check u
-- daemon-check: next version, answered fast
-- spec 030 FR18: a proof's `simp [f]` realizes `f`'s equation lemmas, whose entries in the tag
-- extensions (`protectedExt`, `auxRecExt`, …) and `backward.defeq` a realization writes outside the
-- command's recording; made `sorry`, the proof realizes none. The states tell which keys differ
-- (none but the lemmas'), so the later commands, which read none of them, are not elaborated again.
def f : Nat → List Nat
  | 0 => []
  | n + 1 => n :: f n

theorem t (n : Nat) : (f (n + 1)).length = (f n).length + 1 := by
  simp [f]

theorem u : (f 3).length = (f 2).length + 1 := t 2

#check u
