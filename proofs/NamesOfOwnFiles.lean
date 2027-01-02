/-!
# Which modules with files of their own have a name (`engines/slean-pack/src/own_names.rs`, `together.rs`, spec 012 FR45)

In a project that's being built each module is in a file of its own, and an import has thousands of these. Whoever looks for a name can't ask each file. So a process has one table of all the modules
that it has met with such a file: by half of a name's hash, which modules have a constant or a function with such a name. An import takes of what it finds there the modules that are its own, and asks
their files. A module's file is entered once, by the first import that has it.

What has to hold, for any number of threads that enter files and look for names, in whatever order:

* `Part.finds`: **whoever looks for a half finds each module that was entered with it before.** Nobody who looks has a lock, or waits; and what others write meanwhile he may see or not, each place by
  itself.
* `Part.each_once`: he finds no module twice. `Part.only_entered`: and none that wasn't entered with that half.
* `Part.has_room`: each entry finds a free place (`expect("a table with room")`).
* `Part.several_right`: the halves that are said to be several modules' are those that were entered for two modules at least.
* `asks_all`: so an import that asks only those files that the table says, and those of packages, finds whatever it would find in all of its files.
* `two_are_told`: and each name that two modules of an import have, wherever these are, is among those that it's told to have twice (`Together::of_two`).
* `Listed.same_names`: of a module outside the module system an import finds just the names that Lean's has of it, which goes by the module's `extraConstNames`, if its file says that it goes by its
  functions; and `Listed.stays_if_listed`: of a name that two modules have, a function that's a constant of its module as well is told where Lean's import meets it. `Controls`: what the file said until
  Jan 2, 2027 wasn't so of a module as Lean writes it, and an import that asks no list finds a name that Lean's doesn't.

| here | in the code | as read |
|---|---|---|
| `Drawn` | `engines/slean-pack/src/own_names.rs` `first_of` | `7a0cbd26` |
| `place` | `engines/slean-pack/src/own_names.rs` `slots_of` | `d2aad382` |
| `entry`, `entry_says` | `engines/slean-pack/src/own_names.rs` `half_of` | `828976b2` |
| `free`, `put` | `engines/slean-pack/src/own_names.rs` `put` | `bccefb6b` |
| `size` | `engines/slean-pack/src/own_names.rs` `slots` | `dd68f620` |
| `copy` | `engines/slean-pack/src/own_names.rs` `Part::grown` | `0d39005c` |
| `Step` | `engines/slean-pack/src/own_names.rs` `Part::enter` | `c9cdffac` |
| `Sees`, `found` | `engines/slean-pack/src/own_names.rs` `Part::with` | `2186e4ca` |
| a half is always in one part | `engines/slean-pack/src/own_names.rs` `part` | `fc8f36ba` |
| the same | `engines/slean-pack/src/own_names.rs` `Modules::with` | `26e3d8e7` |
| the same | `engines/slean-pack/src/own_names.rs` `Modules::enter` | `612d59ff` |
| `Part.several` | `engines/slean-pack/src/own_names.rs` `Modules::several` | `89639fab` |
| `Import.entered` | `engines/slean-pack/src/own_names.rs` `entered` | `38475e65` |
| the same: the halves of all names of a file | `engines/slean-pack/src/form/read.rs` `Form::halves` | `2a7ba42e` |
| `Import`: each own file with its module, each module once; the packages' files in some order, whichever that is | `engines/slean-pack/src/together.rs` `Together::of` | `c38e9756` |
| `Import.ownWith` | `engines/slean-pack/src/together.rs` `Together::own_with` | `31fd0b34` |
| `Import.asks` | `engines/slean-pack/src/together.rs` `Together::may_have` | `1c346211` |
| `asks_all`: one name | `engines/slean-pack/src/together.rs` `Together::any` | `5111b285` |
| `asks_all`: all with some hashes | `engines/slean-pack/src/together.rs` `Together::with` | `3885cdd4` |
| `Import.two` | `engines/slean-pack/src/together.rs` `Together::of_two` | `6017aa6a` |
| `Import.beside` | `engines/slean-pack/src/together.rs` `Together::beside` | `64fe47d0` |
| `shared_same`: which way it's found | `engines/slean-pack/src/together.rs` `Together::shared_with` | `82b48422` |
| `Import.inBoth` | `engines/slean-pack/src/together.rs` `in_both` | `6675ef47` |
| `Listed.GoesBy` | `engines/slean-pack/src/form/agree.rs` `go_by_functions` | `11d9e5d3` |
| `Listed.found`: which functions an import finds of a module | `engines/slean-pack/src/together.rs` `File::module_of_function` | `4f967015` |
| `Listed.stays` | `engines/slean-pack/src/together.rs` `Together::once` | `65f3e112` |
| the same: whether the list names one | `engines/slean-pack/src/together.rs` `Together::lists_all_the_same` | `1249080f` |
| which list that is | `ports/slean-lean/src/env/import_walk.rs` `Whole::by_name` | `194d2bcb` |

What's taken for granted: Rust's `Mutex`, `OnceLock` and atomics do what their documentation says. All that's in a part is written by whoever has its lock, so the writes have one order, and each here
has its time. Whoever has read what a `Release` store wrote, by an `Acquire` load, has all that was written before; of whatever comes later he may see the old value, at each place by itself. There are
fewer than 2^32 - 1 modules' names, and a part has fewer than 2^27 entries (its 21 tables). What a file has is fixed by what stands for it, a hash of its front, which has a checksum of each piece.
-/

set_option linter.unusedSectionVars false

namespace NamesOfOwnFiles

/-! ## One table -/

/-- An entry: half a hash, and the number of a module. -/
abbrev Entry := Nat × Nat

/-- A table by its slots; `none` is a free one. -/
abbrev Table := Nat → Option Entry

/-- The entry as a number, which is never 0. -/
def entry (e : Entry) : Nat := e.1 * 2 ^ 32 + (e.2 + 1)

/-- Both can be read of it again. -/
theorem entry_says (e : Entry) (h : e.2 + 1 < 2 ^ 32) : entry e ≠ 0 ∧ entry e / 2 ^ 32 = e.1 ∧ entry e % 2 ^ 32 - 1 = e.2 := by
  unfold entry; omega

/-- What a process draws: the slot in which an entry of a half is looked for first, in tables of any size. Whoever writes a file doesn't know it (spec 017 FR51). It can be any function: all that follows holds for each. -/
class Drawn where
  first : Nat → Nat

variable [Drawn]

/-- The `i`-th slot in which an entry with half `half` can be, of `n`. (`n` is a power of two: `& (n - 1)`.) -/
def place (n half i : Nat) : Nat := (Drawn.first half + i) % n

/-- The first free one, from the `i`-th on. -/
def free (n : Nat) (T : Table) (half : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, i => if T (place n half i) = none then some i else free n T half k (i + 1)

def set (T : Table) (p : Nat) (e : Entry) : Table := fun q => if q = p then some e else T q

/-- Puts `e` into `T`: as it is if there's no room. -/
def put (n : Nat) (T : Table) (e : Entry) : Table :=
  match free n T e.1 n 0 with
  | some i => set T (place n e.1 i) e
  | none => T

/-- How many of the first `k` slots have something. -/
def used (T : Table) : Nat → Nat
  | 0 => 0
  | k + 1 => used T k + if T k = none then 0 else 1

theorem used_le (T : Table) (k) : used T k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => unfold used; split <;> omega

theorem used_set {T : Table} {p e} (hp : T p = none) : ∀ k, used (set T p e) k = used T k + if p < k then 1 else 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold used; rw [ih]
    by_cases h : k = p
    · subst h; simp [set, hp]
    · simp only [set, ite_eq_right h]
      have : p < k + 1 ↔ p < k := by omega
      simp only [this]; omega

/-- Where fewer than all are used one is free. -/
theorem some_free {T : Table} : ∀ {k}, used T k < k → ∃ p, p < k ∧ T p = none := by
  intro k
  induction k with
  | zero => intro h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro h
    by_cases hk : T k = none
    · exact ⟨k, Nat.lt_succ_self _, hk⟩
    · unfold used at h; rw [ite_eq_right hk] at h
      obtain ⟨p, h1, h2⟩ := ih (by omega)
      exact ⟨p, Nat.lt_succ_of_lt h1, h2⟩

theorem place_lt {n : Nat} (hn : 0 < n) (half i) : place n half i < n := Nat.mod_lt _ hn

/-- Each slot is one of an entry's. -/
theorem place_hits {n p : Nat} (hp : p < n) (half : Nat) : ∃ i, i < n ∧ place n half i = p := by
  have hn : 0 < n := by omega
  unfold place
  generalize Drawn.first half = half
  have h1 := Nat.mod_lt half hn
  refine ⟨(p + (n - half % n)) % n, Nat.mod_lt _ hn, ?_⟩
  rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm half p, Nat.add_assoc]
  have h2 : half + (n - half % n) = n * (half / n + 1) := by
    have := Nat.div_add_mod half n
    rw [Nat.mul_succ]; omega
  rw [h2, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hp

theorem place_inj {n half i j : Nat} (hi : i < n) (hj : j < n) (h : place n half i = place n half j) : i = j := by
  unfold place at h
  generalize Drawn.first half = half at h
  have h1 := Nat.div_add_mod (half + i) n
  have h2 := Nat.div_add_mod (half + j) n
  rw [h] at h1
  generalize (half + i) / n = x at h1
  generalize (half + j) / n = y at h2
  rcases Nat.lt_trichotomy x y with h4 | h4 | h4
  · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h4); rw [Nat.mul_succ] at this; omega
  · subst h4; omega
  · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h4); rw [Nat.mul_succ] at this; omega

theorem free_some {n T half} : ∀ {k i r}, free n T half k i = some r →
    i ≤ r ∧ r < i + k ∧ T (place n half r) = none ∧ ∀ j, i ≤ j → j < r → T (place n half j) ≠ none := by
  intro k
  induction k with
  | zero => intro i r h; cases h
  | succ k ih =>
    intro i r h
    unfold free at h
    split at h
    · rename_i h1; cases h; exact ⟨Nat.le_refl _, by omega, h1, fun j h2 h3 => by omega⟩
    · rename_i h1
      obtain ⟨h2, h3, h4, h5⟩ := ih h
      refine ⟨by omega, by omega, h4, fun j h6 h7 => ?_⟩
      rcases Nat.eq_or_lt_of_le h6 with h8 | h8
      · subst h8; exact h1
      · exact h5 j h8 h7

theorem free_none {n T half} : ∀ {k i}, free n T half k i = none → ∀ j, i ≤ j → j < i + k → T (place n half j) ≠ none := by
  intro k
  induction k with
  | zero => intro i _ j h1 h2; omega
  | succ k ih =>
    intro i h j h1 h2
    unfold free at h
    split at h
    · cases h
    · rename_i h3
      rcases Nat.eq_or_lt_of_le h1 with h8 | h8
      · subst h8; exact h3
      · exact ih h j h8 (by omega)

/-- `e` is in `T` where whoever looks for its half comes by: all slots before that one have something. -/
def Has (n : Nat) (T : Table) (e : Entry) : Prop := ∃ i, i < n ∧ T (place n e.1 i) = some e ∧ ∀ j, j < i → T (place n e.1 j) ≠ none

/-- A table that's right: each entry is where it's looked for, and at one place. -/
structure Right (n : Nat) (T : Table) : Prop where
  pos : 0 < n
  has : ∀ p e, p < n → T p = some e → Has n T e
  once : ∀ p q e, p < n → q < n → T p = some e → T q = some e → p = q

/-- There's room for one more where not all are used. -/
theorem room {n T} (half : Nat) (h : used T n < n) : ∃ i, free n T half n 0 = some i := by
  cases h1 : free n T half n 0 with
  | some i => exact ⟨i, rfl⟩
  | none =>
    obtain ⟨p, h2, h3⟩ := some_free h
    obtain ⟨i, h4, h5⟩ := place_hits h2 half
    exact absurd (h5 ▸ h3) (free_none h1 i (Nat.zero_le _) (by omega))

theorem Has.mono {n T T' e} (h : Has n T e) (hm : ∀ p x, T p = some x → T' p = some x) : Has n T' e := by
  obtain ⟨i, h1, h2, h3⟩ := h
  refine ⟨i, h1, hm _ _ h2, fun j hj => ?_⟩
  cases h4 : T (place n e.1 j) with
  | none => exact absurd h4 (h3 j hj)
  | some x => rw [hm _ _ h4]; intro h5; cases h5

/-- What putting an entry in does. -/
theorem put_right {n T e} (h : Right n T) (hr : used T n < n) (hn : ∀ p, p < n → T p ≠ some e) :
    Right n (put n T e) ∧ Has n (put n T e) e ∧ (∀ p x, T p = some x → put n T e p = some x) ∧ used (put n T e) n = used T n + 1 ∧
      ∀ p x, put n T e p = some x → T p = some x ∨ x = e := by
  obtain ⟨i, hi⟩ := room e.1 hr
  obtain ⟨_, h2, h3, h4⟩ := free_some hi
  have hp := place_lt h.pos e.1 i
  have e1 : put n T e = set T (place n e.1 i) e := by unfold put; rw [hi]
  have mono : ∀ p x, T p = some x → set T (place n e.1 i) e p = some x := by
    intro p x hx; unfold set; split
    · rename_i h5; subst h5; rw [h3] at hx; cases hx
    · exact hx
  have only : ∀ p x, set T (place n e.1 i) e p = some x → T p = some x ∨ x = e := by
    intro p x hx; unfold set at hx; split at hx
    · cases hx; exact .inr rfl
    · exact .inl hx
  have has : Has n (set T (place n e.1 i) e) e := by
    refine ⟨i, by omega, by simp [set], fun j hj => ?_⟩
    cases h5 : T (place n e.1 j) with
    | none => exact absurd h5 (h4 j (Nat.zero_le _) hj)
    | some x => rw [mono _ _ h5]; intro h6; cases h6
  rw [e1]
  refine ⟨⟨h.pos, fun p x hlt hx => ?_, fun p q x h5 h6 h7 h8 => ?_⟩, has, mono, ?_, only⟩
  · rcases only p x hx with h5 | h5
    · exact (h.has p x hlt h5).mono mono
    · subst h5; exact has
  · unfold set at h7 h8
    split at h7 <;> split at h8
    · rename_i a b; rw [a, b]
    · cases h7; exact absurd h8 (hn q h6)
    · cases h8; exact absurd h7 (hn p h5)
    · exact h.once p q x h5 h6 h7 h8
  · rw [used_set h3]; simp [hp]

/-- `grown`: an empty table with the entries of the first `k` slots of `T`. -/
def copy (n : Nat) (T : Table) : Nat → Table
  | 0 => fun _ => none
  | k + 1 => match T k with
    | some e => put n (copy n T k) e
    | none => copy n T k

theorem used_none (k) : used (fun _ => none) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => unfold used; rw [ih]; rfl

/-- A copy that's larger than what the one before has: right, with the same entries. -/
theorem copy_right {m n T} (hT : Right m T) (hn : used T m < n) : ∀ k, k ≤ m →
    Right n (copy n T k) ∧ used (copy n T k) n = used T k ∧ (∀ p e, p < k → T p = some e → Has n (copy n T k) e) ∧
      ∀ q e, copy n T k q = some e → ∃ p, p < k ∧ T p = some e := by
  have mono : ∀ {a b}, a ≤ b → used T a ≤ used T b := by
    intro a b h
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => refine Nat.le_trans ih ?_; show _ ≤ used T _ + _; omega
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨⟨by omega, fun _ _ _ h => ?_, fun _ _ _ _ _ h => ?_⟩, used_none n, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => ?_⟩ <;> cases h
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have hu : used T (k + 1) = used T k + if T k = none then 0 else 1 := rfl
    rw [hu]; unfold copy
    cases h5 : T k with
    | none =>
      refine ⟨h1, by simpa using h2, fun p e hp he => ?_, fun q e he => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h6 | h6
        · exact h3 p e h6 he
        · subst h6; rw [h5] at he; cases he
      · obtain ⟨p, h6, h7⟩ := h4 q e he; exact ⟨p, by omega, h7⟩
    | some x =>
      have hx : ∀ p, p < n → copy n T k p ≠ some x := by
        intro p _ h6
        obtain ⟨q, h7, h8⟩ := h4 p x h6
        have := hT.once q k x (by omega) (by omega) h8 h5; omega
      have hr : used (copy n T k) n < n := by rw [h2]; have := mono (Nat.le_of_succ_le hk); omega
      obtain ⟨g1, g2, g3, g4, g5⟩ := put_right h1 hr hx
      refine ⟨g1, by rw [g4, h2]; rfl, fun p e hp he => ?_, fun q e he => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h6 | h6
        · exact (h3 p e h6 he).mono g3
        · subst h6; rw [h5] at he; cases he; exact g2
      · rcases g5 q e he with h6 | h6
        · obtain ⟨p, h7, h8⟩ := h4 q e h6; exact ⟨p, by omega, h8⟩
        · subst h6; exact ⟨k, Nat.lt_succ_self _, h5⟩

/-! ## A part: its tables, one after the other -/

/-- How many slots the table `k` has. -/
def size (k : Nat) : Nat := 2 ^ (k + 8)

theorem size_pos (k) : 0 < size k := Nat.pow_pos (by decide)
theorem size_succ (k) : size (k + 1) = 2 * size k := by
  unfold size; rw [show k + 1 + 8 = (k + 8) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

/-- What a part is after some of its writes. -/
structure Part where
  /-- The number of the table that has them all. -/
  cur : Nat := 0
  tabs : Nat → Table := fun _ _ => none
  /-- Not in the code, but for how many there are: the entries that somebody is done with. -/
  all : List Entry := []
  /-- One that's in a new table, which isn't said to be the one yet. -/
  next : Option Entry := none
  several : List Nat := []

def Part.setTab (s : Part) (k : Nat) (T : Table) : Nat → Table := fun j => if j = k then T else s.tabs j

/-- The modules that have `half`. -/
def modulesOf (half : Nat) (all : List Entry) : List Nat := (all.filter (·.1 = half)).map (·.2)

/-- `adds.several.push(half)`, if just one other has it. -/
def noted (all : List Entry) (several : List Nat) (half : Nat) : List Nat :=
  if (modulesOf half all).length = 1 then half :: several else several

/-- One write by whoever has the lock: an entry that isn't there goes into the table, or, where that would be more than half full with it, into a new one, which is the one from the next write on. -/
inductive Step : Part → Part → Prop
  | adds {s : Part} {e} : s.next = none → e ∉ s.all → 2 * (s.all.length + 1) ≤ size s.cur →
      Step s { s with tabs := s.setTab s.cur (put (size s.cur) (s.tabs s.cur) e), all := e :: s.all, several := noted s.all s.several e.1 }
  | grows {s : Part} {e} : s.next = none → e ∉ s.all → size s.cur < 2 * (s.all.length + 1) →
      Step s { s with tabs := s.setTab (s.cur + 1) (put (size (s.cur + 1)) (copy (size (s.cur + 1)) (s.tabs s.cur) (size s.cur)) e), next := some e }
  | says {s : Part} {e} : s.next = some e →
      Step s { s with cur := s.cur + 1, all := e :: s.all, next := none, several := noted s.all s.several e.1 }

/-- What holds after each write. -/
structure Good (s : Part) : Prop where
  right : Right (size s.cur) (s.tabs s.cur)
  used : used (s.tabs s.cur) (size s.cur) = s.all.length
  half_full : 2 * s.all.length ≤ size s.cur
  has : ∀ e ∈ s.all, Has (size s.cur) (s.tabs s.cur) e
  only : ∀ p e, s.tabs s.cur p = some e → e ∈ s.all
  nodup : s.all.Nodup
  /-- The new one that isn't said yet. -/
  new : ∀ e, s.next = some e → e ∉ s.all ∧ Right (size (s.cur + 1)) (s.tabs (s.cur + 1)) ∧
    NamesOfOwnFiles.used (s.tabs (s.cur + 1)) (size (s.cur + 1)) = s.all.length + 1 ∧
    (∀ x ∈ e :: s.all, Has (size (s.cur + 1)) (s.tabs (s.cur + 1)) x) ∧ ∀ p x, s.tabs (s.cur + 1) p = some x → x ∈ e :: s.all
  /-- No later one is there. -/
  none_later : ∀ k p, s.cur < k → (k = s.cur + 1 → s.next = none) → s.tabs k p = none

theorem good_init : Good {} where
  right := ⟨size_pos _, fun _ _ _ h => by (cases h), fun _ _ _ _ _ h => by (cases h)⟩
  used := used_none _
  half_full := Nat.zero_le _
  has := fun _ h => (List.not_mem_nil h).elim
  only := fun _ _ h => by cases h
  nodup := List.nodup_nil
  new := fun _ h => by cases h
  none_later := fun _ _ _ _ => rfl

theorem Good.step {s s' : Part} (h : Good s) (hs : Step s s') : Good s' := by
  have hp := size_pos s.cur
  have h2 := size_succ s.cur
  have h3 := h.half_full
  cases hs with
  | @adds e h0 hn hr =>
    have hx : ∀ p, p < size s.cur → s.tabs s.cur p ≠ some e := fun p _ h1 => hn (h.only p e h1)
    obtain ⟨g1, g2, g3, g4, g5⟩ := put_right h.right (by rw [h.used]; omega) hx
    refine ⟨?_, ?_, ?_, ?_, ?_, List.nodup_cons.2 ⟨hn, h.nodup⟩, fun x hx => ?_, fun k p hk hk' => ?_⟩
    · simpa [Part.setTab] using g1
    · simp only [Part.setTab, ite_true, List.length_cons]; rw [g4, h.used]
    · simpa using hr
    · intro x hx; simp only [Part.setTab, ite_true]
      rcases List.mem_cons.1 hx with h4 | h4
      · subst h4; exact g2
      · exact (h.has x h4).mono g3
    · intro p x hx; simp only [Part.setTab, ite_true] at hx
      rcases g5 p x hx with h4 | h4
      · exact .tail _ (h.only p x h4)
      · subst h4; exact .head _
    · change s.next = some x at hx; rw [h0] at hx; cases hx
    · have : k ≠ s.cur := by intro h1; subst h1; exact Nat.lt_irrefl _ hk
      simp only [Part.setTab, ite_eq_right this]; exact h.none_later k p hk hk'
  | @grows e h0 hn hr =>
    have hne : s.cur ≠ s.cur + 1 := by omega
    obtain ⟨c1, c2, c3, c4⟩ := copy_right (n := size (s.cur + 1)) h.right (by rw [h.used]; omega) (size s.cur) (Nat.le_refl _)
    have hx : ∀ p, p < size (s.cur + 1) → copy (size (s.cur + 1)) (s.tabs s.cur) (size s.cur) p ≠ some e := by
      intro p _ h1; obtain ⟨q, _, h5⟩ := c4 p e h1; exact hn (h.only q e h5)
    obtain ⟨g1, g2, g3, g4, g5⟩ := put_right c1 (by rw [c2, h.used]; omega) hx
    refine ⟨?_, ?_, h3, ?_, ?_, h.nodup, fun x hx => ?_, fun k p hk hk' => ?_⟩
    · simpa [Part.setTab, hne] using h.right
    · simpa [Part.setTab, hne] using h.used
    · simpa [Part.setTab, hne] using h.has
    · simpa [Part.setTab, hne] using h.only
    · cases hx
      refine ⟨hn, ?_, ?_, fun x hx => ?_, fun p x hx => ?_⟩
      · simpa [Part.setTab] using g1
      · simp only [Part.setTab, ite_true]; rw [g4, c2, h.used]
      · simp only [Part.setTab, ite_true]
        rcases List.mem_cons.1 hx with h4 | h4
        · subst h4; exact g2
        · obtain ⟨i, h5, h6, _⟩ := h.has x h4
          exact (c3 _ x (place_lt hp _ _) h6).mono g3
      · simp only [Part.setTab, ite_true] at hx
        rcases g5 p x hx with h4 | h4
        · obtain ⟨q, _, h5⟩ := c4 p x h4; exact .tail _ (h.only q x h5)
        · subst h4; exact .head _
    · have : k ≠ s.cur + 1 := fun h1 => by have := hk' h1; cases this
      simp only [Part.setTab, ite_eq_right this]
      exact h.none_later k p hk fun h1 => absurd h1 this
  | @says e h0 =>
    obtain ⟨n1, n2, n3, n4, n5⟩ := h.new e h0
    refine ⟨n2, by simpa using n3, by simp only [List.length_cons]; omega, n4, n5, List.nodup_cons.2 ⟨n1, h.nodup⟩, fun x hx => by (cases hx), fun k p hk _ => ?_⟩
    exact h.none_later k p (Nat.lt_of_succ_lt hk) fun h1 => absurd hk (by subst h1; exact Nat.lt_irrefl _)

/-- A part, write by write: `at t` is what it is after `t` of them. (After the last one it stays as it is.) -/
structure Run where
  at_ : Nat → Part
  begins : at_ 0 = {}
  goes : ∀ t, at_ (t + 1) = at_ t ∨ Step (at_ t) (at_ (t + 1))

namespace Run

variable (r : Run)

theorem good (t) : Good (r.at_ t) := by
  induction t with
  | zero => rw [r.begins]; exact good_init
  | succ t ih => rcases r.goes t with h | h
                 · rw [h]; exact ih
                 · exact ih.step h

/-- Each table keeps what it has, and nobody who was entered goes. -/
theorem stays {t t'} (h : t ≤ t') : (r.at_ t).cur ≤ (r.at_ t').cur ∧ (∀ e ∈ (r.at_ t).all, e ∈ (r.at_ t').all) ∧
    ∀ k p e, (r.at_ t).tabs k p = some e → (r.at_ t').tabs k p = some e := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, fun _ h => h, fun _ _ _ h => h⟩
  | @step t' _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have g := r.good t'
    rcases r.goes t' with h | h
    · rw [h]; exact ⟨h1, h2, h3⟩
    · revert h; generalize r.at_ (t' + 1) = s'; intro h
      cases h with
      | @adds e h0 hn hr =>
        refine ⟨h1, fun e h => .tail _ (h2 e h), fun k p x hx => ?_⟩
        have hx := h3 k p x hx
        simp only [Part.setTab]; split
        · rename_i hk; subst hk
          have := g.half_full; have := size_pos (r.at_ t').cur
          exact (put_right g.right (by rw [g.used]; omega) fun p _ h1 => hn (g.only p _ h1)).2.2.1 p x hx
        · exact hx
      | @grows e h0 hn hr =>
        refine ⟨h1, h2, fun k p x hx => ?_⟩
        have hx := h3 k p x hx
        simp only [Part.setTab]; split
        · rename_i hk; subst hk
          rw [g.none_later _ p (Nat.lt_succ_self _) fun _ => h0] at hx; cases hx
        · exact hx
      | @says e h0 => exact ⟨Nat.le_succ_of_le h1, fun e h => .tail _ (h2 e h), h3⟩

/-- **Each entry has a free place.** (Where one goes into a new table that's so by `Good.new`: it has one more than the one before.) -/
theorem has_room (t half) (h : 2 * ((r.at_ t).all.length + 1) ≤ size (r.at_ t).cur) :
    ∃ i, free (size (r.at_ t).cur) ((r.at_ t).tabs (r.at_ t).cur) half (size (r.at_ t).cur) 0 = some i := by
  refine room half ?_; rw [(r.good t).used]; omega

/-! ### Who looks -/

/-- Somebody looks for a half who knows of the first `knows` writes. He loads the number of the table that has them all as it was after `asked` of them, or of more than he knew of; then he knows of
all up to `since`, the write that said this number. And each slot he sees as it was at a moment of its own, `sees i`, from then on. -/
structure Sees where
  knows : Nat
  asked : Nat
  later : knows ≤ asked
  since : Nat
  before : since ≤ asked
  said : (r.at_ since).cur = (r.at_ asked).cur
  sees : Nat → Nat
  sees_after : ∀ i, max knows since ≤ sees i

namespace Sees

variable {r} (v : r.Sees)

/-- The number of the table that he looks into. -/
def table : Nat := (r.at_ v.asked).cur

/-- What he sees in the `i`-th slot for `half`. -/
def slot (half i : Nat) : Option Entry := (r.at_ (v.sees i)).tabs v.table (place (size v.table) half i)

/-- What he finds in the next `k` slots from the `i`-th on: all entries with that half before the first free one. -/
def found (half : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, i => match v.slot half i with
    | none => []
    | some e => if e.1 = half then e.2 :: found half k (i + 1) else found half k (i + 1)

theorem found_mem {half m} : ∀ {k i}, m ∈ v.found half k i → ∃ j, i ≤ j ∧ j < i + k ∧ v.slot half j = some (half, m) := by
  intro k
  induction k with
  | zero => intro i h; cases h
  | succ k ih =>
    intro i h
    unfold found at h
    cases h1 : v.slot half i with
    | none => rw [h1] at h; cases h
    | some e =>
      rw [h1] at h; dsimp only at h
      have next : m ∈ v.found half k (i + 1) → ∃ j, i ≤ j ∧ j < i + (k + 1) ∧ v.slot half j = some (half, m) := fun h2 => by
        obtain ⟨j, h3, h4, h5⟩ := ih h2; exact ⟨j, by omega, by omega, h5⟩
      split at h
      · rename_i h2
        rcases List.mem_cons.1 h with h3 | h3
        · subst h3; subst h2; exact ⟨i, Nat.le_refl _, by omega, h1⟩
        · exact next h3
      · exact next h

theorem mem_found {half m} : ∀ {k i j}, i ≤ j → j < i + k → v.slot half j = some (half, m) → (∀ l, i ≤ l → l < j → v.slot half l ≠ none) → m ∈ v.found half k i := by
  intro k
  induction k with
  | zero => intro i j h1 h2; omega
  | succ k ih =>
    intro i j h1 h2 h3 h4
    unfold found
    rcases Nat.eq_or_lt_of_le h1 with h5 | h5
    · subst h5; rw [h3]; simp
    · cases h6 : v.slot half i with
      | none => exact absurd h6 (h4 i (Nat.le_refl _) h5)
      | some e =>
        have := ih h5 (by omega) h3 fun l h7 h8 => h4 l (by omega) h8
        dsimp only; split
        · exact .tail _ this
        · exact this

/-- At any later moment the table has what he sees. -/
theorem slot_later {half i e t} (h : v.slot half i = some e) (ht : v.sees i ≤ t) : (r.at_ t).tabs v.table (place (size v.table) half i) = some e :=
  (r.stays ht).2.2 _ _ _ h

/-- **Whoever looks for a half finds each module that was entered with it before**, whatever happens meanwhile. -/
theorem finds {half m} (h : (half, m) ∈ (r.at_ v.knows).all) : m ∈ v.found half (size v.table) 0 := by
  -- (as he comes to the slots he knows of all up to this moment, and the table is the same)
  let t := max v.knows v.since
  have ht : t ≤ v.asked := Nat.max_le.2 ⟨v.later, v.before⟩
  have hcur : (r.at_ t).cur = v.table := by
    have h1 : (r.at_ v.since).cur ≤ (r.at_ t).cur := (r.stays (Nat.le_max_right v.knows v.since)).1
    have h2 := (r.stays ht).1
    have h3 := v.said
    unfold table; omega
  have hall := (r.stays (Nat.le_max_left v.knows v.since)).2.1 _ h
  obtain ⟨i, h1, h2, h3⟩ := (r.good t).has _ hall
  change (r.at_ t).tabs (r.at_ t).cur _ = _ at h2
  rw [hcur] at h1 h2
  have h3 := hcur ▸ h3
  refine v.mem_found (Nat.zero_le _) (by omega) ((r.stays (v.sees_after i)).2.2 _ _ _ h2) fun l _ hl => ?_
  cases h4 : (r.at_ t).tabs v.table (place (size v.table) half l) with
  | none => exact absurd h4 (h3 l hl)
  | some x =>
    have := (r.stays (v.sees_after l)).2.2 _ _ _ h4
    unfold slot; rw [this]; intro h5; cases h5

/-- Some moment by which all that he sees is there. -/
theorem all_seen (n : Nat) : ∃ t, v.asked ≤ t ∧ ∀ i, i < n → v.sees i ≤ t := by
  induction n with
  | zero => exact ⟨_, Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨t, h1, h2⟩ := ih
    refine ⟨max t (v.sees n), by omega, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | h3
    · have := h2 i h3; omega
    · subst h3; omega

/-- A table that was the one keeps its entries apart, whatever comes after it. -/
theorem right_later {k t} (hk : k ≤ (r.at_ t).cur) : Right (size k) ((r.at_ t).tabs k) ∧ ∀ p e, (r.at_ t).tabs k p = some e → e ∈ (r.at_ t).all := by
  induction t with
  | zero =>
    have h0 : (r.at_ 0).cur = 0 := by rw [r.begins]
    have : k = (r.at_ 0).cur := by omega
    subst this; exact ⟨(r.good 0).right, (r.good 0).only⟩
  | succ t ih =>
    have g := r.good t
    have g' := r.good (t + 1)
    by_cases hc : k = (r.at_ (t + 1)).cur
    · subst hc; exact ⟨g'.right, g'.only⟩
    rcases r.goes t with h | h
    · rw [h] at hk ⊢; exact ih hk
    · have hall := (r.stays (Nat.le_succ t)).2.1
      revert h hk hc hall; clear g'; generalize r.at_ (t + 1) = s'; intro hk hc h hall
      cases h with
      | @adds e h0 hn hr =>
        have : k ≠ (r.at_ t).cur := hc
        obtain ⟨h1, h2⟩ := ih hk
        simp only [Part.setTab, ite_eq_right this]; exact ⟨h1, fun p e h => hall e (h2 p e h)⟩
      | @grows e h0 hn hr =>
        have : k ≠ (r.at_ t).cur + 1 := by change k ≤ (r.at_ t).cur at hk; omega
        obtain ⟨h1, h2⟩ := ih hk
        simp only [Part.setTab, ite_eq_right this]; exact ⟨h1, h2⟩
      | @says e h0 =>
        change k ≤ (r.at_ t).cur + 1 at hk; change k ≠ (r.at_ t).cur + 1 at hc
        obtain ⟨h1, h2⟩ := ih (by omega)
        exact ⟨h1, fun p e h => hall e (h2 p e h)⟩

/-- **He finds no module that wasn't entered with that half.** -/
theorem only_entered {half m} (h : m ∈ v.found half (size v.table) 0) : ∃ t, (half, m) ∈ (r.at_ t).all := by
  obtain ⟨j, _, _, h1⟩ := v.found_mem h
  refine ⟨max v.asked (v.sees j), (right_later (k := v.table) ?_).2 _ _ (v.slot_later h1 (Nat.le_max_right _ _))⟩
  exact (r.stays (Nat.le_max_left v.asked (v.sees j))).1

/-- **And none twice.** -/
theorem each_once (half : Nat) : (v.found half (size v.table) 0).Nodup := by
  obtain ⟨t, h1, h2⟩ := v.all_seen (size v.table)
  obtain ⟨hr, _⟩ := right_later (k := v.table) (r.stays h1).1
  have : ∀ k i, i + k ≤ size v.table → (v.found half k i).Nodup := by
    intro k
    induction k with
    | zero => intro _ _; exact List.nodup_nil
    | succ k ih =>
      intro i hi
      unfold found
      cases h3 : v.slot half i with
      | none => exact List.nodup_nil
      | some e =>
        have h4 := ih (i + 1) (by omega)
        dsimp only; split
        · rename_i h5
          refine List.nodup_cons.2 ⟨fun h6 => ?_, h4⟩
          obtain ⟨j, h7, h8, h9⟩ := v.found_mem h6
          have a := v.slot_later h3 (h2 i (by omega))
          have e1 : e = (half, e.2) := by rw [← h5]
          rw [e1] at a
          have b := v.slot_later h9 (h2 j (by omega))
          have := place_inj (n := size v.table) (half := half) (i := i) (j := j) (by omega) (by omega) (hr.once _ _ _ (place_lt hr.pos _ _) (place_lt hr.pos _ _) a b)
          omega
        · exact h4
  exact this _ _ (by omega)

end Sees

/-- **The halves that are said to be several modules' are those that two modules at least were entered with.** -/
theorem several_right (t half) : half ∈ (r.at_ t).several ↔ 2 ≤ (modulesOf half (r.at_ t).all).length := by
  induction t with
  | zero => rw [r.begins]; simp [modulesOf]
  | succ t ih =>
    have more : ∀ e, half ∈ noted (r.at_ t).all (r.at_ t).several e.1 ↔ 2 ≤ (modulesOf half (e :: (r.at_ t).all)).length := by
      intro e
      unfold noted
      by_cases h : e.1 = half
      · subst h
        have h2 : (modulesOf e.1 (e :: (r.at_ t).all)).length = (modulesOf e.1 (r.at_ t).all).length + 1 := by simp [modulesOf]
        rw [h2]; split
        · rename_i h3; simp [h3]
        · rename_i h3; rw [ih]; omega
      · have h2 : modulesOf half (e :: (r.at_ t).all) = modulesOf half (r.at_ t).all := by simp [modulesOf, h]
        rw [h2]; split
        · simp only [List.mem_cons, ih]; exact ⟨fun h3 => h3.resolve_left fun h4 => h h4.symm, .inr⟩
        · exact ih
    rcases r.goes t with h | h
    · rw [h]; exact ih
    · revert h; generalize r.at_ (t + 1) = s'; intro h
      cases h with
      | adds => exact more _
      | grows => exact ih
      | says => exact more _

end Run

/-! ## An import -/

variable {N : Type} [DecidableEq N]

/-- A package's file: what stands for it, the names that each of its modules has a constant or a function of, and those that it says two of them have. -/
structure Package (N : Type) where
  id : Nat
  modules : List (List N)
  ofTwo : List N
  told : ∀ (a b : Nat) (x y : List N) (n : N), a ≠ b → modules[a]? = some x → modules[b]? = some y → n ∈ x → n ∈ y → n ∈ ofTwo

def Package.names (p : Package N) : List N := p.modules.flatten

/-- The files of an import: of each module with a file of its own its number and the names there, and the packages'. -/
structure Import (N : Type) where
  own : List (Nat × List N)
  once : (own.map (·.1)).Nodup
  packages : List (Package N)
  same : ∀ p ∈ packages, ∀ q ∈ packages, p.id = q.id → p.modules = q.modules

/-- The upper half of a hash. -/
def half (h : Nat) : Nat := h / 2 ^ 32

/-- `File::hashes_with` -/
def hashesWith (hash : N → Nat) (names : List N) (h : Nat) : List Nat := (names.map hash).filter fun x => half x = h

theorem mem_hashesWith {hash : N → Nat} {names h x} : x ∈ hashesWith hash names h ↔ (∃ n ∈ names, hash n = x) ∧ half x = h := by
  simp [hashesWith]

namespace Import

variable (i : Import N) (hash : N → Nat)

/-- What the import finds in the table: for half a hash the modules that may have such a name (`Sees.found`). -/
abbrev Finds := Nat → List Nat

/-- Each file was entered before the import looks, by itself or by another import that it has waited for. So this is `Sees.finds` of each. -/
def Entered (finds : Finds) : Prop := ∀ f ∈ i.own, ∀ n ∈ f.2, f.1 ∈ finds (half (hash n))

/-- What an import is told that has entered its files (`entered`) before it looks. -/
theorem entered {r : Run} {v : Nat → r.Sees} (h : ∀ f ∈ i.own, ∀ n ∈ f.2, ∀ h, (half (hash n), f.1) ∈ (r.at_ (v h).knows).all) :
    i.Entered hash fun h => (v h).found h (size (v h).table) 0 :=
  fun f hf n hn => (v _).finds (h f hf n hn _)

variable (finds : Finds) (several : List Nat)

/-- `own_with` -/
def ownWith (h : Nat) : List (Nat × List N) := i.own.filter fun f => f.1 ∈ finds h

/-- `may_have`: the names of each file that's asked for one with the hash `h`. -/
def asks (h : Nat) : List (List N) := (i.ownWith finds (half h)).map (·.2) ++ i.packages.map Package.names

/-- All files. -/
def files : List (List N) := i.own.map (·.2) ++ i.packages.map Package.names

/-- **An import that asks only the files that the table says finds what it would find in all of them.** -/
theorem asks_all (he : i.Entered hash finds) (n : N) (f : List N) : (f ∈ i.asks finds (hash n) ∧ n ∈ f) ↔ (f ∈ i.files ∧ n ∈ f) := by
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨?_, hn⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨x, h1, h2⟩ := List.mem_map.1 h
      exact List.mem_append_left _ (List.mem_map.2 ⟨x, (List.mem_filter.1 h1).1, h2⟩)
    · exact List.mem_append_right _ h
  · rintro ⟨h, hn⟩
    refine ⟨?_, hn⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨x, h1, h2⟩ := List.mem_map.1 h
      subst h2
      exact List.mem_append_left _ (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨h1, by simpa using he x h1 n hn⟩, rfl⟩)
    · exact List.mem_append_right _ h

/-! ### Names that two modules have -/

/-- `shared_with`, where each name of the own files is looked up in the package's. -/
def shared (names package : List N) : List Nat := (names.map fun n => half (hash n)).filter fun h => h ∈ package.map fun n => half (hash n)

/-- `shared_with`, where each name of the package's file is looked up in the table. -/
def sharedByTable (module : Nat) (package : List N) : List Nat := (package.map fun n => half (hash n)).filter fun h => module ∈ finds h

/-- `beside`, of one own file: the hashes of its names that begin as one in the package's file does. -/
def beside (names : List N) (halves : List Nat) : List Nat := halves.flatMap (hashesWith hash names)

/-- **Which way it's found makes no difference.** (The table may say a module that has such a name no more, as of a file that was there before; then its file has none.) -/
theorem shared_same (he : i.Entered hash finds) {f} (hf : f ∈ i.own) (package : List N) (x : Nat) :
    x ∈ beside hash f.2 (shared hash f.2 package) ↔ x ∈ beside hash f.2 (sharedByTable hash finds f.1 package) := by
  simp only [beside, List.mem_flatMap, mem_hashesWith, shared, sharedByTable, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨h, ⟨_, h1⟩, ⟨n, h2, h3⟩, h4⟩
    subst h3; subst h4
    exact ⟨_, ⟨h1, he f hf n h2⟩, ⟨n, h2, rfl⟩, rfl⟩
  · rintro ⟨h, ⟨h1, _⟩, ⟨n, h2, h3⟩, h4⟩
    subst h3; subst h4
    exact ⟨_, ⟨⟨n, h2, rfl⟩, h1⟩, ⟨n, h2, rfl⟩, rfl⟩

/-- `of_two`: the hashes of the names that each package's file says two of its modules have; of those that any two of these files have, unless they say the same (`in_both`); of those that several own files
have, as far as half a hash goes; and of those that an own file has together with a package's. -/
def two : List Nat :=
  (i.packages.flatMap fun p => p.ofTwo.map hash) ++
  (i.packages.zipIdx.flatMap fun p => ((i.packages.take p.2).filter fun q => q.id ≠ p.1.id).flatMap fun q => (p.1.names.filter fun n => n ∈ q.names).map hash) ++
  (several.flatMap fun h => if 1 < (i.ownWith finds h).length then (i.ownWith finds h).flatMap fun f => hashesWith hash f.2 h else []) ++
  i.packages.flatMap fun p => i.own.flatMap fun f => beside hash f.2 (shared hash f.2 p.names)

/-- Where a module of an import is. -/
inductive Where where
  | own (k : Nat)
  | package (k m : Nat)

/-- The names that it has. -/
def names : Where → List N
  | .own k => ((i.own[k]?).map (·.2)).getD []
  | .package k m => ((i.packages[k]?).bind fun p => p.modules[m]?).getD []

theorem two_of {α} {l : List α} {a b} (h : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) : 1 < l.length := by
  match l, ha, hb with
  | [x], ha, hb => rw [List.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) h
  | _ :: _ :: _, _, _ => simp

/-- What `several_right` says of the import's modules, as it has entered them. -/
def SeveralRight : Prop := ∀ f ∈ i.own, ∀ g ∈ i.own, f.1 ≠ g.1 → ∀ n ∈ f.2, n ∈ g.2 → half (hash n) ∈ several

theorem several_told {r : Run} {t : Nat} (h : ∀ f ∈ i.own, ∀ n ∈ f.2, (half (hash n), f.1) ∈ (r.at_ t).all) : i.SeveralRight hash (r.at_ t).several := by
  intro f hf g hg hne n h1 h2
  refine (r.several_right t _).2 (two_of hne ?_ ?_) <;> simp only [modulesOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
  · exact ⟨_, ⟨h f hf n h1, rfl⟩, rfl⟩
  · exact ⟨_, ⟨h g hg n h2, rfl⟩, rfl⟩

theorem mem_names_own {k n} (h : n ∈ i.names (.own k)) : ∃ f, i.own[k]? = some f ∧ f ∈ i.own ∧ n ∈ f.2 := by
  change n ∈ ((i.own[k]?).map (·.2)).getD [] at h
  cases h1 : i.own[k]? with
  | none => rw [h1] at h; cases h
  | some f => rw [h1] at h; exact ⟨f, rfl, List.mem_of_getElem? h1, h⟩

theorem mem_names_package {k m n} (h : n ∈ i.names (.package k m)) :
    ∃ p x, i.packages[k]? = some p ∧ p ∈ i.packages ∧ p.modules[m]? = some x ∧ n ∈ x ∧ n ∈ p.names := by
  change n ∈ ((i.packages[k]?).bind fun p => p.modules[m]?).getD [] at h
  cases h1 : i.packages[k]? with
  | none => rw [h1] at h; cases h
  | some p =>
    rw [h1] at h; dsimp only [Option.bind_some] at h
    cases h2 : p.modules[m]? with
    | none => rw [h2] at h; cases h
    | some x =>
      rw [h2] at h
      exact ⟨p, x, rfl, List.mem_of_getElem? h1, h2, h, List.mem_flatten.2 ⟨x, List.mem_of_getElem? h2, h⟩⟩

variable {i hash finds several}

theorem two_packages {k k' : Nat} {p q : Package N} {n : N} (hlt : k' < k) (hid : q.id ≠ p.id) (hp : i.packages[k]? = some p) (hq : i.packages[k']? = some q) (h1 : n ∈ p.names) (h2 : n ∈ q.names) :
    hash n ∈ i.two hash finds several := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(p, k), ?_, List.mem_flatMap.2 ⟨q, ?_, ?_⟩⟩)))
  · exact List.mem_zipIdx_iff_getElem?.2 hp
  · exact List.mem_filter.2 ⟨List.mem_of_getElem? (i := k') (by rw [List.getElem?_take_of_lt hlt]; exact hq), by simpa using hid⟩
  · exact List.mem_map.2 ⟨n, List.mem_filter.2 ⟨h1, by simpa using h2⟩, rfl⟩

theorem own_and_package {f : Nat × List N} {p : Package N} {n : N} (hf : f ∈ i.own) (hp : p ∈ i.packages) (h1 : n ∈ f.2) (h2 : n ∈ p.names) : hash n ∈ i.two hash finds several := by
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨f, hf, List.mem_flatMap.2 ⟨half (hash n), ?_, ?_⟩⟩⟩)
  · simp only [shared, List.mem_filter, List.mem_map, decide_eq_true_eq]; exact ⟨⟨n, h1, rfl⟩, n, h2, rfl⟩
  · exact mem_hashesWith.2 ⟨⟨n, h1, rfl⟩, rfl⟩

/-- Two modules of an import: at two places, and of two files that say the same never the same module, since an import has each once. -/
def Two (i : Import N) : Where → Where → Prop
  | .package k m, .package k' m' => m = m' → ∀ p q, i.packages[k]? = some p → i.packages[k']? = some q → p.id ≠ q.id
  | w, w' => w ≠ w'

/-- **Each name that two modules of an import have, wherever these are, is among those that it's told to have twice.** -/
theorem two_are_told (he : i.Entered hash finds) (hs : i.SeveralRight hash several) {w w' : Where} {n : N} (hne : i.Two w w') (h : n ∈ i.names w)
    (h' : n ∈ i.names w') : hash n ∈ i.two hash finds several := by
  cases w with
  | own k =>
    obtain ⟨f, h1, h2, h3⟩ := i.mem_names_own h
    cases w' with
    | own k' =>
      obtain ⟨g, g1, g2, g3⟩ := i.mem_names_own h'
      have hm : f.1 ≠ g.1 := fun e => (show Where.own k ≠ Where.own k' from hne) (by
        have hk := (List.getElem?_eq_some_iff.1 h1).1
        have := (List.Nodup.getElem?_inj (i := k) (j := k') (by simpa using hk) i.once).1 (by simp [h1, g1, e])
        rw [this])
      have hf : f ∈ i.ownWith finds (half (hash n)) := List.mem_filter.2 ⟨h2, by simpa using he f h2 n h3⟩
      have hg : g ∈ i.ownWith finds (half (hash n)) := List.mem_filter.2 ⟨g2, by simpa using he g g2 n g3⟩
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hs f h2 g g2 hm n h3 g3, ?_⟩))
      rw [ite_eq_left (two_of (fun e => hm (by rw [e])) hf hg)]
      exact List.mem_flatMap.2 ⟨f, hf, mem_hashesWith.2 ⟨⟨n, h3, rfl⟩, rfl⟩⟩
    | package k' m =>
      obtain ⟨p, _, _, g2, _, _, g3⟩ := i.mem_names_package h'
      exact own_and_package h2 g2 h3 g3
  | package k m =>
    obtain ⟨p, x, h1, h2, h3, h4, h5⟩ := i.mem_names_package h
    cases w' with
    | own k' =>
      obtain ⟨f, _, g2, g3⟩ := i.mem_names_own h'
      exact own_and_package g2 h2 g3 h5
    | package k' m' =>
      obtain ⟨q, y, g1, g2, g3, g4, g5⟩ := i.mem_names_package h'
      by_cases hid : p.id = q.id
      · -- (one file, or two that say the same: it says itself which names two of its modules have)
        have : m ≠ m' := fun e => hne e p q h1 g1 hid
        have h6 := i.same p h2 q g2 hid
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨p, h2, List.mem_map.2 ⟨n, p.told m m' x y n this h3 (h6 ▸ g3) h4 g4, rfl⟩⟩)))
      · rcases Nat.lt_trichotomy k k' with hk | hk | hk
        · exact two_packages hk hid g1 h1 g5 h5
        · subst hk; rw [h1] at g1; cases g1; exact absurd rfl hid
        · exact two_packages hk (fun e => hid e.symm) h1 g1 h5 g5

end Import

/-! ## Which functions Lean's import knows of a module -/

/-- What the file says of a module outside the module system: the names of its constants, those of its functions, and its `extraConstNames`. Lean's writer lists the functions that aren't constants at that
moment (`getIRExtraConstNames`), and that's another one than when it asks for the constants: what `split` makes of a `match` is in both. -/
structure Listed (N : Type) where
  consts : List N
  functions : List N
  extra : List N

namespace Listed

variable (m : Listed N)

/-- `go_by_functions`: what's listed are functions, and every other function is a constant. -/
def GoesBy : Prop := (∀ n ∈ m.extra, n ∈ m.functions) ∧ ∀ n ∈ m.functions, n ∈ m.extra ∨ n ∈ m.consts

/-- The names that `const2ModIdx` gets of it in `finalizeImport`: its `constNames`, and then its `extraConstNames`. -/
def leans : List N := m.consts ++ m.extra

/-- Those that an import finds in its file: its constants, and all its functions. -/
def found : List N := m.consts ++ m.functions

/-- **An import that goes by names finds just those that Lean's has.** -/
theorem same_names (h : m.GoesBy) (n : N) : n ∈ m.found ↔ n ∈ m.leans := by
  simp only [found, leans, List.mem_append]
  constructor
  · rintro (c | f)
    · exact Or.inl c
    · exact (h.2 n f).symm
  · rintro (c | l)
    · exact Or.inl c
    · exact Or.inr (h.1 n l)

/-- `once`: a function stays that's no constant of the module, or that's listed all the same. -/
def stays (n : N) : Prop := n ∈ m.functions ∧ (n ∈ m.consts → n ∈ m.extra)

/-- **So those stay that Lean's import comes to beside the constants,** each of which another module's name can take (spec 015 FR73). -/
theorem stays_if_listed (h : m.GoesBy) (n : N) : m.stays n ↔ n ∈ m.extra := by
  constructor
  · rintro ⟨f, c⟩
    rcases h.2 n f with l | k
    · exact l
    · exact c k
  · exact fun l => ⟨h.1 n l, fun _ => l⟩

namespace Controls

/-- What a file had to say until Jan 2, 2027: that what's listed are the functions that are no constants. -/
def WentBy (m : Listed N) : Prop := ∀ n, n ∈ m.extra ↔ n ∈ m.functions ∧ n ∉ m.consts

/-- `f`, 0, and its `match`'s splitter, 1, a constant and a function that Lean lists. -/
def split : Listed Nat := ⟨[0, 1], [0, 1], [1]⟩

theorem not_as_lean_writes_it : split.GoesBy ∧ ¬WentBy split :=
  ⟨by unfold GoesBy; decide, fun h => ((h 1).1 (by decide)).2 (by decide)⟩

/-- A function that nothing lists, and that's no constant: an import that took it for the module's would find a name that Lean's doesn't. -/
theorem another_name_without_the_list : ∃ m : Listed Nat, ¬m.GoesBy ∧ ∃ n, n ∈ m.found ∧ n ∉ m.leans :=
  ⟨⟨[], [0], []⟩, by unfold GoesBy; decide, 0, by decide, by decide⟩

end Controls

end Listed

end NamesOfOwnFiles

#print axioms NamesOfOwnFiles.Run.has_room
#print axioms NamesOfOwnFiles.Run.Sees.finds
#print axioms NamesOfOwnFiles.Run.Sees.only_entered
#print axioms NamesOfOwnFiles.Run.Sees.each_once
#print axioms NamesOfOwnFiles.Run.several_right
#print axioms NamesOfOwnFiles.Import.entered
#print axioms NamesOfOwnFiles.Import.asks_all
#print axioms NamesOfOwnFiles.Import.shared_same
#print axioms NamesOfOwnFiles.Import.several_told
#print axioms NamesOfOwnFiles.Import.two_are_told
#print axioms NamesOfOwnFiles.Listed.same_names
#print axioms NamesOfOwnFiles.Listed.stays_if_listed
#print axioms NamesOfOwnFiles.Listed.Controls.not_as_lean_writes_it
#print axioms NamesOfOwnFiles.Listed.Controls.another_name_without_the_list
