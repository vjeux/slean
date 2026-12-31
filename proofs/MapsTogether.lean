/-!
# A session's maps of constants go all at once (`engines/slean-olean-abi/src/import.rs`, `Together`, spec 012 FR18)

The maps that an import makes for a session are lists of cells, one list for each bucket, some 1.2 million cells for a file over Mathlib. They lie in
pages of their own, and the pages go when nobody has a map or a cell any more. Lean code can have a cell without the map: the rest of a list
that it's going through. So who lets the pages go looks at every cell's count first, one after the other, while other threads run.

This file proves that this is enough, whatever other threads do meanwhile: once the looking ends with "nobody has it" for every cell, no
thread has a cell, and none ever gets one again (`nobody_has_a_cell`).

What a thread can do with cells is what Lean's reference counts allow: whoever has one can take one more reference to it, read which one is behind it
and take a reference to that, or let go of one. The first cells of the lists are had from the map's array alone, which nobody has any more but the
pages themselves: that's looked at first, and stays so, as a thread that has no reference to something gets one only from who has. A
cell's count is the number of the threads' references and the one that its list has (`SessionRefcount.lean`), and what's read of it is the count at
some moment: every change of it is atomic, and who reads that the last one let go sees all that this one did before (`Ordering::Acquire`).

The cells lie in pieces, each with whole lists: a map's, or those of some buckets, of one map or of two, where an import goes by parts of them. They are
looked at piece after piece, in each from the last one that was made to the first. A cell leads to earlier ones of its piece only, as each new one is put in
front of its list (`new_cell`; `NamesInCommon.lean` has what the lists are). So whoever has a cell that wasn't looked at yet gets to none that was. If somebody has one, nothing goes, and all are looked at again when the next session of the process ends, or the next one imports.

What lies in the pages goes at no other time: nobody frees or changes a cell or an array by itself, since that takes the only reference to it. The
pages have one to each array, so nobody ever has the only one there; and the only one to a cell is in its list, where nobody writes who hasn't got the
only reference to the array or the cell in front. Names and constants, which a cell holds, are never counted and never freed, and nobody reads them
here.

| here | in the code | as read |
|---|---|---|
| `Step.look` | `engines/slean-olean-abi/src/import.rs` `Together::nobody_has_a_cell` | `754c8167` |
| nobody has an array | `engines/slean-olean-abi/src/import.rs` `Together::no_map_has_them` | `1fae2d86` |
| `State.count` | `engines/slean-olean-abi/src/import.rs` `references` | `f99b9369` |
| what goes, and when | `engines/slean-olean-abi/src/import.rs` `let_go_of_maps` | `a352fff9` |
| the same: back to the system | `engines/slean-rt-core/src/alloc.rs` `Pages::free` | `3842c321` |
| the pages' own reference to each array | `engines/slean-olean-abi/src/import.rs` `Memory::map` | `c7ffa874` |
| the pages, the arrays and the pieces, all of one import | `engines/slean-olean-abi/src/import.rs` `build_maps` | `4ab738db` |
| the pieces: a map each | `engines/slean-olean-abi/src/import.rs` `by_names` | `cf9a066e` |
| the same: a part of the buckets each | `engines/slean-olean-abi/src/import.rs` `by_parts` | `f4ffb532` |
| `behind`: a cell leads to earlier ones | `engines/slean-olean-abi/src/import.rs` `new_cell` | `8c62d328` |
| the same: to those of its list, which lies in its piece | `engines/slean-olean-abi/src/import.rs` `fill` | `a80e4641` |
| the same | `engines/slean-olean-abi/src/import.rs` `fill_part` | `92338c63` |
| the same: cells one behind the other | `engines/slean-olean-abi/src/import.rs` `Cells::next` | `f815d9e5` |
-/

namespace MapsTogether

/-- The process at one moment: how many references the threads have to each cell, together, and how many cells of the last ones were looked at.
(The cells of a piece are numbered as they were made, and the pieces one after the other: the first has the highest numbers.) -/
structure State where
  has : Nat → Nat
  looked : Nat

/-- What a cell's count says: the threads' references and its list's. -/
def State.count (s : State) (c : Nat) : Nat := s.has c + 1

def upd (f : Nat → Nat) (a b : Nat) : Nat → Nat := fun x => if x = a then b else f x

/-- One step of any thread, or of the one that looks. `n`: how many cells there are; `behind c`: the one behind `c` in its list. -/
inductive Step (n : Nat) (behind : Nat → Option Nat) : State → State → Prop where
  /-- Who has a cell takes one more reference to it. -/
  | again {s c} (h : 0 < s.has c) : Step n behind s { s with has := upd s.has c (s.has c + 1) }
  /-- Who has a cell reads which one is behind it, and takes a reference to that. -/
  | next {s c d} (h : 0 < s.has c) (e : behind c = some d) : Step n behind s { s with has := upd s.has d (s.has d + 1) }
  /-- Who has a cell lets go of it. -/
  | drop {s c} (h : 0 < s.has c) : Step n behind s { s with has := upd s.has c (s.has c - 1) }
  /-- The next cell from the end is looked at: its count says that only its list has it. (Else the looking ends, and nothing goes.) -/
  | look {s} (h : s.looked < n) (e : s.count (n - 1 - s.looked) = 1) : Step n behind s { s with looked := s.looked + 1 }

inductive Steps (n : Nat) (behind : Nat → Option Nat) : State → State → Prop where
  | none {s} : Steps n behind s s
  | one {s s' s''} (h : Steps n behind s s') (h' : Step n behind s' s'') : Steps n behind s s''

variable {n : Nat} {behind : Nat → Option Nat}

/-- Nobody has a cell that was looked at. -/
def Free (n : Nat) (s : State) : Prop := s.looked ≤ n ∧ ∀ c, n - s.looked ≤ c → s.has c = 0

theorem Free.step (hb : ∀ c d, behind c = some d → d < c) {s s' : State} (h : Free n s) (st : Step n behind s s') : Free n s' := by
  obtain ⟨h1, h2⟩ := h
  -- a cell that somebody has wasn't looked at
  have not_yet : ∀ {c}, 0 < s.has c → c < n - s.looked := fun {c} hc => by
    rcases Nat.lt_or_ge c (n - s.looked) with h | h
    · exact h
    · have := h2 c h; omega
  cases st with
  | @again c h =>
    refine ⟨h1, fun x hx => ?_⟩
    have := not_yet h
    have e : x ≠ c := fun e => by subst e; simp only at hx; omega
    simpa [upd, e] using h2 x hx
  | @next c d h e =>
    refine ⟨h1, fun x hx => ?_⟩
    have := not_yet h
    have := hb c d e
    have e : x ≠ d := fun e => by subst e; simp only at hx; omega
    simpa [upd, e] using h2 x hx
  | @drop c h =>
    refine ⟨h1, fun x hx => ?_⟩
    by_cases e : x = c
    · subst e; have := h2 x hx; simp [upd, this]
    · simpa [upd, e] using h2 x hx
  | look h e =>
    refine ⟨h, fun x hx => ?_⟩
    simp only at hx
    rcases Nat.lt_or_ge x (n - s.looked) with h3 | h3
    · have : x = n - 1 - s.looked := by omega
      subst this; simpa [State.count] using e
    · exact h2 x h3

/-- **Once every cell was looked at, no thread has one, and none gets one whatever it does.** The threads began with any references. -/
theorem nobody_has_a_cell (hb : ∀ c d, behind c = some d → d < c) {has : Nat → Nat} (hn : ∀ c, n ≤ c → has c = 0) {s : State}
    (h : Steps n behind { has, looked := 0 } s) (all : s.looked = n) :
    (∀ c, s.has c = 0) ∧ ∀ s', Steps n behind s s' → ∀ c, s'.has c = 0 := by
  have free : ∀ {s s'}, Steps n behind s s' → Free n s → Free n s' := fun st => by
    induction st with
    | none => exact id
    | one _ st ih => exact fun h => (ih h).step hb st
  have looked : ∀ {s s'}, Steps n behind s s' → s.looked ≤ s'.looked := fun st => by
    induction st with
    | none => exact Nat.le_refl _
    | one _ st ih => cases st <;> simp only <;> omega
  have h0 := free h ⟨Nat.zero_le _, fun c hc => hn c (by simpa using hc)⟩
  refine ⟨fun c => h0.2 c (by omega), fun s' st c => ?_⟩
  have := looked st
  exact (free st h0).2 c (by omega)

/-- **Control.** In the other order it isn't enough: here a thread has the cell `1`, whose list goes on with `0`. While `0` is looked at nobody has
it; then the thread goes on to it and lets go of `1`, and `1` is free when it's looked at. -/
theorem bug_from_the_first_to_the_last :
    ∃ (behind : Nat → Option Nat) (s0 s1 s2 : State), s0.has 1 = 1 ∧ s0.count 0 = 1 ∧ Step 2 behind s0 s1 ∧ Step 2 behind s1 s2 ∧
      s2.count 1 = 1 ∧ s2.has 0 = 1 := by
  refine ⟨fun c => if c = 1 then some 0 else none, ⟨fun c => if c = 1 then 1 else 0, 0⟩, _, _, rfl, rfl,
    .next (c := 1) (d := 0) (by simp) (by simp), .drop (c := 1) (by simp [upd]), ?_, ?_⟩ <;> simp [upd, State.count]

end MapsTogether

#print axioms MapsTogether.nobody_has_a_cell
#print axioms MapsTogether.bug_from_the_first_to_the_last
