/-!
# Reads of one object are asked about once, and by one comparison (spec 043 FR20, spec 017 FR72)

Some fields of some of Lean's structures are watched: what's left to be made in one is made when a program first reads it, and a run that notes what it
reads notes that. A read is a load, and nothing in an object says of which structure it is but its header (the constructor, the number of fields, the
size) and what its fields hold. So the interpreter and code that's compiled just in time ask at each read of such a field.

Compiled code compared the header with that of each structure that's watched there, at each read. From Dec 29, 2026 on that were four at a second field, and a
loop under `lean --run`, which reads two fields of its range at each turn, took up to 1.4 times as long. Now it asks once about reads of one object that
are right behind each other, before the first of them, and by one multiplication and one comparison, which nearly every other structure's header fails.

What has to hold, for any structures that are watched, any objects and any number to multiply by:

* `asks_who_is_watched`: **an object that somebody is to be told of is never let go by.**
* `asked_once`: **the function gets what it got, and those who are told are told the same, in the same order,** as when it's asked at each read.

What's taken for granted, and where it's from:

* The header of an object that others have never changes, and an object has each field that's read of it: a read behind the object's last field reads what isn't
  its own. (The reads are right behind each other: where one is made, all are. None of slean's passes makes a read that wasn't there, or moves one past a `case`:
  `opt/loops.rs` and `rename.rs` write the ones that are there, under other names.)
* `Fills`: who's told changes nothing in the object but what's left to be made there, to what belongs there. That's the maker of a map (`fill` in the table): it writes
  its buckets, and its size where that isn't known yet. The others make what's in an array or a map, and the field holds the same one as before.
* `Made`: once it has been asked who's to be told of a field's read, the field holds what belongs there. That's what the question is for: whoever watches a field for
  something that's left to be made in it is told as long as it is. (And what is once made stays: other threads change nothing after that.)
* A field that's read only to be let go of isn't asked about, and what's there in the end is let go of.
* What a function sees of a map's object it tells beside this, by the object's own header and its keys (spec 043 FR38), which nobody changes who's told of a read.
* Each instruction does what Cranelift says of it. slean-ir's `reads_of_a_watched_field_are_told` runs a function that reads three fields, one of them twice, on ten
  thousand objects, watched and not, in both tiers of compiled code and in the interpreter, which asks at each read: all three tell the same.

| here | in the code | as read |
|---|---|---|
| `product`, `least` | `engines/slean-ir/src/field_reads.rs` `apart` | `7db084e9` |
| `fieldsOf` | `engines/slean-ir/src/field_reads.rs` `fields_of` | `dfaf1f3e` |
| the same: how a header is made | `engines/slean-ir/src/field_reads.rs` `header` | `3ead386d` |
| `asks`, `AreThose`, `atOnce` | `engines/slean-ir/src/jit/mod.rs` `Translator::tell_reads` | `08786570` |
| `Read.ask`: `test`, and who's called | `engines/slean-ir/src/jit/mod.rs` `Translator::tell_read` | `aeda5aec` |
| the same: what the fields hold | `engines/slean-ir/src/jit/mod.rs` `Translator::go_on_if_held` | `cfb7fc42` |
| the reads that are one question | `engines/slean-ir/src/field_reads.rs` `of_one` | `4d45ab11` |
| `Read.call` | `engines/slean-ir/src/field_reads.rs` `tell` | `e6494833` |
| the same: who's told of what | `engines/slean-ir/src/field_reads.rs` `tell_those` | `490d7df7` |
| `oneByOne`: by the interpreter | `engines/slean-ir/src/field_reads.rs` `field` | `503f1760` |
| `Fills`: a map's maker | `engines/lean-obj/src/later.rs` `fill` | `1a4a4149` |
| `Fills`: what else is made | `ports/slean-lean/src/env/raw_fields.rs` `ALWAYS` | `e216ee87` |
-/

namespace AskedOnce

/-! ## One multiplication and one comparison -/

/-- What a header gives multiplied by the number `by`, 32 bits of it. -/
def product (by' head : Nat) : Nat := head * by' % 2 ^ 32

/-- The least that these headers give. -/
def least (by' : Nat) (heads : List Nat) : Nat := heads.foldr (fun h n => min (product by' h) n) (2 ^ 32)

/-- Whether the code goes on to ask who's to be told, by the object's header `head`: if it's the only one that's asked for, or gives as much as the least of them. -/
def asks (by' : Nat) (heads : List Nat) (head : Nat) : Bool :=
  match heads with
  | [] => false
  | [one] => head == one
  | heads => decide (least by' heads ≤ product by' head)

theorem least_le (h : head ∈ heads) : least by' heads ≤ product by' head := by
  induction heads with
  | nil => cases h
  | cons x xs ih =>
    simp only [least, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left ..
    · exact Nat.le_trans (Nat.min_le_right ..) (ih h)

/-- **Whatever the number is, each header that's asked for stays.** -/
theorem asks_of_mem (h : head ∈ heads) : asks by' heads head = true := by
  unfold asks
  split
  · cases h
  · simp [List.mem_singleton.mp h]
  · exact decide_eq_true (least_le h)

/-! ## Reads right behind each other -/

/-- How many fields an object with this header has. -/
def fieldsOf (head : Nat) : Nat := head / 2 ^ 16 % 2 ^ 8

/-- What there is at a moment: what the object's fields hold, and all else, what has been noted among it. -/
structure State (V R : Type) where
  holds : Nat → V
  rest : R

/-- The read of a field, and who's to be told of it: the headers of the structures that are watched there; whether the object, as it is, may be one of them; and what
happens where the function calls whoever tells. -/
structure Read (V R : Type) where
  field : Nat
  heads : List Nat
  test : State V R → Bool
  call : State V R → State V R

variable {V R : Type}

/-- The question before the read. -/
def Read.ask (r : Read V R) (s : State V R) : State V R := if r.test s then r.call s else s

/-- What's asked and read one by one, each question before its read: what there is in the end, and what the function got. -/
def oneByOne : List (Read V R) → State V R → State V R × List V
  | [], s => (s, [])
  | r :: rs, s =>
    let (t, got) := oneByOne rs (r.ask s)
    (t, (r.ask s).holds r.field :: got)

/-- The headers of the structures that are watched where one of these is read, of those with so many `fields` at least. -/
def headers (fields : Nat) (rs : List (Read V R)) : List Nat := (rs.flatMap (·.heads)).filter (fields ≤ fieldsOf ·)

/-- `heads` are these, in whatever order and however often each: the code has each once, by its size. -/
def AreThose (heads : List Nat) (fields : Nat) (rs : List (Read V R)) : Prop := ∀ h, h ∈ heads ↔ h ∈ headers fields rs

/-- All questions before the first read, if the object's header is one of `heads`, or may be. -/
def atOnce (by' : Nat) (heads : List Nat) (head : Nat) (rs : List (Read V R)) (s : State V R) : State V R × List V :=
  let t := if asks by' heads head then rs.foldl (fun s r => r.ask s) s else s
  (t, rs.map fun r => t.holds r.field)

/-- Somebody may be told only of an object whose header is one of the structures' that are watched there. -/
def ByHeader (head : Nat) (rs : List (Read V R)) : Prop := ∀ r ∈ rs, ∀ s, r.test s = true → head ∈ r.heads

/-- **An object that somebody is to be told of is never let go by.** -/
theorem asks_who_is_watched {rs : List (Read V R)} (ha : AreThose heads fields rs) (hf : fields ≤ fieldsOf head) (hh : ByHeader head rs) (hr : r ∈ rs)
    (ht : r.test s = true) : asks by' heads head = true := by
  apply asks_of_mem
  rw [ha head]
  simp only [headers, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
  exact ⟨⟨r, hr, hh r hr s ht⟩, hf⟩

theorem let_go {rs : List (Read V R)} (ha : AreThose heads fields rs) (hf : fields ≤ fieldsOf head) (hh : ByHeader head rs) (hn : asks by' heads head = false)
    (hr : r ∈ rs) (s : State V R) : r.ask s = s := by
  unfold Read.ask
  split
  · next ht => rw [asks_who_is_watched ha hf hh hr ht] at hn; cases hn
  · rfl

/-- What there is after all questions, whether the object was let go by or not. -/
theorem all_asked {rs : List (Read V R)} (ha : AreThose heads fields rs) (hf : fields ≤ fieldsOf head) (hh : ByHeader head rs) (s : State V R) :
    (atOnce by' heads head rs s).1 = rs.foldl (fun s r => r.ask s) s := by
  simp only [atOnce]
  split
  · rfl
  · next hn =>
    have hn : asks by' heads head = false := by simpa using hn
    have (qs : List (Read V R)) (hq : ∀ q ∈ qs, q ∈ rs) : qs.foldl (fun s r => r.ask s) s = s := by
      induction qs with
      | nil => rfl
      | cons q qs ih =>
        rw [List.foldl_cons, let_go ha hf hh hn (hq q (.head _))]
        exact ih fun q h => hq q (.tail _ h)
    exact (this rs fun _ h => h).symm

/-! ## What the function gets -/

/-- Each field holds what it held at first, or what belongs there. -/
def Fine (start final : Nat → V) (s : State V R) : Prop := ∀ i, s.holds i = start i ∨ s.holds i = final i

/-- Who's told changes nothing in the object but to what belongs there. -/
def Fills (final : Nat → V) (rs : List (Read V R)) : Prop := ∀ r ∈ rs, ∀ s i, (r.ask s).holds i = s.holds i ∨ (r.ask s).holds i = final i

/-- Once it has been asked who's to be told of its read, a field holds what belongs there. -/
def Made (start final : Nat → V) (rs : List (Read V R)) : Prop := ∀ r ∈ rs, ∀ s, Fine start final s → (r.ask s).holds r.field = final r.field

theorem Fine.ask {start final : Nat → V} {rs : List (Read V R)} (hs : Fine start final s) (hf : Fills final rs) (hr : r ∈ rs) : Fine start final (r.ask s) := by
  intro i
  rcases hf r hr s i with h | h
  · rw [h]; exact hs i
  · exact .inr h

/-- What belongs in a field stays there. -/
theorem stays {final : Nat → V} {rs : List (Read V R)} {s : State V R} (hf : Fills final rs) (hi : s.holds i = final i) :
    (rs.foldl (fun s r => r.ask s) s).holds i = final i := by
  induction rs generalizing s with
  | nil => exact hi
  | cons r rs ih =>
    refine ih (fun q hq => hf q (.tail _ hq)) ?_
    rcases hf r (.head _) s i with h | h
    · rw [h, hi]
    · exact h

theorem got_in_the_end {start final : Nat → V} {rs : List (Read V R)} (hs : Fine start final s) (hf : Fills final rs) (hm : Made start final rs) :
    ∀ r ∈ rs, (rs.foldl (fun s r => r.ask s) s).holds r.field = final r.field := by
  induction rs generalizing s with
  | nil => intro r h; cases h
  | cons q rs ih =>
    have hf' : Fills final rs := fun r h => hf r (.tail _ h)
    intro r h
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact stays hf' (hm r (.head _) s hs)
    · exact ih (hs.ask hf (.head _)) hf' (fun r h => hm r (.tail _ h)) r h

theorem got_one_by_one {start final : Nat → V} {rs : List (Read V R)} (hs : Fine start final s) (hf : Fills final rs) (hm : Made start final rs) :
    oneByOne rs s = (rs.foldl (fun s r => r.ask s) s, rs.map fun r => final r.field) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have := ih (hs.ask hf (.head _)) (fun r h => hf r (.tail _ h)) (fun r h => hm r (.tail _ h))
    simp only [oneByOne, this, List.foldl_cons, List.map_cons, hm r (.head _) s hs]

/-- **All that's told, all that's made and all that the function gets is the same as when it's asked at each read.** -/
theorem asked_once {start final : Nat → V} {rs : List (Read V R)} (ha : AreThose heads fields rs) (hf : fields ≤ fieldsOf head) (hh : ByHeader head rs)
    (hs : Fine start final s) (hfill : Fills final rs) (hm : Made start final rs) : atOnce by' heads head rs s = oneByOne rs s := by
  have ht := all_asked (by' := by') ha hf hh s
  rw [got_one_by_one hs hfill hm]
  refine Prod.ext ht ?_
  simp only [atOnce] at ht ⊢
  rw [ht]
  exact List.map_congr_left (got_in_the_end hs hfill hm)

/-! ## Controls: each of the assumptions is needed, and a wrong bound is found out -/

namespace Controls

/-- The header of a map that waits, and those of a structure with three fields and a word beside them, and of a range. -/
def late : Nat := 0xf3030020
def constant : Nat := 0x30028
def range : Nat := 0x30020

/-- The number that the code takes for a range's two reads, with the headers that are watched there from Lean 4.36.0 on: these stay, the range goes by. -/
example : ([constant, 0x50038, 0x80050, 0xd0078, late].map (asks 0x71c2669a [constant, 0x50038, 0x80050, 0xd0078, late]), asks 0x71c2669a [constant, 0x50038, 0x80050, 0xd0078, late] range) =
    ([true, true, true, true, true], false) := by decide

/-- A bound that's one too high lets one of them go by. -/
example : decide (least 0x71c2669a [constant, late] + 1 ≤ product 0x71c2669a constant) = false ∨
    decide (least 0x71c2669a [constant, late] + 1 ≤ product 0x71c2669a late) = false := by decide

/-- A map's second field has 0 until somebody is told of its read, who puts 5 there; and its first, whose read nobody is told of, has 0 as well until then. -/
def buckets : Read Nat Nat := ⟨1, [late], fun s => s.holds 1 == 0, fun s => ⟨fun i => if i ≤ 1 then 5 else s.holds i, s.rest + 1⟩⟩
def size : Read Nat Nat := ⟨0, [], fun _ => false, id⟩
def waits : State Nat Nat := ⟨fun _ => 0, 0⟩

/-- Asked at once, one is told, and the function gets what's made. -/
example : let (s, got) := atOnce 0x71c2669a (headers 2 [buckets]) late [buckets, buckets] waits; (s.rest, got) = (1, [5, 5]) := by decide

/-- `Made` is needed: whoever reads the size first, and asks nobody, gets 0 where it isn't known, and what belongs there if the questions come first. (So a map whose size
isn't known is made before Lean's code has it.) -/
example : ((oneByOne [size, buckets] waits).2, (atOnce 0x71c2669a (headers 2 [size, buckets]) late [size, buckets] waits).2) = ([0, 5], [5, 5]) := by decide

/-- An object whose last field isn't read at all where it's said that it is: the header isn't asked for, and nobody is told. -/
example : (atOnce 0x71c2669a (headers 4 [buckets]) late [buckets] waits).1.rest = 0 := by decide

end Controls

#print axioms asks_who_is_watched
#print axioms asked_once

end AskedOnce
