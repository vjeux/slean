/-!
# The room for one chunk in a store's block (`engines/slean-term/src/chunked.rs`, spec 014 FR8)

A store's arrays lie in chunks that never move. Whoever writes the first entry of a chunk makes it, and several threads may do so at the same time: each comes with a piece of
memory, one of them puts his there, and the others' pieces go. All of these pieces were the system's. Now an array has room for one chunk in the block that its store begins with, and
whichever chunk is made first gets that. A thread takes the room by one exchange (`swap`), and puts it back if another one was quicker with that chunk.

**What is to be shown,** for any number of threads and chunks and whatever each does between two steps of another one:

* two chunks never share a piece, the room least of all (`no_two_chunks_share`);
* a chunk that's there stays where it is (`a_chunk_stays`), and nobody has given its memory back (`no_chunk_is_freed`), nor will anybody who comes later;
* once nobody is at it, each piece that the system was asked for is a chunk's, or was given back (`nothing_is_lost`): so the end of the array, which gives back all its chunks but the one in
  the block, gives back all there is, each once.

**Taken as given:** that what the system gives is zeros and nobody else's, and that the block goes after the last of its arrays (it's an `Arc`).

An array can begin with the chunks of another one (`Chunked::begins_with`, spec 014 FR118). Those aren't made here, so they're none of these, and the end leaves them to that one (`proofs/ConstantsReadOnce.lean`).

| here | in the code | as read |
|---|---|---|
| `takes`, `asks`, `puts`, `givesBack`, `frees` | `engines/slean-term/src/chunked.rs` `Chunked::allocate_chunk` | `b13ef4e5` |
| the array's end: every chunk of its own but the one in the block | `engines/slean-term/src/chunked.rs` `Chunked::drop` | `63496cf4` |
| `State.isThere` at first | `engines/slean-term/src/chunked.rs` `Arrays::array` | `d187f5c8` |
-/

namespace OneBlockForAStore

/-- Memory for a chunk: the room in the block, or what the system was asked for as the `n`-th. -/
inductive Piece where
  | room
  | own (n : Nat)
deriving DecidableEq

structure State where
  /-- The room is there for whoever comes next. -/
  isThere : Bool := true
  /-- Where each chunk lies, once it's made. -/
  chunk : Nat → Option Piece := fun _ => none
  /-- What each thread has brought for which chunk, and hasn't put there yet. -/
  has : Nat → Option (Nat × Piece) := fun _ => none
  asked : Nat := 0
  freed : Nat → Bool := fun _ => false

def put {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

/-- One step of the thread `t`, which makes the chunk `k`. -/
inductive Step : State → State → Prop
  | takes {s} (t k : Nat) (h : s.has t = none) (r : s.isThere = true) :
      Step s { s with isThere := false, has := put s.has t (some (k, .room)) }
  | asks {s} (t k : Nat) (h : s.has t = none) (r : s.isThere = false) :
      Step s { s with has := put s.has t (some (k, .own s.asked)), asked := s.asked + 1 }
  /-- The chunk isn't there yet: it's his piece from now on. -/
  | puts {s} (t k : Nat) (p : Piece) (h : s.has t = some (k, p)) (c : s.chunk k = none) :
      Step s { s with chunk := put s.chunk k (some p), has := put s.has t none }
  /-- Another one was quicker. -/
  | givesBack {s} (t k : Nat) (h : s.has t = some (k, .room)) (c : s.chunk k ≠ none) :
      Step s { s with isThere := true, has := put s.has t none }
  | frees {s} (t k n : Nat) (h : s.has t = some (k, .own n)) (c : s.chunk k ≠ none) :
      Step s { s with freed := put s.freed n true, has := put s.has t none }

/-- Whatever threads do, in any order. -/
inductive Comes : State → Prop
  | start : Comes {}
  | step {s s'} : Comes s → Step s s' → Comes s'

/-- Each piece is at one place. -/
structure Right (s : State) : Prop where
  chunks : ∀ k k' p, s.chunk k = some p → s.chunk k' = some p → k = k'
  hands : ∀ t t' k k' p, s.has t = some (k, p) → s.has t' = some (k', p) → t = t'
  handOrChunk : ∀ t k k' p, s.has t = some (k, p) → s.chunk k' ≠ some p
  there : s.isThere = true → (∀ k, s.chunk k ≠ some .room) ∧ ∀ t k, s.has t ≠ some (k, .room)
  freed : ∀ n, s.freed n = true → n < s.asked ∧ (∀ k, s.chunk k ≠ some (.own n)) ∧ ∀ t k, s.has t ≠ some (k, .own n)
  known : ∀ n, (∃ k, s.chunk k = some (.own n)) ∨ (∃ t k, s.has t = some (k, .own n)) → n < s.asked
  somewhere : ∀ n, n < s.asked → s.freed n = true ∨ (∃ k, s.chunk k = some (.own n)) ∨ ∃ t k, s.has t = some (k, .own n)

attribute [local grind =] put

theorem somewhere_step {s s' : State} (h : Right s) (st : Step s s') (n : Nat) (a : n < s'.asked) :
    s'.freed n = true ∨ (∃ k, s'.chunk k = some (.own n)) ∨ ∃ t k, s'.has t = some (k, .own n) := by
  have old := h.somewhere n
  cases st with
  | takes t k h r =>
    rcases old a with f | ⟨k', c⟩ | ⟨w, k', c⟩
    · exact .inl f
    · exact .inr (.inl ⟨k', c⟩)
    · exact .inr (.inr ⟨w, k', by grind⟩)
  | asks t k h r =>
    by_cases e : n = s.asked
    · exact .inr (.inr ⟨t, k, by grind⟩)
    · rcases old (by grind) with f | ⟨k', c⟩ | ⟨w, k', c⟩
      · exact .inl f
      · exact .inr (.inl ⟨k', c⟩)
      · exact .inr (.inr ⟨w, k', by grind⟩)
  | puts t k p h c =>
    rcases old a with f | ⟨k', c⟩ | ⟨w, k', c⟩
    · exact .inl f
    · exact .inr (.inl ⟨k', by grind⟩)
    · by_cases e : w = t
      · exact .inr (.inl ⟨k, by grind⟩)
      · exact .inr (.inr ⟨w, k', by grind⟩)
  | givesBack t k h c =>
    rcases old a with f | ⟨k', c⟩ | ⟨w, k', c⟩
    · exact .inl f
    · exact .inr (.inl ⟨k', c⟩)
    · exact .inr (.inr ⟨w, k', by grind⟩)
  | frees t k m h c =>
    rcases old a with f | ⟨k', c⟩ | ⟨w, k', c⟩
    · exact .inl (by grind)
    · exact .inr (.inl ⟨k', c⟩)
    · by_cases e : w = t
      · exact .inl (by grind)
      · exact .inr (.inr ⟨w, k', by grind⟩)

theorem right_step {s s' : State} (h : Right s) (st : Step s s') : Right s' := by
  -- the next one that the system gives is nobody's yet
  have newInHands : ∀ t k, s.has t ≠ some (k, .own s.asked) := fun t k e => absurd (h.known _ (.inr ⟨t, k, e⟩)) (Nat.lt_irrefl _)
  have newInChunks : ∀ k, s.chunk k ≠ some (.own s.asked) := fun k e => absurd (h.known _ (.inl ⟨k, e⟩)) (Nat.lt_irrefl _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, somewhere_step h st⟩ <;> obtain ⟨chunks, hands, handOrChunk, there, freed, known, _⟩ := h <;> cases st <;> grind

/-- That's so at each moment. -/
theorem right {s : State} (h : Comes s) : Right s := by
  induction h with
  | start => constructor <;> simp
  | step _ st h => exact right_step h st

/-- **Theorem.** Two chunks never lie in the same piece. -/
theorem no_two_chunks_share {s : State} (h : Comes s) {k k' : Nat} {p : Piece} (a : s.chunk k = some p) (b : s.chunk k' = some p) : k = k' :=
  (right h).chunks k k' p a b

/-- **Theorem.** A chunk's memory wasn't given back, and isn't there for anybody else. -/
theorem no_chunk_is_freed {s : State} (h : Comes s) (k : Nat) :
    (∀ n, s.chunk k = some (.own n) → s.freed n = false) ∧ (s.chunk k = some .room → s.isThere = false) := by
  have r := right h
  constructor
  · intro n c
    cases f : s.freed n with
    | false => rfl
    | true => exact absurd c ((r.freed n f).2.1 k)
  · intro c
    cases f : s.isThere with
    | false => rfl
    | true => exact absurd c ((r.there f).1 k)

/-- **Theorem.** A chunk that's there stays where it is, whatever anybody does. -/
theorem a_chunk_stays {s s' : State} (st : Step s s') {k : Nat} {p : Piece} (c : s.chunk k = some p) : s'.chunk k = some p := by
  cases st <;> grind

/-- **Theorem.** Once nobody is at it, what the system was asked for is a chunk's or was given back, and never both. -/
theorem nothing_is_lost {s : State} (h : Comes s) (o : ∀ t, s.has t = none) (n : Nat) (a : n < s.asked) :
    (s.freed n = true) ≠ ∃ k, s.chunk k = some (.own n) := by
  have r := right h
  have := r.somewhere n a
  have := r.freed n
  grind

/-! ## Control -/

/-- One that puts the room back though he has just made it a chunk. -/
inductive Wrong : State → State → Prop
  | right {s s'} : Step s s' → Wrong s s'
  | keeps {s} (t k : Nat) (h : s.has t = some (k, .room)) (c : s.chunk k = none) :
      Wrong s { s with chunk := put s.chunk k (some .room), has := put s.has t none, isThere := true }

/-- **Control.** Two chunks would lie in the block at one place. -/
theorem bug_the_room_is_put_back_in_any_case :
    ∃ s s' s'' s''', Wrong {} s ∧ Wrong s s' ∧ Wrong s' s'' ∧ Wrong s'' s''' ∧ s'''.chunk 0 = some .room ∧ s'''.chunk 1 = some .room :=
  ⟨_, _, _, _, .right (.takes 0 0 rfl rfl), .keeps 0 0 rfl rfl, .right (.takes 0 1 rfl rfl), .keeps 0 1 rfl rfl, rfl, rfl⟩

#print axioms no_two_chunks_share
#print axioms no_chunk_is_freed
#print axioms a_chunk_stays
#print axioms nothing_is_lost
#print axioms bug_the_room_is_put_back_in_any_case

end OneBlockForAStore
