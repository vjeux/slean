/-!
# Room for bytes that are made once and read by everybody (`Room`, `engines/slean-os/src/room.rs`, spec 017 DEC-15, FR83)

What a process has unpacked of a file lies in a `Room`: each place of it is empty until somebody puts bytes there, and from then on everybody reads them, without a lock, for as long as the room is there. All that slean reads of its files
goes by it, and a signal's handler does, too. So it's proved here, for any number of threads and of calls, in any order of their steps:

1. `no_race`: of any two that read or write one byte, one of them writing, the one that came first is known to the other one to have been before (by the memory orders as the code has them). So nobody reads half-written bytes.
2. `nobody_writes_there`: nobody writes what a place has, nor what another call was given to write on.
3. `from_there_on_nobodys`: what a call gives back of its part as it ends is nobody's by then, and what the next one gets is nobody's either.
4. `one_content`: once a place's word says where its bytes are, or that they can't be made, it says so for good, and the bytes there never change. `all_get_the_same`: so all who get something of a place get the same, whoever made it.
5. `as_they_were_made`: and that is what its maker left there, to the last byte.
6. `his_own`: nobody takes back, or makes an end of, what another one has begun.
7. `comes_through`: a call that waits for nobody can always go on, whatever the others do and wherever they've stopped, and it's through after five steps of its own. In a signal's handler nobody waits: that's what `PagesMadeWhenRead.lean`
   asks of whoever makes a page. `somebody_goes_on`: and of those that wait one always can.

And of the memory below: a part lies in one stretch (`fits_is`), at a multiple of 8 (`at_units`); no two places have one address, whichever threads ask for the stretches at once (`address_inj`, `address_add`); no number gets too large
(`no_overflow`); and a place's word says just where its bytes are (`word_is`, `long_ones_say_it`).

## What a step is

One reading or writing of bytes, any range at once; one compare-and-swap that succeeds. One that fails has done nothing, and whoever made it tries again with what he found, or finds the place's bytes (`Step.finds`). **What's known to whom** is
`Past`: the readings and writings that are before the next step of a call, by their numbers. A call knows its own; whoever succeeds on `taken` with `Acquire` learns what all those knew who had given something back with `Release` (each change of
`taken` is a compare-and-swap, so what one of them has released stays there); whoever puts a place's bytes there (`AcqRel`) says what he knows, and whoever finds them (`Acquire`) learns that. Where the code's orders say more than that, less is
known here than there: what's proved holds all the more. Two calls of one thread know nothing of each other here, so what's proved holds for a signal's handler and the thread that it has interrupted as for two threads.

A thread that reads a place's word may get an older one than there is. It finds the place without bytes then, and looks again, or makes them, as here (`Step.takes` doesn't ask what the word says): the word that says where the bytes are is the
last one there ever is.

## What it takes for granted, and who sees to that

* **The system** gives memory that nobody else in the process has (`MemoryStep.gets`), a whole number of pages, and keeps it there until it's given back.
* **Rust:** `make` gets its part as a `&mut [u8]`: so it writes there and nowhere else, and not after it has returned. Whoever has a place's bytes has borrowed the room (`Room::get`, `Room::make`): so nobody has any as the room goes, and all
  stretches are given back (`Room::drop`).
* **Whoever waits while he makes a place's bytes waits for a place that comes before that one,** by the places' numbers (`order` in `somebody_goes_on`). In `Form` a file's pieces have the places 2i and 2i + 1, which ask for nothing while they're
  made, and behind all of these come the hashes of the pieces of texts, one place each, which ask for pieces alone, and then those of the pieces of names: they ask for pieces, for hashes of texts, and for hashes of names in pieces before their own.
* **A place's bytes follow from the place alone,** whoever makes them. Nothing here rests on it but this: it doesn't matter who was first.
* **A thread that's stopped for good** in the middle of making (spec 044 FR10) leaves the place as it is. Whoever waits for it says so (`Spinning`, in `Form::make`), and the process ends (FR42), as for any lock that such a thread holds.

| here | in the code | as read |
|---|---|---|
| `Step`, each step of one call; `Call.begun`: `Begun` | `engines/slean-os/src/room.rs` `Room::make` | `380eccd8` |
| `Step.takesBack`; `Step.panics` | `engines/slean-os/src/room.rs` `Begun::drop` | `60cf6b45` |
| `Step.finds` for who only looks | `engines/slean-os/src/room.rs` `Room::get` | `e09c8652` |
| `thereOf`; `Step.reads` | `engines/slean-os/src/room.rs` `Room::there` | `3c52a5e0` |
| `Step.takes`, `fits`, `size` | `engines/slean-os/src/room.rs` `Room::take` | `34b9527c` |
| `State`, as it begins | `engines/slean-os/src/room.rs` `Room::new` | `0101cafe` |
| all stretches go, and nobody has anything of them | `engines/slean-os/src/room.rs` `Room::drop` | `a74f5927` |
| `MemoryStep` | `engines/slean-os/src/room.rs` `stretch_at` | `f6ae77d1` |
| `MemoryStep.gets` | `engines/slean-os/src/pages.rs` `new` | `9b4fbf9c` |
| `MemoryStep.givesBack` | `engines/slean-os/src/pages.rs` `free` | `fe39c741` |
| `unit` | `engines/slean-os/src/room.rs` `UNIT` | `af5b92f1` |
| `first` | `engines/slean-os/src/room.rs` `FIRST` | `a710ac75` |
| `stretches` | `engines/slean-os/src/room.rs` `STRETCHES` | `017ec85d` |
| `BITS` | `engines/slean-os/src/room.rs` `BITS` | `e63daa09` |
| `LONG` | `engines/slean-os/src/room.rs` `LONG` | `9d76a97c` |
| `Word.empty`, 0 | `engines/slean-os/src/room.rs` `EMPTY` | `8ad4d96a` |
| `Word.begun`, 1 | `engines/slean-os/src/room.rs` `BEGUN` | `f1d9a7d5` |
| `Word.never`, 2 | `engines/slean-os/src/room.rs` `NEVER` | `4afe9716` |
| who waits for nobody | `engines/slean-os/src/late.rs` `answers` | `ae64af3b` |
| the same: the handler says so | `engines/slean-os/src/late.rs` `answering` | `4ffb100a` |
| whoever waits says so | `engines/slean-pack/src/form/read.rs` `Form::make` | `a3bc04a9` |
| `order`: asks for nothing | `engines/slean-pack/src/form/read.rs` `Form::unpack` | `9f987c3e` |
| `order`: asks for nothing | `engines/slean-pack/src/form/read.rs` `Form::work` | `7da0c87d` |
| `order`: asks for a piece, before it begins | `engines/slean-pack/src/form/read.rs` `Form::text_hash` | `a1aa7b7a` |
| the same: behind the pieces, before the names' hashes | `engines/slean-pack/src/form/read.rs` `Form::room_of_text_hashes` | `34548bd6` |
| `order`: asks for pieces, for texts' hashes, and for names' before its own | `engines/slean-pack/src/form/read.rs` `Form::make_hashes` | `c4197afd` |
| the same: of a prefix, whose number is less | `engines/slean-pack/src/form/read.rs` `Form::hash_alone` | `74aa0240` |
| the same: of the pieces up to that one's, the first one first. Those before `hashed` have theirs: who raised that number (`Release`) had found or made them, and who reads it (`Acquire`) knows what they knew, so it finds them, too | `engines/slean-pack/src/form/read.rs` `Form::hash_of_long` | `3379335f` |
-/

namespace RoomForBytes

/-- Lean's library has these two under these names from v4.36 on. -/
theorem ite_eq_left {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := if_neg h

/-! ## Where a part lies -/

/-- `UNIT`. -/
def unit : Nat := 8
/-- `FIRST`, `STRETCHES`. -/
def first : Nat := 2 ^ 16
def stretches : Nat := 32

/-- How long the stretch `k` is, and at which place of all stretches together it begins: behind those before it, which are as long as it is but for the first one's length. -/
def long (k : Nat) : Nat := first * 2 ^ k
def begins (k : Nat) : Nat := long k - first

/-- `Room::take`, its inner loop: from which place on, `at_` or later, `size` bytes lie in one stretch. (The loop goes on to a later stretch each time, so it ends after `stretches` rounds.) -/
def fits : (rounds : Nat) → (size at_ : Nat) → Option Nat
  | 0, _, _ => none
  | n + 1, size, at_ =>
    let k := (at_ / first + 1).log2
    if stretches ≤ k then none
    else if size ≤ long k - (at_ - begins k) then some at_
    else fits n size (at_ + (long k - (at_ - begins k)))

theorem pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)

theorem in_stretch (at_ : Nat) : begins (at_ / first + 1).log2 ≤ at_ ∧ at_ < begins (at_ / first + 1).log2 + long (at_ / first + 1).log2 := by
  have h1 := Nat.log2_self_le (n := at_ / first + 1) (Nat.succ_ne_zero _)
  have h2 := Nat.lt_log2_self (n := at_ / first + 1)
  generalize (at_ / first + 1).log2 = k at h1 h2 ⊢
  rw [Nat.pow_succ] at h2
  have := pos k
  unfold begins long first at *
  generalize 2 ^ k = m at *
  omega

/-- **A part lies in one stretch,** at or behind the place from which on nobody has anything. -/
theorem fits_is : ∀ {rounds size at_ p : Nat}, fits rounds size at_ = some p → at_ ≤ p ∧ ∃ k, k < stretches ∧ begins k ≤ p ∧ p + size ≤ begins k + long k
  | 0, _, _, _, h => by cases h
  | n + 1, size, at_, p, h => by
    have ⟨b, l⟩ := in_stretch at_
    unfold fits at h
    dsimp only at h
    split at h
    · cases h
    · next q =>
      split at h
      · next f => cases h; exact ⟨Nat.le_refl _, _, by omega, b, by omega⟩
      · have ⟨a, r⟩ := fits_is h; exact ⟨by omega, r⟩

/-- Each part begins at a multiple of `UNIT`. -/
theorem fits_at : ∀ {rounds size at_ p : Nat}, fits rounds size at_ = some p → at_ % unit = 0 → p % unit = 0
  | 0, _, _, _, h, _ => by cases h
  | n + 1, size, at_, p, h, u => by
    have ⟨b, l⟩ := in_stretch at_
    have := pos (at_ / first + 1).log2
    unfold fits at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h; exact u
      · refine fits_at h ?_
        unfold begins long first unit at *
        generalize 2 ^ (at_ / 2 ^ 16 + 1).log2 = m at *
        omega

/-- The stretch of a place is the only one that it's in. -/
theorem which_is {p k : Nat} (h1 : begins k ≤ p) (h2 : p < begins k + long k) : (p / first + 1).log2 = k := by
  have m0 := pos k
  have a : 2 ^ k ≤ p / first + 1 := by
    unfold begins long first at *
    generalize 2 ^ k = m at *
    omega
  have b : p / first + 1 < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    unfold begins long first at *
    generalize 2 ^ k = m at *
    omega
  exact (Nat.log2_eq_iff (by omega)).mpr ⟨a, b⟩

/-! ## The room, and who's at it -/

/-- What's known of what was done before: of every reading and writing its number, where the memory orders say that it was before. -/
abbrev Past := Nat → Prop
def Past.and (a b : Past) : Past := fun i => a i ∨ b i
def Past.with (a : Past) (n : Nat) : Past := fun i => a i ∨ i = n
def nothing : Past := fun _ => False

/-- Somebody has read or written the bytes from `at_` to `end_`. -/
structure Access where
  at_ : Nat
  end_ : Nat
  writes : Bool
  /-- What was before it. -/
  past : Past

/-- What a place's word says. -/
inductive Word where
  /-- Nobody has asked for its bytes. -/
  | empty
  /-- Somebody makes them. -/
  | begun
  /-- They can't be made. -/
  | never
  /-- They're `used` bytes, behind the word that the part which begins at `at_` has before them. -/
  | there (at_ used : Nat)
deriving DecidableEq

/-- Nobody's bytes are there yet. -/
def Word.isOpen : Word → Bool | .empty | .begun => true | _ => false

/-- How far a call of `Room::make` or `Room::get` is. -/
inductive Phase where
  /-- It looks at the word, or waits. -/
  | asks
  /-- `make` writes into the part that it was given. -/
  | makes
  /-- That's over, and said how many of the bytes are used; or that there are none. -/
  | made (used : Option Nat)
  /-- What isn't used of the part is given back, or it isn't the last one any more. -/
  | gave (used : Option Nat)
  /-- Long ones have their length before them. -/
  | ready (used : Option Nat)
  /-- It's over: that's what the place has. -/
  | has (w : Word)
  /-- The system has no more memory. -/
  | none_

structure Call where
  phase : Phase := .asks
  /-- It has said that it makes them, and hasn't taken that back (`Begun`). -/
  begun : Bool := false
  /-- What it was given, and hasn't given back. -/
  part : Option (Nat × Nat) := none
  past : Past := nothing

structure State where
  /-- Each place's word, and what whoever reads that knows by it. -/
  word : Nat → Word := fun _ => .empty
  known : Nat → Past := fun _ => nothing
  /-- How much of all stretches was given to somebody, and what whoever gets the next part knows by it. -/
  taken : Nat := 0
  free : Past := nothing
  calls : Nat → Call := fun _ => {}
  mem : Nat → Nat
  /-- All readings and writings of bytes, by their numbers. -/
  n : Nat := 0
  log : Nat → Access := fun _ => ⟨0, 0, false, nothing⟩

/-- `BITS`, `LONG`. -/
def BITS : Nat := 19
def LONG : Nat := 2 ^ BITS - 1
/-- How much a part is that has room for `len` bytes. -/
def size (len : Nat) : Nat := (len + unit + (unit - 1)) / unit * unit
/-- How much of it is given back, if `used` of `len` bytes are used. -/
def left (len used : Nat) : Nat := (len - used) / unit * unit

def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else f j

/-- What a call puts into the word at its end. -/
def Phase.says (at_ : Nat) : Option Nat → Word
  | none => .never
  | some used => .there at_ used

/-- The bytes of the word that a long one has before it. -/
def lengthAt (used i : Nat) : Nat := used / 2 ^ (8 * i) % 2 ^ 8

namespace State
variable (s : State)
def call (c : Nat) (x : Call) : State := { s with calls := upd s.calls c x }
/-- The call `c` reads or writes these bytes. -/
def access (c at_ end_ : Nat) (writes : Bool) : State :=
  { s with n := s.n + 1, log := upd s.log s.n ⟨at_, end_, writes, (s.calls c).past⟩, calls := upd s.calls c { s.calls c with past := (s.calls c).past.with s.n } }
/-- What's there from `at_` to `end_` afterwards. -/
def write (at_ end_ : Nat) (v : Nat → Nat) : State := { s with mem := fun b => if at_ ≤ b ∧ b < end_ then v b else s.mem b }
end State

/-- **A step of one of the calls,** of which the call `c` asks for the place `place c`, with room for `len c` bytes. -/
inductive Step (place len : Nat → Nat) : State → State → Prop where
  /-- It says that it makes the place's bytes: `begin`. -/
  | begins (c : Nat) {s} (h : (s.calls c).phase = .asks) (n : (s.calls c).begun = false) (e : s.word (place c) = .empty) :
      Step place len s ({ s with word := upd s.word (place c) .begun }.call c { s.calls c with begun := true })
  /-- `take`: one compare-and-swap that finds `taken` as it was read, `Acquire`. (Whether it has begun or not: a signal's handler makes them as well.) -/
  | takes (c at_ : Nat) {s} (h : (s.calls c).phase = .asks) (f : fits stretches (size (len c)) s.taken = some at_) :
      Step place len s { s.call c { s.calls c with phase := .makes, part := some (at_, at_ + size (len c)), past := (s.calls c).past.and s.free } with taken := at_ + size (len c) }
  /-- There's no memory: whoever has begun takes that back, and nobody else does. -/
  | noMemory (c : Nat) {s} (h : (s.calls c).phase = .asks) (n : (s.calls c).begun = false) : Step place len s (s.call c { s.calls c with phase := .none_ })
  | takesBack (c : Nat) {s} (h : (s.calls c).phase = .asks) (b : (s.calls c).begun = true) :
      Step place len s ({ s with word := if s.word (place c) = Word.begun then upd s.word (place c) .empty else s.word }.call c { s.calls c with phase := .none_, begun := false })
  /-- `make` reads some of the `len c` bytes that it was given, or writes them, whatever it likes. -/
  | looks (c at_ end_ a b : Nat) {s} (h : (s.calls c).phase = .makes) (p : (s.calls c).part = some (at_, end_)) (ha : at_ + unit ≤ a) (hb : b ≤ at_ + unit + len c) : Step place len s (s.access c a b false)
  | writes (c at_ end_ a b : Nat) (v : Nat → Nat) {s} (h : (s.calls c).phase = .makes) (p : (s.calls c).part = some (at_, end_)) (ha : at_ + unit ≤ a) (hb : b ≤ at_ + unit + len c) :
      Step place len s ((s.access c a b true).write a b v)
  /-- It says how many of them are used, or that they can't be made. -/
  | ends (c : Nat) (used : Option Nat) {s} (h : (s.calls c).phase = .makes) (u : ∀ k, used = some k → k ≤ len c) : Step place len s (s.call c { s.calls c with phase := .made used })
  /-- It panics: nothing is given back, and the word says that they can't be made (`Begun::drop`). -/
  | panics (c : Nat) {s} (h : (s.calls c).phase = .makes) : Step place len s (s.call c { s.calls c with phase := .ready none })
  /-- What isn't used is given back if nobody was given anything behind it: one compare-and-swap, `Release`. -/
  | givesBack (c at_ end_ : Nat) (used : Option Nat) {s} (h : (s.calls c).phase = .made used) (p : (s.calls c).part = some (at_, end_)) (last : s.taken = end_) :
      Step place len s { s.call c { s.calls c with phase := .gave used, part := some (at_, end_ - left (len c) (used.getD 0)) } with
        taken := end_ - left (len c) (used.getD 0), free := s.free.and (s.calls c).past }
  | keeps (c at_ end_ : Nat) (used : Option Nat) {s} (h : (s.calls c).phase = .made used) (p : (s.calls c).part = some (at_, end_)) (last : s.taken ≠ end_) : Step place len s (s.call c { s.calls c with phase := .gave used })
  | short (c : Nat) (used : Option Nat) {s} (h : (s.calls c).phase = .gave used) (l : ∀ k, used = some k → k < LONG) : Step place len s (s.call c { s.calls c with phase := .ready used })
  | says_long (c at_ end_ used : Nat) {s} (h : (s.calls c).phase = .gave (some used)) (p : (s.calls c).part = some (at_, end_)) (l : LONG ≤ used) :
      Step place len s (((s.access c at_ (at_ + unit) true).write at_ (at_ + unit) fun b => lengthAt used (b - at_)).call c { s.calls c with phase := .ready (some used), past := (s.calls c).past.with s.n })
  /-- The first one's bytes are what the place has: one compare-and-swap, `AcqRel`. -/
  | puts (c at_ end_ : Nat) (used : Option Nat) {s} (h : (s.calls c).phase = .ready used) (p : (s.calls c).part = some (at_, end_)) (o : (s.word (place c)).isOpen = true) :
      Step place len s { s.call c { s.calls c with phase := .has (Phase.says at_ used), past := (s.calls c).past.and (s.known (place c)) } with
        word := upd s.word (place c) (Phase.says at_ used), known := upd s.known (place c) ((s.known (place c)).and (s.calls c).past) }
  /-- Whoever finds that the place has its bytes, or never has any, is through: `Acquire`. -/
  | finds (c : Nat) {s} (h : (s.calls c).phase = .asks ∨ ∃ used, (s.calls c).phase = .ready used) (o : (s.word (place c)).isOpen = false) :
      Step place len s (s.call c { s.calls c with phase := .has (s.word (place c)), past := (s.calls c).past.and (s.known (place c)) })
  /-- Whoever has got them reads them, for as long as he likes. -/
  | reads (c at_ used a b : Nat) {s} (h : (s.calls c).phase = .has (.there at_ used)) (ha : at_ ≤ a) (hb : b ≤ at_ + unit + used) : Step place len s (s.access c a b false)

inductive Reachable (place len : Nat → Nat) (mem : Nat → Nat) : State → Prop where
  | start : Reachable place len mem { mem }
  | step {s s'} (h : Reachable place len mem s) (st : Step place len s s') : Reachable place len mem s'

/-! ## What always holds -/

def Access.has (a : Access) (b : Nat) : Prop := a.at_ ≤ b ∧ b < a.end_

/-- **No two of them race:** of two that are about one byte, one of them a writing, the earlier one is known to be before the later one. -/
def State.NoRace (s : State) : Prop := ∀ i j b, i < j → j < s.n → (s.log i).has b → (s.log j).has b → ((s.log i).writes = true ∨ (s.log j).writes = true) → (s.log j).past i

/-- Whoever has a part and hasn't put it anywhere. -/
def Phase.isOwn : Phase → Bool | .makes | .made _ | .gave _ | .ready _ => true | _ => false

/-- What holds of the call `c` by how far it is. -/
def Fine (place len : Nat → Nat) (s : State) (c : Nat) : Prop := match (s.calls c).phase with
  | .asks | .none_ => (s.calls c).part = none
  | .makes => ∃ p, (s.calls c).part = some (p, p + size (len c))
  | .made u => (∃ p, (s.calls c).part = some (p, p + size (len c))) ∧ ∀ k, u = some k → k ≤ len c
  | .gave u => ∃ p e, (s.calls c).part = some (p, e) ∧ ∀ k, u = some k → p + unit + k ≤ e
  | .ready u => ∃ p e, (s.calls c).part = some (p, e) ∧ ∀ k, u = some k → p + unit + k ≤ e ∧ (LONG ≤ k → ∀ i, i < unit → s.mem (p + i) = lengthAt k i)
  | .has w => w = s.word (place c) ∧ w.isOpen = false ∧ ∀ i, s.known (place c) i → (s.calls c).past i

structure Good (place len : Nat → Nat) (s : State) : Prop where
  /-- Each part has a word at least, and all lie before what's still nobody's. -/
  parts : ∀ c p e, (s.calls c).part = some (p, e) → p + unit ≤ e ∧ e ≤ s.taken
  /-- No two have a byte in common. -/
  apart : ∀ c d p e q f, c ≠ d → (s.calls c).part = some (p, e) → (s.calls d).part = some (q, f) → e ≤ q ∨ f ≤ p
  fine : ∀ c, Fine place len s c
  /-- Whoever has a part for himself knows of all that was ever done there. -/
  own : ∀ c p e, (s.calls c).part = some (p, e) → (s.calls c).phase.isOwn = true → ∀ i b, i < s.n → p ≤ b → b < e → (s.log i).has b → (s.calls c).past i
  /-- And whoever gets the next one will. -/
  free : ∀ i b, i < s.n → s.taken ≤ b → (s.log i).has b → s.free i
  /-- What a place has is some call's part, which is over; and whoever gets it knows of all that was written there. -/
  said : ∀ P p u, s.word P = .there p u → ∃ c e w, (s.calls c).part = some (p, e) ∧ p + unit + u ≤ e ∧ (s.calls c).phase = .has w ∧
    (∀ i b, i < s.n → p ≤ b → b < e → (s.log i).has b → (s.log i).writes = true → s.known P i) ∧ (LONG ≤ u → ∀ i, i < unit → s.mem (p + i) = lengthAt u i)
  noRace : s.NoRace

theorem size_is (len : Nat) : len + unit ≤ size len := by unfold size unit; omega
theorem left_is {len used : Nat} (h : used ≤ len) : used + unit + left len used ≤ size len := by unfold left size unit; omega

theorem good_start (place len mem : Nat → Nat) : Good place len { mem } := by
  constructor <;> simp [Fine, State.NoRace, Phase.isOwn]

theorem Fine.same {place len : Nat → Nat} {s s' : State} {c : Nat} (f : Fine place len s c) (hc : s'.calls c = s.calls c) (hw : ∀ w, (s.calls c).phase = .has w → s'.word (place c) = s.word (place c) ∧ s'.known (place c) = s.known (place c))
    (hm : ∀ p e b, (s.calls c).part = some (p, e) → (s.calls c).phase.isOwn = true → p ≤ b → b < e → s'.mem b = s.mem b) : Fine place len s' c := by
  unfold Fine at f ⊢
  rw [hc]
  split at f
  · exact f
  · exact f
  · exact f
  · exact f
  · exact f
  · next u hu =>
    obtain ⟨p, e, hp, k⟩ := f
    refine ⟨p, e, hp, fun j hj => ⟨(k j hj).1, fun l i hi => ?_⟩⟩
    have := (k j hj).1
    rw [hm p e (p + i) hp (by rw [hu]; rfl) (by omega) (by omega)]
    exact (k j hj).2 l i hi
  · next w hw' =>
    obtain ⟨h1, h2⟩ := hw w hw'
    rw [h1, h2]; exact f

/-- A call goes on, and nothing changes for anybody else. -/
theorem good_call {place len : Nat → Nat} {s : State} (g : Good place len s) (c : Nat) (x : Call) (hp : x.part = (s.calls c).part) (hk : ∀ i, (s.calls c).past i → x.past i)
    (ho : x.phase.isOwn = true → (s.calls c).phase.isOwn = true) (hh : ∀ w, (s.calls c).phase ≠ .has w) (f : Fine place len (s.call c x) c) : Good place len (s.call c x) := by
  obtain ⟨parts, apart, fine, own, free, said, noRace⟩ := g
  have part : ∀ d, ((s.call c x).calls d).part = (s.calls d).part := fun d => by
    simp only [State.call, upd]; split
    · next e => rw [e, hp]
    · rfl
  refine ⟨fun d p e h => parts d p e (part d ▸ h), fun d d' p e q f n h h' => apart d d' p e q f n (part d ▸ h) (part d' ▸ h'), fun d => ?_, fun d p e h o i b hi h1 h2 hb => ?_, free, fun P p u e => ?_, noRace⟩
  · by_cases e : d = c
    · rw [e]; exact f
    · exact (fine d).same (by simp [State.call, upd, e]) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ _ => rfl)
  · by_cases e' : d = c
    · subst e'
      simp only [State.call, upd, ↓reduceIte] at o ⊢
      exact hk i (own d p e (part d ▸ h) (ho o) i b hi h1 h2 hb)
    · simp only [State.call, upd, e', ↓reduceIte] at h o ⊢
      exact own d p e h o i b hi h1 h2 hb
  · obtain ⟨d, e, w, h1, h2, h3, h4⟩ := said P p u e
    refine ⟨d, e, w, by rw [part]; exact h1, h2, ?_, h4⟩
    have : d ≠ c := fun e => hh w (e ▸ h3)
    simp only [State.call, upd, this, ↓reduceIte]; exact h3

/-- Somebody reads or writes some bytes: of a part of his own, or of what a place has. -/
theorem good_access {place len : Nat → Nat} {s : State} (g : Good place len s) (c a b : Nat) (w : Bool) (m : Nat → Nat) (hm : ∀ x, w = false ∨ ¬ (a ≤ x ∧ x < b) → m x = s.mem x)
    (h : (∃ p e, (s.calls c).part = some (p, e) ∧ (s.calls c).phase.isOwn = true ∧ p ≤ a ∧ b ≤ e) ∨ w = false ∧ ∃ p u, (s.calls c).phase = .has (.there p u) ∧ p ≤ a ∧ b ≤ p + unit + u)
    (hr : ∀ u, (s.calls c).phase ≠ .ready u) : Good place len { s.access c a b w with mem := m } := by
  obtain ⟨parts, apart, fine, own, free, said, noRace⟩ := g
  -- nobody else has these bytes for himself
  have mine : ∀ d p e x, (s.calls d).part = some (p, e) → (s.calls d).phase.isOwn = true → d ≠ c → p ≤ x → x < e → a ≤ x → x < b → False := by
    intro d p e x hd od n h3 h4 h5 h6
    rcases h with ⟨q, f, hc, _, h1, h2⟩ | ⟨-, q, u, hc, h1, h2⟩
    · have := apart d c p e q f n hd hc; omega
    · have f := fine c
      unfold Fine at f; rw [hc] at f
      obtain ⟨d', e', w', h7, h8, h9, -⟩ := said (place c) q u f.1.symm
      have : d ≠ d' := fun e => by rw [e, h9] at od; cases od
      have := apart d d' p e q e' this hd h7; omega
  -- and if they're written, no place has them
  have nobodys : w = true → ∀ d p e v x, (s.calls d).part = some (p, e) → (s.calls d).phase = .has v → p ≤ x → x < e → a ≤ x → x < b → False := by
    intro hw d p e v x hd od h3 h4 h5 h6
    rcases h with ⟨q, f, hc, oc, h1, h2⟩ | ⟨h, -⟩
    · have : d ≠ c := fun e => by rw [e] at od; rw [od] at oc; cases oc
      have := apart d c p e q f this hd hc; omega
    · rw [h] at hw; cases hw
  have part : ∀ d, ((s.access c a b w).calls d).part = (s.calls d).part ∧ ((s.access c a b w).calls d).phase = (s.calls d).phase := fun d => by
    simp only [State.access, upd]; split
    · next e => rw [e]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have past : ∀ d i, (s.calls d).past i → ((s.access c a b w).calls d).past i := fun d i h => by
    simp only [State.access, upd]; split
    · next e => rw [e] at h; exact .inl h
    · exact h
  have old : ∀ i, i < s.n → (s.access c a b w).log i = s.log i := fun i h => by simp only [State.access, upd]; split; omega; rfl
  have new : (s.access c a b w).log s.n = ⟨a, b, w, (s.calls c).past⟩ := by simp [State.access, upd]
  refine ⟨fun d p e h => parts d p e ((part d).1 ▸ h), fun d d' p e q f n h h' => apart d d' p e q f n ((part d).1 ▸ h) ((part d').1 ▸ h'), fun d => ?_, fun d p e h o i x hi h1 h2 hb => ?_, fun i x hi hx hb => ?_, fun P p u e => ?_, ?_⟩
  · have f := fine d
    unfold Fine at f ⊢
    simp only [(part d).1, (part d).2]
    cases hd : (s.calls d).phase <;> simp only [hd] at f ⊢
    · exact f
    · exact f
    · exact f
    · exact f
    · next u =>
      obtain ⟨p, e, hp, k⟩ := f
      refine ⟨p, e, hp, fun j hj => ⟨(k j hj).1, fun l i hi => ?_⟩⟩
      have := (k j hj).1
      rw [hm (p + i) (.inr fun q => mine d p e (p + i) hp (by rw [hd]; rfl) (fun e => hr u (e ▸ hd)) (by omega) (by omega) q.1 q.2)]
      exact (k j hj).2 l i hi
    · exact ⟨f.1, f.2.1, fun i h => past d i (f.2.2 i h)⟩
    · exact f
  · rw [(part d).1] at h; rw [(part d).2] at o
    rcases Nat.lt_or_ge i s.n with q | q
    · exact past d i (own d p e h o i x q h1 h2 (old i q ▸ hb))
    · have : i = s.n := by change i < s.n + 1 at hi; omega
      subst this
      rw [show ({ s.access c a b w with mem := m } : State).log s.n = _ from new] at hb
      by_cases n : d = c
      · subst n; show ((s.access d a b w).calls d).past s.n; simp [State.access, upd, Past.with]
      · exact (mine d p e x h o n h1 h2 hb.1 hb.2).elim
  · rcases Nat.lt_or_ge i s.n with q | q
    · exact free i x q hx (old i q ▸ hb)
    · have : i = s.n := by change i < s.n + 1 at hi; omega
      subst this
      rw [show ({ s.access c a b w with mem := m } : State).log s.n = _ from new] at hb
      exfalso
      obtain ⟨h5, h6⟩ : a ≤ x ∧ x < b := hb
      change s.taken ≤ x at hx
      rcases h with ⟨q, f, hc, _, h1, h2⟩ | ⟨-, q, u, hc, h1, h2⟩
      · have := parts c q f hc; omega
      · have f := fine c
        unfold Fine at f; rw [hc] at f
        obtain ⟨d', e', w', h7, h8, h9, -⟩ := said (place c) q u f.1.symm
        have := parts d' q e' h7; omega
  · obtain ⟨d, f, v, h1, h2, h3, h4, h5⟩ := said P p u e
    refine ⟨d, f, v, by rw [(part d).1]; exact h1, h2, by rw [(part d).2]; exact h3, fun i x hi hx hy hb hw => ?_, fun l i hi => ?_⟩
    · rcases Nat.lt_or_ge i s.n with q | q
      · rw [show ({ s.access c a b w with mem := m } : State).log i = _ from old i q] at hb hw
        exact h4 i x q hx hy hb hw
      · have : i = s.n := by change i < s.n + 1 at hi; omega
        subst this
        rw [show ({ s.access c a b w with mem := m } : State).log s.n = _ from new] at hb hw
        exact (nobodys hw d p f v x h1 h3 hx hy hb.1 hb.2).elim
    · show m (p + i) = _
      rw [hm (p + i) ?_]
      · exact h5 l i hi
      · cases w with
        | false => exact .inl rfl
        | true => exact .inr fun q => nobodys rfl d p f v (p + i) h1 h3 (by omega) (by omega) q.1 q.2
  · intro i j x hij hj hi' hj' hw
    rcases Nat.lt_or_ge j s.n with q | q
    · rw [show ({ s.access c a b w with mem := m } : State).log i = _ from old i (by omega), show ({ s.access c a b w with mem := m } : State).log j = _ from old j q] at *
      exact noRace i j x hij q hi' hj' hw
    · have : j = s.n := by change j < s.n + 1 at hj; omega
      subst this
      rw [show ({ s.access c a b w with mem := m } : State).log i = _ from old i hij] at hi' hw
      rw [show ({ s.access c a b w with mem := m } : State).log s.n = _ from new] at hj' hw ⊢
      show (s.calls c).past i
      obtain ⟨h5, h6⟩ : a ≤ x ∧ x < b := hj'
      rcases h with ⟨p, f, hc, oc, h1, h2⟩ | ⟨hw', p, u, hc, h1, h2⟩
      · exact own c p f hc oc i x hij (by omega) (by omega) hi'
      · have f := fine c
        unfold Fine at f; rw [hc] at f
        obtain ⟨d', e', w', h7, h8, h9, h10, -⟩ := said (place c) p u f.1.symm
        exact f.2.2 i (h10 i x hij (by omega) (by omega) hi' (hw.resolve_right (by rw [hw']; simp)))

/-- A place's word says that somebody makes the bytes, or doesn't any more. -/
theorem good_opens {place len : Nat → Nat} {s : State} (g : Good place len s) (p : Nat) (w : Word) (h : (s.word p).isOpen = true) (o : w.isOpen = true) : Good place len { s with word := upd s.word p w } := by
  obtain ⟨parts, apart, fine, own, free, said, noRace⟩ := g
  refine ⟨parts, apart, fun c => ?_, own, free, fun P q u e => ?_, noRace⟩
  · have f := fine c
    unfold Fine at f ⊢
    simp only [upd] at *
    cases hc : (s.calls c).phase <;> simp only [hc] at f ⊢ <;> grind
  · simp only [upd] at e ⊢
    split at e
    · subst e; cases o
    · exact said P q u e

/-- **One step keeps all of it.** -/
theorem good_step {place len : Nat → Nat} {s s' : State} (g : Good place len s) (st : Step place len s s') : Good place len s' := by
  cases st with
  | begins c h n e =>
    have g1 := good_opens g (place c) .begun (by rw [e]; rfl) rfl
    have f := g.fine c
    unfold Fine at f; rw [h] at f
    exact good_call g1 c _ rfl (fun _ h => h) (fun o => by simp only [h] at o; cases o) (fun w e => by simp only [h] at e; cases e)
      (by unfold Fine; simp only [State.call, upd, ↓reduceIte, h]; exact f)
  | takesBack c h b =>
    have f := g.fine c
    unfold Fine at f; rw [h] at f
    split
    · next e =>
      exact good_call (good_opens g (place c) .empty (by rw [e]; rfl) rfl) c _ rfl (fun _ h => h) (fun h => by cases h) (fun w e => by simp only [h] at e; cases e)
        (by unfold Fine; simp only [State.call, upd, ↓reduceIte]; exact f)
    · exact good_call g c _ rfl (fun _ h => h) (fun h => by cases h) (fun w e => by rw [h] at e; cases e) (by unfold Fine; simp only [State.call, upd, ↓reduceIte]; exact f)
  | noMemory c h n =>
    have f := g.fine c
    unfold Fine at f; rw [h] at f
    exact good_call g c _ rfl (fun _ h => h) (fun h => by cases h) (fun w e => by rw [h] at e; cases e) (by unfold Fine; simp only [State.call, upd, ↓reduceIte]; exact f)
  | ends c used h u =>
    have f := g.fine c
    unfold Fine at f; rw [h] at f
    exact good_call g c _ rfl (fun _ h => h) (fun _ => by rw [h]; rfl) (fun w e => by rw [h] at e; cases e) (by unfold Fine; simp only [State.call, upd, ↓reduceIte]; exact ⟨f, u⟩)
  | panics c h =>
    have f := g.fine c
    unfold Fine at f; rw [h] at f
    obtain ⟨p, hp⟩ := f
    exact good_call g c _ rfl (fun _ h => h) (fun _ => by rw [h]; rfl) (fun w e => by rw [h] at e; cases e)
      (by unfold Fine; simp only [State.call, upd, ↓reduceIte]; exact ⟨p, _, hp, fun k e => by cases e⟩)
  | keeps c p e used h hp last =>
    have f := g.fine c
    unfold Fine at f; rw [h] at f
    obtain ⟨⟨q, hq⟩, u⟩ := f
    exact good_call g c _ rfl (fun _ h => h) (fun _ => by rw [h]; rfl) (fun w e => by rw [h] at e; cases e)
      (by unfold Fine; simp only [State.call, upd, ↓reduceIte]; exact ⟨q, _, hq, fun k e => by have := u k e; have := size_is (len c); omega⟩)
  | short c used h l =>
    have f := g.fine c
    unfold Fine at f; rw [h] at f
    obtain ⟨p, e, hp, u⟩ := f
    exact good_call g c _ rfl (fun _ h => h) (fun _ => by rw [h]; rfl) (fun w e => by rw [h] at e; cases e)
      (by unfold Fine; simp only [State.call, upd, ↓reduceIte]; exact ⟨p, e, hp, fun k hk => ⟨u k hk, fun h => by have := l k hk; omega⟩⟩)
  | finds c h o =>
    exact good_call g c _ rfl (fun _ h => .inl h) (fun h => by cases h) (fun w e => by rcases h with h | ⟨u, h⟩ <;> rw [h] at e <;> cases e)
      (by unfold Fine; simp only [State.call, upd, ↓reduceIte]; exact ⟨trivial, o, fun i h => .inr h⟩)
  | looks c p e a b h hp ha hb =>
    have f := g.fine c
    unfold Fine at f; rw [h] at f
    obtain ⟨q, hq⟩ := f
    rw [hq] at hp; cases hp
    have := size_is (len c)
    exact good_access g c a b false s.mem (fun _ _ => rfl) (.inl ⟨_, _, hq, by rw [h]; rfl, by omega, by omega⟩) (fun u e => by rw [h] at e; cases e)
  | writes c p e a b v h hp ha hb =>
    have f := g.fine c
    unfold Fine at f; rw [h] at f
    obtain ⟨q, hq⟩ := f
    rw [hq] at hp; cases hp
    have := size_is (len c)
    exact good_access g c a b true (fun x => if a ≤ x ∧ x < b then v x else s.mem x) (fun x o => by rcases o with o | o; cases o; simp only [o, ↓reduceIte])
      (.inl ⟨_, _, hq, by rw [h]; rfl, by omega, by omega⟩) (fun u e => by rw [h] at e; cases e)
  | reads c p u a b h ha hb =>
    exact good_access g c a b false s.mem (fun _ _ => rfl) (.inr ⟨rfl, _, _, h, ha, hb⟩) (fun u e => by rw [h] at e; cases e)
  | says_long c p e used h hp l =>
    have f := g.fine c
    unfold Fine at f; rw [h] at f
    obtain ⟨q, f, hq, k⟩ := f
    rw [hq] at hp; cases hp
    have k := k used rfl
    let v := fun b => lengthAt used (b - p)
    have g1 := good_access g c p (p + unit) true (fun x => if p ≤ x ∧ x < p + unit then v x else s.mem x) (fun x o => by rcases o with o | o; cases o; simp only [o, ↓reduceIte])
      (.inl ⟨_, _, hq, by rw [h]; rfl, by omega, by omega⟩) (fun u e => by rw [h] at e; cases e)
    refine good_call g1 c { s.calls c with phase := .ready (some used), past := (s.calls c).past.with s.n } ?_ ?_ ?_ ?_ ?_
    · simp [State.access, upd]
    · intro i h; simp only [State.access, upd, ↓reduceIte] at h; exact h
    · intro _; simp only [State.access, upd, ↓reduceIte, h]; rfl
    · intro w; simp only [State.access, upd, ↓reduceIte, h]; exact fun e => by cases e
    · unfold Fine; simp only [State.call, upd, ↓reduceIte]
      refine ⟨p, e, hq, fun j hj => ?_⟩
      cases hj
      refine ⟨k, fun _ i hi => ?_⟩
      show (if p ≤ p + i ∧ p + i < p + unit then v (p + i) else _) = _
      rw [ite_eq_left ⟨by omega, by omega⟩]
      show lengthAt used (p + i - p) = _
      rw [Nat.add_sub_cancel_left]
  | takes c p h hf =>
    obtain ⟨parts, apart, fine, own, free, said, noRace⟩ := g
    obtain ⟨h1, -⟩ := fits_is hf
    have h2 := size_is (len c)
    have f := fine c
    unfold Fine at f; rw [h] at f
    refine ⟨fun d q e hd => ?_, fun d d' q e q' e' n hd hd' => ?_, fun d => ?_, fun d q e hd o i b hi b1 b2 hb => ?_, fun i b hi hb hl => ?_, fun P q u e => ?_, noRace⟩
    · simp only [State.call, upd] at hd
      split at hd
      · cases hd; exact ⟨by omega, Nat.le_refl _⟩
      · have := parts d q e hd; exact ⟨this.1, by show e ≤ p + size (len c); omega⟩
    · simp only [State.call, upd] at hd hd'
      split at hd <;> split at hd'
      · next a b => exact (n (a.trans b.symm)).elim
      · cases hd; have := parts d' q' e' hd'; omega
      · cases hd'; have := parts d q e hd; omega
      · exact apart d d' q e q' e' n hd hd'
    · by_cases e : d = c
      · subst e; unfold Fine; simp only [State.call, upd, ↓reduceIte]; exact ⟨p, rfl⟩
      · exact (fine d).same (by simp [State.call, upd, e]) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ _ => rfl)
    · simp only [State.call, upd] at hd o ⊢
      split at hd
      · next e' => cases hd; simp only [e', ↓reduceIte]; exact .inr (free i b hi (by omega) hb)
      · next e' => simp only [e', ↓reduceIte] at o ⊢; exact own d q e hd o i b hi b1 b2 hb
    · exact free i b hi (by change p + size (len c) ≤ b at hb; omega) hl
    · obtain ⟨d, e', w, h3, h4, h5, h6⟩ := said P q u e
      have : d ≠ c := fun e => by rw [e, h] at h5; cases h5
      exact ⟨d, e', w, by simp only [State.call, upd, this, ↓reduceIte]; exact h3, h4, by simp only [State.call, upd, this, ↓reduceIte]; exact h5, h6⟩
  | givesBack c p e used h hp last =>
    obtain ⟨parts, apart, fine, own, free, said, noRace⟩ := g
    have f := fine c
    unfold Fine at f; rw [h] at f
    obtain ⟨⟨q, hq⟩, u⟩ := f
    rw [hq] at hp; cases hp
    have u' : used.getD 0 ≤ len c := by cases used with | none => exact Nat.zero_le _ | some k => exact u k rfl
    have h2 := left_is u'
    generalize hl : left (len c) (used.getD 0) = l at *
    -- the others' parts are all before this one: it's the last
    have before : ∀ d q e, d ≠ c → (s.calls d).part = some (q, e) → e ≤ p := fun d q e n hd => by
      have := apart d c q e p _ n hd hq; have := parts d q e hd; unfold unit at *; omega
    refine ⟨fun d q e hd => ?_, fun d d' q e q' e' n hd hd' => ?_, fun d => ?_, fun d q e hd o i b hi b1 b2 hb => ?_, fun i b hi hb hl => ?_, fun P q u e => ?_, noRace⟩
    · simp only [State.call, upd] at hd
      split at hd
      · cases hd; exact ⟨by omega, Nat.le_refl _⟩
      · next n => have := parts d q e hd; have := before d q e n hd; exact ⟨by omega, by show e ≤ p + size (len c) - l; omega⟩
    · simp only [State.call, upd] at hd hd'
      split at hd <;> split at hd'
      · next a b => exact (n (a.trans b.symm)).elim
      · next n' => cases hd; have := before d' q' e' n' hd'; omega
      · next n' _ => cases hd'; have := before d q e n' hd; omega
      · exact apart d d' q e q' e' n hd hd'
    · by_cases e : d = c
      · subst e; unfold Fine; simp only [State.call, upd, ↓reduceIte]
        exact ⟨p, _, rfl, fun k hk => by rw [hk] at h2; simp only [Option.getD_some] at h2; omega⟩
      · exact (fine d).same (by simp [State.call, upd, e]) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ _ => rfl)
    · simp only [State.call, upd] at hd o ⊢
      split at hd
      · next e' => cases hd; subst e'; simp only [↓reduceIte]; exact own _ p _ hq (by rw [h]; rfl) i b hi b1 (by omega) hb
      · next e' => simp only [e', ↓reduceIte] at o ⊢; exact own d q e hd o i b hi b1 b2 hb
    · rcases Nat.lt_or_ge b (p + size (len c)) with q | q
      · exact .inr (own c p _ hq (by rw [h]; rfl) i b hi (by change p + size (len c) - l ≤ b at hb; omega) q hl)
      · exact .inl (free i b hi (by omega) hl)
    · obtain ⟨d, e', w, h3, h4, h5, h6⟩ := said P q u e
      have : d ≠ c := fun e => by rw [e, h] at h5; cases h5
      exact ⟨d, e', w, by simp only [State.call, upd, this, ↓reduceIte]; exact h3, h4, by simp only [State.call, upd, this, ↓reduceIte]; exact h5, h6⟩
  | puts c p e used h hp o =>
    obtain ⟨parts, apart, fine, own, free, said, noRace⟩ := g
    have f := fine c
    unfold Fine at f; rw [h] at f
    obtain ⟨q, e, hq, u⟩ := f
    rw [hq] at hp; cases hp
    have part : ∀ d, d ≠ c → (upd s.calls c { s.calls c with phase := .has (Phase.says p used), past := (s.calls c).past.and (s.known (place c)) }) d = s.calls d := fun d n => by simp [upd, n]
    have open_ : ∀ d w, (s.calls d).phase = .has w → place d ≠ place c := fun d w hd e => by
      have f := fine d
      unfold Fine at f; rw [hd] at f; rw [e] at f
      have := f.2.1; rw [f.1, o] at this; cases this
    refine ⟨fun d q e hd => ?_, fun d d' q e q' e' n hd hd' => ?_, fun d => ?_, fun d q e hd o i b hi b1 b2 hb => ?_, free, fun P q k e' => ?_, noRace⟩
    · simp only [State.call, upd] at hd
      split at hd
      · exact parts c q e hd
      · exact parts d q e hd
    · simp only [State.call, upd] at hd hd'
      split at hd <;> split at hd'
      · next a b => exact (n (a.trans b.symm)).elim
      · next a b => exact apart c d' q e q' e' (fun e => n (a.trans e)) hd hd'
      · next a b => exact apart d c q e q' e' a hd hd'
      · exact apart d d' q e q' e' n hd hd'
    · by_cases e' : d = c
      · subst e'; unfold Fine; simp only [State.call, upd, ↓reduceIte]
        refine ⟨trivial, ?_, fun i hi => ?_⟩
        · cases used <;> rfl
        · rcases hi with hi | hi
          · exact .inr hi
          · exact .inl hi
      · exact (fine d).same (by simp [State.call, upd, e']) (fun w hw => by have := open_ d w hw; exact ⟨by simp [upd, this], by simp [upd, this]⟩) (fun _ _ _ _ _ _ _ => rfl)
    · simp only [State.call, upd] at hd o ⊢
      split at hd
      · next e' => simp only [e', ↓reduceIte] at o; cases o
      · next e' => simp only [e', ↓reduceIte] at o ⊢; exact own d q e hd o i b hi b1 b2 hb
    · simp only [upd] at e' ⊢
      split at e'
      · next hP =>
        cases used with
        | none => cases e'
        | some k' =>
          cases e'
          refine ⟨c, e, _, by simp only [State.call, upd, ↓reduceIte]; exact hq, (u _ rfl).1, by simp only [State.call, upd, ↓reduceIte]; rfl, fun i b hi b1 b2 hb _ => ?_, (u _ rfl).2⟩
          simp only [hP, ↓reduceIte]
          exact .inr (own c _ _ hq (by rw [h]; rfl) i b hi b1 b2 hb)
      · next hP =>
        obtain ⟨d, f, w, h3, h4, h5, h6, h7⟩ := said P q k e'
        have : d ≠ c := fun e => by rw [e, h] at h5; cases h5
        refine ⟨d, f, w, by simp only [State.call, upd, this, ↓reduceIte]; exact h3, h4, by simp only [State.call, upd, this, ↓reduceIte]; exact h5, ?_, h7⟩
        simp only [hP, ↓reduceIte]; exact h6

theorem good {place len mem : Nat → Nat} {s : State} (r : Reachable place len mem s) : Good place len s := by
  induction r with
  | start => exact good_start place len mem
  | step _ st ih => exact good_step ih st

/-! ## What it's for -/

/-- **Theorem 1.** No two readings and writings of a byte race, whatever the threads do and in whatever order. -/
theorem no_race {place len mem : Nat → Nat} {s : State} (r : Reachable place len mem s) : s.NoRace := (good r).noRace

/-- **Theorem 2.** Nobody writes what a place has, nor what another one was given for himself. -/
theorem nobody_writes_there {place len mem : Nat → Nat} {s : State} (r : Reachable place len mem s) {c p e : Nat} (hc : (s.calls c).part = some (p, e)) (o : (s.calls c).phase.isOwn = true) :
    (∀ P q u, s.word P = .there q u → e ≤ q ∨ q + unit + u ≤ p) ∧ ∀ d q f, d ≠ c → (s.calls d).part = some (q, f) → e ≤ q ∨ f ≤ p := by
  have g := good r
  refine ⟨fun P q u h => ?_, fun d q f n hd => g.apart c d p e q f (Ne.symm n) hc hd⟩
  obtain ⟨d, f, w, h1, h2, h3, -⟩ := g.said P q u h
  have : c ≠ d := fun e => by rw [e, h3] at o; cases o
  have := g.apart c d p e q f this hc h1
  omega

/-- **Theorem 3.** What's from `taken` on is nobody's: neither a place's, nor anybody's who has a part for himself. So what the last one gives back of his part is free, and what the next one gets of it, too. -/
theorem from_there_on_nobodys {place len mem : Nat → Nat} {s : State} (r : Reachable place len mem s) :
    (∀ P q u, s.word P = .there q u → q + unit + u ≤ s.taken) ∧ ∀ c p e, (s.calls c).part = some (p, e) → e ≤ s.taken := by
  have g := good r
  refine ⟨fun P q u h => ?_, fun c p e h => (g.parts c p e h).2⟩
  obtain ⟨d, f, w, h1, h2, -⟩ := g.said P q u h
  have := (g.parts d q f h1).2
  omega

/-- What one call's step writes are bytes of its own part, before it's over, or the word before them. -/
theorem writes_its_own {place len : Nat → Nat} {s s' : State} (g : Good place len s) (st : Step place len s s') : s'.mem = s.mem ∨
    ∃ c p e, (s.calls c).part = some (p, e) ∧ (s.calls c).phase.isOwn = true ∧ ∀ b, s'.mem b ≠ s.mem b → p ≤ b ∧ b < e ∧ ((s.calls c).phase = .makes ∨ b < p + unit) := by
  cases st with
  | writes c p e a b v h hp ha hb =>
    have f := g.fine c
    unfold Fine at f; rw [h] at f
    obtain ⟨q, hq⟩ := f
    rw [hq] at hp; cases hp
    have := size_is (len c)
    refine .inr ⟨c, p, _, hq, by rw [h]; rfl, fun x hx => ?_⟩
    have : a ≤ x ∧ x < b := Decidable.byContradiction fun n => hx (by show (if a ≤ x ∧ x < b then v x else s.mem x) = _; rw [ite_eq_right n])
    exact ⟨by omega, by omega, .inl h⟩
  | says_long c p e used h hp l =>
    have f := g.fine c
    unfold Fine at f; rw [h] at f
    obtain ⟨q, f, hq, k⟩ := f
    rw [hq] at hp; cases hp
    have k := k used rfl
    refine .inr ⟨c, p, _, hq, by rw [h]; rfl, fun x hx => ?_⟩
    have : p ≤ x ∧ x < p + unit := Decidable.byContradiction fun n => hx (by show (if p ≤ x ∧ x < p + unit then lengthAt used (x - p) else s.mem x) = _; rw [ite_eq_right n])
    exact ⟨by omega, by omega, .inr (by omega)⟩
  | _ => exact .inl rfl

inductive Steps (place len : Nat → Nat) : State → State → Prop where
  | none {s} : Steps place len s s
  | step {s s' s''} (h : Steps place len s s') (st : Step place len s' s'') : Steps place len s s''

theorem Reachable.steps {place len mem : Nat → Nat} {s s' : State} (r : Reachable place len mem s) (t : Steps place len s s') : Reachable place len mem s' := by
  induction t with
  | none => exact r
  | step _ st ih => exact .step ih st

theorem upd_other {f : Nat → Word} {p P : Nat} {x : Word} (h : (f P).isOpen = false) (o : (f p).isOpen = true) : upd f p x P = f P := by
  unfold upd
  split
  · next e => rw [e, o] at h; cases h
  · rfl

/-- **Theorem 4. A place has one content for ever:** once its word says that they can't be made, or where they are, it says so for good, and the bytes there stay as they are. -/
theorem one_content {place len mem : Nat → Nat} {s s' : State} (r : Reachable place len mem s) (t : Steps place len s s') {P : Nat} (h : (s.word P).isOpen = false) :
    s'.word P = s.word P ∧ ∀ q u b, s.word P = .there q u → q ≤ b → b < q + unit + u → s'.mem b = s.mem b := by
  induction t with
  | none => exact ⟨rfl, fun _ _ _ _ _ _ => rfl⟩
  | @step s1 s2 t st ih =>
    obtain ⟨h1, h2⟩ := ih
    have r1 := r.steps t
    refine ⟨?_, fun q u b hq b1 b2 => ?_⟩
    · rw [← h1]
      rw [← h1] at h
      cases st with
      | begins c hc n e => exact upd_other h (by rw [e]; rfl)
      | takesBack c hc b =>
        show (if s1.word (place c) = Word.begun then upd s1.word (place c) .empty else s1.word) P = _
        split
        · next e => exact upd_other h (by rw [e]; rfl)
        · rfl
      | puts c p e used hc hp o => exact upd_other h o
      | _ => rfl
    · rw [← h2 q u b hq b1 b2]
      rcases writes_its_own (good r1) st with m | ⟨c, p, e, hc, o, m⟩
      · rw [m]
      · refine Decidable.byContradiction fun n => ?_
        have := m b n
        rcases (nobody_writes_there r1 hc o).1 P q u (h1.trans hq) with x | x <;> omega

/-- **And all who get something of a place get the same,** whoever made it: what its word says from then on. -/
theorem all_get_the_same {place len mem : Nat → Nat} {s s' : State} (r : Reachable place len mem s) (t : Steps place len s s') {c d : Nat} {w v : Word} (hc : (s.calls c).phase = .has w)
    (hd : (s'.calls d).phase = .has v) (e : place c = place d) : w = v := by
  have f := (good r).fine c
  have f' := (good (r.steps t)).fine d
  unfold Fine at f f'
  rw [hc] at f; rw [hd] at f'
  rw [f.1, f'.1, ← e, (one_content r t (by rw [← f.1]; exact f.2.1)).1]

/-- The call `c` has a part that begins at `p`, of which `used` bytes are used, and doesn't write them any more. -/
def Kept (s : State) (c p used : Nat) : Prop :=
  (∃ e, (s.calls c).part = some (p, e) ∧ p + unit + used ≤ e) ∧
    ((s.calls c).phase = .made (some used) ∨ (s.calls c).phase = .gave (some used) ∨ (s.calls c).phase = .ready (some used) ∨ ∃ w, (s.calls c).phase = .has w)

theorem Kept.step {place len : Nat → Nat} {s s' : State} {c p used : Nat} (g : Good place len s) (k : Kept s c p used) (st : Step place len s s') : Kept s' c p used := by
  obtain ⟨⟨e, hp, he⟩, ph⟩ := k
  have keep : s'.calls c = s.calls c → Kept s' c p used := fun h => ⟨⟨e, by rw [h]; exact hp, he⟩, by rw [h]; exact ph⟩
  -- (whose step it is)
  cases st with
  | begins d h n e =>
    by_cases n : d = c
    · subst n; rw [h] at ph; simp at ph
    · exact keep (by simp [State.call, upd, Ne.symm n])
  | takesBack d h b =>
    by_cases n : d = c
    · subst n; rw [h] at ph; simp at ph
    · exact keep (by simp [State.call, upd, Ne.symm n])
  | takes d q h f =>
    by_cases n : d = c
    · subst n; rw [h] at ph; simp at ph
    · exact keep (by simp [State.call, upd, Ne.symm n])
  | noMemory d h _ =>
    by_cases n : d = c
    · subst n; rw [h] at ph; simp at ph
    · exact keep (by simp [State.call, upd, Ne.symm n])
  | looks d q f a b h hq ha hb =>
    by_cases n : d = c
    · subst n; rw [h] at ph; simp at ph
    · exact keep (by simp [State.access, upd, Ne.symm n])
  | writes d q f a b v h hq ha hb =>
    by_cases n : d = c
    · subst n; rw [h] at ph; simp at ph
    · exact keep (by simp [State.access, State.write, upd, Ne.symm n])
  | ends d u h hu =>
    by_cases n : d = c
    · subst n; rw [h] at ph; simp at ph
    · exact keep (by simp [State.call, upd, Ne.symm n])
  | panics d h =>
    by_cases n : d = c
    · subst n; rw [h] at ph; simp at ph
    · exact keep (by simp [State.call, upd, Ne.symm n])
  | givesBack d q f u h hq last =>
    by_cases n : d = c
    · subst n
      rw [h] at ph; simp at ph; subst ph
      have f' := g.fine d
      unfold Fine at f'; rw [h] at f'
      obtain ⟨⟨r, hr⟩, hu⟩ := f'
      rw [hr] at hp hq; cases hp; cases hq
      have := left_is (hu used rfl)
      exact ⟨⟨_, by simp only [State.call, upd, ↓reduceIte]; rfl, by show p + unit + used ≤ p + size (len d) - left (len d) used; omega⟩, .inr (.inl (by simp only [State.call, upd, ↓reduceIte]))⟩
    · exact keep (by simp [State.call, upd, Ne.symm n])
  | keeps d q f u h hq last =>
    by_cases n : d = c
    · subst n
      rw [h] at ph; simp at ph; subst ph
      exact ⟨⟨e, by simp only [State.call, upd, ↓reduceIte]; exact hp, he⟩, .inr (.inl (by simp only [State.call, upd, ↓reduceIte]))⟩
    · exact keep (by simp [State.call, upd, Ne.symm n])
  | short d u h l =>
    by_cases n : d = c
    · subst n
      rw [h] at ph; simp at ph; subst ph
      exact ⟨⟨e, by simp only [State.call, upd, ↓reduceIte]; exact hp, he⟩, .inr (.inr (.inl (by simp only [State.call, upd, ↓reduceIte])))⟩
    · exact keep (by simp [State.call, upd, Ne.symm n])
  | says_long d q f u h hq l =>
    by_cases n : d = c
    · subst n
      rw [h] at ph; simp at ph; subst ph
      exact ⟨⟨e, by simp only [State.call, upd, ↓reduceIte]; exact hp, he⟩, .inr (.inr (.inl (by simp only [State.call, upd, ↓reduceIte])))⟩
    · exact keep (by simp [State.call, State.access, State.write, upd, Ne.symm n])
  | puts d q f u h hq o =>
    by_cases n : d = c
    · subst n; exact ⟨⟨e, by simp only [State.call, upd, ↓reduceIte]; exact hp, he⟩, .inr (.inr (.inr ⟨_, by simp only [State.call, upd, ↓reduceIte]; rfl⟩))⟩
    · exact keep (by simp [State.call, upd, Ne.symm n])
  | finds d h o =>
    by_cases n : d = c
    · subst n; exact ⟨⟨e, by simp only [State.call, upd, ↓reduceIte]; exact hp, he⟩, .inr (.inr (.inr ⟨_, by simp only [State.call, upd, ↓reduceIte]; rfl⟩))⟩
    · exact keep (by simp [State.call, upd, Ne.symm n])
  | reads d q u a b h ha hb =>
    by_cases n : d = c
    · subst n; exact ⟨⟨e, by simp only [State.access, upd, ↓reduceIte]; exact hp, he⟩, .inr (.inr (.inr ⟨_, by simp only [State.access, upd, ↓reduceIte]; exact h⟩))⟩
    · exact keep (by simp [State.access, upd, Ne.symm n])

/-- **Theorem 5. What a place has is what its maker left,** down to the last byte: from the moment that `make` has said how many there are nobody writes them any more, neither before they're put there nor after. -/
theorem as_they_were_made {place len mem : Nat → Nat} {s s' : State} (r : Reachable place len mem s) (t : Steps place len s s') {c p e used : Nat} (hc : (s.calls c).part = some (p, e))
    (h : (s.calls c).phase = .made (some used)) : Kept s' c p used ∧ ∀ b, p + unit ≤ b → b < p + unit + used → s'.mem b = s.mem b := by
  induction t with
  | none =>
    have f := (good r).fine c
    unfold Fine at f; rw [h] at f
    obtain ⟨⟨q, hq⟩, u⟩ := f
    rw [hq] at hc; cases hc
    have := u used rfl; have := size_is (len c)
    exact ⟨⟨⟨_, hq, by omega⟩, .inl h⟩, fun _ _ _ => rfl⟩
  | @step s1 s2 t st ih =>
    obtain ⟨k, m⟩ := ih
    have g := good (r.steps t)
    refine ⟨k.step g st, fun b b1 b2 => ?_⟩
    rw [← m b b1 b2]
    rcases writes_its_own g st with n | ⟨d, q, f, hd, o, n⟩
    · rw [n]
    · refine Decidable.byContradiction fun x => ?_
      obtain ⟨n1, n2, n3⟩ := n b x
      obtain ⟨⟨e', hp, he⟩, ph⟩ := k
      by_cases i : d = c
      · subst i
        rw [hp] at hd; cases hd
        rcases n3 with n3 | n3
        · rw [n3] at ph; simp at ph
        · omega
      · have := g.apart d c q f p e' i hd hp; omega

/-- **What its word says of a place's bytes is so:** where they are, how many, and for long ones that many stand before them. -/
theorem long_ones_say_it {place len mem : Nat → Nat} {s : State} (r : Reachable place len mem s) {P p used : Nat} (h : s.word P = .there p used) (l : LONG ≤ used) :
    ∀ i, i < unit → s.mem (p + i) = lengthAt used i := by
  obtain ⟨c, e, w, -, -, -, -, h⟩ := (good r).said P p used h
  exact h l

/-! ### Whose `BEGUN` it is -/

/-- Whoever has said that he makes a place's bytes finds that there still, unless the place has its bytes by now (a signal's handler has made them as well), and no other one has said so of that place. -/
structure Ours (place : Nat → Nat) (s : State) : Prop where
  still : ∀ c, (s.calls c).begun = true → s.word (place c) = .begun ∨ (s.word (place c)).isOpen = false
  alone : ∀ c d, c ≠ d → (s.calls c).begun = true → (s.calls d).begun = true → place c = place d → (s.word (place c)).isOpen = false
  /-- And whoever got no memory has said nothing, or has taken it back. -/
  back : ∀ c, (s.calls c).phase = .none_ → (s.calls c).begun = false

theorem ours_step {place len : Nat → Nat} {s s' : State} (o : Ours place s) (st : Step place len s s') : Ours place s' := by
  obtain ⟨still, alone, back⟩ := o
  -- nothing's said or taken back, and a word only goes from open to closed
  have rest : (∀ c, (s'.calls c).begun = (s.calls c).begun) → (∀ c, (s'.calls c).phase = .none_ → (s.calls c).begun = false) → (∀ P, s'.word P = s.word P ∨ (s'.word P).isOpen = false) → Ours place s' := fun hb hn hw => by
    refine ⟨fun c h => ?_, fun c d n h1 h2 e => ?_, fun c h => by rw [hb]; exact hn c h⟩
    · rcases hw (place c) with w | w
      · rw [w]; exact still c (hb c ▸ h)
      · exact .inr w
    · rcases hw (place c) with w | w
      · rw [w]; exact alone c d n (hb c ▸ h1) (hb d ▸ h2) e
      · exact w
  have one : ∀ c (x : Call), x.begun = (s.calls c).begun → ∀ d, (upd s.calls c x d).begun = (s.calls d).begun := fun c x hx d => by
    unfold upd; split
    · next e => rw [hx, e]
    · rfl
  have none_ : ∀ c (x : Call), (x.phase = .none_ → (s.calls c).begun = false) → ∀ d, (upd s.calls c x d).phase = .none_ → (s.calls d).begun = false := fun c x hx d hd => by
    unfold upd at hd; split at hd
    · next e => rw [e]; exact hx hd
    · exact back d hd
  have same : ∀ P, s.word P = s.word P ∨ (s.word P).isOpen = false := fun P => .inl rfl
  cases st with
  | begins c h n e =>
    refine ⟨fun d hd => ?_, fun d d' n' h1 h2 e' => ?_, fun d hd => ?_⟩
    · simp only [State.call, upd] at hd ⊢
      split
      · exact .inl rfl
      · split at hd
        · next x y => exact (x (by rw [y])).elim
        · exact still d hd
    · simp only [State.call, upd] at h1 h2 ⊢
      split at h1 <;> split at h2
      · next x y => exact (n' (x.trans y.symm)).elim
      · next x y =>
        subst x
        rcases still d' h2 with w | w <;> rw [← e', e] at w <;> cases w
      · next x y =>
        subst y
        rcases still d h1 with w | w <;> rw [e', e] at w <;> cases w
      · next x y =>
        have := alone d d' n' h1 h2 e'
        split
        · next z => rw [z, e] at this; cases this
        · exact this
    · simp only [State.call, upd] at hd ⊢
      split at hd
      · next x => simp only [h] at hd; cases hd
      · next x => simp only [x, ↓reduceIte]; exact back d hd
  | takesBack c h b =>
    refine ⟨fun d hd => ?_, fun d d' n' h1 h2 e' => ?_, fun d hd => ?_⟩
    · simp only [State.call, upd] at hd
      split at hd
      · cases hd
      · next x =>
        show (if s.word (place c) = Word.begun then upd s.word (place c) .empty else s.word) (place d) = _ ∨ _
        split
        · next w =>
          have : place d ≠ place c := fun e => by
            have := alone d c x hd b e
            rw [e, w] at this; cases this
          simp only [State.call, upd, this, ↓reduceIte]; exact still d hd
        · exact still d hd
    · simp only [State.call, upd] at h1 h2
      split at h1
      · cases h1
      · split at h2
        · cases h2
        · next x y =>
          have := alone d d' n' h1 h2 e'
          show ((if s.word (place c) = Word.begun then upd s.word (place c) .empty else s.word) (place d)).isOpen = false
          split
          · next w =>
            unfold upd; split
            · next z => rw [z, w] at this; cases this
            · exact this
          · exact this
    · simp only [State.call, upd] at hd ⊢
      split at hd
      · next x => simp only [x, ↓reduceIte]
      · next x => simp only [x, ↓reduceIte]; exact back d hd
  | noMemory c h n => exact rest (one c _ rfl) (none_ c _ fun _ => n) same
  | takes c p h f => exact rest (one c _ rfl) (none_ c _ fun e => by cases e) same
  | looks c p e a b h hp ha hb => exact rest (one c _ rfl) (none_ c _ fun e => by simp only [h] at e; cases e) same
  | writes c p e a b v h hp ha hb => exact rest (one c _ rfl) (none_ c _ fun e => by simp only [h] at e; cases e) same
  | ends c u h hu => exact rest (one c _ rfl) (none_ c _ fun e => by cases e) same
  | panics c h => exact rest (one c _ rfl) (none_ c _ fun e => by cases e) same
  | givesBack c p e u h hp l => exact rest (one c _ rfl) (none_ c _ fun e => by cases e) same
  | keeps c p e u h hp l => exact rest (one c _ rfl) (none_ c _ fun e => by cases e) same
  | short c u h l => exact rest (one c _ rfl) (none_ c _ fun e => by cases e) same
  | says_long c p e u h hp l =>
    refine rest (fun d => ?_) (fun d hd => ?_) same
    · simp only [State.call, State.access, State.write, upd]; split
      · next e => rw [e]
      · rfl
    · simp only [State.call, State.access, State.write, upd] at hd; split at hd
      · cases hd
      · exact back d hd
  | puts c p e u h hp o =>
    refine rest (one c _ rfl) (none_ c _ fun e => by cases e) fun P => ?_
    show upd s.word (place c) _ P = _ ∨ (upd s.word (place c) _ P).isOpen = false
    unfold upd; split
    · right; cases u <;> rfl
    · exact .inl rfl
  | finds c h o => exact rest (one c _ rfl) (none_ c _ fun e => by cases e) same
  | reads c p u a b h ha hb => exact rest (one c _ rfl) (none_ c _ fun e => by simp only [h] at e; cases e) same

theorem ours {place len mem : Nat → Nat} {s : State} (r : Reachable place len mem s) : Ours place s := by
  induction r with
  | start => constructor <;> simp
  | step _ st ih => exact ours_step ih st

/-- **Theorem 6. Nobody touches what another one has begun:** where a place's word says "somebody makes them", and a call takes that back or says for it that they can't be made, it's that call's own. And whoever got no memory, or
has the place's bytes, has nothing to take back any more: what `Begun::drop` does then changes nothing. -/
theorem his_own {place len mem : Nat → Nat} {s : State} (r : Reachable place len mem s) {c : Nat} (h : (s.calls c).begun = true) :
    (s.word (place c) = .begun → ∀ d, d ≠ c → place d = place c → (s.calls d).begun = false) ∧ (s.calls c).phase ≠ .none_ ∧ ∀ w, (s.calls c).phase = .has w → s.word (place c) ≠ .begun := by
  have o := ours r
  refine ⟨fun w d n e => ?_, fun e => (by rw [o.back c e] at h; cases h), fun w hw e => ?_⟩
  · cases hd : (s.calls d).begun with
    | false => rfl
    | true => have := o.alone c d (Ne.symm n) h hd e.symm; rw [w] at this; cases this
  · have f := (good r).fine c
    unfold Fine at f; rw [hw] at f
    have := f.2.1; rw [f.1, e] at this; cases this

/-- Those eight bytes as a number, the lowest first. -/
theorem length_is {used : Nat} (h : used < 2 ^ 64) : lengthAt used 0 + 2 ^ 8 * (lengthAt used 1 + 2 ^ 8 * (lengthAt used 2 + 2 ^ 8 * (lengthAt used 3 + 2 ^ 8 * (lengthAt used 4 + 2 ^ 8 *
    (lengthAt used 5 + 2 ^ 8 * (lengthAt used 6 + 2 ^ 8 * lengthAt used 7)))))) = used := by unfold lengthAt; omega

/-! ## Who waits, and for whom -/

/-- How many steps of its own a call has before it at most, when it waits for nobody. -/
def Phase.left : Phase → Nat | .asks => 5 | .makes => 4 | .made _ => 3 | .gave _ => 2 | .ready _ => 1 | .has _ | .none_ => 0

/-- **Theorem 7. A call that waits for nobody can always go on by itself,** wherever all others are and whatever they do, and it's through after five steps of its own (`make` itself is one of them). So is a signal's
handler, which never waits. (A compare-and-swap that fails since somebody else's came first is no step here: it's tried again, and that other one has got on by his.) -/
theorem comes_through {place len mem : Nat → Nat} {s : State} (r : Reachable place len mem s) (c : Nat) (h : (s.calls c).phase.left ≠ 0) :
    ∃ s', Step place len s s' ∧ (s'.calls c).phase.left < (s.calls c).phase.left ∧ ∀ d, d ≠ c → s'.calls d = s.calls d := by
  have f := (good r).fine c
  unfold Fine at f
  have other : ∀ (s1 : State) x d, d ≠ c → (s1.call c x).calls d = s1.calls d := fun s1 x d n => by simp [State.call, upd, n]
  cases hc : (s.calls c).phase with
  | asks =>
    cases hf : fits stretches (size (len c)) s.taken with
    | none =>
      cases b : (s.calls c).begun with
      | false => exact ⟨_, .noMemory c hc b, by simp [State.call, upd, Phase.left], other s _⟩
      | true => exact ⟨_, .takesBack c hc b, by simp [State.call, upd, Phase.left], other _ _⟩
    | some p => exact ⟨_, .takes c p hc hf, by simp [State.call, upd, Phase.left], other s _⟩
  | makes => exact ⟨_, .ends c none hc (fun _ e => by cases e), by simp [State.call, upd, Phase.left], other s _⟩
  | made u =>
    rw [hc] at f
    obtain ⟨⟨p, hp⟩, -⟩ := f
    by_cases l : s.taken = p + size (len c)
    · exact ⟨_, .givesBack c p _ u hc hp l, by simp [State.call, upd, Phase.left], other s _⟩
    · exact ⟨_, .keeps c p _ u hc hp l, by simp [State.call, upd, Phase.left], other s _⟩
  | gave u =>
    rw [hc] at f
    obtain ⟨p, e, hp, -⟩ := f
    by_cases l : ∃ k, u = some k ∧ LONG ≤ k
    · obtain ⟨k, rfl, l⟩ := l
      exact ⟨_, .says_long c p e k hc hp l, by simp [State.call, upd, Phase.left], fun d n => by simp [State.call, State.access, State.write, upd, n]⟩
    · exact ⟨_, .short c u hc (fun k e => Nat.lt_of_not_le fun q => l ⟨k, e, q⟩), by simp [State.call, upd, Phase.left], other s _⟩
  | ready u =>
    rw [hc] at f
    obtain ⟨p, e, hp, -⟩ := f
    cases o : (s.word (place c)).isOpen with
    | true => exact ⟨_, .puts c p e u hc hp o, by simp [State.call, upd, Phase.left], other s _⟩
    | false => exact ⟨_, .finds c (.inr ⟨u, hc⟩) o, by simp [State.call, upd, Phase.left], other s _⟩
  | has w => rw [hc] at h; simp [Phase.left] at h
  | none_ => rw [hc] at h; simp [Phase.left] at h

/-- **Theorem 8. Nobody waits for good.** Threads wait for one another's places. If what a thread waits for while it makes something comes before that in an order that all go by, then behind whoever waits there's always one that makes
something and waits for nobody: that one goes on (Theorem 7), and so in the end do all. (One that's stopped for good is no such one: `Spinning` says that somebody waits, and the process ends, spec 044 FR42.) -/
theorem somebody_goes_on {makes waits : Nat → Nat → Prop} (order : ∀ t P Q, waits t P → makes t Q → P < Q) (made : ∀ t P, waits t P → ∃ u, makes u P) :
    ∀ {P t : Nat}, waits t P → ∃ u Q, Q ≤ P ∧ makes u Q ∧ ∀ R, ¬ waits u R := by
  intro P
  induction P using Nat.strongRecOn with
  | _ P ih =>
    intro t h
    obtain ⟨u, hu⟩ := made t P h
    by_cases w : ∃ R, waits u R
    · obtain ⟨R, hR⟩ := w
      have l := order u R P hR hu
      obtain ⟨v, Q, h1, h2, h3⟩ := ih R l hR
      exact ⟨v, Q, by omega, h2, h3⟩
    · exact ⟨u, P, Nat.le_refl _, hu, fun R h => w ⟨R, h⟩⟩

/-- **It does happen:** one call makes the three bytes of a place, and another one gets them and reads them. (So the theorems aren't about nothing.) -/
theorem one_makes_and_another_reads : ∃ s, Reachable (fun _ => 0) (fun _ => 3) (fun _ => 0) s ∧ s.word 0 = .there 0 3 ∧ (s.calls 1).phase = .has (.there 0 3) ∧ s.mem 8 = 7 ∧ s.n = 2 := by
  have h : Reachable (fun _ => 0) (fun _ => 3) (fun _ => 0) { mem := fun _ => 0 } := .start
  have h := h.step (.begins 0 rfl rfl rfl)
  have h := h.step (.takes 0 0 rfl (by decide))
  have h := h.step (.writes 0 0 16 8 11 (fun _ => 7) rfl rfl (by decide) (by decide))
  have h := h.step (.ends 0 (some 3) rfl (fun k e => by cases e; decide))
  have h := h.step (.givesBack 0 0 16 (some 3) rfl rfl rfl)
  have h := h.step (.short 0 (some 3) rfl (fun k e => by cases e; decide))
  have h := h.step (.puts 0 0 16 (some 3) rfl rfl rfl)
  have h := h.step (.finds 1 (.inl rfl) rfl)
  have h := h.step (.reads 1 0 3 8 11 rfl (by decide) (by decide))
  exact ⟨_, h, rfl, rfl, rfl, rfl⟩

/-! ## The stretches -/

/-- Where each stretch begins in memory, once somebody has needed it, and what the threads have got from the system for one and haven't put there yet: which one, and where that begins. -/
structure Memory where
  base : Nat → Option Nat := fun _ => none
  held : Nat → Option (Nat × Nat) := fun _ => none

def Apart (k a j b : Nat) : Prop := a + long k ≤ b ∨ b + long j ≤ a

/-- `stretch_at`, by the thread `t`. -/
inductive MemoryStep : Memory → Memory → Prop where
  /-- The system gives memory that nobody in the process has. -/
  | gets (t k a : Nat) {m} (h : m.held t = none) (h1 : ∀ j b, m.base j = some b → Apart k a j b) (h2 : ∀ u j b, m.held u = some (j, b) → Apart k a j b) : MemoryStep m { m with held := upd m.held t (some (k, a)) }
  /-- The first one's is the stretch: one compare-and-swap. -/
  | puts (t k a : Nat) {m} (h : m.held t = some (k, a)) (n : m.base k = none) : MemoryStep m { base := upd m.base k (some a), held := upd m.held t none }
  /-- Whoever comes later gives his back, of which he has told nobody. -/
  | givesBack (t k a b : Nat) {m} (h : m.held t = some (k, a)) (n : m.base k = some b) : MemoryStep m { m with held := upd m.held t none }

inductive Memory.Reachable : Memory → Prop where
  | start : Reachable {}
  | step {m m'} (h : Reachable m) (st : MemoryStep m m') : Reachable m'

structure Memory.Good (m : Memory) : Prop where
  bases : ∀ j k a b, j ≠ k → m.base j = some a → m.base k = some b → Apart j a k b
  held : ∀ t j k a b, m.held t = some (j, a) → m.base k = some b → Apart j a k b
  others : ∀ t u j k a b, t ≠ u → m.held t = some (j, a) → m.held u = some (k, b) → Apart j a k b

theorem Apart.symm {k a j b : Nat} (h : Apart k a j b) : Apart j b k a := Or.symm h

theorem Memory.good {m : Memory} (r : m.Reachable) : m.Good := by
  induction r with
  | start => constructor <;> simp
  | step _ st ih =>
    obtain ⟨bases, held, others⟩ := ih
    cases st with
    | gets t k a h h1 h2 =>
      refine ⟨bases, fun u j k' a' b hu hb => ?_, fun u v j k' a' b n hu hv => ?_⟩
      · simp only [upd] at hu; split at hu
        · cases hu; exact h1 _ _ hb
        · exact held u j k' a' b hu hb
      · simp only [upd] at hu hv; split at hu <;> split at hv
        · next x y => exact (n (x.trans y.symm)).elim
        · cases hu; exact h2 _ _ _ hv
        · cases hv; exact (h2 _ _ _ hu).symm
        · exact others u v j k' a' b n hu hv
    | puts t k a h n =>
      refine ⟨fun j k' a' b n' h1 h2 => ?_, fun u j k' a' b hu hb => ?_, fun u v j k' a' b n' hu hv => ?_⟩
      · simp only [upd] at h1 h2; split at h1 <;> split at h2
        · next x y => exact (n' (x.trans y.symm)).elim
        · next x _ => cases h1; subst x; exact held t _ _ _ _ h h2
        · next y => cases h2; subst y; exact (held t _ _ _ _ h h1).symm
        · exact bases j k' a' b n' h1 h2
      · simp only [upd] at hu hb; split at hu
        · cases hu
        · next x => split at hb
                    · next y => cases hb; subst y; exact others u t _ _ _ _ x hu h
                    · exact held u j k' a' b hu hb
      · simp only [upd] at hu hv; split at hu
        · cases hu
        · split at hv
          · cases hv
          · exact others u v j k' a' b n' hu hv
    | givesBack t k a b h n =>
      refine ⟨bases, fun u j k' a' b hu hb => ?_, fun u v j k' a' b n' hu hv => ?_⟩
      · simp only [upd] at hu; split at hu
        · cases hu
        · exact held u j k' a' b hu hb
      · simp only [upd] at hu hv; split at hu
        · cases hu
        · split at hv
          · cases hv
          · exact others u v j k' a' b n' hu hv

/-- **A stretch stays where it is,** and what somebody gives back is none of the stretches'. -/
theorem Memory.stays {m m' : Memory} (st : MemoryStep m m') {k a : Nat} (h : m.base k = some a) : m'.base k = some a := by
  cases st with
  | puts t j b _ n => show upd m.base j _ k = _; unfold upd; split
                      · next e => rw [← e, h] at n; cases n
                      · exact h
  | _ => exact h

/-- Where the place `p` of all stretches is in memory. -/
def address (base : Nat → Option Nat) (p : Nat) : Nat := (base (p / first + 1).log2).getD 0 + (p - begins (p / first + 1).log2)

/-- **Two places are two addresses.** So all that's said above of places holds of the bytes in memory. -/
theorem address_inj {m : Memory} (r : m.Reachable) {p q : Nat} (hp : (m.base (p / first + 1).log2).isSome = true) (hq : (m.base (q / first + 1).log2).isSome = true) (h : address m.base p = address m.base q) : p = q := by
  have ⟨a1, a2⟩ := in_stretch p
  have ⟨b1, b2⟩ := in_stretch q
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hq
  unfold address at h
  rw [ha, hb] at h
  simp only [Option.getD_some] at h
  by_cases e : (p / first + 1).log2 = (q / first + 1).log2
  · rw [e] at ha a1 a2 h; rw [ha] at hb; cases hb; omega
  · have := (Memory.good r).bases _ _ a b e ha hb
    unfold Apart at this
    omega

/-- **And a part's bytes follow each other there, too.** -/
theorem address_add {base : Nat → Option Nat} {rounds size at_ p i : Nat} (h : fits rounds size at_ = some p) (hi : i < size) : address base (p + i) = address base p + i := by
  obtain ⟨-, k, -, h1, h2⟩ := fits_is h
  unfold address
  rw [which_is (k := k) (p := p + i) (by omega) (by omega), which_is (k := k) (p := p) h1 (by omega)]
  omega

/-- No number in `take` gets too large for 64 bits. -/
theorem no_overflow {rounds size at_ p : Nat} (h : fits rounds size at_ = some p) : p + size ≤ 2 ^ 48 := by
  obtain ⟨-, k, hk, h1, h2⟩ := fits_is h
  have : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by unfold stretches at hk; omega)
  unfold begins long first at *
  omega

/-- **Every part begins at a multiple of `UNIT`,** and so does what's still nobody's. -/
theorem at_units {place len mem : Nat → Nat} {s : State} (r : Reachable place len mem s) : s.taken % unit = 0 ∧ ∀ c p e, (s.calls c).part = some (p, e) → p % unit = 0 := by
  induction r with
  | start => exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | @step s s' r st ih =>
    obtain ⟨t, h⟩ := ih
    have g := good r
    have same : ∀ {s1 : State}, (∀ d, (s1.calls d).part = (s.calls d).part) → ∀ d p e, (s1.calls d).part = some (p, e) → p % unit = 0 := fun hs d p e hd => h d p e (hs d ▸ hd)
    have call : ∀ c (x : Call), x.part = (s.calls c).part → ∀ d, (upd s.calls c x d).part = (s.calls d).part := fun c x hx d => by
      unfold upd; split
      · next e => rw [hx, e]
      · rfl
    cases st with
    | takes c p hc hf =>
      have hp := fits_at hf t
      refine ⟨by show (p + size (len c)) % unit = 0; unfold size unit at *; omega, fun d q e hd => ?_⟩
      simp only [State.call, upd] at hd; split at hd
      · cases hd; exact hp
      · exact h _ _ _ hd
    | givesBack c p e used hc hp last =>
      have f := g.fine c
      unfold Fine at f; rw [hc] at f
      obtain ⟨⟨q, hq⟩, u⟩ := f
      rw [hq] at hp; cases hp
      have l : left (len c) (used.getD 0) % unit = 0 := by unfold left unit; omega
      have l' : left (len c) (used.getD 0) ≤ size (len c) := by unfold left size unit; omega
      refine ⟨by show (p + size (len c) - left (len c) (used.getD 0)) % unit = 0; unfold unit at *; omega, fun d q' e hd => ?_⟩
      simp only [State.call, upd] at hd; split at hd
      · cases hd; exact h _ _ _ hq
      · exact h _ _ _ hd
    | says_long c p e used hc hp l =>
      refine ⟨t, fun d q e' hd => ?_⟩
      simp only [State.call, State.access, State.write, upd] at hd; split at hd
      · exact h _ _ _ hd
      · exact h _ _ _ hd
    | begins c | noMemory c | takesBack c | looks c | writes c | ends c | panics c | keeps c | short c | puts c | finds c | reads c => exact ⟨t, same (call c _ rfl)⟩

/-! ## The word -/

/-- What `Room::make` puts into a place's word, for `used` bytes of the part that begins at the address `a`: `(a / UNIT + 1) << BITS | used`, or `(a / UNIT) << BITS | LONG`. -/
def wordOf (a used : Nat) : Nat := if used < LONG then (a / unit + 1) * 2 ^ BITS ||| used else a / unit * 2 ^ BITS ||| LONG
/-- What `Room::there` makes of it: where the bytes are and how many; `l` is what the eight bytes say to which the word points. -/
def thereOf (w l : Nat) : Nat × Nat := if w % 2 ^ BITS = LONG then (w / 2 ^ BITS * unit + unit, l) else (w / 2 ^ BITS * unit, w % 2 ^ BITS)

/-- **The word says where the bytes are,** behind the part's first word, and it's none of the three that say something else (`EMPTY`, `BEGUN`, `NEVER`), nor too large for 64 bits. (`stretch_at` takes no memory at or past 2^48.) -/
theorem word_is {a used : Nat} (h : a % unit = 0) (e : a + unit < 2 ^ 48) : thereOf (wordOf a used) used = (a + unit, used) ∧ 2 < wordOf a used ∧ wordOf a used < 2 ^ 64 := by
  unfold wordOf
  split
  · next l =>
    have l' : used < 2 ^ BITS := by unfold LONG at l; omega
    rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt l']
    unfold thereOf
    have m : (2 ^ BITS * (a / unit + 1) + used) % 2 ^ BITS = used := by unfold BITS at *; omega
    rw [m, ite_eq_right (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · unfold BITS unit at *; simp only [Prod.mk.injEq, and_true]; omega
    · unfold BITS unit at *; omega
    · unfold BITS unit at *; omega
  · next l =>
    have l' : LONG < 2 ^ BITS := by decide
    rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt l']
    unfold thereOf
    have m : (2 ^ BITS * (a / unit) + LONG) % 2 ^ BITS = LONG := by unfold LONG BITS at *; omega
    rw [m, ite_eq_left rfl]
    refine ⟨?_, ?_, ?_⟩
    · unfold LONG BITS unit at *; simp only [Prod.mk.injEq, and_true]; omega
    · unfold LONG BITS unit at *; omega
    · unfold LONG BITS unit at *; omega

end RoomForBytes

#print axioms RoomForBytes.no_race
#print axioms RoomForBytes.nobody_writes_there
#print axioms RoomForBytes.from_there_on_nobodys
#print axioms RoomForBytes.one_content
#print axioms RoomForBytes.all_get_the_same
#print axioms RoomForBytes.as_they_were_made
#print axioms RoomForBytes.his_own
#print axioms RoomForBytes.comes_through
#print axioms RoomForBytes.somebody_goes_on
#print axioms RoomForBytes.long_ones_say_it
#print axioms RoomForBytes.length_is
#print axioms RoomForBytes.at_units
#print axioms RoomForBytes.address_inj
#print axioms RoomForBytes.address_add
#print axioms RoomForBytes.no_overflow
#print axioms RoomForBytes.word_is
#print axioms RoomForBytes.one_makes_and_another_reads
