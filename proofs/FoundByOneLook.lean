/-!
# What somebody has found of a name is found again by one look (`engines/slean-base/src/found.rs`, `by_name.rs`, spec 012 FR45)

Whoever asks an import which constant a name is, or which module it's of, finds that in the files' indexes, with five looks or more into memory that no cache has. A file asks for the same few thousand
names again and again. So what somebody has found goes into a table of a few thousand places (`Found`), and whoever asks next looks there first. A place has what came there last, as one word: a part
of a key, and what was found. All threads note there and look there, and none waits for another.

What has to hold: **whoever asks is told what the search says** (`constant_right`, `module_right`), whatever was noted before, by whom, and in whichever order the words of other threads get to them.

* By a name's hash the place says only what *may* be meant: a few bits of a hash are many names'. So whoever goes by that compares the name of what's there with their own (`Guess`).
* By an object's address it says it itself, since the object is never freed, nor changed: at that address there's one name for good (`Stays`). The code has all bits of the address in the word.
* What's too large for a word isn't noted (`Word.put`), so no word says anything that nobody has noted (`word_says`).

| here | in the code | as read |
|---|---|---|
| `Word.of`, `Word.get` | `engines/slean-base/src/found.rs` `Found::get` | `6e196852` |
| `Word.put` | `engines/slean-base/src/found.rs` `Found::put` | `3e576a30` |
| `Guess.part`: some of a hash's bits | `engines/slean-base/src/found.rs` `Found::part` | `f363445c` |
| `two`, `two_says`: what a word says | `engines/slean-base/src/found.rs` `Found::two` | `f2275360` |
| `two`: the word that's noted; `Guess.ask`: whoever goes by it asks first whether it's right, and else searches | `engines/slean-base/src/found.rs` `Found::or_find` | `bfbc30f5` |
| `Guess`, of constants: where the constant is | `ports/slean-lean/src/env/pack_read/by_name.rs` `ByName::row` | `d078a21c` |
| `Guess.is` of a constant: its object's name, if somebody has made that, or the file's | `ports/slean-lean/src/env/pack_read/by_name.rs` `ByName::is_constant` | `e3e58ad1` |
| `Guess`, by the object that somebody was given; else what's at the place that `ByName::row` says | `ports/slean-lean/src/env/pack_read/by_name.rs` `ByName::constant` | `0424ea42` |
| `Stays` | `ports/slean-lean/src/env/pack_read/by_name.rs` `ByName::module` | `b81700f4` |
| `Guess`, of modules | `ports/slean-lean/src/env/pack_read/by_name.rs` `ByName::module_by_name` | `86295d4b` |
| `Guess.is` of a module | `ports/slean-lean/src/env/pack_read/by_name.rs` `ByName::is_named` | `c7ecacaf` |

What's taken for granted: an import's files say the same for as long as the import is there, so a search for a name says the same each time. The word of a place is one that somebody has put there, or 0
(`AtomicU64`); whoever has read one has all that was written before it was put there (`Release`, `Acquire`). An object with the count 0 stays where it is and as it is until the process ends (spec 003
FR33). One in a module's region that a program has freed (`CompactedRegion.free`) nobody has any more, so nobody asks by its address; and no other object is ever there (spec 003 FR17).
-/

namespace FoundByOneLook

/-! ## A word -/

/-- The bits of a word for what was found are `n`, and those for the key `64 - n`. -/
structure Word (n : Nat) where
  bits : Nat

namespace Word

/-- `key << n | what` -/
def of (n key what : Nat) : Word n := ⟨key * 2 ^ n + what⟩

/-- `Found::put`: the word of a place from now on, if both have room in one. -/
def put (n : Nat) (was : Word n) (key what : Nat) : Word n :=
  if key < 2 ^ (64 - n) ∧ what < 2 ^ n ∧ what ≠ 0 then of n key what else was

/-- `Found::get` -/
def get {n : Nat} (w : Word n) (key : Nat) : Option Nat :=
  if w.bits / 2 ^ n = key ∧ w.bits % 2 ^ n ≠ 0 then some (w.bits % 2 ^ n) else none

theorem get_of {n key what : Nat} (h : what < 2 ^ n) (h0 : what ≠ 0) (k : Nat) : (of n key what).get k = if key = k then some what else none := by
  have h1 : (key * 2 ^ n + what) / 2 ^ n = key := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt h, Nat.add_zero]
  have h2 : (key * 2 ^ n + what) % 2 ^ n = what := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  simp only [get, of, h1, h2, ne_eq, h0, not_false_eq_true, and_true]

/-- A place after any threads have come there with these keys and finds, the last one first. -/
def after (n : Nat) : List (Nat × Nat) → Word n
  | [] => ⟨0⟩
  | (key, what) :: before => put n (after n before) key what

/-- **What a place says for a key somebody has noted there for that key.** -/
theorem says {n : Nat} {all : List (Nat × Nat)} {key what : Nat} (h : (after n all).get key = some what) : (key, what) ∈ all := by
  induction all with
  | nil => simp [after, get] at h
  | cons x before ih =>
    obtain ⟨k, w⟩ := x
    unfold after put at h
    split at h
    · rename_i hr
      rw [get_of hr.2.1 hr.2.2] at h
      split at h
      · rename_i hk; cases h; subst hk; exact .head _
      · cases h
    · exact .tail _ (ih h)

/-- The word for two numbers of 32 bits, the first one and one more in front. -/
def two (at_ row : Nat) : Nat := (at_ + 1) * 2 ^ 32 + row

/-- `Found::two` says them again, and none of these is 0. -/
theorem two_says {at_ row : Nat} (h : row < 2 ^ 32) : two at_ row / 2 ^ 32 - 1 = at_ ∧ two at_ row % 2 ^ 32 = row ∧ two at_ row ≠ 0 := by
  unfold two; omega

end Word

/-! ## Whoever asks -/

variable {Name At : Type}

/-- What an import's files say. -/
structure Import (Name At : Type) where
  /-- What a search finds: of several modules that have a name the one that was settled at the import. -/
  search : Name → Option At
  /-- The name of what's somewhere. -/
  named : At → Name
  /-- A search finds what has the name. -/
  finds : ∀ {n a}, search n = some a → named a = n

/-- A table whose places say what may be meant, by a part of the name's hash (`part`); `spot` is an address as a number, and back. -/
structure Guess (i : Import Name At) where
  part : Name → Nat
  spot : At → Nat
  back : Nat → At
  same : ∀ a, back (spot a) = a

/-- `Found::or_find`, and `ByName::constant`: what the word `w` of the name's place says, if that has the name, else what a search finds. -/
def Guess.ask {i : Import Name At} [DecidableEq Name] (g : Guess i) {n : Nat} (w : Word n) (name : Name) : Option At :=
  match w.get (g.part name) with
  | some what => if i.named (g.back what) = name then some (g.back what) else i.search name
  | none => i.search name

/-- Everything that was noted was found by a search: under some name, with a part of that one's hash. -/
def Guess.Noted {i : Import Name At} (g : Guess i) (all : List (Nat × Nat)) : Prop :=
  ∀ x ∈ all, ∃ name a, i.search name = some a ∧ x = (g.part name, g.spot a)

/-- **Whoever asks is told what the search says**, whatever anybody has noted at the place before. -/
theorem constant_right {i : Import Name At} [DecidableEq Name] (g : Guess i) {n : Nat} {all : List (Nat × Nat)} (h : g.Noted all) (name : Name) :
    g.ask (Word.after n all) name = i.search name := by
  unfold Guess.ask
  split
  · rename_i what hw
    obtain ⟨m, a, h1, h2⟩ := h _ (Word.says hw)
    obtain rfl := (Prod.mk.inj h2).2
    rw [g.same]
    split
    · rename_i hn
      -- (it was found by the name `m`, and has the name that's asked for: so that is `m`)
      have := i.finds h1
      rw [← h1, ← this, hn]
    · rfl
  · rfl

/-- By the address of an object that stays: `name` is what's there, for good. -/
structure Stays (i : Import Name At) where
  name : Nat → Name
  /-- A module's number and one more, or the word for none. -/
  spot : Option At → Nat
  back : Nat → Option At
  same : ∀ a, back (spot a) = a

/-- `ByName::module` of such an object: what the word says, else what `module_by_name` finds. -/
def Stays.ask {i : Import Name At} (s : Stays i) {n : Nat} (w : Word n) (address : Nat) : Option At :=
  match w.get address with
  | some what => s.back what
  | none => i.search (s.name address)

def Stays.Noted {i : Import Name At} (s : Stays i) (all : List (Nat × Nat)) : Prop :=
  ∀ x ∈ all, x.2 = s.spot (i.search (s.name x.1))

/-- **Here, too, though nothing is compared.** -/
theorem module_right {i : Import Name At} (s : Stays i) {n : Nat} {all : List (Nat × Nat)} (h : s.Noted all) (address : Nat) :
    s.ask (Word.after n all) address = i.search (s.name address) := by
  unfold Stays.ask
  split
  · rename_i what hw
    have := h _ (Word.says hw)
    dsimp only at this
    rw [this, s.same]
  · rfl

/-! ## Controls -/

namespace Controls

/-- Two names, each with a constant, and one part of a hash for both. -/
def two : Import Bool Bool where
  search n := some n
  named a := a
  finds h := by cases h; rfl

def alike : Guess two where
  part _ := 7
  spot a := if a then 2 else 1
  back w := w == 2
  same a := by cases a <;> rfl

/-- Were nobody to compare the names, whoever asks for one could be told the other one's constant. -/
theorem without_comparing : ∃ all, alike.Noted all ∧ ((Word.after 50 all).get (alike.part false)).map alike.back ≠ two.search false :=
  ⟨[(7, 2)], by intro x hx; cases List.mem_singleton.1 hx; exact ⟨true, true, rfl, rfl⟩, by decide⟩

/-- Were what's too large noted all the same, a word would say something that nobody has noted. -/
theorem without_room : (Word.of 4 1 (2 ^ 4 + 3)).get 2 = some 3 := by decide

end Controls

end FoundByOneLook

#print axioms FoundByOneLook.Word.says
#print axioms FoundByOneLook.Word.two_says
#print axioms FoundByOneLook.constant_right
#print axioms FoundByOneLook.module_right
#print axioms FoundByOneLook.Controls.without_comparing
#print axioms FoundByOneLook.Controls.without_room
