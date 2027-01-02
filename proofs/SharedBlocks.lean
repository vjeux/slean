/-!
# Blocks that all threads share: each unit is one's at a time (spec 010 FR131)

Blocks of 32 KiB to 2 MiB lie in segments that no thread has for itself. A segment has 56 units, a block is some of them side by side, and one word says which are free. Who wants a block clears its units' bits by one exchange, and who
frees it sets them again; nobody takes a lock. One thread at a time takes free units as well, to give their memory back to the system, and frees them again. A unit doesn't begin with a page of the system's: the page where one ends and
the next one begins has a part of both.

What has to hold, for any number of threads and any order of their steps:

* `place_is_free`, `place_is_the_first`, `no_place`: the units that are looked for are found where there are so many side by side, the first ones of these, and they lie within the segment, since no bit is ever set behind its last unit's
  (`within`); `mask_is_the_run`: the bits that the exchange clears are those units'.
* `one_has_it`: **no two blocks have a unit in common**, and no free unit is one's who has a block there. So nobody writes into a block but who has it, and no memory goes back that somebody uses.
* `who_writes_has_memory`: every page that has a part of a unit has memory once the unit's owner uses it, whoever gave it back before, and whatever becomes of the units beside it (on Windows nobody may touch it else). `zeros_are_zeros`: a
  unit that's said to hold zeros does, so who wants zeros needn't clear it, whether or not the system took what it was given back.
* `both_go`: who takes an old unit takes those beside it, too, that are free and have no memory of their own any more: so the page in common goes with the second of them.
* `somebody_hears_of_it`: whenever a unit is free and has its memory still, either that's said (`some_have_theirs`), or a thread is about to say it, or one that looks for such units has still to come to this one, or has seen it. So as
  long as anybody looks now and then, none stays for good.
* Five controls: what would happen if the word were read and written in two steps (`Controls.two_steps`), if memory went back of units that aren't taken before (`Controls.without_taking`), if every page went that has a part of the units,
  and not only those that have nothing else (`Controls.with_the_page_in_common`), if what went back were taken for zeros (`Controls.taken_for_zeros`: as it was in the first form of this, where old bytes came back once somebody had locked
  the memory), and if the word that says that there are some were cleared after the look (`Controls.cleared_late`).

| here | in the code | as read |
|---|---|---|
| `place` | `engines/slean-rt-core/src/alloc/shared.rs` `place` | `bcade3c9` |
| `ones`, and `ALL` by it | `engines/slean-rt-core/src/alloc/shared.rs` `ones` | `b3c1040a` |
| `mask` | `engines/slean-rt-core/src/alloc/shared.rs` `Run::mask` | `41f6136f` |
| `Step.takes`: those of a block | `engines/slean-rt-core/src/alloc/shared.rs` `Row::take` | `89e04bb4` |
| the same, of a new segment, whose others are free from then on | `engines/slean-rt-core/src/alloc/shared.rs` `Shared::more` | `bdbd198d` |
| the same: those behind a block that gets longer; `Step.frees`: the last ones of one that gets shorter | `engines/slean-rt-core/src/alloc/shared.rs` `Shared::has` | `9382f878` |
| `Step.uses`, before the block is anybody's | `engines/slean-rt-core/src/alloc/shared.rs` `Shared::take` | `5eb88b7d` |
| `Step.uses` | `engines/slean-rt-core/src/alloc/shared.rs` `is_used` | `e7ee3ebb` |
| `Step.frees`; `Said.Step.frees`, `Said.Step.says` | `engines/slean-rt-core/src/alloc/shared.rs` `Shared::is_free` | `8d56f435` |
| the same: all that the block has | `engines/slean-rt-core/src/alloc/shared.rs` `Shared::free` | `a2178a58` |
| the same: who comes there, by where the block lies, whatever an object says of its size | `engines/slean-rt-core/src/alloc.rs` `dealloc` | `8d550298` |
| the same: a segment without a heap is one of these | `engines/slean-rt-core/src/alloc.rs` `free_remote` | `263aef7c` |
| the same: how many that is, by what its owner wrote | `engines/slean-rt-core/src/alloc/shared.rs` `run_of` | `b5ea0fe9` |
| `Step.takes`, `Step.gives_back`, `Step.frees`, `taken`; `Said.Step.clears`, `Said.Step.sees`, `Said.Step.passes`, `Said.Step.ends` | `engines/slean-rt-core/src/alloc/shared.rs` `Shared::give_back` | `869e0dc4` |
| `only` in `Step.gives_back`, and the pages of `Step.uses`: `pages_within`, `pages_around` | `engines/slean-rt-core/src/alloc/shared.rs` `Run::pages` | `0e12f930` |

What's taken for granted: an exchange of a word is one step, whoever else comes to it, and who finds a bit set there has what was written before it was (`Release` and `Acquire`); `SeqCst` has one order for all threads. The bits of `clean`
and `gone` that are a unit's are changed by its owner alone. And of memory that went back each page is as it was or zeros once it's asked for again, whatever the system said.
-/

namespace SharedBlocks

/-! ## Where so many are free side by side -/

/-- The unit at `i` and the `n - 1` after it are free. -/
def Free (free i n : Nat) : Prop := ∀ k, k < n → free.testBit (i + k) = true

/-- How many of the lowest bits are 0 (`u64::trailing_zeros`, of what isn't 0). -/
def zerosBelow (n : Nat) : Nat :=
  if n = 0 ∨ n % 2 = 1 then 0 else zerosBelow (n / 2) + 1
termination_by n
decreasing_by omega

/-- The loop: `begins` has the places where `those` are free side by side. -/
def placeFrom (begins those many : Nat) : Option Nat :=
  if 0 < those ∧ those < many ∧ begins ≠ 0 then
    let more := if those < many - those then those else many - those
    placeFrom (begins &&& (begins >>> more)) (those + more) many
  else if begins = 0 then none
  else some (zerosBelow begins)
termination_by many - those
decreasing_by split <;> omega

def place (free many : Nat) : Option Nat := placeFrom free 1 many

theorem testBit_zero_iff (n : Nat) : n.testBit 0 = true ↔ n % 2 = 1 := by
  rw [Nat.testBit_zero]; exact decide_eq_true_iff

theorem zerosBelow_spec (n : Nat) (h : n ≠ 0) : n.testBit (zerosBelow n) = true ∧ ∀ i, i < zerosBelow n → n.testBit i = false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold zerosBelow
    by_cases odd : n % 2 = 1
    · rw [ite_eq_left (Or.inr odd)]
      exact ⟨(testBit_zero_iff n).2 odd, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rw [ite_eq_right (by omega)]
      obtain ⟨is, below⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨by rw [Nat.testBit_succ]; exact is, fun i hi => ?_⟩
      cases i with
      | zero => exact Bool.eq_false_iff.2 fun e => odd ((testBit_zero_iff n).1 e)
      | succ i => rw [Nat.testBit_succ]; exact below i (by omega)

/-- What the loop keeps: after each step `begins` has the places where `those + more` are free. -/
theorem begins_step {free begins those more : Nat} (is : ∀ i, begins.testBit i = true ↔ Free free i those) (few : more ≤ those) :
    ∀ i, (begins &&& (begins >>> more)).testBit i = true ↔ Free free i (those + more) := by
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, is, is]
  constructor
  · rintro ⟨a, b⟩ k hk
    by_cases h : k < those
    · exact a k h
    · have := b (k - more) (by omega)
      rwa [show more + i + (k - more) = i + k by omega] at this
  · intro a
    exact ⟨fun k hk => a k (by omega), fun k hk => by rw [show more + i + k = i + (more + k) by omega]; exact a _ (by omega)⟩

theorem placeFrom_spec (free : Nat) : ∀ (begins those many : Nat), 0 < those → those ≤ many → (∀ i, begins.testBit i = true ↔ Free free i those) →
    match placeFrom begins those many with
    | some i => Free free i many ∧ ∀ j, j < i → ¬Free free j many
    | none => ∀ i, ¬Free free i many := by
  intro begins those many
  induction begins, those using placeFrom.induct (many := many) with
  | case1 begins those h more ih =>
    intro pos le is
    have few : more ≤ those := by simp only [more]; split <;> omega
    have fits : those + more ≤ many := by simp only [more]; split <;> omega
    unfold placeFrom
    rw [ite_eq_left h]
    exact ih (by omega) fits (begins_step is few)
  | case2 those h =>
    intro pos le is
    unfold placeFrom
    rw [ite_eq_right h, ite_eq_left rfl]
    intro i all
    have : (0 : Nat).testBit i = true := (is i).2 fun k hk => all k (by omega)
    rw [Nat.zero_testBit] at this
    exact Bool.noConfusion this
  | case3 begins those h some_ =>
    intro pos le is
    have all : those = many := by omega
    subst all
    unfold placeFrom
    rw [ite_eq_right h, ite_eq_right some_]
    obtain ⟨one, below⟩ := zerosBelow_spec begins some_
    exact ⟨(is _).1 one, fun j hj all => Bool.noConfusion ((below j hj).symm.trans ((is j).2 all))⟩

theorem place_spec (free many : Nat) (some_ : 0 < many) :
    match place free many with
    | some i => Free free i many ∧ ∀ j, j < i → ¬Free free j many
    | none => ∀ i, ¬Free free i many :=
  placeFrom_spec free free 1 many (by omega) (by omega) fun i =>
    ⟨fun h k hk => by rw [show k = 0 by omega]; exact h, fun h => h 0 (by omega)⟩

/-- What's found is free. -/
theorem place_is_free {free many i : Nat} (some_ : 0 < many) (h : place free many = some i) : Free free i many := by
  have := place_spec free many some_; rw [h] at this; exact this.1

/-- And nothing before it was. -/
theorem place_is_the_first {free many i : Nat} (some_ : 0 < many) (h : place free many = some i) : ∀ j, j < i → ¬Free free j many := by
  have := place_spec free many some_; rw [h] at this; exact this.2

/-- Where nothing is found there's nothing. -/
theorem no_place {free many : Nat} (some_ : 0 < many) (h : place free many = none) : ∀ i, ¬Free free i many := by
  have := place_spec free many some_; rw [h] at this; exact this

/-- Where no bit is set from that of `units` on, what's free lies within the segment that has so many. -/
theorem within {free units i many : Nat} (word : free < 2 ^ units) (some_ : 0 < many) (h : Free free i many) : i + many ≤ units := by
  refine Nat.le_of_not_lt fun past => ?_
  have last := h (many - 1) (by omega)
  have small : free < 2 ^ (i + (many - 1)) := Nat.lt_of_lt_of_le word (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.testBit_lt_two_pow small] at last
  exact Bool.noConfusion last

/-- `u64::MAX >> (64 - many)`. -/
def ones (many : Nat) : Nat := (2 ^ 64 - 1) >>> (64 - many)
/-- `ones(many) << first`, in 64 bits. -/
def mask (first many : Nat) : Nat := (ones many <<< first) % 2 ^ 64

/-- The word of a segment with all of its `units` free has no bit behind them, and what's taken of it or freed stays below that, too: no exchange sets a bit but one of a run that was taken. -/
theorem all_is_within {units : Nat} (fits : units ≤ 64) : ones units < 2 ^ units := by
  unfold ones
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show units + (64 - units) = 64 by omega]
  decide

/-- The bits of a run are those of its units. -/
theorem mask_is_the_run {first many : Nat} (fits : first + many ≤ 64) (i : Nat) : (mask first many).testBit i = true ↔ first ≤ i ∧ i < first + many := by
  have bits : ∀ k, (ones many).testBit k = true ↔ k < many := by
    intro k
    unfold ones
    rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
    omega
  unfold mask
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, bits]
  omega

/-! ## Which pages -/

/-- Of `from` to `to` the pages that hold nothing else, each of `page` bytes: where they begin, and where they end. -/
def within_ (from_ to page : Nat) : Nat × Nat := ((from_ + page - 1) / page * page, to / page * page)
/-- And all that have a part of it. -/
def around (from_ to page : Nat) : Nat × Nat := (from_ / page * page, (to + page - 1) / page * page)

/-- What goes back is the run's own, every byte of it: of a page that another unit has a part of nothing goes. -/
theorem pages_within {from_ to page : Nat} (some_ : 0 < page) : from_ ≤ (within_ from_ to page).1 ∧ (within_ from_ to page).2 ≤ to := by
  refine ⟨?_, Nat.div_mul_le_self to page⟩
  have := Nat.lt_div_mul_add (a := from_ + page - 1) some_
  simp only [within_]; omega

/-- What's asked for again is all of the run, whatever else is on its first and its last page. -/
theorem pages_around {from_ to page : Nat} (some_ : 0 < page) : (around from_ to page).1 ≤ from_ ∧ to ≤ (around from_ to page).2 := by
  refine ⟨Nat.div_mul_le_self from_ page, ?_⟩
  have := Nat.lt_div_mul_add (a := to + page - 1) some_
  simp only [around]; omega

/-- The units that are taken to give back their memory: the old ones, and those beside them that are free and have none. -/
def taken (old free has : Nat) : Nat := old ||| ((old <<< 1 ||| old >>> 1) &&& free &&& (free ^^^ (free &&& has)))

/-- **The unit beside an old one is taken with it**, if it's free and has no memory of its own: so nothing stays of the page that both have a part of. -/
theorem both_go {old free has : Nat} (u : Nat) :
    (old.testBit u = true → (taken old free has).testBit u = true) ∧
    (old.testBit u = true → free.testBit (u + 1) = true → has.testBit (u + 1) = false → (taken old free has).testBit (u + 1) = true) ∧
    (old.testBit (u + 1) = true → free.testBit u = true → has.testBit u = false → (taken old free has).testBit u = true) := by
  unfold taken
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  refine ⟨fun o => by simp [o], fun o f h => ?_, fun o f h => ?_⟩
  · have back : u + 1 - 1 = u := by omega
    simp [back, o, f, h]
  · have on : 1 + u = u + 1 := by omega
    simp [on, o, f, h]

/-! ## Each unit is one's -/

/-- A segment: what its words say, who has which units, and how these are. (Which of the system's pages have a part of which units, `part p u`, is where they lie: it stays.) -/
structure World where
  /-- The units whose bit is set in the word of free ones. -/
  free : Nat → Prop
  /-- Who has which: as a block, or to give back their memory. -/
  has : Nat → Nat → Prop
  /-- The units that are said to hold zeros, and those whose memory is said to have gone back. -/
  clean : Nat → Prop
  gone : Nat → Prop
  /-- Those that hold zeros, and the pages that have memory. -/
  zeros : Nat → Prop
  there : Nat → Prop

/-- What anybody does. -/
inductive Step (part : Nat → Nat → Prop) : World → World → Prop where
  /-- One exchange of the word: all of these were free, and now they're `h`'s, besides what it had. -/
  | takes (w : World) (h : Nat) (its : Nat → Prop) (free : ∀ u, its u → w.free u) :
      Step part w { w with free := fun u => w.free u ∧ ¬its u, has := fun g u => w.has g u ∨ g = h ∧ its u }
  /-- `h` sets the bits of some that it has. -/
  | frees (w : World) (h : Nat) (its : Nat → Prop) (mine : ∀ u, its u → w.has h u) :
      Step part w { w with free := fun u => w.free u ∨ its u, has := fun g u => w.has g u ∧ ¬(g = h ∧ its u) }
  /-- It's about to write to some that it has, and asks the system again for every page with a part of them, where one's memory went back. -/
  | uses (w : World) (h : Nat) (its : Nat → Prop) (mine : ∀ u, its u → w.has h u) :
      Step part w { w with clean := fun u => w.clean u ∧ ¬its u, gone := fun u => w.gone u ∧ ¬its u, there := fun p => w.there p ∨ ∃ u, its u ∧ part p u }
  /-- It writes something, or clears them, after that. -/
  | writes (w : World) (h : Nat) (its zeros : Nat → Prop) (mine : ∀ u, its u → w.has h u) (used : ∀ u, its u → ¬w.clean u ∧ ¬w.gone u) :
      Step part w { w with zeros := fun u => (w.zeros u ∧ ¬its u) ∨ (its u ∧ zeros u) }
  /-- It gives back the memory of some that it has, the pages that hold nothing else, and says so. They're as they were then, or zeros: so what held zeros does still. -/
  | gives_back (w : World) (h : Nat) (its goes zeros : Nat → Prop) (mine : ∀ u, its u → w.has h u) (only : ∀ p, goes p → ∀ u, part p u → its u) (stay : ∀ u, w.zeros u → zeros u) :
      Step part w { w with there := fun p => w.there p ∧ ¬goes p, gone := fun u => w.gone u ∨ its u, zeros := zeros }

/-- One step after the other. -/
inductive Steps (part : Nat → Nat → Prop) : World → World → Prop where
  | none (w : World) : Steps part w w
  | more : Steps part u v → Step part v w → Steps part u w

/-- What holds from the start on. -/
structure Right (part : Nat → Nat → Prop) (w : World) : Prop where
  one : ∀ g h u, w.has g u → w.has h u → g = h
  free : ∀ h u, w.free u → ¬w.has h u
  clean : ∀ u, w.clean u → w.zeros u
  there : ∀ u, ¬w.gone u → ∀ p, part p u → w.there p

theorem Right.step {part : Nat → Nat → Prop} {v w : World} (r : Right part v) (s : Step part v w) : Right part w := by
  cases s with
  | takes h its free =>
    refine ⟨?_, ?_, r.clean, r.there⟩
    · rintro g k u (a | ⟨rfl, a⟩) (b | ⟨rfl, b⟩)
      · exact r.one g k u a b
      · exact absurd a (r.free g u (free u b))
      · exact absurd b (r.free k u (free u a))
      · rfl
    · rintro g u ⟨f, no⟩ (a | ⟨_, a⟩)
      · exact r.free g u f a
      · exact no a
  | frees h its mine =>
    refine ⟨fun g k u a b => r.one g k u a.1 b.1, ?_, r.clean, r.there⟩
    rintro g u (f | i) ⟨a, no⟩
    · exact r.free g u f a
    · exact no ⟨r.one g h u a (mine u i), i⟩
  | uses h its mine =>
    refine ⟨r.one, r.free, fun u c => r.clean u c.1, fun u no p has => ?_⟩
    by_cases i : its u
    · exact Or.inr ⟨u, i, has⟩
    · exact Or.inl (r.there u (fun g => no ⟨g, i⟩) p has)
  | writes h its zeros mine used =>
    refine ⟨r.one, r.free, fun u c => Or.inl ⟨r.clean u c, fun i => (used u i).1 c⟩, r.there⟩
  | gives_back h its goes zeros mine only stay =>
    exact ⟨r.one, r.free, fun u c => stay u (r.clean u c), fun u no p has => ⟨r.there u (fun g => no (Or.inl g)) p has, fun g => no (Or.inr (only p g u has))⟩⟩

/-- A new segment: zeros, all there, of which nobody has any. -/
def start (free : Nat → Prop) : World := ⟨free, fun _ _ => False, free, fun _ => False, fun _ => True, fun _ => True⟩

theorem Right.steps {part : Nat → Nat → Prop} {v w : World} (r : Right part v) (s : Steps part v w) : Right part w := by
  induction s with
  | none => exact r
  | more _ t ih => exact ih.step t

theorem right_always {part : Nat → Nat → Prop} {free : Nat → Prop} {w : World} (s : Steps part (start free) w) : Right part w :=
  have begins : Right part (start free) := ⟨fun _ _ _ a => a.elim, fun _ _ _ a => a, fun _ _ => trivial, fun _ _ _ _ => trivial⟩
  begins.steps s

/-- **No unit is two blocks', and none that's free is anybody's.** -/
theorem one_has_it {part : Nat → Nat → Prop} {free : Nat → Prop} {w : World} (s : Steps part (start free) w) (u : Nat) :
    (∀ g h, w.has g u → w.has h u → g = h) ∧ (w.free u → ∀ h, ¬w.has h u) :=
  ⟨fun g h => (right_always s).one g h u, fun f h => (right_always s).free h u f⟩

/-- **Who has said that it uses a unit finds memory there, on each page that has a part of it**, as long as it's said. -/
theorem who_writes_has_memory {part : Nat → Nat → Prop} {free : Nat → Prop} {w : World} (s : Steps part (start free) w) (u : Nat) (used : ¬w.gone u) (p : Nat) (has : part p u) : w.there p :=
  (right_always s).there u used p has

/-- **A unit that's said to hold zeros does.** -/
theorem zeros_are_zeros {part : Nat → Nat → Prop} {free : Nat → Prop} {w : World} (s : Steps part (start free) w) (u : Nat) (said : w.clean u) : w.zeros u :=
  (right_always s).clean u said

/-! ## What's free and has its memory: somebody hears of it -/

namespace Said

/-- One who looks for such units, as far as one unit goes. -/
inductive Looks where
  /-- It looks for none. -/
  | no
  /-- It has cleared the word, and hasn't come to this unit yet. -/
  | before
  /-- It has seen that this one is free and has its memory, and leaves it: it's going to say so. -/
  | saw
  /-- It has been there: the unit had none, or wasn't free, or it has given its memory back. -/
  | past
  deriving DecidableEq

/-- One unit, and the word that says that there may be some. -/
structure World where
  /-- It's free, and has its memory. -/
  warm : Prop
  said : Prop
  /-- Who has freed it, and hasn't looked at the word since. -/
  frees : Nat → Prop
  looks : Nat → Looks

inductive Step : World → World → Prop where
  /-- Somebody frees it. -/
  | frees (w : World) (t : Nat) : Step w { w with warm := True, frees := fun u => w.frees u ∨ u = t }
  /-- And then the same one finds the word set, or sets it. -/
  | says (w : World) (t : Nat) : Step w { w with said := True, frees := fun u => w.frees u ∧ u ≠ t }
  /-- Somebody takes it. -/
  | takes (w : World) : Step w { w with warm := False }
  /-- Somebody begins to look: it clears the word first. -/
  | clears (w : World) (l : Nat) (h : w.looks l = .no) : Step w { w with said := False, looks := fun k => if k = l then .before else w.looks k }
  /-- It comes to this unit, which has its memory and isn't old, or isn't any more once it's taken. -/
  | sees (w : World) (l : Nat) (h : w.looks l = .before) : Step w { w with looks := fun k => if k = l then .saw else w.looks k }
  /-- It comes to it, and it has none when it goes on. -/
  | passes (w : World) (l : Nat) (h : w.looks l = .before) : Step w { w with warm := False, looks := fun k => if k = l then .past else w.looks k }
  /-- It has been at all: if it left some it sets the word. -/
  | ends (w : World) (l : Nat) (h : w.looks l = .saw ∨ w.looks l = .past) :
      Step w { w with said := w.said ∨ w.looks l = .saw, looks := fun k => if k = l then .no else w.looks k }

inductive Steps : World → World → Prop where
  | none (w : World) : Steps w w
  | more : Steps u v → Step v w → Steps u w

/-- Somebody hears of it. -/
def Heard (w : World) : Prop := w.said ∨ (∃ t, w.frees t) ∨ ∃ l, w.looks l = .before ∨ w.looks l = .saw

theorem step {v w : World} (r : v.warm → Heard v) (s : Step v w) : w.warm → Heard w := by
  cases s with
  | frees t => exact fun _ => Or.inr (Or.inl ⟨t, Or.inr rfl⟩)
  | says t => exact fun _ => Or.inl trivial
  | takes => exact False.elim
  | clears l h => exact fun _ => Or.inr (Or.inr ⟨l, Or.inl (ite_eq_left rfl)⟩)
  | sees l h => exact fun _ => Or.inr (Or.inr ⟨l, Or.inr (ite_eq_left rfl)⟩)
  | passes l h => exact False.elim
  | ends l h =>
    intro warm
    rcases r warm with said | ⟨t, frees⟩ | ⟨k, looks⟩
    · exact Or.inl (Or.inl said)
    · exact Or.inr (Or.inl ⟨t, frees⟩)
    · by_cases e : k = l
      · subst e
        rcases h with saw | past
        · exact Or.inl (Or.inr saw)
        · rw [past] at looks
          exact looks.elim Looks.noConfusion Looks.noConfusion
      · refine Or.inr (Or.inr ⟨k, ?_⟩)
        simp only [e, ite_false]
        exact looks

/-- **Whenever a unit is free and has its memory, somebody hears of it**: whoever looks next, or one that's at it. -/
theorem somebody_hears_of_it {v w : World} (start : ¬v.warm) (s : Steps v w) : w.warm → Heard w := by
  induction s with
  | none => exact fun warm => absurd warm start
  | more _ t ih => exact step ih t

end Said

namespace Controls

/-- Each unit has one page of its own, and the page 7 has a part of the units 1 and 2. -/
def part (p u : Nat) : Prop := p = u ∨ p = 7 ∧ (u = 1 ∨ u = 2)

/-- As it would be if who wants a block read the word and wrote it back later: what it found free then it takes, whatever has become of it. -/
inductive InTwoSteps : World → World → Prop where
  | step : Step part v w → InTwoSteps v w
  | takes (w : World) (h : Nat) (its : Nat → Prop) : InTwoSteps w { w with free := fun u => w.free u ∧ ¬its u, has := fun g u => w.has g u ∨ g = h ∧ its u }

/-- Two have one unit then. -/
theorem two_steps : ∃ b c : World, InTwoSteps (start fun _ => True) b ∧ InTwoSteps b c ∧ ∃ g h u, c.has g u ∧ c.has h u ∧ g ≠ h :=
  ⟨_, _, .takes _ 0 fun u => u = 1, .takes _ 1 fun u => u = 1, 0, 1, 1, Or.inl (Or.inr ⟨rfl, rfl⟩), Or.inr ⟨rfl, rfl⟩, by decide⟩

/-- As it would be if who gives memory back didn't take the units first: it saw that they were free. -/
inductive WithoutTaking : World → World → Prop where
  | step : Step part v w → WithoutTaking v w
  | gives_back (w : World) (its : Nat → Prop) : WithoutTaking w { w with there := fun p => w.there p ∧ ¬its p }

/-- Somebody has a unit then, and uses it, and it has no memory. -/
theorem without_taking : ∃ b c d : World, WithoutTaking (start fun _ => True) b ∧ WithoutTaking b c ∧ WithoutTaking c d ∧ ∃ h u p, d.has h u ∧ ¬d.gone u ∧ part p u ∧ ¬d.there p :=
  ⟨_, _, _, .step (.takes _ 0 (fun u => u = 1) fun _ _ => trivial), .step (.uses _ 0 (fun u => u = 1) fun _ i => Or.inr ⟨rfl, i⟩), .gives_back _ fun p => p = 1,
    0, 1, 1, Or.inr ⟨rfl, rfl⟩, fun g => g.1, Or.inl rfl, fun t => t.2 rfl⟩

/-- As it would be if each page went that has a part of the units, and not only those that have nothing else. -/
inductive WithTheCommonPage : World → World → Prop where
  | step : Step part v w → WithTheCommonPage v w
  | gives_back (w : World) (h : Nat) (its : Nat → Prop) (mine : ∀ u, its u → w.has h u) :
      WithTheCommonPage w { w with there := fun p => w.there p ∧ ¬∃ u, its u ∧ part p u, gone := fun u => w.gone u ∨ its u }

/-- One has the unit 1 then and uses it, and has no memory on the page that it shares with the unit 2, which was given back. -/
theorem with_the_page_in_common : ∃ b c d e : World, WithTheCommonPage (start fun _ => True) b ∧ WithTheCommonPage b c ∧ WithTheCommonPage c d ∧ WithTheCommonPage d e ∧
    ∃ h u p, e.has h u ∧ ¬e.gone u ∧ part p u ∧ ¬e.there p := by
  refine ⟨_, _, _, _, .step (.takes _ 0 (fun u => u = 1) fun _ _ => trivial), .step (.uses _ 0 (fun u => u = 1) fun _ i => Or.inr ⟨rfl, i⟩),
    .step (.takes _ 1 (fun u => u = 2) fun u i => ⟨trivial, by omega⟩), .gives_back _ 1 (fun u => u = 2) fun _ i => Or.inr ⟨rfl, i⟩, 0, 1, 7, Or.inl (Or.inr ⟨rfl, rfl⟩), ?_, Or.inr ⟨rfl, Or.inl rfl⟩,
    fun t => t.2 ⟨2, rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩⟩
  rintro (g | i)
  · exact g.1
  · exact absurd i (by decide)

/-- As it would be if what went back were taken for zeros, though the system may leave it as it was. -/
inductive TakenForZeros : World → World → Prop where
  | step : Step part v w → TakenForZeros v w
  | gives_back (w : World) (h : Nat) (its goes zeros : Nat → Prop) (mine : ∀ u, its u → w.has h u) (only : ∀ p, goes p → ∀ u, part p u → its u) (stay : ∀ u, w.zeros u → zeros u) :
      TakenForZeros w { w with there := fun p => w.there p ∧ ¬goes p, gone := fun u => w.gone u ∨ its u, zeros := zeros, clean := fun u => w.clean u ∨ its u }

/-- A unit is said to hold zeros then, and has what its last owner wrote. -/
theorem taken_for_zeros : ∃ b c d e : World, TakenForZeros (start fun _ => True) b ∧ TakenForZeros b c ∧ TakenForZeros c d ∧ TakenForZeros d e ∧ ∃ u, e.clean u ∧ ¬e.zeros u := by
  refine ⟨_, _, _, _, .step (.takes _ 0 (fun u => u = 3) fun _ _ => trivial), .step (.uses _ 0 (fun u => u = 3) fun _ i => Or.inr ⟨rfl, i⟩),
    .step (.writes _ 0 (fun u => u = 3) (fun _ => False) (fun _ i => Or.inr ⟨rfl, i⟩) fun _ i => ⟨fun c => c.2 i, fun g => g.1⟩),
    .gives_back _ 0 (fun u => u = 3) (fun p => p = 3) _ (fun _ i => Or.inr ⟨rfl, i⟩) ?_ fun _ z => z, 3, Or.inr rfl, ?_⟩
  · rintro p rfl u (rfl | ⟨no, _⟩)
    · rfl
    · exact absurd no (by decide)
  · rintro (⟨_, no⟩ | ⟨_, no⟩)
    · exact no rfl
    · exact no

/-- As it would be if who looks cleared the word at its end, when it has seen none. -/
inductive ClearedLate : Said.World → Said.World → Prop where
  | step : Said.Step v w → ClearedLate v w
  | begins (w : Said.World) (l : Nat) : ClearedLate w { w with looks := fun k => if k = l then .before else w.looks k }
  | ends (w : Said.World) (l : Nat) (h : w.looks l = .past) : ClearedLate w { w with said := False, looks := fun k => if k = l then .no else w.looks k }

/-- It has been at the unit when somebody frees it and says so, and then it clears that: the unit has its memory, and nobody hears of it. -/
theorem cleared_late : ∃ a b c d e f : Said.World, ¬a.warm ∧ ClearedLate a b ∧ ClearedLate b c ∧ ClearedLate c d ∧ ClearedLate d e ∧ ClearedLate e f ∧ f.warm ∧ ¬Said.Heard f := by
  let a : Said.World := ⟨False, False, fun _ => False, fun _ => .no⟩
  refine ⟨a, _, _, _, _, _, fun h => h, .begins _ 0, .step (.passes _ 0 rfl), .step (.frees _ 1), .step (.says _ 1), .ends _ 0 rfl, trivial, ?_⟩
  rintro (said | ⟨t, (h | h), no⟩ | ⟨l, h⟩)
  · exact said
  · exact h
  · exact no h
  · by_cases e : l = 0 <;> simp [a, e] at h

end Controls

#print axioms place_is_free
#print axioms place_is_the_first
#print axioms no_place
#print axioms within
#print axioms all_is_within
#print axioms mask_is_the_run
#print axioms pages_within
#print axioms pages_around
#print axioms both_go
#print axioms one_has_it
#print axioms who_writes_has_memory
#print axioms zeros_are_zeros
#print axioms Said.somebody_hears_of_it
#print axioms Controls.two_steps
#print axioms Controls.without_taking
#print axioms Controls.with_the_page_in_common
#print axioms Controls.taken_for_zeros
#print axioms Controls.cleared_late

end SharedBlocks
