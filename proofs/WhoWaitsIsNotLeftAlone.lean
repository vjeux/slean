/-!
# Whoever waits for his own work is never left alone with it (spec 010 FR116)

Slean's own code hands out work, does it itself as well, and waits until all of it is over (`desks::each`, `both`, `steps`). He may hold a lock meanwhile,
and others may want that lock: whoever helps him goes to something else between two items, and may wait there for that lock, for as long as he has it. So this
has to hold: **as long as he sleeps and nobody has told him to wake up, somebody is at his work who needs nothing of him.**

* `somebody_is_at_it`: that, in every state that can be reached, for any number of items, whatever each of them waits for, and for any number of helpers.
* `who_is_at_it_goes_on`: whoever is at it has a next step of his own, whatever the others do.
* `the_maker_goes_on`: the maker has one, too, unless he sleeps and nobody has told him.
* `Controls`: without any one of the four rules there's a run at whose end he sleeps, his work isn't over, nobody has told him, and nobody is at it who
  needs nothing of him. All four were missing in the code for some hours.

## The four rules

1. A thread of the desks lets go of what it has from another run *before* it takes any of his items (`letsGoFirst`). That can run a program's code.
2. Whoever leaves items that he has taken puts them into the queue, and *then* tells who waits for them (`tells`).
3. Whoever is about to wait says so, and *then* looks once more what lies there (`looksOnceMore`).
4. The maker may do what lies there himself, on whatever stack he has (`doesItHimself`): he has done the first items there as well.

## What a step is

One thing that a thread does in one go: under a lock, or by one change of an atomic word. The locks here (the desks', the queue's, the list's, and the one of
the job's end) are held for that alone, and nobody waits for anything else meanwhile. An item itself takes as long as it takes; its code takes no lock that the
maker holds: that's what is asked of whoever hands in work.

2 and 3 go by one lock, the one of the job's end (`Job::ends`): the maker says there that he waits, and whoever tells him looks there. Whichever of the two has
it later sees what the other one did before. So no fence is needed there.

| here | in the code | as read |
|---|---|---|
| `Begins`: the maker lays his work onto his desk, or into the list | `engines/slean-base/src/desks.rs` `all_of` | `581ba3f9` |
| `Step.takes`, once he has let go of what he has from another run | `engines/slean-base/src/desks.rs` `sits` | `7682af9d` |
| the same: what he looks for | `engines/slean-base/src/desks.rs` `next` | `87cb27b8` |
| the same: from a desk | `engines/slean-base/src/desks.rs` `looks_at_the_desks` | `5281d97a` |
| the same: from the queue | `engines/slean-base/src/desks.rs` `from_the_queue` | `34171a3e` |
| the same: whose it is | `engines/slean-base/src/desks.rs` `is_another_s` | `a4b310c5` |
| `Step.takes`, by one who is at the job already | `engines/slean-base/src/desks.rs` `Items::next_of_others` | `3699c808` |
| `Works.begins` | `engines/slean-base/src/desks.rs` `Items::next` | `99ef5885` |
| the same: of a piece, or of the list | `engines/slean-base/src/desks.rs` `Piece::next` | `33b7f18e` |
| `Works.oneLess`, `Works.frees`, `Works.ends` | `engines/slean-base/src/desks.rs` `steps` | `e775032f` |
| `Works.lists` | `engines/slean-base/src/desks.rs` `Ready::come` | `a2fc8cd5` |
| `Step.leaves`, `Step.tells`, `Step.seesNone` | `engines/slean-base/src/desks.rs` `Items::leaves` | `ccf58de9` |
| `State.told` | `engines/slean-base/src/desks.rs` `Job::wakes_who_waits` | `3f03c77f` |
| `Step.counts`, `Step.countsTheLast` | `engines/slean-base/src/desks.rs` `Job::done` | `fcde9271` |
| `Step.saysThatItsOver` | `engines/slean-base/src/desks.rs` `Job::is_over_now` | `de68c3ac` |
| `MakerStep.counts`, `MakerStep.countsTheLast` | `engines/slean-base/src/desks.rs` `work` | `5b3ab723` |
| `MakerStep.takes`, `.waits`, `.seesNone`, `.wakes`, `.knows` | `engines/slean-base/src/desks.rs` `wait_for` | `db04ed12` |
| `MakerStep.waits`: he is among those who are told | `engines/slean-base/src/desks.rs` `Job::notes_who_waits` | `7572b580` |
| `Rules.doesItHimself` | `engines/slean-base/src/desks.rs` `Pass::for_one_who_waits` | `8735b464` |

Not here: a job of `later`, which one thread does as a whole, and whose maker waits for it without a lock; what an item does; and that a thread really has nothing of another run any more
once it has let go. For the last one `sits` asks in builds with debug assertions, and there are tests: slean-base's `what_a_thread_keeps_goes_before_anybody_waits_for_it` and
`a_place_that_comes_back_is_no_way_round_that`, and `kept-of-another-session` in slean-rt-core's tests/desks_apart.rs.
-/

namespace WhoWaitsIsNotLeftAlone

/-- Who has an item: the maker (`none`), or one who helps. -/
abbrev Who := Option Nat

/-- Where an item is. -/
inductive At where
  /-- It waits for others to be done (`steps`). -/
  | later
  /-- In the queue: somebody has left it. -/
  | queue
  /-- In the list of the steps that can begin. (A job has things in the one or in the other: `each` and `both` in the queue, `steps` in its list.) -/
  | listed
  /-- He has it, and hasn't begun it. It lies on his desk, where others may cut from it, or will in a moment. -/
  | taken (w : Who)
  | begun (w : Who)
  /-- What he did last was the last thing that it waited for. He puts it into the list next. -/
  | freed (w : Who)
  /-- It's done, and he hasn't counted it yet: he counts all that he did at once. -/
  | done (w : Who)
  | over
deriving DecidableEq

/-- What one who helps is at. -/
inductive Helper where
  /-- At something else, or he sleeps. He may wait for what the maker holds, for as long as he holds it. -/
  | away
  /-- (Only without rule 1.) He has taken some, and lets go of what he has from another run now. There he may wait for what the maker holds as well. -/
  | letsGo
  /-- At the maker's items. He needs nothing of him. -/
  | here
  /-- He has put what he had left into the queue, and hasn't told the maker yet. -/
  | left
  /-- He has told him, or had nothing to tell of; he counts what he did next. -/
  | out
  /-- He has counted the last ones, and hasn't said yet that it's over. -/
  | last
deriving DecidableEq

/-- What the maker is at. -/
inductive Maker where
  /-- At items, or he looks for some that he may do. -/
  | works
  /-- He has found nothing and said that he waits, and looks once more what lies there. -/
  | looks
  /-- He has seen nothing: he sleeps now, or will in a moment. If he was told meanwhile, he wakes up at once. -/
  | sleeps
  /-- He knows that all is over. -/
  | back
deriving DecidableEq

structure Rules where
  letsGoFirst : Bool := true
  tells : Bool := true
  looksOnceMore : Bool := true
  doesItHimself : Bool := true

@[ext] structure State where
  item : Nat → At
  /-- Whether `k` still waits for `i`. -/
  waits : Nat → Nat → Bool
  helper : Nat → Helper := fun _ => .away
  maker : Maker := .works
  /-- He is among those who wait for the end. -/
  isNoted : Bool := false
  /-- Somebody has told him, and he hasn't slept since. -/
  isTold : Bool := false
  /-- The job's end was said. -/
  isOver : Bool := false

namespace State

def allOver (s : State) : Prop := ∀ i, s.item i = .over

/-- `w` is at the job's items. -/
def isAt (s : State) : Who → Prop
  | none => s.maker = .works
  | some h => s.helper h = .here

/-- `h` is at `p` now. -/
def to (s : State) (h : Nat) (p : Helper) : State := { s with helper := fun k => if k = h then p else s.helper k }

/-- Whoever waits is told. -/
def told (s : State) : State := { s with isTold := s.isTold || s.isNoted, isNoted := false }

/-- All that's at `a` is at `b` now. -/
def moves (s : State) (a b : At) : State := { s with item := fun k => if s.item k = a then b else s.item k }

/-- `w` has all of `which` now. -/
def gives (s : State) (which : Nat → Bool) (w : Who) : State := { s with item := fun i => if which i then .taken w else s.item i }

end State

/-- What whoever is at the items does with them, the maker or a helper. -/
inductive Works (w : Who) : State → State → Prop where
  | begins {s} (i : Nat) (hw : s.isAt w) (hi : s.item i = .taken w) : Works w s { s with item := fun k => if k = i then .begun w else s.item k }
  /-- `i` is done, and `k` doesn't wait for it any more, but for others, -/
  | oneLess {s} (i k : Nat) (hw : s.isAt w) (hi : s.item i = .begun w) (hk : s.waits k i = true) (others : ∃ j, j ≠ i ∧ s.waits k j = true) :
      Works w s { s with waits := fun a b => if a = k ∧ b = i then false else s.waits a b }
  /-- or for nothing. -/
  | frees {s} (i k : Nat) (hw : s.isAt w) (hi : s.item i = .begun w) (hk : s.waits k i = true) (others : ∀ j, j ≠ i → s.waits k j = false) :
      Works w s { s with waits := fun a b => if a = k ∧ b = i then false else s.waits a b, item := fun a => if a = k then .freed w else s.item a }
  | lists {s} (hw : s.isAt w) : Works w s (s.moves (.freed w) .listed)
  | ends {s} (i : Nat) (hw : s.isAt w) (hi : s.item i = .begun w) (all : ∀ k, s.waits k i = false) :
      Works w s { s with item := fun k => if k = i then .done w else s.item k }

/-- He has nothing left that he'd have to do or to hand on. -/
def State.hasDone (s : State) (w : Who) : Prop := ∀ i, s.item i ≠ .begun w ∧ s.item i ≠ .taken w ∧ s.item i ≠ .freed w

/-- The steps of `h`, who helps. -/
inductive Step (r : Rules) (h : Nat) : State → State → Prop where
  /-- He takes some: from the queue, from the list, or from what lies on somebody's desk. -/
  | takes {s} (which : Nat → Bool) (hh : s.helper h = .away ∨ s.helper h = .here) (any : ∃ i, which i = true)
      (can : ∀ i, which i = true → s.item i = .queue ∨ s.item i = .listed ∨ ∃ w, s.item i = .taken w) :
      Step r h s ((s.gives which (some h)).to h (if s.helper h = .away ∧ r.letsGoFirst = false then .letsGo else .here))
  | hasLetGo {s} (hh : s.helper h = .letsGo) : Step r h s (s.to h .here)
  | works {s s'} (hw : Works (some h) s s') : Step r h s s'
  /-- Something else is more urgent, or one too many is at work: what he hasn't begun is for whoever is free next. -/
  | leaves {s} (hh : s.helper h = .here) (hb : ∀ i, s.item i ≠ .begun (some h) ∧ s.item i ≠ .freed (some h)) :
      Step r h s ((s.moves (.taken (some h)) .queue).to h .left)
  | tells {s} (hh : s.helper h = .left) : Step r h s ((if r.tells then s.told else s).to h .out)
  /-- He has none left, and there's none in the list. (There may be some in the queue: whoever left them there tells of them.) -/
  | seesNone {s} (hh : s.helper h = .here) (hn : s.hasDone (some h)) (hl : ∀ i, s.item i ≠ .listed) : Step r h s (s.to h .out)
  /-- He counts what he did: there are others, or he did none (somebody was faster), -/
  | counts {s} (hh : s.helper h = .out) (others : (∃ i, s.item i ≠ .over ∧ s.item i ≠ .done (some h)) ∨ ∀ i, s.item i ≠ .done (some h)) :
      Step r h s ((s.moves (.done (some h)) .over).to h .away)
  /-- or these were the last ones. -/
  | countsTheLast {s} (hh : s.helper h = .out) (all : ∀ i, s.item i = .over ∨ s.item i = .done (some h)) (any : ∃ i, s.item i = .done (some h)) :
      Step r h s ((s.moves (.done (some h)) .over).to h .last)
  | saysThatItsOver {s} (hh : s.helper h = .last) : Step r h s (({ s.told with isOver := true } : State).to h .away)

/-- The maker's. -/
inductive MakerStep (r : Rules) : State → State → Prop where
  /-- He takes some that others have left, or have on their desks, or that can begin. -/
  | takes {s} (which : Nat → Bool) (hm : s.maker = .works ∨ s.maker = .looks)
      (can : ∀ i, which i = true → (∃ h, s.item i = .taken (some h)) ∨ ((s.item i = .queue ∨ s.item i = .listed) ∧ r.doesItHimself = true)) :
      MakerStep r s { s.gives which none with maker := .works }
  | works {s s'} (hw : Works none s s') : MakerStep r s s'
  /-- He counts what he did: there are others, -/
  | counts {s} (hm : s.maker = .works) (hn : s.hasDone none) (others : ∃ i, s.item i ≠ .over ∧ s.item i ≠ .done none) :
      MakerStep r s (s.moves (.done none) .over)
  /-- or these were the last ones, and he says that it's over. -/
  | countsTheLast {s} (hm : s.maker = .works) (all : ∀ i, s.item i = .over ∨ s.item i = .done none) (any : ∃ i, s.item i = .done none) :
      MakerStep r s { s.moves (.done none) .over with isOver := true }
  /-- He finds none (there may be some by now, which he hasn't seen), and says that he waits. -/
  | waits {s} (hm : s.maker = .works) (hn : s.hasDone none) (hd : ∀ i, s.item i ≠ .done none) (ho : s.isOver = false) :
      MakerStep r s { s with isNoted := true, maker := if r.looksOnceMore then .looks else .sleeps }
  | seesNone {s} (hm : s.maker = .looks) (hq : r.doesItHimself = true → ∀ i, s.item i ≠ .queue ∧ s.item i ≠ .listed) :
      MakerStep r s { s with maker := .sleeps }
  | wakes {s} (hm : s.maker = .sleeps) (ht : s.isTold = true) : MakerStep r s { s with maker := .works, isTold := false }
  | knows {s} (hm : s.maker = .works) (ho : s.isOver = true ∨ s.allOver) : MakerStep r s { s with maker := .back }

/-- Where the work begins: one item at least. Those that wait for nothing are on the maker's desk, or in the list; each of the others waits for earlier ones. -/
structure Begins (s : State) : Prop where
  rest : s = { item := s.item, waits := s.waits }
  item : ∀ i, s.item i = .later ∨ s.item i = .listed ∨ s.item i = .taken none ∨ s.item i = .over
  any : ∃ i, s.item i ≠ .over
  waits : ∀ k i, s.waits k i = true → i < k ∧ s.item k = .later ∧ s.item i ≠ .over
  later : ∀ k, s.item k = .later → ∃ i, s.waits k i = true

inductive Reachable (r : Rules) : State → Prop where
  | begins {s} : Begins s → Reachable r s
  | step {s s'} (h : Nat) : Reachable r s → Step r h s s' → Reachable r s'
  | makers {s s'} : Reachable r s → MakerStep r s s' → Reachable r s'

/-- What always holds with the four rules. -/
structure Inv (s : State) : Prop where
  /-- Who has some that aren't counted is at them. -/
  taken : ∀ i w, s.item i = .taken w ∨ s.item i = .begun w ∨ s.item i = .freed w → s.isAt w
  done : ∀ i h, s.item i = .done (some h) → s.helper h = .here ∨ s.helper h = .left ∨ s.helper h = .out
  doneByHim : ∀ i, s.item i = .done none → s.maker = .works
  noLetsGo : ∀ h, s.helper h ≠ .letsGo
  /-- What waits for something waits for an earlier one that isn't done. -/
  waits : ∀ k i, s.waits k i = true → i < k ∧ s.item k = .later ∧ s.item i ≠ .over ∧ ∀ w, s.item i ≠ .done w
  later : ∀ k, s.item k = .later → ∃ i, s.waits k i = true
  /-- Whoever waits is told, or among those who are told next. -/
  noted : s.maker = .looks ∨ s.maker = .sleeps → s.isTold = true ∨ s.isNoted = true
  /-- What lies in the queue while he sleeps was left by somebody who tells him next, -/
  left : s.maker = .sleeps → s.isTold = false → ∀ i, s.item i = .queue → ∃ h, s.helper h = .left
  /-- and as long as there's something in the list, somebody is at it who looks there once more, or tells him. -/
  listed : s.maker = .sleeps → s.isTold = false → ∀ i, s.item i = .listed → ∃ h, s.helper h = .here ∨ s.helper h = .left
  last : ∀ h, s.helper h = .last → s.allOver
  over : s.isOver = true → s.allOver
  said : s.allOver → s.isOver = true ∨ ∃ h, s.helper h = .last
  toldOfTheEnd : s.isOver = true → (s.maker = .looks ∨ s.maker = .sleeps) → s.isTold = true

theorem inv_begins {s : State} (b : Begins s) : Inv s := by
  obtain ⟨rest, item, any, waits, later⟩ := b
  rw [rest]
  constructor <;> simp only [State.isAt, State.allOver] <;> grind

theorem inv_works {w : Who} {s s' : State} (I : Inv s) (st : Works w s s') : Inv s' := by
  obtain ⟨taken, done, doneByHim, noLetsGo, waits, later, noted, left, listed, last, over, said, toldOfTheEnd⟩ := I
  cases w <;> cases st <;> constructor <;> simp only [State.isAt, State.moves, State.allOver] at * <;> grind

theorem inv_step {h : Nat} {s s' : State} (I : Inv s) (st : Step {} h s s') : Inv s' := by
  cases st with
  | works hw => exact inv_works I hw
  | _ =>
    obtain ⟨taken, done, doneByHim, noLetsGo, waits, later, noted, left, listed, last, over, said, toldOfTheEnd⟩ := I
    constructor <;> simp only [State.isAt, State.to, State.told, State.gives, State.moves, State.hasDone, State.allOver] at * <;> grind

theorem inv_makers {s s' : State} (I : Inv s) (st : MakerStep {} s s') : Inv s' := by
  cases st with
  | works hw => exact inv_works I hw
  | _ =>
    obtain ⟨taken, done, doneByHim, noLetsGo, waits, later, noted, left, listed, last, over, said, toldOfTheEnd⟩ := I
    constructor <;> simp only [State.isAt, State.gives, State.moves, State.hasDone, State.allOver] at * <;> grind

theorem inv {s : State} (r : Reachable {} s) : Inv s := by
  induction r with
  | begins b => exact inv_begins b
  | step h _ st ih => exact inv_step ih st
  | makers _ st ih => exact inv_makers ih st

/-- Of what isn't over there's always one that waits for nothing. -/
theorem one_waits_for_nothing {s : State} (I : Inv s) (hn : ¬ s.allOver) : ∃ i, s.item i ≠ .over ∧ s.item i ≠ .later := by
  obtain ⟨i, hi⟩ := Classical.not_forall.mp hn
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : s.item i = .later
    · obtain ⟨j, hj⟩ := I.later i e
      have := I.waits i j hj
      exact ih j this.1 this.2.2.1
    · exact ⟨i, hi, e⟩

/-- **As long as the maker sleeps and nobody has told him to wake up, somebody is at his work who needs nothing of him.** -/
theorem somebody_is_at_it {s : State} (r : Reachable {} s) (hm : s.maker = .sleeps) (ht : s.isTold = false) :
    ∃ h, s.helper h = .here ∨ s.helper h = .left ∨ s.helper h = .out ∨ s.helper h = .last := by
  have I := inv r
  by_cases ho : s.allOver
  · rcases I.said ho with h | ⟨h, hh⟩
    · have := I.toldOfTheEnd h (.inr hm); simp_all
    · exact ⟨h, .inr (.inr (.inr hh))⟩
  · obtain ⟨i, hi, hl⟩ := one_waits_for_nothing I ho
    have hw : ∀ w, s.isAt w → ∃ h, s.helper h = .here := fun w hw => by
      cases w with
      | none => simp [State.isAt, hm] at hw
      | some h => exact ⟨h, hw⟩
    cases e : s.item i with
    | later => exact absurd e hl
    | over => exact absurd e hi
    | queue => obtain ⟨h, hh⟩ := I.left hm ht i e; exact ⟨h, .inr (.inl hh)⟩
    | listed => obtain ⟨h, hh | hh⟩ := I.listed hm ht i e
                · exact ⟨h, .inl hh⟩
                · exact ⟨h, .inr (.inl hh)⟩
    | taken w => obtain ⟨h, hh⟩ := hw w (I.taken i w (.inl e)); exact ⟨h, .inl hh⟩
    | begun w => obtain ⟨h, hh⟩ := hw w (I.taken i w (.inr (.inl e))); exact ⟨h, .inl hh⟩
    | freed w => obtain ⟨h, hh⟩ := hw w (I.taken i w (.inr (.inr e))); exact ⟨h, .inl hh⟩
    | done w =>
      cases w with
      | none => simp [I.doneByHim i e] at hm
      | some h => rcases I.done i h e with hh | hh | hh
                  · exact ⟨h, .inl hh⟩
                  · exact ⟨h, .inr (.inl hh)⟩
                  · exact ⟨h, .inr (.inr (.inl hh))⟩

/-- Whoever is at items that he has begun can go on with them. -/
theorem who_has_begun_goes_on {w : Who} {s : State} (hw : s.isAt w) {i : Nat} (hi : s.item i = .begun w) : ∃ s', Works w s s' := by
  by_cases hk : ∃ k, s.waits k i = true
  · obtain ⟨k, hk⟩ := hk
    by_cases others : ∃ j, j ≠ i ∧ s.waits k j = true
    · exact ⟨_, .oneLess i k hw hi hk others⟩
    · refine ⟨_, .frees i k hw hi hk fun j hj => ?_⟩
      cases e : s.waits k j with
      | false => rfl
      | true => exact absurd ⟨j, hj, e⟩ others
  · refine ⟨_, .ends i hw hi fun k => ?_⟩
    cases e : s.waits k i with
    | false => rfl
    | true => exact absurd ⟨k, e⟩ hk

/-- Whoever is at it has a next step of his own. (Where he's in the middle of an item, that's its end.) -/
theorem who_is_at_it_goes_on {s : State} {h : Nat}
    (hh : s.helper h = .here ∨ s.helper h = .left ∨ s.helper h = .out ∨ s.helper h = .last) : ∃ s', Step {} h s s' := by
  rcases hh with hh | hh | hh | hh
  · by_cases hb : ∃ i, s.item i = .begun (some h)
    · obtain ⟨i, hi⟩ := hb
      obtain ⟨s', hw⟩ := who_has_begun_goes_on (w := some h) hh hi
      exact ⟨s', .works hw⟩
    · by_cases hf : ∃ i, s.item i = .freed (some h)
      · exact ⟨_, .works (.lists hh)⟩
      · exact ⟨_, .leaves hh fun i => ⟨fun e => hb ⟨i, e⟩, fun e => hf ⟨i, e⟩⟩⟩
  · exact ⟨_, .tells hh⟩
  · by_cases any : ∃ i, s.item i = .done (some h)
    · by_cases others : ∃ i, s.item i ≠ .over ∧ s.item i ≠ .done (some h)
      · exact ⟨_, .counts hh (.inl others)⟩
      · refine ⟨_, .countsTheLast hh (fun i => ?_) any⟩
        by_cases e : s.item i = .over
        · exact .inl e
        · exact .inr (Classical.byContradiction fun e' => others ⟨i, e, e'⟩)
    · exact ⟨_, .counts hh (.inr fun i e => any ⟨i, e⟩)⟩
  · exact ⟨_, .saysThatItsOver hh⟩

/-- The maker has one, unless he's back, or sleeps and nobody has told him. -/
theorem the_maker_goes_on {s : State} (hb : s.maker ≠ .back) (hs : s.maker = .sleeps → s.isTold = true) : ∃ s', MakerStep {} s s' := by
  cases hm : s.maker with
  | back => exact absurd hm hb
  | sleeps => exact ⟨_, .wakes hm (hs hm)⟩
  | looks =>
    by_cases hq : ∃ i, s.item i = .queue ∨ s.item i = .listed
    · obtain ⟨i, hi⟩ := hq
      exact ⟨_, .takes (fun k => k == i) (.inr hm) fun k hk => by have := eq_of_beq hk; subst this; exact .inr ⟨hi, rfl⟩⟩
    · exact ⟨_, .seesNone hm fun _ i => ⟨fun e => hq ⟨i, .inl e⟩, fun e => hq ⟨i, .inr e⟩⟩⟩
  | works =>
    by_cases ho : s.isOver = true
    · exact ⟨_, .knows hm (.inl ho)⟩
    by_cases hb : ∃ i, s.item i = .begun none
    · obtain ⟨i, hi⟩ := hb
      obtain ⟨s', hw⟩ := who_has_begun_goes_on (w := none) hm hi
      exact ⟨s', .works hw⟩
    by_cases hf : ∃ i, s.item i = .freed none
    · exact ⟨_, .works (.lists hm)⟩
    by_cases ht : ∃ i, s.item i = .taken none
    · obtain ⟨i, hi⟩ := ht
      exact ⟨_, .works (.begins i hm hi)⟩
    have hn : s.hasDone none := fun i => ⟨fun e => hb ⟨i, e⟩, fun e => ht ⟨i, e⟩, fun e => hf ⟨i, e⟩⟩
    by_cases any : ∃ i, s.item i = .done none
    · by_cases others : ∃ i, s.item i ≠ .over ∧ s.item i ≠ .done none
      · exact ⟨_, .counts hm hn others⟩
      · refine ⟨_, .countsTheLast hm (fun i => ?_) any⟩
        by_cases e : s.item i = .over
        · exact .inl e
        · exact .inr (Classical.byContradiction fun e' => others ⟨i, e, e'⟩)
    · exact ⟨_, .waits hm hn (fun i e => any ⟨i, e⟩) (by simpa using ho)⟩

namespace Controls

/-- He sleeps, his work isn't over, nobody has told him, and whoever isn't at something else has yet to let go of something. -/
def Fails (s : State) : Prop :=
  s.maker = .sleeps ∧ s.isTold = false ∧ s.isOver = false ∧ ¬ s.allOver ∧ ∀ h, s.helper h = .away ∨ s.helper h = .letsGo

/-- Three items (all others are none), 1 who helps, and the maker; nobody waits for anything but the end. -/
def three (a b c : At) (one : Helper) (maker : Maker) (isNoted isTold : Bool) : State where
  item | 0 => a | 1 => b | 2 => c | _ + 3 => .over
  waits _ _ := false
  helper k := if k = 1 then one else .away
  maker := maker
  isNoted := isNoted
  isTold := isTold

/-- What a step asks for, or what it leads to, looked at item by item. -/
macro "seen" : tactic => `(tactic| first
  | rfl
  | (intro i; rcases i with _ | _ | _ | i <;> simp [three, State.hasDone, State.allOver])
  | (apply State.ext <;> first
      | rfl
      | (funext i; rcases i with _ | _ | _ | i <;> simp [three, State.to, State.told, State.gives, State.moves])))

theorem begins {r : Rules} : Reachable r (three (.taken none) (.taken none) (.taken none) .away .works false false) := by
  refine .begins ⟨?_, by seen, ⟨0, by simp [three]⟩, ?_, ?_⟩
  · apply State.ext <;> try rfl
    funext k; simp [three]
  · simp [three]
  · seen

section
variable {r : Rules} {s t s' : State}

/-- 1 does something. -/
theorem one (h : Reachable r s) (st : Step r 1 s s') (e : s' = t := by seen) : Reachable r t := e ▸ .step 1 h st

/-- The maker does something. -/
theorem makes (h : Reachable r s) (st : MakerStep r s s') (e : s' = t := by seen) : Reachable r t := e ▸ .makers h st
end

/-- What the first three have in common: 1 takes two of the three, and the maker does the first one and counts it. -/
theorem the_maker_does_his {r : Rules} (hr : r.letsGoFirst = true) :
    Reachable r (three .over (.taken (some 1)) (.taken (some 1)) .here .works false false) := by
  have h := one (t := three (.taken none) (.taken (some 1)) (.taken (some 1)) .here .works false false) (begins (r := r))
    (.takes (fun i => i == 1 || i == 2) (.inl rfl) ⟨1, rfl⟩ (by seen)) (by simp only [hr]; seen)
  have h := makes (t := three (.begun none) (.taken (some 1)) (.taken (some 1)) .here .works false false) h (.works (.begins 0 rfl rfl))
  have h := makes (t := three (.done none) (.taken (some 1)) (.taken (some 1)) .here .works false false) h (.works (.ends 0 rfl rfl fun _ => rfl))
  exact makes h (.counts rfl (by seen) ⟨1, by simp [three]⟩)

/-- 1 takes two items, and lets go of what he has from another run only then: he waits for what the maker holds, and the maker for him. -/
theorem who_takes_some_and_lets_go_after_that : ∃ s, Reachable { letsGoFirst := false } s ∧ Fails s := by
  have h := one (t := three (.taken none) (.taken (some 1)) (.taken (some 1)) .letsGo .works false false) (begins (r := { letsGoFirst := false }))
    (.takes (fun i => i == 1 || i == 2) (.inl rfl) ⟨1, rfl⟩ (by seen))
  have h := makes (t := three (.begun none) (.taken (some 1)) (.taken (some 1)) .letsGo .works false false) h (.works (.begins 0 rfl rfl))
  have h := makes (t := three (.done none) (.taken (some 1)) (.taken (some 1)) .letsGo .works false false) h (.works (.ends 0 rfl rfl fun _ => rfl))
  have h := makes (t := three .over (.taken (some 1)) (.taken (some 1)) .letsGo .works false false) h (.counts rfl (by seen) ⟨1, by simp [three]⟩)
  have h := makes (t := three .over (.taken (some 1)) (.taken (some 1)) .letsGo .looks true false) h (.waits rfl (by seen) (by seen) rfl)
  have h := makes (t := three .over (.taken (some 1)) (.taken (some 1)) .letsGo .sleeps true false) h (.seesNone rfl fun _ => by seen)
  exact ⟨_, h, rfl, rfl, rfl, fun a => by simpa [three] using a 1, fun k => by by_cases e : k = 1 <;> simp [three, e]⟩

/-- The maker sleeps. 1 does one of his two items and leaves the other one, and nobody tells the maker. -/
theorem who_leaves_some_and_says_nothing : ∃ s, Reachable { tells := false } s ∧ Fails s := by
  have h := the_maker_does_his (r := { tells := false }) rfl
  have h := makes (t := three .over (.taken (some 1)) (.taken (some 1)) .here .looks true false) h (.waits rfl (by seen) (by seen) rfl)
  have h := makes (t := three .over (.taken (some 1)) (.taken (some 1)) .here .sleeps true false) h (.seesNone rfl fun _ => by seen)
  have h := one (t := three .over (.begun (some 1)) (.taken (some 1)) .here .sleeps true false) h (.works (.begins 1 rfl rfl))
  have h := one (t := three .over (.done (some 1)) (.taken (some 1)) .here .sleeps true false) h (.works (.ends 1 rfl rfl fun _ => rfl))
  have h := one (t := three .over (.done (some 1)) .queue .left .sleeps true false) h (.leaves rfl (by seen))
  have h := one (t := three .over (.done (some 1)) .queue .out .sleeps true false) h (.tells rfl)
  have h := one (t := three .over .over .queue .away .sleeps true false) h (.counts rfl (.inl ⟨2, by simp [three]⟩))
  exact ⟨_, h, rfl, rfl, rfl, fun a => by simpa [three] using a 2, fun k => by by_cases e : k = 1 <;> simp [three, e]⟩

/-- The maker finds nothing. Before he says that he waits, 1 leaves an item, and there's nobody to tell. -/
theorem who_says_that_he_waits_and_looks_no_more : ∃ s, Reachable { looksOnceMore := false } s ∧ Fails s := by
  have h := the_maker_does_his (r := { looksOnceMore := false }) rfl
  have h := one (t := three .over (.begun (some 1)) (.taken (some 1)) .here .works false false) h (.works (.begins 1 rfl rfl))
  have h := one (t := three .over (.done (some 1)) (.taken (some 1)) .here .works false false) h (.works (.ends 1 rfl rfl fun _ => rfl))
  have h := one (t := three .over (.done (some 1)) .queue .left .works false false) h (.leaves rfl (by seen))
  have h := one (t := three .over (.done (some 1)) .queue .out .works false false) h (.tells rfl)
  have h := one (t := three .over .over .queue .away .works false false) h (.counts rfl (.inl ⟨2, by simp [three]⟩))
  have h := makes (t := three .over .over .queue .away .sleeps true false) h (.waits rfl (by seen) (by seen) rfl)
  exact ⟨_, h, rfl, rfl, rfl, fun a => by simpa [three] using a 2, fun k => by by_cases e : k = 1 <;> simp [three, e]⟩

/-- The maker is told, but he may not do what lies there: by what's asked of others, he has too little stack for it. -/
theorem who_is_told_and_may_not_do_it : ∃ s, Reachable { doesItHimself := false } s ∧ Fails s := by
  have h := the_maker_does_his (r := { doesItHimself := false }) rfl
  have h := makes (t := three .over (.taken (some 1)) (.taken (some 1)) .here .looks true false) h (.waits rfl (by seen) (by seen) rfl)
  have h := makes (t := three .over (.taken (some 1)) (.taken (some 1)) .here .sleeps true false) h (.seesNone rfl (by simp))
  have h := one (t := three .over (.begun (some 1)) (.taken (some 1)) .here .sleeps true false) h (.works (.begins 1 rfl rfl))
  have h := one (t := three .over (.done (some 1)) (.taken (some 1)) .here .sleeps true false) h (.works (.ends 1 rfl rfl fun _ => rfl))
  have h := one (t := three .over (.done (some 1)) .queue .left .sleeps true false) h (.leaves rfl (by seen))
  have h := one (t := three .over (.done (some 1)) .queue .out .sleeps false true) h (.tells rfl)
  have h := one (t := three .over .over .queue .away .sleeps false true) h (.counts rfl (.inl ⟨2, by simp [three]⟩))
  have h := makes (t := three .over .over .queue .away .works false false) h (.wakes rfl rfl)
  have h := makes (t := three .over .over .queue .away .looks true false) h (.waits rfl (by seen) (by seen) rfl)
  have h := makes (t := three .over .over .queue .away .sleeps true false) h (.seesNone rfl (by simp))
  exact ⟨_, h, rfl, rfl, rfl, fun a => by simpa [three] using a 2, fun k => by by_cases e : k = 1 <;> simp [three, e]⟩

end Controls

#print axioms who_is_at_it_goes_on
#print axioms the_maker_goes_on
#print axioms Controls.who_takes_some_and_lets_go_after_that
#print axioms Controls.who_leaves_some_and_says_nothing
#print axioms Controls.who_says_that_he_waits_and_looks_no_more
#print axioms Controls.who_is_told_and_may_not_do_it
#print axioms somebody_is_at_it

end WhoWaitsIsNotLeftAlone
