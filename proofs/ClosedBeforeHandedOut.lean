/-!
# What's handed out of a file can't be written any more (spec 003 FR33)

Threads build the rows of a file together: each takes what others have made of it already from the tables that they share. What a thread has made can be written until it closes that. So whoever hands
something out of these tables, a constant by its name or an import's modules, waits first: until all who were making something of the file at that moment have closed what they made.

Who makes something is on a list, by a number that nobody had before. He's on it before he makes anything, and goes from it once he has closed all of it. Whoever hands something out reads the last
number that was given, and waits until no number up to that one is on the list.

What has to hold: **from then on nobody can write into anything that was there as he began to wait** (`closed`), **nor into anything that it's made of** (`closed_below`), whoever made it, and whatever
others make meanwhile. He waits for none who has come to the list since. (`Controls.without_the_wait`: a thread that has closed all of its own and doesn't wait can hand out something with a part that
can be written.)

Who's asked for one thing by itself, once an import is done, is on no list: he puts what he makes where nobody can write from the start on (`Step.put`), and there's nothing to close
(`never_open`). He waits all the same before he hands it out: what it's made of may be another thread's.

A thread may be on the lists of several files, and two files may have one list: then what's said here of one file is said of both together.

| here | in the code | as read |
|---|---|---|
| `Step.enter` | `engines/slean-rt-core/src/making.rs` `Makers::enter` | `01b3a8cf` |
| `Step.leave` | `engines/slean-rt-core/src/making.rs` `Makers::leave` | `be5cb98d` |
| the same: once all is closed | `engines/slean-rt-core/src/making.rs` `is_done` | `c1f26797` |
| `Step.make`: only by who's on the list | `engines/slean-rt-core/src/making.rs` `begins` | `6743447c` |
| `Waited` | `engines/slean-rt-core/src/making.rs` `Makers::are_done` | `3306f874` |
| the same: he has closed his own by then | `engines/slean-rt-core/src/making.rs` `closed_of` | `528d3aed` |
| the same, for several files | `engines/slean-rt-core/src/making.rs` `closed_of_each` | `57365252` |
| `Step.close`, before `Step.leave` | `engines/slean-rt-core/src/alloc.rs` `close` | `fcc999dd` |
| `Step.put`: at its address nobody can write, before anybody knows that | `engines/slean-rt-core/src/for_good.rs` `put` | `a8ede1a0` |
| the same: whoever stores a row's object has put it there, or is on the list | `engines/lean-obj/src/obj.rs` `Obj::kept` | `64d6e8a7` |
| the same: who asks once an import is done isn't on the list | `ports/slean-lean/src/env/pack_read.rs` `PackMat::with` | `4fd615bc` |

What's taken for granted: each of the steps is one step for all threads (the list's lock, and the order that all of these atomic operations have, `SeqCst`): `first` is written with the list, and `last`
after both, so whoever sees a number sees that it's on the list. What a file's objects refer to is the same file's. And a thread that waits is on no list, by an assertion in the code, and one that's on
a list waits for nobody who waits here: that everyone who waits comes to the end of that isn't proved here.
-/

namespace ClosedBeforeHandedOut

variable {Obj : Type} [DecidableEq Obj]

/-- What there is of one file. -/
structure World (Obj : Type) where
  /-- The last number that somebody got, and those on the list. -/
  last : Nat
  list : List Nat
  /-- By whom each object was made, once it's there. -/
  maker : Obj → Option Nat
  /-- Whether somebody can write into it. -/
  isOpen : Obj → Prop
  /-- What it refers to. -/
  parts : Obj → List Obj

/-- What a thread does. -/
inductive Step : World Obj → World Obj → Prop where
  | enter (w : World Obj) : Step w { w with last := w.last + 1, list := w.list ++ [w.last + 1] }
  /-- It makes `o` of what's there. -/
  | make (w : World Obj) (n : Nat) (o : Obj) (of : List Obj) (on : n ∈ w.list) (new : w.maker o = none) (there : ∀ p ∈ of, w.maker p ≠ none) :
      Step w { w with maker := fun x => if x = o then some n else w.maker x, isOpen := fun x => x = o ∨ w.isOpen x, parts := fun x => if x = o then of else w.parts x }
  /-- It closes something of its own. -/
  | close (w : World Obj) (n : Nat) (these : Obj → Prop) (own : ∀ x, these x → w.maker x = some n) :
      Step w { w with isOpen := fun x => w.isOpen x ∧ ¬these x }
  /-- It puts `o`, made of what's there, where nobody can write. It's on no list for that, and 0 is nobody's number there. -/
  | put (w : World Obj) (o : Obj) (of : List Obj) (new : w.maker o = none) (there : ∀ p ∈ of, w.maker p ≠ none) :
      Step w { w with maker := fun x => if x = o then some 0 else w.maker x, parts := fun x => if x = o then of else w.parts x }
  /-- It goes from the list, with nothing left that can be written. -/
  | leave (w : World Obj) (n : Nat) (done : ∀ x, w.maker x = some n → ¬w.isOpen x) : Step w { w with list := w.list.filter (· ≠ n) }

/-- One step after the other. -/
inductive Steps : World Obj → World Obj → Prop where
  | none (w : World Obj) : Steps w w
  | more : Steps u v → Step v w → Steps u w

/-- What holds from the start on: what can be written is there, and its maker is on the list; nobody on it has a number past the last; and what an object refers to is there. -/
structure Right (w : World Obj) : Prop where
  on_the_list : ∀ x, w.isOpen x → ∃ n, w.maker x = some n ∧ n ∈ w.list
  given : ∀ n ∈ w.list, n ≤ w.last
  below : ∀ x, w.maker x ≠ none → ∀ p ∈ w.parts x, w.maker p ≠ none

theorem Right.step {v w : World Obj} (r : Right v) (s : Step v w) : Right w := by
  cases s with
  | enter =>
    refine ⟨fun x h => ?_, fun n h => ?_, r.below⟩
    · obtain ⟨n, m, l⟩ := r.on_the_list x h
      exact ⟨n, m, List.mem_append_left _ l⟩
    · rcases List.mem_append.1 h with h | h
      · exact Nat.le_succ_of_le (r.given n h)
      · simp only [List.mem_singleton] at h
        exact Nat.le_of_eq h
  | make n o of on new there =>
    refine ⟨fun x h => ?_, r.given, fun x h p hp => ?_⟩
    · by_cases e : x = o
      · exact ⟨n, by simp [e], on⟩
      · obtain ⟨m, hm, l⟩ := r.on_the_list x (h.resolve_left e)
        exact ⟨m, by simpa [e] using hm, l⟩
    · by_cases e : x = o
      · simp only [e, ite_true] at hp
        by_cases e' : p = o
        · simp [e']
        · simpa [e'] using there p hp
      · simp only [e, ite_false] at hp h
        by_cases e' : p = o
        · simp [e']
        · simpa [e'] using r.below x h p hp
  | close n these own =>
    exact ⟨fun x h => r.on_the_list x h.1, r.given, r.below⟩
  | put o of new there =>
    refine ⟨fun x h => ?_, r.given, fun x h p hp => ?_⟩
    · obtain ⟨m, hm, l⟩ := r.on_the_list x h
      have e : x ≠ o := by rintro rfl; rw [new] at hm; cases hm
      exact ⟨m, by simpa [e] using hm, l⟩
    · by_cases e' : p = o
      · simp [e']
      · by_cases e : x = o
        · simp only [e, ite_true] at hp
          simpa [e'] using there p hp
        · simp only [e, ite_false] at hp h
          simpa [e'] using r.below x h p hp
  | leave n done =>
    refine ⟨fun x h => ?_, fun m h => r.given m (List.mem_filter.1 h).1, r.below⟩
    obtain ⟨m, hm, l⟩ := r.on_the_list x h
    refine ⟨m, hm, List.mem_filter.2 ⟨l, ?_⟩⟩
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    rintro rfl
    exact done x hm h

/-- What's there stays, made by the same one and of the same parts. -/
theorem stays {v w : World Obj} (s : Step v w) (x : Obj) (n : Nat) (h : v.maker x = some n) : w.maker x = some n ∧ w.parts x = v.parts x := by
  cases s with
  | make m o of on new there | put o of new there =>
    have e : x ≠ o := by rintro rfl; rw [new] at h; cases h
    simp [e, h]
  | _ => exact ⟨h, rfl⟩

/-- Nobody opens what's closed. -/
theorem stays_closed {v w : World Obj} (s : Step v w) (x : Obj) (n : Nat) (h : v.maker x = some n) (c : ¬v.isOpen x) : ¬w.isOpen x := by
  cases s with
  | make m o of on new there =>
    rintro (e | e)
    · subst e; rw [new] at h; cases h
    · exact c e
  | close m these own => exact fun h => c h.1
  | _ => exact c

/-- `w` is a moment at which somebody, who began to wait at `v`, has nobody left to wait for. -/
def Waited (v w : World Obj) : Prop := Steps v w ∧ ∀ n ∈ w.list, v.last < n

/-- What's there stays as it was, over any number of steps, and what can't be written stays so. -/
theorem after {v w : World Obj} (r : Right v) (s : Steps v w) :
    Right w ∧ ∀ x n, v.maker x = some n → w.maker x = some n ∧ w.parts x = v.parts x ∧ (w.isOpen x → v.isOpen x) := by
  induction s with
  | none => exact ⟨r, fun x n h => ⟨h, rfl, id⟩⟩
  | more _ t ih =>
    obtain ⟨ru, all⟩ := ih
    refine ⟨ru.step t, fun x n h => ?_⟩
    obtain ⟨m, p, o⟩ := all x n h
    obtain ⟨m', p'⟩ := stays t x n m
    exact ⟨m', p'.trans p, fun h' => o (Classical.byContradiction fun c => stays_closed t x n m c h')⟩

/-- **Whoever has waited can hand out what was there as he began: nobody can write into it.** -/
theorem closed {v w : World Obj} (r : Right v) (h : Waited v w) (x : Obj) (there : v.maker x ≠ none) : ¬w.isOpen x := fun o => by
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 there
  obtain ⟨rw, all⟩ := after r h.1
  obtain ⟨hw, _, was⟩ := all x n hn
  -- (it could be written before, too: so its maker was on the list as he began, and is still)
  obtain ⟨m, hm, l⟩ := r.on_the_list x (was o)
  obtain ⟨k, hk, l'⟩ := rw.on_the_list x o
  rw [hn] at hm; cases hm
  rw [hw] at hk; cases hk
  exact absurd (h.2 n l') (Nat.not_lt.2 (r.given n l))

/-- **It stays so.** -/
theorem closed_after {v w z : World Obj} (r : Right v) (h : Waited v w) (s : Steps w z) (x : Obj) (there : v.maker x ≠ none) : ¬z.isOpen x := fun o => by
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 there
  obtain ⟨rw, all⟩ := after r h.1
  exact closed r h x there (((after rw s).2 x n (all x n hn).1).2.2 o)

/-- **What was put where nobody can write can't be written, now or later, though nobody waits for it.** -/
theorem never_open {v z : World Obj} (r : Right v) (o : Obj) (of : List Obj) (new : v.maker o = none) (there : ∀ p ∈ of, v.maker p ≠ none)
    (s : Steps { v with maker := fun x => if x = o then some 0 else v.maker x, parts := fun x => if x = o then of else v.parts x } z) : ¬z.isOpen o := fun h => by
  have was := ((after (r.step (.put v o of new there)) s).2 o 0 (by simp)).2.2 h
  obtain ⟨n, hn, _⟩ := r.on_the_list o was
  rw [new] at hn; cases hn

/-- What `x` is made of, as far down as it goes, and `x` itself. -/
inductive Below (w : World Obj) : Obj → Obj → Prop where
  | itself (x : Obj) : Below w x x
  | part : Below w x y → p ∈ w.parts y → Below w x p

/-- **Nor into anything that it's made of.** -/
theorem closed_below {v w : World Obj} (r : Right v) (h : Waited v w) (x y : Obj) (there : v.maker x ≠ none) (b : Below w x y) : ¬w.isOpen y := by
  refine closed r h y ?_
  induction b with
  | itself => exact there
  | @part y p _ hp ih =>
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 ih
    rw [((after r h.1).2 y n hn).2.1] at hp
    exact r.below y ih p hp

omit [DecidableEq Obj] in
/-- The start: nothing is there. -/
theorem at_the_start : Right (Obj := Obj) ⟨0, [], fun _ => none, fun _ => False, fun _ => []⟩ :=
  ⟨fun _ h => h.elim, fun _ h => by simp at h, fun _ h => absurd rfl h⟩

namespace Controls

/-- A name and a constant that has it. -/
inductive Two where
  | name
  | constant
  deriving DecidableEq

/-- One thread has made the name and is at work on more. Another one makes the constant, closes it, and goes: it could hand that out now. But the name in it can be written. -/
theorem without_the_wait : ∃ w : World Two, Steps ⟨0, [], fun _ => none, fun _ => False, fun _ => []⟩ w ∧
    ¬w.isOpen .constant ∧ .name ∈ w.parts .constant ∧ w.isOpen .name ∧ 2 ∉ w.list := by
  refine ⟨_, .more (.more (.more (.more (.more (.more (.none _) (.enter _)) (.make _ 1 .name [] ?_ rfl ?_)) (.enter _)) (.make _ 2 .constant [.name] ?_ ?_ ?_))
    (.close _ 2 (· = .constant) ?_)) (.leave _ 2 ?_), ?_, ?_, ?_, ?_⟩
  all_goals simp

end Controls

#print axioms closed
#print axioms closed_after
#print axioms closed_below
#print axioms never_open
#print axioms at_the_start
#print axioms Controls.without_the_wait

end ClosedBeforeHandedOut
