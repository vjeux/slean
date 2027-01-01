/-!
# What's handed out of a file can't be written any more (spec 003 FR33)

Threads build the rows of a file together: each takes what others have made of it already from the tables that they share. What a thread has made can be written until it closes that. So whoever hands
something out of these tables, a constant by its name or an import's modules, waits first: until all who were making something of the file at that moment have closed what they made.

Who makes something is on a list, by a number that nobody had before. He's on it before he makes anything, and goes from it once he has closed all of it. Whoever hands something out reads the last
number that was given, and waits until no number up to that one is on the list.

What has to hold: **from then on nobody can write into anything that was there as he began to wait** (`closed`), **nor into anything that it's made of** (`closed_below`), whoever made it, and whatever
others make meanwhile. He waits for none who has come to the list since. (`Controls.without_the_wait`: a thread that has closed all of its own and doesn't wait can hand out something with a part that
can be written.)

Who's asked for one thing by itself, once an import is done, puts what he makes where nobody can write from the start on (`Step.put`), and there's nothing to close (`never_open`). He's on the list all
the same, and waits before he hands it out: what it's made of may be another thread's.

And he's on the list for another reason. Each row has a place in a table. Who makes a row looks there first, and once he has made it he stores it, unless somebody else's is there by then: a
store that finds one changes nothing. Whoever is handed a constant has a reference to its place, and reads it there as he reads any other memory. So **from then on nobody may be about to store
there** (`nobody_stores`). (`Controls.who_is_on_no_list`: one who looks and stores without being on the list can be about to, however long whoever hands the row out has waited. It was so on `main` for some
hours, by `d321266c25`, and ThreadSanitizer said so, Dec 30, 2026.)

A thread may be on the lists of several files, and two files may have one list: then what's said here of one file is said of both together.

| here | in the code | as read |
|---|---|---|
| `Step.enter` | `engines/slean-rt-core/src/making.rs` `Makers::enter` | `4f0f09ea` |
| `Step.leave` | `engines/slean-rt-core/src/making.rs` `Makers::leave` | `be5cb98d` |
| the same: once all is closed | `engines/slean-rt-core/src/making.rs` `is_done` | `c1f26797` |
| `Step.make`: only by who's on the list | `engines/slean-rt-core/src/making.rs` `begins` | `6743447c` |
| `Waited` | `engines/slean-rt-core/src/making.rs` `Makers::are_done` | `5a623a45` |
| the same: he has closed his own by then | `engines/slean-rt-core/src/making.rs` `closed_of` | `528d3aed` |
| the same, for several files | `engines/slean-rt-core/src/making.rs` `closed_of_each` | `57365252` |
| `Step.close`, before `Step.leave` | `engines/slean-rt-core/src/alloc.rs` `close` | `fcc999dd` |
| `Step.put`: at its address nobody can write, before anybody knows that | `engines/slean-rt-core/src/for_good.rs` `put` | `a8ede1a0` |
| the same: whoever stores a row's object has put it there, or closes it | `engines/lean-obj/src/obj.rs` `Obj::kept` | `64d6e8a7` |
| `Step.looks`, `Step.stores`: only by who's on the list, and he stays there from the one to the other | `ports/slean-lean/src/env/pack_read.rs` `PackMat::with` | `678e79dd` |
| the same: the list | `engines/slean-rt-core/src/making.rs` `makes` | `d6034435` |
| `Step.stores` | `engines/lean-obj/src/threads.rs` `PersistentCell::set` | `65577e82` |
| who's handed something, which on Lean 4.37 is a module's parts with their constants, or an extension's entries: he has waited (a constant's name is looked for in the module's own tree, so nobody asks for a row by itself) | `ports/slean-lean/src/env/pack_read.rs` `parts_in` | `1d9cb589` |
| the same, of a module's own pack | `ports/slean-lean/src/env/pack_read.rs` `read_parts_of` | `9c5ac6d4` |
| the same, of what somebody asks for after an import | `ports/slean-lean/src/env/pack_read.rs` `with_own` | `7926087a` |

What's taken for granted: each of the steps is one step for all threads (the list's lock, and the order that all of these atomic operations have, `SeqCst`): `first` is written with the list, and `last`
after both, so whoever sees a number sees that it's on the list. A row's place is written and read by weaker operations. That who comes to the list after somebody has looked at `last` finds what had
been stored before that look is by a fence on each side (`Makers::enter`, `Makers::are_done`). What a file's objects refer to is the same file's. And a thread that waits is on no list, by an assertion in the code, and one that's on
a list waits for nobody who waits here: that everyone who waits comes to the end of that isn't proved here.
-/

namespace ClosedBeforeHandedOut

variable {Obj : Type} [DecidableEq Obj]

/-- What there is of one file. (A row's place goes by a number.) -/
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
  /-- What's at each row's place. -/
  at_ : Nat → Option Obj
  /-- Who has found nothing at which place, and is about to store something there. -/
  about : List (Nat × Nat)

/-- What a thread does. -/
inductive Step : World Obj → World Obj → Prop where
  | enter (w : World Obj) : Step w { w with last := w.last + 1, list := w.list ++ [w.last + 1] }
  /-- It makes `o` of what's there. -/
  | make (w : World Obj) (n : Nat) (o : Obj) (of : List Obj) (on : n ∈ w.list) (new : w.maker o = none) (there : ∀ p ∈ of, w.maker p ≠ none) :
      Step w { w with maker := fun x => if x = o then some n else w.maker x, isOpen := fun x => x = o ∨ w.isOpen x, parts := fun x => if x = o then of else w.parts x }
  /-- It closes something of its own. -/
  | close (w : World Obj) (n : Nat) (these : Obj → Prop) (own : ∀ x, these x → w.maker x = some n) :
      Step w { w with isOpen := fun x => w.isOpen x ∧ ¬these x }
  /-- It puts `o`, made of what's there, where nobody can write. -/
  | put (w : World Obj) (n : Nat) (o : Obj) (of : List Obj) (on : n ∈ w.list) (new : w.maker o = none) (there : ∀ p ∈ of, w.maker p ≠ none) :
      Step w { w with maker := fun x => if x = o then some n else w.maker x, parts := fun x => if x = o then of else w.parts x }
  /-- It finds nothing at the place `c`. (Where something is, it takes that and stores nothing.) -/
  | looks (w : World Obj) (n c : Nat) (on : n ∈ w.list) (none_there : w.at_ c = none) : Step w { w with about := (n, c) :: w.about }
  /-- It stores `o` at `c`, unless something is there by now. -/
  | stores (w : World Obj) (n c : Nat) (o : Obj) (its : (n, c) ∈ w.about) :
      Step w { w with at_ := fun d => if d = c then (w.at_ c).or (some o) else w.at_ d, about := w.about.filter (· ≠ (n, c)) }
  /-- It goes from the list, with nothing left that can be written, and nothing to store. -/
  | leave (w : World Obj) (n : Nat) (done : ∀ x, w.maker x = some n → ¬w.isOpen x) (stored : ∀ c, (n, c) ∉ w.about) : Step w { w with list := w.list.filter (· ≠ n) }

/-- One step after the other. -/
inductive Steps : World Obj → World Obj → Prop where
  | none (w : World Obj) : Steps w w
  | more : Steps u v → Step v w → Steps u w

/-- What holds from the start on: what can be written is there, and its maker is on the list; nobody on it has a number past the last; what an object refers to is there; and who's about to store
something is on the list. -/
structure Right (w : World Obj) : Prop where
  on_the_list : ∀ x, w.isOpen x → ∃ n, w.maker x = some n ∧ n ∈ w.list
  given : ∀ n ∈ w.list, n ≤ w.last
  below : ∀ x, w.maker x ≠ none → ∀ p ∈ w.parts x, w.maker p ≠ none
  storing : ∀ n c, (n, c) ∈ w.about → n ∈ w.list

theorem Right.step {v w : World Obj} (r : Right v) (s : Step v w) : Right w := by
  cases s with
  | enter =>
    refine ⟨fun x h => ?_, fun n h => ?_, r.below, fun n c h => List.mem_append_left _ (r.storing n c h)⟩
    · obtain ⟨n, m, l⟩ := r.on_the_list x h
      exact ⟨n, m, List.mem_append_left _ l⟩
    · rcases List.mem_append.1 h with h | h
      · exact Nat.le_succ_of_le (r.given n h)
      · simp only [List.mem_singleton] at h
        exact Nat.le_of_eq h
  | make n o of on new there =>
    refine ⟨fun x h => ?_, r.given, fun x h p hp => ?_, r.storing⟩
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
    exact ⟨fun x h => r.on_the_list x h.1, r.given, r.below, r.storing⟩
  | looks n c on none_there =>
    refine ⟨r.on_the_list, r.given, r.below, fun m d h => ?_⟩
    rcases List.mem_cons.1 h with e | h
    · cases e; exact on
    · exact r.storing m d h
  | stores n c o its =>
    exact ⟨r.on_the_list, r.given, r.below, fun m d h => r.storing m d (List.mem_filter.1 h).1⟩
  | put n o of on new there =>
    refine ⟨fun x h => ?_, r.given, fun x h p hp => ?_, r.storing⟩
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
  | leave n done stored =>
    refine ⟨fun x h => ?_, fun m h => r.given m (List.mem_filter.1 h).1, r.below, fun m c h => ?_⟩
    · obtain ⟨m, hm, l⟩ := r.on_the_list x h
      refine ⟨m, hm, List.mem_filter.2 ⟨l, ?_⟩⟩
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      rintro rfl
      exact done x hm h
    · refine List.mem_filter.2 ⟨r.storing m c h, ?_⟩
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      rintro rfl
      exact stored c h

/-- What's there stays, made by the same one and of the same parts. -/
theorem stays {v w : World Obj} (s : Step v w) (x : Obj) (n : Nat) (h : v.maker x = some n) : w.maker x = some n ∧ w.parts x = v.parts x := by
  cases s with
  | make m o of on new there | put m o of on new there =>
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
theorem never_open {v z : World Obj} (r : Right v) (n : Nat) (o : Obj) (of : List Obj) (on : n ∈ v.list) (new : v.maker o = none) (there : ∀ p ∈ of, v.maker p ≠ none)
    (s : Steps { v with maker := fun x => if x = o then some n else v.maker x, parts := fun x => if x = o then of else v.parts x } z) : ¬z.isOpen o := fun h => by
  have was := ((after (r.step (.put v n o of on new there)) s).2 o n (by simp)).2.2 h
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

/-- What's at a place stays there, and nobody finds nothing there any more: who's about to store there was so before. -/
theorem stays_there {v w : World Obj} (s : Steps v w) (c : Nat) (there : v.at_ c ≠ none) : w.at_ c = v.at_ c ∧ ∀ n, (n, c) ∈ w.about → (n, c) ∈ v.about := by
  induction s with
  | none => exact ⟨rfl, fun _ => id⟩
  | more _ t ih =>
    obtain ⟨same, was⟩ := ih
    cases t with
    | looks n d on none_there =>
      refine ⟨same, fun m h => ?_⟩
      rcases List.mem_cons.1 h with e | h
      · cases e; exact absurd none_there (same ▸ there)
      · exact was m h
    | stores n d o its =>
      refine ⟨?_, fun m h => was m (List.mem_filter.1 h).1⟩
      by_cases e : c = d
      · subst e
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 there
        simp [same, hx]
      · simp [e, same]
    | _ => exact ⟨same, was⟩

/-- **Once whoever hands out what's at a place has waited, nobody is about to store there**: so he can read it as any other memory. -/
theorem nobody_stores {v w : World Obj} (r : Right v) (h : Waited v w) (c : Nat) (there : v.at_ c ≠ none) (n : Nat) : (n, c) ∉ w.about := fun about =>
  -- (he was about to before the wait began, so he was on the list then; and he still is)
  absurd (h.2 n ((after r h.1).1.storing n c about)) (Nat.not_lt.2 (r.given n (r.storing n c ((stays_there h.1 c there).2 n about))))

/-- **It stays so**, and the same is there. -/
theorem nobody_stores_after {v w z : World Obj} (r : Right v) (h : Waited v w) (s : Steps w z) (c : Nat) (there : v.at_ c ≠ none) :
    z.at_ c = v.at_ c ∧ ∀ n, (n, c) ∉ z.about := by
  have same := (stays_there h.1 c there).1
  obtain ⟨still, was⟩ := stays_there s c (same ▸ there)
  exact ⟨still.trans same, fun n about => nobody_stores r h c there n (was n about)⟩

omit [DecidableEq Obj] in
/-- The start: nothing is there. -/
def start : World Obj := ⟨0, [], fun _ => none, fun _ => False, fun _ => [], fun _ => none, []⟩

omit [DecidableEq Obj] in
theorem at_the_start : Right (start (Obj := Obj)) :=
  ⟨fun _ h => h.elim, fun _ h => by simp [start] at h, fun _ h => absurd rfl h, fun _ _ h => by simp [start] at h⟩

namespace Controls

/-- A name and a constant that has it. -/
inductive Two where
  | name
  | constant
  deriving DecidableEq

/-- One thread has made the name and is at work on more. Another one makes the constant, closes it, and goes: it could hand that out now. But the name in it can be written. -/
theorem without_the_wait : ∃ w : World Two, Steps start w ∧
    ¬w.isOpen .constant ∧ .name ∈ w.parts .constant ∧ w.isOpen .name ∧ 2 ∉ w.list := by
  refine ⟨_, .more (.more (.more (.more (.more (.more (.none _) (.enter _)) (.make _ 1 .name [] ?_ rfl ?_)) (.enter _)) (.make _ 2 .constant [.name] ?_ ?_ ?_))
    (.close _ 2 (· = .constant) ?_)) (.leave _ 2 ?_ ?_), ?_, ?_, ?_, ?_⟩
  all_goals simp [start]

/-- The steps, and one that looks at a place without being on the list. -/
inductive Loose (u : World Two) : World Two → Prop where
  | steps : Steps u v → Loose u v
  | looks (n c : Nat) : Loose u v → v.at_ c = none → Loose u { v with about := (n, c) :: v.about }
  | more : Loose u v → Step v w → Loose u w

/-- Two make one constant. The first one is on no list. The other one is, stores his, and goes. There's nobody to wait for then, the constant is there and can be handed out, and the first one is still about
to store his at the same place. -/
theorem who_is_on_no_list : ∃ w : World Two, Loose start w ∧ w.at_ 0 = some .constant ∧ (∀ n, n ∉ w.list) ∧ (7, 0) ∈ w.about := by
  refine ⟨_, .more (.more (.more (.more (.more (.looks 7 0 (.steps (.none _)) rfl) (.enter _)) (.looks _ 1 0 ?_ ?_)) (.put _ 1 .constant [] ?_ ?_ ?_)) (.stores _ 1 0 .constant ?_))
    (.leave _ 1 ?_ ?_), ?_, ?_, ?_⟩
  all_goals simp [start]

end Controls

#print axioms closed
#print axioms closed_after
#print axioms closed_below
#print axioms never_open
#print axioms nobody_stores
#print axioms nobody_stores_after
#print axioms at_the_start
#print axioms Controls.without_the_wait
#print axioms Controls.who_is_on_no_list

end ClosedBeforeHandedOut
