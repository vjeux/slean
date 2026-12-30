/-!
# What a run has of its own lies with it (spec 044 FR59)

What the initializers of a run's modules gave, the constants that compiled code read for it, its environments, the numbers of those that its closures were made in, and the
libraries that it loaded: each was a table of the process, by the run (a session, by its number) and a name. Now each run has these tables for itself, made when it first asks, and
they go when it has ended. A thread remembers whose it asked for last, so that it finds them again without a lock.

What has to hold, for any runs, any threads, any keys, and in whatever order things are done:

* `same_answers`: **every run finds for each key what it would have found in the one table for all,** also where it has nothing and the process's own is asked (0 here), also after
  other runs have ended, and also if one that has ended asks once more.
* `last_is_its_own`: the tables that a thread remembers for a run are that run's, for as long as they're there. So it never comes to another run's by them, nor to ones that the run
  hasn't any more.
* `same_environments`: a number stands for one environment, whoever asks by it: as long as the run that has it lasts, and for nobody afterwards. That's what a closure has that a run
  made, and another run may have the closure.
* `a_number_is_given_once`: so no number that was some run's is ever another one's.

What's taken for granted, and where it's from:

* **The tables of a run are gone from the process once it has ended** (`New.alive`): the process has them once, a thread remembers them without keeping them there (`Weak`), and a
  run is over when nothing works for it any more (`Session`'s end, FR47), so nobody has them in hand. Whoever goes through all runs' (`own::each`) has them for a moment, and
  asks for nothing by a run's number.
* Runs have numbers that are never given twice (`NEXT_ID`, `slean-rt-core/src/session.rs`).
* What's done to one run's tables is done under that run's lock, so it's one thing after the other here; and the table of all runs' is in shares (proofs/TableInShares.lean).

| here | in the code | as read |
|---|---|---|
| `New.find`, `New.own` | `engines/slean-ir/src/own.rs` `of` | `ebe3f96b` |
| the same: 0 is what's outside any run | `engines/slean-ir/src/own.rs` `with` | `6f1f8cda` |
| `else_outside` | `engines/slean-ir/src/own.rs` `find` | `632bbdff` |
| `Does.ends` | `engines/slean-ir/src/own.rs` `take` | `51f8aa23` |
| the same, and the environments whose numbers it had | `engines/slean-ir/src/interp.rs` `forget_session` | `a0022c4a` |
| `else_outside`: what initializers gave | `engines/slean-ir/src/initialized.rs` `Constant::ran` | `4fd8333d` |
| the same: whether any ran | `engines/slean-ir/src/initialized.rs` `given` | `a3e0b806` |
| `Does.at`: what one gave | `engines/slean-ir/src/initialized.rs` `note` | `addae38e` |
| `Does.at`: a constant's value | `engines/slean-ir/src/interp.rs` `session_const_under` | `20c5a120` |
| the same: it's asked | `engines/slean-ir/src/interp.rs` `known_session_const` | `891676d2` |
| `Does.at`, of each key: a run that goes on forgets its constants | `engines/slean-ir/src/interp.rs` `forget_consts` | `4aae604a` |
| `Does.at`: its environment | `engines/slean-ir/src/interp.rs` `note_session_env` | `4da83ef1` |
| the same: its imports' | `engines/slean-ir/src/interp.rs` `note_bound_session_env` | `32b86d69` |
| `Numbers.number` | `engines/slean-ir/src/interp.rs` `stub_env_id` | `de4df9ed` |
| `Numbers.envs` | `engines/slean-ir/src/interp.rs` `stub_env` | `f38f1831` |
| `Does.at`: a library that it loads | `engines/slean-ir/src/library.rs` `Library::in_session` | `925e0ca7` |
-/

namespace EachRunItsOwn

variable {K V : Type}

/-! ## One table for all, and one for each -/

/-- Something that's done, by a thread that works for the run `run` (0: for none). -/
inductive Does (K V : Type) where
  /-- What's there for `k` becomes `f` of what was there. -/
  | at (thread run : Nat) (k : K) (f : Option V → Option V)
  /-- Somebody only asks. -/
  | asks (thread run : Nat)
  /-- The run is over, and all that it had goes. -/
  | ends (run : Nat)

/-- The table for all, by the run and the key. -/
abbrev Old (K V : Type) := Nat → K → Option V

def Old.does [DecidableEq K] (o : Old K V) : Does K V → Old K V
  | .at _ r k f => fun r' k' => if r' = r ∧ k' = k then f (o r k) else o r' k'
  | .asks .. => o
  | .ends r => fun r' k' => if r' = r then none else o r' k'

/-- A set of tables for each run, known by a number that it's given when it's made. -/
structure New (K V : Type) where
  /-- Which are the run's, if it has any yet. -/
  own : Nat → Option Nat
  has : Nat → K → Option V
  /-- How many were made. -/
  made : Nat
  /-- The run that the thread asked for last, and which it found. -/
  last : Nat → Option (Nat × Nat)

/-- Still there: some run has them. -/
def New.alive (n : New K V) (i : Nat) : Prop := ∃ r, n.own r = some i

open Classical in
/-- The tables of the run `r`, as `thread` comes to them: those that it remembers, if they're that run's and still there; else the run's own, made now if it has none. -/
noncomputable def New.find (n : New K V) (thread r : Nat) : Nat × New K V :=
  match n.last thread with
  | some (r', i) => if r' = r ∧ n.alive i then (i, n) else ask
  | none => ask
where
  ask : Nat × New K V :=
    match n.own r with
    | some i => (i, { n with last := fun t => if t = thread then some (r, i) else n.last t })
    | none => (n.made, {
        own := fun r' => if r' = r then some n.made else n.own r'
        has := fun i => if i = n.made then fun _ => none else n.has i
        made := n.made + 1
        last := fun t => if t = thread then some (r, n.made) else n.last t })

open Classical in
noncomputable def New.does (n : New K V) : Does K V → New K V
  | .at t r k f =>
    let (i, n) := n.find t r
    { n with has := fun i' k' => if i' = i ∧ k' = k then f (n.has i k) else n.has i' k' }
  | .asks t r => (n.find t r).2
  | .ends r => { n with own := fun r' => if r' = r then none else n.own r' }

/-- What the run `r` has for `k`. -/
def New.answers (n : New K V) (r : Nat) (k : K) : Option V := (n.own r).bind fun i => n.has i k

/-- What a run finds: its own, else what's outside any (0). -/
def else_outside (answers : Nat → K → Option V) (r : Nat) (k : K) : Option V := (answers r k).or (answers 0 k)

def New.empty : New K V := ⟨fun _ => none, fun _ _ => none, 0, fun _ => none⟩

/-- What holds at every moment. `whose` says which run each was made for. -/
structure Right (n : New K V) (whose : Nat → Nat) : Prop where
  own_is : ∀ {r i}, n.own r = some i → whose i = r ∧ i < n.made
  last_is : ∀ {t r i}, n.last t = some (r, i) → whose i = r ∧ i < n.made

theorem Right.last_own {n : New K V} {whose} (h : Right n whose) {t r i} (l : n.last t = some (r, i)) (a : n.alive i) : n.own r = some i := by
  obtain ⟨r', o⟩ := a
  have e : r' = r := (h.own_is o).1.symm.trans (h.last_is l).1
  exact e ▸ o

/-- What a thread finds are the run's own from then on, all others have what they had, and nobody's answers are others. -/
theorem find_right {n : New K V} {whose} (h : Right n whose) (t r : Nat) :
    ∃ whose', Right (n.find t r).2 whose' ∧ (n.find t r).2.own r = some (n.find t r).1 ∧ (n.find t r).2.answers = n.answers := by
  have asks : ∃ whose', Right (New.find.ask n t r).2 whose' ∧ (New.find.ask n t r).2.own r = some (New.find.ask n t r).1 ∧ (New.find.ask n t r).2.answers = n.answers := by
    unfold New.find.ask
    split
    · next i o =>
      refine ⟨whose, ⟨h.own_is, ?_⟩, o, rfl⟩
      intro t' r' i' l
      by_cases e : t' = t
      · simp only [e, ite_true, Option.some.injEq, Prod.mk.injEq] at l
        obtain ⟨rfl, rfl⟩ := l
        exact h.own_is o
      · simp only [e, ite_false] at l
        exact h.last_is l
    · next o =>
      refine ⟨fun i => if i = n.made then r else whose i, ⟨?_, ?_⟩, by simp, ?_⟩
      · intro r' i' o'
        by_cases e : r' = r
        · simp only [e, ite_true, Option.some.injEq] at o'
          subst o'; simp [e]
        · simp only [e, ite_false] at o'
          have := h.own_is o'
          refine ⟨?_, by show i' < n.made + 1; omega⟩
          show (if i' = n.made then r else whose i') = r'
          rw [ite_eq_right (by omega)]; exact this.1
      · intro t' r' i' l
        by_cases e : t' = t
        · simp only [e, ite_true, Option.some.injEq, Prod.mk.injEq] at l
          obtain ⟨rfl, rfl⟩ := l; simp
        · simp only [e, ite_false] at l
          have := h.last_is l
          refine ⟨?_, by show i' < n.made + 1; omega⟩
          show (if i' = n.made then r else whose i') = r'
          rw [ite_eq_right (by omega)]; exact this.1
      · funext r' k
        by_cases e : r' = r
        · subst e; simp [New.answers, o]
        · simp only [New.answers, e, ite_false]
          cases o' : n.own r' with
          | none => rfl
          | some i =>
            have := (h.own_is o').2
            simp only [Option.bind_some, ite_eq_right (show i ≠ n.made by omega)]
  unfold New.find
  split
  · next r' i l =>
    split
    · next c =>
      obtain ⟨rfl, a⟩ := c
      exact ⟨whose, h, h.last_own l a, rfl⟩
    · exact asks
  · exact asks

/-- **What a thread remembers of a run is that run's, as long as it's there.** -/
theorem last_is_its_own {n : New K V} {whose} (h : Right n whose) {t r i} (l : n.last t = some (r, i)) (a : n.alive i) (k : K) : n.has i k = n.answers r k := by
  simp [New.answers, h.last_own l a]

theorem does_right [DecidableEq K] {n : New K V} {whose} {o : Old K V} (h : Right n whose) (same : n.answers = o) (d : Does K V) :
    ∃ whose', Right (n.does d) whose' ∧ (n.does d).answers = o.does d := by
  subst same
  cases d with
  | asks t r =>
    obtain ⟨w, hr, _, ans⟩ := find_right h t r
    exact ⟨w, hr, ans⟩
  | ends r =>
    refine ⟨whose, ⟨?_, h.last_is⟩, ?_⟩
    · intro r' i o'
      by_cases e : r' = r <;> simp only [New.does, e, ite_true, ite_false] at o'
      · exact absurd o' (by simp)
      · exact h.own_is o'
    · funext r' k
      by_cases e : r' = r <;> simp [New.answers, New.does, Old.does, e]
  | «at» t r k f =>
    obtain ⟨w, hr, own, ans⟩ := find_right h t r
    generalize hf : n.find t r = found at hr own ans
    obtain ⟨i, m⟩ := found
    replace hr : Right m w := hr
    replace own : m.own r = some i := own
    replace ans : m.answers = n.answers := ans
    refine ⟨w, by simp only [New.does, hf]; exact ⟨hr.own_is, hr.last_is⟩, ?_⟩
    funext r' k'
    have at_r : m.has i k = n.answers r k := by rw [← ans]; simp [New.answers, own]
    simp only [New.does, hf, New.answers, Old.does]
    by_cases e : r' = r
    · subst e
      simp only [own, Option.bind_some, true_and]
      split
      · rw [at_r, New.answers]
      · rw [show m.has i k' = m.answers r' k' by simp [New.answers, own], ans, New.answers]
    · simp only [e, false_and, ite_false]
      cases o' : m.own r' with
      | none => rw [← New.answers, ← ans]; simp [New.answers, o']
      | some i' =>
        have ne : i' ≠ i := fun e' => e ((hr.own_is o').1.symm.trans (e' ▸ (hr.own_is own).1))
        simp only [Option.bind_some, ne, false_and, ite_false]
        rw [show m.has i' k' = m.answers r' k' by simp [New.answers, o'], ans, New.answers]

/-- **After whatever was done, by whichever threads, for whichever runs, each run finds what it would have found in one table for all.** -/
theorem same_answers [DecidableEq K] (ds : List (Does K V)) :
    ∃ whose, Right (ds.foldl New.does New.empty) whose ∧ (ds.foldl New.does New.empty).answers = ds.foldl Old.does fun _ _ => none := by
  suffices ∀ (n : New K V) whose (o : Old K V), Right n whose → n.answers = o → ∃ whose', Right (ds.foldl New.does n) whose' ∧ (ds.foldl New.does n).answers = ds.foldl Old.does o by
    exact this New.empty (fun _ => 0) _ ⟨by simp [New.empty], by simp [New.empty]⟩ (by funext r k; simp [New.answers, New.empty])
  induction ds with
  | nil => exact fun n w o h s => ⟨w, h, s⟩
  | cons d ds ih =>
    intro n w o h s
    obtain ⟨w', h', s'⟩ := does_right h s d
    exact ih _ w' _ h' s'

/-- The same of what's asked: its own, else what's outside any. -/
theorem same_or_outside [DecidableEq K] (ds : List (Does K V)) (r : Nat) (k : K) :
    else_outside (ds.foldl New.does New.empty).answers r k = else_outside (ds.foldl Old.does fun _ _ => none) r k := by
  obtain ⟨_, _, s⟩ := same_answers ds
  rw [s]

/-! ## The numbers of environments, which closures have -/

/-- What's done: a run asks for the number of an environment, which is `e` and is known by `id`; or it's over. -/
inductive Asks (Id E : Type) where
  | number (run : Nat) (id : Id) (e : E)
  | ends (run : Nat)

/-- As it was: one table by numbers, with whose each is, and one by the run and what the environment is known by. -/
structure One (Id E : Type) where
  envs : Nat → Option (Nat × E)
  number : Nat → Id → Option Nat
  last : Nat

def One.does {Id E : Type} [DecidableEq Id] (o : One Id E) : Asks Id E → One Id E
  | .number r id e => match o.number r id with
    | some _ => o
    | none => {
        envs := fun n => if n = o.last + 1 then some (r, e) else o.envs n
        number := fun r' id' => if r' = r ∧ id' = id then some (o.last + 1) else o.number r' id'
        last := o.last + 1 }
  | .ends r => { o with
        envs := fun n => (o.envs n).filter fun its => its.1 ≠ r
        number := fun r' id => if r' = r then none else o.number r' id }

/-- As it is: the environments by their numbers alone, and each run has the numbers of its own. -/
structure Numbers (Id E : Type) where
  envs : Nat → Option E
  number : Nat → Id → Option Nat
  last : Nat

open Classical in
noncomputable def Numbers.does {Id E : Type} [DecidableEq Id] (s : Numbers Id E) : Asks Id E → Numbers Id E
  | .number r id e => match s.number r id with
    | some _ => s
    | none => {
        envs := fun n => if n = s.last + 1 then some e else s.envs n
        number := fun r' id' => if r' = r ∧ id' = id then some (s.last + 1) else s.number r' id'
        last := s.last + 1 }
  | .ends r => { s with
        envs := fun n => if ∃ id, s.number r id = some n then none else s.envs n
        number := fun r' id => if r' = r then none else s.number r' id }

/-- The two say the same, and in the one table a number is there exactly as long as its run has it. -/
structure Same {Id E : Type} (o : One Id E) (s : Numbers Id E) : Prop where
  number : s.number = o.number
  last : s.last = o.last
  envs : ∀ n, s.envs n = (o.envs n).map Prod.snd
  its : ∀ {r id n}, o.number r id = some n → n ≤ o.last ∧ ∃ e, o.envs n = some (r, e)
  whose : ∀ {n r e}, o.envs n = some (r, e) → n ≤ o.last ∧ ∃ id, o.number r id = some n

open Classical in
theorem does_same {Id E : Type} [DecidableEq Id] {o : One Id E} {s : Numbers Id E} (h : Same o s) (a : Asks Id E) : Same (o.does a) (s.does a) := by
  obtain ⟨num, last, envs, its, whose⟩ := h
  cases a with
  | number r id e =>
    cases has : o.number r id with
    | some n₀ =>
      have hs : s.number r id = some n₀ := by rw [num, has]
      have ho : o.does (.number r id e) = o := by simp [One.does, has]
      have hs : s.does (.number r id e) = s := by simp [Numbers.does, hs]
      rw [ho, hs]; exact ⟨num, last, envs, its, whose⟩
    | none =>
      have hs : s.number r id = none := by rw [num, has]
      have ho : o.does (.number r id e) = {
          envs := fun n => if n = o.last + 1 then some (r, e) else o.envs n
          number := fun r' id' => if r' = r ∧ id' = id then some (o.last + 1) else o.number r' id'
          last := o.last + 1 } := by simp [One.does, has]
      have hs : s.does (.number r id e) = {
          envs := fun n => if n = s.last + 1 then some e else s.envs n
          number := fun r' id' => if r' = r ∧ id' = id then some (s.last + 1) else s.number r' id'
          last := s.last + 1 } := by simp [Numbers.does, hs]
      rw [ho, hs]
      refine ⟨by simp [num, last], by simp [last], ?_, ?_, ?_⟩
      · intro n
        by_cases c : n = o.last + 1 <;> simp [last, c, envs]
      · intro r' id' n hn
        by_cases c : r' = r ∧ id' = id
        · have : o.last + 1 = n := by simpa [c] using hn
          subst this; exact ⟨Nat.le_refl _, e, by simp [c.1]⟩
        · have hn : o.number r' id' = some n := by simpa [c] using hn
          obtain ⟨le, e', he⟩ := its hn
          exact ⟨Nat.le_succ_of_le le, e', by simp [show n ≠ o.last + 1 by omega, he]⟩
      · intro n r' e' hn
        by_cases c : n = o.last + 1
        · have : r = r' ∧ e = e' := by simpa [c] using hn
          exact ⟨by simp [c], id, by simp [c, this.1]⟩
        · have hn : o.envs n = some (r', e') := by simpa [c] using hn
          obtain ⟨le, id', hi⟩ := whose hn
          refine ⟨Nat.le_succ_of_le le, id', ?_⟩
          have : ¬(r' = r ∧ id' = id) := by rintro ⟨rfl, rfl⟩; rw [has] at hi; cases hi
          simp [this, hi]
  | ends r =>
    refine ⟨by simp [One.does, Numbers.does, num], last, ?_, ?_, ?_⟩
    · intro n
      show (if ∃ id, s.number r id = some n then none else s.envs n) = ((o.envs n).filter fun its => its.1 ≠ r).map Prod.snd
      by_cases c : ∃ id, s.number r id = some n
      · obtain ⟨id, hi⟩ := c
        obtain ⟨_, e, he⟩ := its (r := r) (id := id) (by rw [← num]; exact hi)
        rw [ite_eq_left ⟨id, hi⟩, he]; simp [Option.filter]
      · rw [ite_eq_right c, envs]
        cases ho : o.envs n with
        | none => rfl
        | some it =>
          obtain ⟨r', e⟩ := it
          obtain ⟨_, id, hi⟩ := whose ho
          have : r' ≠ r := by rintro rfl; exact c ⟨id, by rw [num]; exact hi⟩
          simp [Option.filter, this]
    · intro r' id n hn
      by_cases c : r' = r
      · simp [One.does, c] at hn
      · have hn : o.number r' id = some n := by simpa [One.does, c] using hn
        obtain ⟨le, e, he⟩ := its hn
        exact ⟨le, e, by simp [One.does, he, c]⟩
    · intro n r' e hn
      have hn : o.envs n = some (r', e) ∧ r' ≠ r := by simpa [One.does, Option.filter_eq_some_iff] using hn
      obtain ⟨le, id, hi⟩ := whose hn.1
      exact ⟨le, id, by simp [One.does, hn.2, hi]⟩

/-- **A number gives the environment that it was given for as long as the run lasts that has it, and none afterwards, as in one table for all; and each run has the same numbers.** -/
theorem same_environments {Id E : Type} [DecidableEq Id] (asks : List (Asks Id E)) :
    Same (asks.foldl One.does ⟨fun _ => none, fun _ _ => none, 0⟩) (asks.foldl Numbers.does ⟨fun _ => none, fun _ _ => none, 0⟩) := by
  suffices ∀ (o : One Id E) (s : Numbers Id E), Same o s → Same (asks.foldl One.does o) (asks.foldl Numbers.does s) from
    this _ _ ⟨rfl, rfl, fun _ => rfl, by simp, by simp⟩
  induction asks with
  | nil => exact fun _ _ h => h
  | cons a asks ih => exact fun o s h => ih _ _ (does_same h a)

/-- **No number is given twice:** what's given for the first time is larger than each that there was, also of runs that have ended. -/
theorem a_number_is_given_once {Id E : Type} [DecidableEq Id] (s : Numbers Id E) (a : Asks Id E) : s.last ≤ (s.does a).last ∧
    ∀ r id n, (s.does a).number r id = some n → s.number r id = some n ∨ s.last < n ∧ n ≤ (s.does a).last := by
  cases a with
  | number r id e =>
    cases has : s.number r id with
    | some n₀ =>
      have : s.does (.number r id e) = s := by simp [Numbers.does, has]
      rw [this]; exact ⟨Nat.le_refl _, fun _ _ _ h => .inl h⟩
    | none =>
      have : (s.does (.number r id e)).last = s.last + 1 := by simp [Numbers.does, has]
      rw [this]
      refine ⟨Nat.le_succ _, fun r' id' n h => ?_⟩
      have h : (if r' = r ∧ id' = id then some (s.last + 1) else s.number r' id') = some n := by simpa [Numbers.does, has] using h
      by_cases c : r' = r ∧ id' = id
      · have : s.last + 1 = n := by simpa [c] using h
        exact .inr (by omega)
      · exact .inl (by simpa [c] using h)
  | ends r =>
    refine ⟨Nat.le_refl _, fun r' id n h => ?_⟩
    have h : (if r' = r then none else s.number r' id) = some n := h
    by_cases c : r' = r
    · simp [c] at h
    · exact .inl (by simpa [c] using h)

/-! ## A control: whoever remembers tables by the thread alone, and not which run's they are, comes to another run's -/

example : ∃ (ds : List (Does Unit Nat)), let n := ds.foldl Old.does fun _ _ => none; n 1 () ≠ n 2 () :=
  ⟨[.at 0 1 () fun _ => some 1, .at 0 2 () fun _ => some 2], by simp [Old.does]⟩

#print axioms same_answers
#print axioms same_or_outside
#print axioms last_is_its_own
#print axioms same_environments
#print axioms a_number_is_given_once

end EachRunItsOwn
