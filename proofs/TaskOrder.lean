/-!
# The task whose turn it is stands first (`engines/slean-rt-core/src/task.rs`, spec 010 FR83, FR106)

A session's queued tasks stand in lines, one for each priority and number of workers. Which line comes next goes by three numbers: how
many of the session's tasks compute, and the round and the number of the line's first task; and a line whose module has its workers already
doesn't come at all (FR77). slean keeps the lines of all sessions in an order by that (`State::turns`), and puts a session's lines where they
stand by now whenever what its tasks do has changed (`State::change`). This file proves, for any number of sessions and lines and any
changes, that the order has every line that may run, at its turn, and nothing else (`kept`); so the first in it is the one that comes before
all others that may run (`first_is_the_next`), the same that a look through all lines finds.

## What is what

| here | in the code |
|---|---|
| `Session` with `lines` | `OfSession`: `σ` stands for all of it, `turnOf` for `OfSession::turn`, which reads it and the line |
| `order` | `State::turns`, all priorities together: an entry has its line's session and which of its lines it is |
| `change` | `State::change`: every line's entry is taken out, the session is changed, others are told how many of its tasks are at work (FR116: a word that nothing here reads), and every line's entry is put in |
| `behind` | `State::queue` where the line is there: a task goes behind the others, and the session counts what's queued and how many of its workers were idle (FR110), which `turnOf` doesn't read, and tells others how many are at work (FR116); one more worker made is a `change`. And `session_ends`, which writes the session's next round, since when none computes and that it has no workers any more: it has no line then |
| `forget` | `State::count`, `State::session_ends`: a session without lines is taken out of the table; none of its numbers is left. (`session_ends` finds none: the session had nothing queued or running, or `end_lines` ran right before, with the same lock held.) |
| `Numbered` | the numbers of the tasks in all lines are different, and below `State::queued`, which `queue` counts up |

An entry has its session, priority and number of workers, and so its line: a session has one line of each such pair, since only `queue` adds
one, and only where none has the pair.

The numbers of all tasks are different (`queued_new`, `queued_behind`, `taken`), so no two lines have one turn (`apart`): that's what makes
the order a map from turns to lines. An entry that's taken out is found by the turn that the line has just then, which `kept` says it has
there. All of it holds in the beginning (`of_none`).

The functions that this is about, as they were when it was last read against them (spec 003 FR35):

| here | in the code | as read |
|---|---|---|
| `change` | `engines/slean-rt-core/src/task.rs` `State::change` | `c85e3698` |
| `turnOf` | `engines/slean-rt-core/src/task.rs` `OfSession::turn` | `27c6b85a` |
| `turnOf` | `engines/slean-rt-core/src/task.rs` `OfSession::has_worker_left` | `6d52ea0f` |
| `behind`, `change` | `engines/slean-rt-core/src/task.rs` `State::queue` | `6f89ed31` |
| `change`, `forget` | `engines/slean-rt-core/src/task.rs` `State::count` | `7331b38f` |
| `change` | `engines/slean-rt-core/src/task.rs` `State::take` | `78425928` |
| `change` | `engines/slean-rt-core/src/task.rs` `State::end_lines` | `6baec7fe` |
| `forget`, `change` | `engines/slean-rt-core/src/task.rs` `State::session_ends` | `c5310218` |
| `first_is_the_next` | `engines/slean-rt-core/src/task.rs` `State::first_of` | `e4186f26` |
-/

namespace TaskOrder

variable {σ Line Turn : Type}

/-- What the manager has of its sessions, by their numbers: each one's state and its lines. -/
structure State (σ Line Turn : Type) where
  of : Nat → σ × List Line
  /-- Turns, each with whose line it is. -/
  order : List (Turn × Nat × Line)

/-- When it's the turn of each line of `x`, if it may run. -/
def turns (turnOf : σ → Line → Option Turn) (x : σ × List Line) : List (Turn × Line) :=
  x.2.filterMap fun l => (turnOf x.1 l).map (·, l)

/-- `BTreeMap::remove`: the entry of the turn `t`. -/
def takeOut [DecidableEq Turn] (t : Turn) (order : List (Turn × Nat × Line)) : List (Turn × Nat × Line) :=
  order.filter fun e => e.1 ≠ t

/-- `State::change`: the session `s` becomes `x`. -/
def change [DecidableEq Turn] (turnOf : σ → Line → Option Turn) (st : State σ Line Turn) (s : Nat) (x : σ × List Line) : State σ Line Turn where
  of i := if i = s then x else st.of i
  order :=
    let without := (turns turnOf (st.of s)).foldl (fun o e => takeOut e.1 o) st.order
    (turns turnOf x).foldl (fun o e => (e.1, s, e.2) :: takeOut e.1 o) without

/-- The order has each line that may run at its turn, and nothing else. -/
def Kept (turnOf : σ → Line → Option Turn) (st : State σ Line Turn) : Prop :=
  ∀ t s l, (t, s, l) ∈ st.order ↔ l ∈ (st.of s).2 ∧ turnOf (st.of s).1 l = some t

/-- No two lines have one turn. -/
def Apart (turnOf : σ → Line → Option Turn) (of : Nat → σ × List Line) : Prop :=
  ∀ s s' l l' t, l ∈ (of s).2 → l' ∈ (of s').2 → turnOf (of s).1 l = some t → turnOf (of s').1 l' = some t → s = s' ∧ l = l'

theorem mem_turns {turnOf : σ → Line → Option Turn} {x : σ × List Line} {t : Turn} {l : Line} :
    (t, l) ∈ turns turnOf x ↔ l ∈ x.2 ∧ turnOf x.1 l = some t := by
  simp only [turns, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨l', h, t', e, rfl, rfl⟩; exact ⟨h, e⟩
  · rintro ⟨h, e⟩; exact ⟨l, h, t, e, rfl, rfl⟩

theorem mem_takeOut [DecidableEq Turn] {t : Turn} {o : List (Turn × Nat × Line)} {e : Turn × Nat × Line} :
    e ∈ takeOut t o ↔ e ∈ o ∧ e.1 ≠ t := by
  simp [takeOut]

theorem mem_without [DecidableEq Turn] (es : List (Turn × Line)) (o : List (Turn × Nat × Line)) (e : Turn × Nat × Line) :
    e ∈ es.foldl (fun o e => takeOut e.1 o) o ↔ e ∈ o ∧ ∀ x ∈ es, e.1 ≠ x.1 := by
  induction es generalizing o with
  | nil => simp
  | cons x es ih => rw [List.foldl_cons, ih, mem_takeOut]; simp [and_assoc]

/-- What's put in is there, if no two of it have one turn, and what was there and has another turn stays. -/
theorem mem_with [DecidableEq Turn] (s : Nat) (es : List (Turn × Line)) (o : List (Turn × Nat × Line)) (e : Turn × Nat × Line)
    (one : ∀ t l l', (t, l) ∈ es → (t, l') ∈ es → l = l') :
    e ∈ es.foldl (fun o e => (e.1, s, e.2) :: takeOut e.1 o) o ↔
      (e.2.1 = s ∧ (e.1, e.2.2) ∈ es) ∨ (e ∈ o ∧ ∀ x ∈ es, e.1 ≠ x.1) := by
  induction es generalizing o with
  | nil => simp
  | cons x es ih =>
    have one' : ∀ t l l', (t, l) ∈ es → (t, l') ∈ es → l = l' :=
      fun t l l' h h' => one t l l' (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ h')
    rw [List.foldl_cons, ih _ one']
    obtain ⟨t, i, l⟩ := e
    obtain ⟨t', l'⟩ := x
    simp only [List.mem_cons, mem_takeOut, Prod.mk.injEq, forall_eq_or_imp]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨⟨rfl, rfl, rfl⟩ | ⟨h, n⟩, r⟩)
      · exact .inl ⟨rfl, .inr h⟩
      · exact .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      · exact .inr ⟨h, n, r⟩
    · rintro (⟨rfl, ⟨rfl, rfl⟩ | h⟩ | ⟨h, n, r⟩)
      · by_cases there : (t, l) ∈ es
        · exact .inl ⟨rfl, there⟩
        · refine .inr ⟨.inl ⟨rfl, rfl, rfl⟩, fun y hy e => there ?_⟩
          obtain ⟨t', l'⟩ := y
          have e : t = t' := e
          subst e
          have : l' = l := one t l' l (List.mem_cons_of_mem _ hy) List.mem_cons_self
          exact this ▸ hy
      · exact .inl ⟨rfl, h⟩
      · exact .inr ⟨.inr ⟨h, n⟩, r⟩

/-- **Theorem.** After a change of a session the order has each line that may run at its turn, and nothing else, if it had so before and
no two lines have one turn now. -/
theorem kept [DecidableEq Turn] {turnOf : σ → Line → Option Turn} {st : State σ Line Turn} (h : Kept turnOf st) (before : Apart turnOf st.of)
    (s : Nat) (x : σ × List Line) (after : Apart turnOf (change turnOf st s x).of) : Kept turnOf (change turnOf st s x) := by
  intro t i l
  have one : ∀ t l l', (t, l) ∈ turns turnOf x → (t, l') ∈ turns turnOf x → l = l' := by
    intro t l l' h h'
    rw [mem_turns] at h h'
    have a := after s s l l' t
    simp only [change, ite_true] at a
    exact (a h.1 h'.1 h.2 h'.2).2
  simp only [change]
  rw [mem_with s _ _ _ one, mem_without]
  by_cases is : i = s
  · subst is
    simp only [ite_true, true_and, mem_turns]
    constructor
    · rintro (h' | ⟨⟨there, gone⟩, _⟩)
      · exact h'
      · exact absurd rfl (gone (t, l) (mem_turns.2 ((h t i l).1 there)))
    · exact .inl
  · simp only [is, ite_false, false_and, false_or]
    constructor
    · rintro ⟨⟨there, _⟩, _⟩; exact (h t i l).1 there
    · intro its
      refine ⟨⟨(h t i l).2 its, fun y hy e => ?_⟩, fun y hy e => ?_⟩
      · obtain ⟨t', l'⟩ := y
        have e : t = t' := e
        subst e
        rw [mem_turns] at hy
        exact is (before i s l l' t its.1 hy.1 its.2 hy.2).1
      · obtain ⟨t', l'⟩ := y
        have e : t = t' := e
        subst e
        rw [mem_turns] at hy
        have a := after i s l l' t
        simp only [change, is, ite_false, ite_true] at a
        exact (a its.1 hy.1 its.2 hy.2).1

/-- What `State::new` makes: no session, and nothing in the order. -/
theorem of_none (turnOf : σ → Line → Option Turn) (d : σ) :
    Kept turnOf ({ of := fun _ => (d, []), order := [] } : State σ Line Turn) := by
  intro t s l; simp

/-- `State::queue` where the line is there, and `session_ends`: the session's state is `x` now and its lines are changed by `f`, each with
the turn that it had. -/
theorem kept_behind {turnOf : σ → Line → Option Turn} {st st' : State σ Line Turn} (f : Line → Line) (s : Nat) (x : σ)
    (h : Kept turnOf st) (as : st'.of = fun i => if i = s then (x, (st.of s).2.map f) else st.of i)
    (order : st'.order = st.order.map fun e => (e.1, e.2.1, if e.2.1 = s then f e.2.2 else e.2.2))
    (same : ∀ l ∈ (st.of s).2, turnOf x (f l) = turnOf (st.of s).1 l) : Kept turnOf st' := by
  intro t i l
  rw [order, as]
  simp only [List.mem_map, Prod.mk.injEq, Prod.exists]
  by_cases is : i = s
  · subst is
    simp only [ite_true, List.mem_map]
    constructor
    · rintro ⟨t', i', l', there, rfl, rfl, rfl⟩
      have its := (h t' i' l').1 there
      simp only [ite_true]
      exact ⟨⟨l', its.1, rfl⟩, (same l' its.1).trans its.2⟩
    · rintro ⟨⟨l', there, rfl⟩, turn⟩
      exact ⟨t, i, l', (h t i l').2 ⟨there, (same l' there).symm.trans turn⟩, rfl, rfl, by simp⟩
  · simp only [is, ite_false]
    constructor
    · rintro ⟨t', i', l', there, rfl, rfl, rfl⟩
      simp only [is, ite_false]
      exact (h t' i' l').1 there
    · intro its
      exact ⟨t, i, l, (h t i l).2 its, rfl, rfl, by simp [is]⟩

/-- A session without lines is taken out of the table: `d` stands for one that isn't there. -/
theorem kept_forget {turnOf : σ → Line → Option Turn} {st : State σ Line Turn} (h : Kept turnOf st) (s : Nat) (d : σ)
    (none : (st.of s).2 = []) :
    Kept turnOf { st with of := fun i => if i = s then (d, []) else st.of i } := by
  intro t i l
  by_cases is : i = s
  · subst is
    simp only [ite_true]
    rw [h t i l, none]
    simp
  · simp only [is, ite_false]
    exact h t i l

/-- The numbers of the tasks in all lines, `numbers` of each, are different, and below `n`, the next one. -/
def Numbered (numbers : Line → List Nat) (of : Nat → σ × List Line) (n : Nat) : Prop :=
  (∀ s, ∀ l ∈ (of s).2, ∀ k ∈ numbers l, k < n) ∧
    ∀ s s' l l' k, l ∈ (of s).2 → l' ∈ (of s').2 → k ∈ numbers l → k ∈ numbers l' → s = s' ∧ l = l'

/-- **Theorem.** So no two lines have one turn, which has the number of the line's first task. -/
theorem apart {turnOf : σ → Line → Option Turn} {numbers : Line → List Nat} {of : Nat → σ × List Line} {n : Nat} (number : Turn → Nat)
    (first : ∀ x l t, turnOf x l = some t → number t ∈ numbers l) (h : Numbered numbers of n) : Apart turnOf of :=
  fun s s' l l' t i i' u u' => h.2 s s' l l' (number t) i i' (first _ _ _ u) (first _ _ _ u')

/-- `State::queue` where the line isn't there: a new one, with the next number alone. -/
theorem queued_new {numbers : Line → List Nat} {of : Nat → σ × List Line} {n : Nat} (h : Numbered numbers of n) (s : Nat) (x : σ) (l : Line)
    (its : numbers l = [n]) : Numbered numbers (fun i => if i = s then (x, (of s).2 ++ [l]) else of i) (n + 1) := by
  have mem {i m} (h : m ∈ (if i = s then (x, (of s).2 ++ [l]) else of i).2) : m ∈ (of i).2 ∨ (i = s ∧ m = l) := by
    by_cases is : i = s
    · subst is; simpa using h
    · simp only [is, ite_false] at h; exact .inl h
  constructor
  · intro i m hm k hk
    rcases mem hm with hm | ⟨-, rfl⟩
    · exact Nat.lt_succ_of_lt (h.1 i m hm k hk)
    · rw [its] at hk; simp at hk; omega
  · intro i i' m m' k hm hm' hk hk'
    have new {j a} (e : a = l) (hk : k ∈ numbers a) (hb : j ∈ (of i).2 ∨ j ∈ (of i').2) (hj : k ∈ numbers j) : False := by
      rw [e, its] at hk
      have e : k = n := by simpa using hk
      rcases hb with hb | hb <;> (have := h.1 _ j hb k hj; omega)
    rcases mem hm with a | ⟨a, e⟩ <;> rcases mem hm' with a' | ⟨a', e'⟩
    · exact h.2 i i' m m' k a a' hk hk'
    · exact (new e' hk' (.inl a) hk).elim
    · exact (new e hk (.inr a') hk').elim
    · exact ⟨a.trans a'.symm, e.trans e'.symm⟩

/-- `State::queue` where the line `l` is there: the next number goes behind the others. -/
theorem queued_behind {numbers : Line → List Nat} {of : Nat → σ × List Line} {n : Nat} (h : Numbered numbers of n) (s : Nat) (x : σ)
    (l : Line) (inn : l ∈ (of s).2) (f : Line → Line) (its : numbers (f l) = numbers l ++ [n]) (others : ∀ m, m ≠ l → f m = m) :
    Numbered numbers (fun i => if i = s then (x, (of s).2.map f) else of i) (n + 1) := by
  -- each line now was one before, and has its numbers, but for `n` in `l`
  have mem {i m} (h : m ∈ (if i = s then (x, (of s).2.map f) else of i).2) :
      ∃ a ∈ (of i).2, (∀ k ∈ numbers m, k ∈ numbers a ∨ (k = n ∧ i = s ∧ a = l)) ∧ (i = s → f a = m) ∧ (i ≠ s → a = m) := by
    by_cases is : i = s
    · subst is
      simp only [ite_true, List.mem_map] at h
      obtain ⟨a, ha, rfl⟩ := h
      refine ⟨a, ha, fun k hk => ?_, fun _ => rfl, fun no => absurd rfl no⟩
      by_cases e : a = l
      · subst e
        rw [its] at hk
        rcases List.mem_append.1 hk with hk | hk
        · exact .inl hk
        · exact .inr ⟨by simpa using hk, rfl, rfl⟩
      · rw [others a e] at hk; exact .inl hk
    · simp only [is, ite_false] at h; exact ⟨m, h, fun _ hk => .inl hk, fun e => absurd e is, fun _ => rfl⟩
  constructor
  · intro i m hm k hk
    obtain ⟨a, ha, old, -⟩ := mem hm
    rcases old k hk with hk | ⟨rfl, -⟩
    · exact Nat.lt_succ_of_lt (h.1 i a ha k hk)
    · exact Nat.lt_succ_self _
  · intro i i' m m' k hm hm' hk hk'
    obtain ⟨a, ha, old, e, o⟩ := mem hm
    obtain ⟨a', ha', old', e', o'⟩ := mem hm'
    have one : i = i' ∧ a = a' := by
      rcases old k hk with hk | ⟨rfl, is, rfl⟩ <;> rcases old' k hk' with hk' | ⟨e', is', e⟩
      · exact h.2 i i' a a' k ha ha' hk hk'
      · subst e'; exact absurd (h.1 i a ha _ hk) (Nat.lt_irrefl _)
      · exact absurd (h.1 i' a' ha' _ hk') (Nat.lt_irrefl _)
      · exact ⟨is.trans is'.symm, e.symm⟩
    obtain ⟨rfl, rfl⟩ := one
    refine ⟨rfl, ?_⟩
    by_cases is : i = s
    · exact (e is).symm.trans (e' is)
    · exact (o is).symm.trans (o' is)

/-- `State::take`, `end_lines`, `count`: tasks are taken out, each line that's left being one of before with no other numbers. -/
theorem taken {numbers : Line → List Nat} {of : Nat → σ × List Line} {n : Nat} (h : Numbered numbers of n) (s : Nat) (x : σ)
    (f : Line → Option Line) (less : ∀ l m, f l = some m → ∀ k ∈ numbers m, k ∈ numbers l) :
    Numbered numbers (fun i => if i = s then (x, (of s).2.filterMap f) else of i) n := by
  have mem {i m} (h : m ∈ (if i = s then (x, (of s).2.filterMap f) else of i).2) :
      ∃ a ∈ (of i).2, (∀ k ∈ numbers m, k ∈ numbers a) ∧ (i = s → f a = some m) ∧ (i ≠ s → a = m) := by
    by_cases is : i = s
    · subst is
      simp only [ite_true, List.mem_filterMap] at h
      obtain ⟨a, ha, e⟩ := h
      exact ⟨a, ha, less a m e, fun _ => e, fun no => absurd rfl no⟩
    · simp only [is, ite_false] at h; exact ⟨m, h, fun _ hk => hk, fun e => absurd e is, fun _ => rfl⟩
  constructor
  · intro i m hm k hk
    obtain ⟨a, ha, l, -⟩ := mem hm
    exact h.1 i a ha k (l k hk)
  · intro i i' m m' k hm hm' hk hk'
    obtain ⟨a, ha, l, e, o⟩ := mem hm
    obtain ⟨a', ha', l', e', o'⟩ := mem hm'
    obtain ⟨rfl, rfl⟩ := h.2 i i' a a' k ha ha' (l k hk) (l' k hk')
    refine ⟨rfl, ?_⟩
    by_cases is : i = s
    · exact Option.some.inj ((e is).symm.trans (e' is))
    · exact (o is).symm.trans (o' is)

/-- **Theorem.** The first in order that `may` come (all lines, or a module's alone) is a line that may run, and comes before each other
such line of any session. -/
theorem first_is_the_next {turnOf : σ → Line → Option Turn} {st : State σ Line Turn} (h : Kept turnOf st)
    (le : Turn → Turn → Prop) (may : Nat → Line → Prop) {t : Turn} {s : Nat} {l : Line}
    (first : (t, s, l) ∈ st.order ∧ may s l ∧ ∀ e ∈ st.order, may e.2.1 e.2.2 → le t e.1) :
    (l ∈ (st.of s).2 ∧ turnOf (st.of s).1 l = some t ∧ may s l) ∧
      ∀ s' l' t', l' ∈ (st.of s').2 → turnOf (st.of s').1 l' = some t' → may s' l' → le t t' := by
  obtain ⟨there, m, least⟩ := first
  have its := (h t s l).1 there
  exact ⟨⟨its.1, its.2, m⟩, fun s' l' t' i u m' => least _ ((h t' s' l').2 ⟨i, u⟩) m'⟩

/-- **Theorem.** If none in the order may come, no line that may run is one that may come. -/
theorem none_is_none {turnOf : σ → Line → Option Turn} {st : State σ Line Turn} (h : Kept turnOf st) (may : Nat → Line → Prop)
    (none : ∀ e ∈ st.order, ¬ may e.2.1 e.2.2) :
    ∀ s l t, l ∈ (st.of s).2 → turnOf (st.of s).1 l = some t → ¬ may s l :=
  fun s l t i u => none _ ((h t s l).2 ⟨i, u⟩)

/-- **Control.** Where a session's state changes and its lines stay where they stood, the order is wrong: here one more task of the
session computes, so its line comes later than before. -/
theorem bug_a_line_stays_where_it_stood :
    let turnOf : Nat → Nat → Option (Nat × Nat) := fun compute number => some (compute, number)
    let st : State Nat Nat (Nat × Nat) := { of := fun _ => (0, [7]), order := [((0, 7), 0, 7)] }
    ((0, 7), 0, 7) ∈ st.order ∧ ¬ Kept turnOf { st with of := fun _ => (1, [7]) } := by
  refine ⟨by simp, fun h => ?_⟩
  have := (h (0, 7) 0 7).1 (by simp)
  simp at this

#print axioms kept
#print axioms kept_behind
#print axioms kept_forget
#print axioms of_none
#print axioms apart
#print axioms queued_new
#print axioms queued_behind
#print axioms taken
#print axioms first_is_the_next
#print axioms none_is_none
#print axioms bug_a_line_stays_where_it_stood

end TaskOrder
