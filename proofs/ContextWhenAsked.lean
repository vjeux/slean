/-!
# A question's local context is read when it's asked for (spec 027 FR39, spec 006 FR19)

A question to the engine stands in a local context of Lean's. The engine has numbers for its variables, which it gives out as it meets them.
It used to read the whole context as the question began. Now it does when something first asks for it, and most questions ask for nothing: so
the variables get other numbers, and the context is read in the middle of a run that went into other contexts and binders before. This file
proves that a run finds the same in both, whatever it does and however it goes on by what it found (`late_is_early`).

A run is a tree (`Run`): it meets a variable, asks for the context without the binders that it opened or with them, goes into another context
and back, opens a binder and leaves it, and goes on by what it was told. It's told variables, not numbers: that this says all that a number
says is `number_is_the_variable`'s, since the numbers are only ever asked whether they are the same.

**What isn't here.**
- That nothing goes by the order of two numbers. They are sorted in one place, `Dec::fvar_closure`, whose lists are asked for what's in them.
- That Lean's local context stays what it was while the question runs: it's an object that nothing writes, held by `MetaCtx::homes`.
- That a run of another environment (`in_realization`) goes into the empty context first, by `MCtx::enter`: it's an `into` here.
- That all binders are there when somebody asks for them: a `match`'s alternatives are made just before, which reads nothing of the question's
  context (`MatchOfManyBranches.seen_the_same`).

| here | in the code | as read |
|---|---|---|
| `State`, `begin` | `ports/slean-meta-arena/src/lib.rs` `MCtx::reset_for_question` | `5be60b14` |
| `base` | `ports/slean-meta-arena/src/lib.rs` `Checker::base_lctx` | `285e763f` |
| `Step.current` | `ports/slean-meta-arena/src/lib.rs` `Checker::current_lctx` | `aa50ceb7` |
| the same: the binders after it | `ports/slean-meta-arena/src/lib.rs` `MCtx::with_binders` | `d72f4a1d` |
| `Run.into`, on the way in | `ports/slean-meta-arena/src/lib.rs` `MCtx::enter` | `05108aa5` |
| the same, on the way out | `ports/slean-meta-arena/src/lib.rs` `MCtx::leave` | `c72948b4` |
| `numbers` of the question's variables | `ports/slean-lean/src/meta/arena.rs` `MetaCtx::own_lctx` | `e2d42a0f` |
| `number` | `ports/slean-lean/src/meta/arena.rs` `Dec::fvar_ordinal` | `76c9af13` |
-/

namespace ContextWhenAsked

variable {V R : Type} [DecidableEq V]

/-! ## The numbers -/

/-- The variable `v`'s number, and the variables that have one after that, in the order in which they got it. -/
def number (met : List V) (v : V) : Nat × List V :=
  if v ∈ met then (met.idxOf v, met) else (met.length, met ++ [v])

/-- The numbers of `vs`, one after the other. -/
def numbers : List V → List V → List Nat × List V
  | met, [] => ([], met)
  | met, v :: vs =>
    let (n, met) := number met v
    let (ns, met) := numbers met vs
    (n :: ns, met)

theorem number_grows (met : List V) (v : V) : ∃ more, (number met v).2 = met ++ more := by
  unfold number; split
  · exact ⟨[], by simp⟩
  · exact ⟨[v], rfl⟩

/-- A number says which variable it is, and goes on saying it however many get one later. -/
theorem number_is_the_variable (met more : List V) (v : V) : ((number met v).2 ++ more)[(number met v).1]? = some v := by
  unfold number; split
  · next h =>
    have := List.idxOf_lt_length_of_mem h
    rw [List.getElem?_append_left this, List.getElem?_eq_getElem this, List.getElem_idxOf this]
  · simp

theorem numbers_grow (met vs : List V) : ∃ more, (numbers met vs).2 = met ++ more := by
  induction vs generalizing met with
  | nil => exact ⟨[], by simp [numbers]⟩
  | cons v vs ih =>
    obtain ⟨a, ha⟩ := number_grows met v
    obtain ⟨b, hb⟩ := ih (number met v).2
    exact ⟨a ++ b, by simp only [numbers]; rw [hb, ha, List.append_assoc]⟩

/-- The variables that the numbers `ns` say. -/
def said (met : List V) (ns : List Nat) : List (Option V) := ns.map (met[·]?)

theorem numbers_say (met vs more : List V) : said ((numbers met vs).2 ++ more) (numbers met vs).1 = vs.map some := by
  induction vs generalizing met more with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨a, ha⟩ := numbers_grow (number met v).2 vs
    simp only [numbers, said, List.map_cons, List.cons.injEq]
    refine ⟨?_, ih _ _⟩
    rw [ha, List.append_assoc]
    exact number_is_the_variable met (a ++ more) v

/-! ## A run -/

/-- What the engine does. A binder that it opens is one of its own, `Nat`; a context that it goes into is a metavariable's: its variables, and
the binders that were open there. -/
inductive Run (V R : Type) where
  | done (r : R)
  | meet (v : V) (next : Run V R)
  | base (next : List (Option V) → Run V R)
  | current (next : List (Option V) → List Nat → Run V R)
  | into (vars : List V) (binders : List Nat) (there : Run V R) (next : Run V R)
  | under (binder : Nat) (there : Run V R) (next : Run V R)

/-- Where the engine stands. `context`: the numbers of the variables of the context that it works in; `none`: that's the question's own, which
nothing has asked for. -/
structure State (V : Type) where
  met : List V
  context : Option (List Nat)
  binders : List Nat

/-- What a run finds, the results of its parts in order. `own`: the variables of the question's context. -/
def Run.run (own : List V) : Run V R → State V → List R × State V
  | done r, s => ([r], s)
  | meet v next, s => next.run own { s with met := (number s.met v).2 }
  | base next, s =>
    let s := asked own s
    (next (said s.met (s.context.getD []))).run own s
  | current next, s =>
    let s := asked own s
    (next (said s.met (s.context.getD [])) s.binders).run own s
  | into vars binders there next, s =>
    let (ns, met) := numbers s.met vars
    let (r, t) := there.run own ⟨met, some ns, binders⟩
    let (r', u) := next.run own { s with met := t.met }
    (r ++ r', u)
  | under b there next, s =>
    let (r, t) := there.run own { s with binders := s.binders ++ [b] }
    let (r', u) := next.run own { t with binders := s.binders }
    (r ++ r', u)
where
  /-- `base_lctx`: the question's context is read if it wasn't yet. -/
  asked (own : List V) (s : State V) : State V :=
    match s.context with
    | some _ => s
    | none => { s with context := some (numbers s.met own).1, met := (numbers s.met own).2 }

/-! ## Early and late -/

/-- The two states of one run: the same binders, and contexts that say the same variables, `none` being the question's own. -/
def Alike (own : List V) (s t : State V) : Prop :=
  s.binders = t.binders ∧ ∃ vs : List V, says s vs ∧ says t vs
where
  says (s : State V) (vs : List V) : Prop :=
    match s.context with
    | none => vs = own
    | some ns => said s.met ns = vs.map some

omit [DecidableEq V] in
/-- What numbers say, they say with more variables met, too. -/
theorem said_grows {met : List V} {ns : List Nat} {vs : List V} (h : said met ns = vs.map some) (more : List V) :
    said (met ++ more) ns = vs.map some := by
  rw [← h]
  apply List.map_congr_left
  intro n hn
  have : (met[n]?).isSome := by
    have hm : met[n]? ∈ vs.map some := h ▸ List.mem_map_of_mem hn
    obtain ⟨v, _, hv⟩ := List.mem_map.1 hm
    simp [← hv]
  have hn : n < met.length := by
    cases hlt : decide (n < met.length) with
    | true => exact of_decide_eq_true hlt
    | false => simp [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at this
  exact List.getElem?_append_left hn

omit [DecidableEq V] in
theorem says_grows {own : List V} {s : State V} {vs : List V} (h : Alike.says own s vs) {met : List V}
    (hm : ∃ more, met = s.met ++ more) : Alike.says own { s with met := met } vs := by
  obtain ⟨more, rfl⟩ := hm
  unfold Alike.says at h ⊢
  cases hc : s.context with
  | none => simpa [hc] using h
  | some ns => simpa [hc] using said_grows (by simpa [hc] using h) more

/-- After the question for the context it's there, and says what it said. -/
theorem asked_says {own : List V} {s : State V} {vs : List V} (h : Alike.says own s vs) :
    said (Run.run.asked own s).met ((Run.run.asked own s).context.getD []) = vs.map some ∧
      Alike.says own (Run.run.asked own s) vs ∧ (Run.run.asked own s).binders = s.binders ∧
      ∃ more, (Run.run.asked own s).met = s.met ++ more := by
  unfold Run.run.asked Alike.says at *
  cases hc : s.context with
  | none =>
    simp only [hc] at h ⊢
    subst h
    have := numbers_say s.met vs []
    simp only [List.append_nil] at this
    exact ⟨this, this, trivial, numbers_grow s.met vs⟩
  | some ns => simp only [hc] at h ⊢; exact ⟨h, h, trivial, [], by simp⟩

/-- A run leaves the context and the binders that it found, with more variables met. -/
theorem run_leaves (own : List V) (p : Run V R) (s : State V) :
    (p.run own s).2.binders = s.binders ∧ (∃ more, (p.run own s).2.met = s.met ++ more) ∧
      ∀ vs, Alike.says own s vs → Alike.says own (p.run own s).2 vs := by
  induction p generalizing s with
  | done r => exact ⟨rfl, ⟨[], by simp [Run.run]⟩, fun _ h => h⟩
  | meet v next ih =>
    obtain ⟨a, ha⟩ := number_grows s.met v
    obtain ⟨h1, ⟨b, hb⟩, h3⟩ := ih { s with met := (number s.met v).2 }
    refine ⟨h1, ⟨a ++ b, ?_⟩, fun vs h => h3 vs (says_grows h ⟨a, ha⟩)⟩
    simp only [Run.run]; rw [hb]; simp [ha]
  | base next ih =>
    obtain ⟨more, hm⟩ : ∃ more, (Run.run.asked own s).met = s.met ++ more := by
      unfold Run.run.asked; split
      · exact ⟨[], by simp⟩
      · exact numbers_grow s.met own
    have hb' : (Run.run.asked own s).binders = s.binders := by unfold Run.run.asked; split <;> rfl
    obtain ⟨h1, ⟨b, hb⟩, h3⟩ := ih _ (Run.run.asked own s)
    exact ⟨h1.trans hb', ⟨more ++ b, by simp only [Run.run]; rw [hb, hm, List.append_assoc]⟩,
      fun vs h => h3 vs (asked_says h).2.1⟩
  | current next ih =>
    obtain ⟨more, hm⟩ : ∃ more, (Run.run.asked own s).met = s.met ++ more := by
      unfold Run.run.asked; split
      · exact ⟨[], by simp⟩
      · exact numbers_grow s.met own
    have hb' : (Run.run.asked own s).binders = s.binders := by unfold Run.run.asked; split <;> rfl
    obtain ⟨h1, ⟨b, hb⟩, h3⟩ := ih _ _ (Run.run.asked own s)
    exact ⟨h1.trans hb', ⟨more ++ b, by simp only [Run.run]; rw [hb, hm, List.append_assoc]⟩,
      fun vs h => h3 vs (asked_says h).2.1⟩
  | «into» vars binders there next iht ihn =>
    obtain ⟨a, ha⟩ := numbers_grow s.met vars
    obtain ⟨_, ⟨b, hb⟩, _⟩ := iht ⟨(numbers s.met vars).2, some (numbers s.met vars).1, binders⟩
    have hmet : (there.run own ⟨(numbers s.met vars).2, some (numbers s.met vars).1, binders⟩).2.met = s.met ++ (a ++ b) := by
      rw [hb]; simp [ha]
    obtain ⟨h1, ⟨c, hc⟩, h3⟩ := ihn { s with met := (there.run own ⟨(numbers s.met vars).2, some (numbers s.met vars).1, binders⟩).2.met }
    refine ⟨h1, ⟨a ++ b ++ c, ?_⟩, fun vs h => h3 vs (says_grows h ⟨_, hmet⟩)⟩
    simp only [Run.run]; rw [hc]; simp [hmet]
  | under x there next iht ihn =>
    obtain ⟨_, ⟨b, hb⟩, h3⟩ := iht { s with binders := s.binders ++ [x] }
    obtain ⟨g1, ⟨c, hc⟩, g3⟩ := ihn { (there.run own { s with binders := s.binders ++ [x] }).2 with binders := s.binders }
    refine ⟨g1, ⟨b ++ c, ?_⟩, fun vs h => g3 vs ?_⟩
    · simp only [Run.run]; rw [hc]; simp [hb]
    · have := h3 vs (by simpa [Alike.says] using h)
      simpa [Alike.says] using this

/-- Two runs from states that are alike find the same. -/
theorem same_from_alike (own : List V) (p : Run V R) (s t : State V) (h : Alike own s t) : (p.run own s).1 = (p.run own t).1 := by
  induction p generalizing s t with
  | done r => rfl
  | meet v next ih =>
    obtain ⟨hb, vs, hs, ht⟩ := h
    exact ih _ _ ⟨hb, vs, says_grows hs (number_grows s.met v), says_grows ht (number_grows t.met v)⟩
  | base next ih =>
    obtain ⟨hb, vs, hs, ht⟩ := h
    obtain ⟨a1, a2, a3, _⟩ := asked_says hs
    obtain ⟨b1, b2, b3, _⟩ := asked_says ht
    simp only [Run.run, a1, b1]
    exact ih _ _ _ ⟨by rw [a3, b3, hb], vs, a2, b2⟩
  | current next ih =>
    obtain ⟨hb, vs, hs, ht⟩ := h
    obtain ⟨a1, a2, a3, _⟩ := asked_says hs
    obtain ⟨b1, b2, b3, _⟩ := asked_says ht
    simp only [Run.run, a1, b1, a3, b3, hb]
    exact ih _ _ _ _ ⟨by rw [a3, b3, hb], vs, a2, b2⟩
  | «into» vars binders there next iht ihn =>
    obtain ⟨hb, vs, hs, ht⟩ := h
    have inside : Alike own ⟨(numbers s.met vars).2, some (numbers s.met vars).1, binders⟩
        ⟨(numbers t.met vars).2, some (numbers t.met vars).1, binders⟩ :=
      ⟨rfl, vars, by simpa [Alike.says] using numbers_say s.met vars [], by simpa [Alike.says] using numbers_say t.met vars []⟩
    have grown (u : State V) : ∃ more, (there.run own ⟨(numbers u.met vars).2, some (numbers u.met vars).1, binders⟩).2.met = u.met ++ more := by
      obtain ⟨a, ha⟩ := numbers_grow u.met vars
      obtain ⟨_, ⟨b, hb⟩, _⟩ := run_leaves own there ⟨(numbers u.met vars).2, some (numbers u.met vars).1, binders⟩
      exact ⟨a ++ b, by rw [hb]; simp [ha]⟩
    have after (u : State V) (hu : Alike.says own u vs) :
        Alike.says own { u with met := (there.run own ⟨(numbers u.met vars).2, some (numbers u.met vars).1, binders⟩).2.met } vs :=
      says_grows hu (grown u)
    have next := ihn { s with met := (there.run own ⟨(numbers s.met vars).2, some (numbers s.met vars).1, binders⟩).2.met }
      { t with met := (there.run own ⟨(numbers t.met vars).2, some (numbers t.met vars).1, binders⟩).2.met }
      ⟨hb, vs, after s hs, after t ht⟩
    simp only [Run.run]
    rw [iht _ _ inside, next]
  | under x there next iht ihn =>
    obtain ⟨hb, vs, hs, ht⟩ := h
    have inside : Alike own { s with binders := s.binders ++ [x] } { t with binders := t.binders ++ [x] } :=
      ⟨by simp [hb], vs, by simpa [Alike.says] using hs, by simpa [Alike.says] using ht⟩
    have after (u : State V) (hu : Alike.says own u vs) :
        Alike.says own { (there.run own { u with binders := u.binders ++ [x] }).2 with binders := u.binders } vs := by
      have := (run_leaves own there { u with binders := u.binders ++ [x] }).2.2 vs (by simpa [Alike.says] using hu)
      simpa [Alike.says] using this
    simp only [Run.run]
    rw [iht _ _ inside, ihn _ _ ⟨by simp [hb], vs, after s hs, after t ht⟩]

/-- As a question begins: `met` are the variables that its terms had. -/
def begin (met : List V) : State V := ⟨met, none, []⟩

/-- The same, its context read at once. -/
def beginEarly (own met : List V) : State V := ⟨(numbers met own).2, some (numbers met own).1, []⟩

/-- **Theorem.** A run finds the same, whether its context is read as it begins or when something first asks for it. -/
theorem late_is_early (own met : List V) (p : Run V R) : (p.run own (begin met)).1 = (p.run own (beginEarly own met)).1 :=
  same_from_alike own p _ _ ⟨rfl, own, rfl, by simpa [Alike.says, beginEarly] using numbers_say met own []⟩

/-- **Control.** With an empty context in place of the one that wasn't read, a question for it is answered otherwise: that was the fault of a
question about a term without variables, whose reduction asked for an instance all the same (until Dec 28, 2026). -/
theorem bug_empty_context :
    ∃ p : Run Nat (List (Option Nat)), (p.run [7] ⟨[], some [], []⟩).1 ≠ (p.run [7] (beginEarly [7] [])).1 :=
  ⟨.base .done, by decide⟩

/-- **Control.** The numbers themselves do differ: read late, 7 comes after 9, which the run met before. -/
example : numbers [] [7] = ([0], [7]) ∧ numbers [9] [7] = ([1], [9, 7]) := by decide

#print axioms number_is_the_variable
#print axioms late_is_early
#print axioms bug_empty_context

end ContextWhenAsked
