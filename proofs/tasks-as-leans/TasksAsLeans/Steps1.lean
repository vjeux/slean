import TasksAsLeans.Drop
import TasksAsLeans.Begin

/-!
# All that a thread can do

`thread_done`: each step of a thread of slean's is a step of the same thread of official Lean's, with others' before and after it (`Done`), or nothing that
official Lean's state shows (`Stays`); of these a thread can do only a few in a row (`rank`).
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s1 : LSt M L V} {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}

/-- How many steps of a thread may come before the next one that official Lean's state shows. -/
def rankOf (P : Prog M L V) (s : LSt M L V) (h : LTh L) : Nat :=
  if h.waits.isNone then (if h.ready then 2 else 10) else match h.frames with
    | .runs c l :: _ => match P.act l with
      | .wait _ _ => if s.pool c then 3 else 1
      | _ => 1
    | _ => 1

def rank (s : LSt M L V) (P : Prog M L V) (i : Thr) : Nat := (s.threads i).elim 11 (rankOf P s)

theorem rank_le3 {h : LTh L} (hr : h.ready = true ∨ h.waits.isSome = true) : rankOf P s h ≤ 3 := by
  unfold rankOf
  split
  · next hw => rcases hr with hr | hr
               · simp [hr]
               · simp_all
  · split
    · split
      · split <;> omega
      · omega
    · omega

/-- A step in its own code. -/
theorem code_done (g : s.Inv P) (h : s.At i c l fs w) (na : ∀ s1, Line.step P s i = some s1 → s1.UnTold) (e : Line.step P s i = some s1) :
    Done P i s s1 ∨ (Stays P s s1 ∧ s1.rank P i < s.rank P i ∧ Passes i s s1) := by
  have hi : s.threads i = some { frames := .runs c l :: fs, worker := w } := h
  have R0 : s.rank P i = 2 := by unfold rank; rw [hi]; rfl
  have whole : ∀ {s2}, Line.step P s i = some s2 → Done P i s s2 → Done P i s s1 := fun h1 h2 => by rw [e] at h1; cases h1; exact h2
  have some_ : (∃ s2, Line.step P s i = some s2 ∧ Done P i s s2) → Done P i s s1 ∨ (Stays P s s1 ∧ s1.rank P i < s.rank P i ∧ Passes i s s1) := fun ⟨_, h1, h2⟩ => .inl (whole h1 h2)
  -- what slean's step is, by the code
  have e0 := e
  unfold Line.step at e0
  simp only [hi, Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at e0
  cases a : P.act l with
  | mem f =>
    simp only [a] at e0
    cases hf : f s.mem with
    | none => rw [hf] at e0; cases e0
    | some q => rw [hf] at e0; cases e0; exact .inl (mem_done g h a hf)
  | spawn kind code k => exact some_ (spawn_done g h a)
  | dep t1 kind code k =>
    cases hx : s.tasks t1 with
    | none => simp only [a, hx] at e0; cases e0
    | some x =>
      cases hv : x.val with
      | none =>
        have hn : x.val.isNone = true := by rw [hv]; rfl
        simp only [a, hx, Option.bind_some, hn, ↓reduceIte] at e0
        cases e0; exact .inl (dep_done g h a hx hv)
      | some v => exact some_ (dep_there_done g h a hx (by simp [hv]))
  | promise k => simp only [a] at e0; cases e0; exact .inl (promise_done g h a)
  | resolve t v k =>
    cases hp : (s.tasks t).any (·.promise) with
    | false => simp only [a, hp, Bool.not_false, ↓reduceIte] at e0; cases e0
    | true =>
      cases hh : s.has t with
      | true => simp only [a, hp, hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e0; cases e0; exact .inl (resolve_there_done g h a hh hp)
      | false => exact some_ (resolve_done g h a hp hh na)
  | peek t k => simp only [a] at e0; cases e0; exact .inl (peek_done g h a)
  | wait t k =>
    cases hv : (s.tasks t).bind (·.val) with
    | some v => simp only [a, hv] at e0; cases e0; exact .inl (wait_there_done g h a hv)
    | none =>
      cases hp : s.pool c with
      | true =>
        simp only [a, hv, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e0
        cases e0; exact .inl (lend_done g h a hv hp)
      | false =>
        simp only [a, hv, hp, Bool.not_false, ↓reduceIte] at e0
        cases e0
        obtain ⟨loc, gg⟩ := g.good
        refine .inr ⟨noWait_stays g h (.inl ⟨t, k, a, rfl, hp⟩), ?_, fun j n => .inl (by rw [← with1_is]; exact with1_past gg hi (by exact rfl) (by exact rfl) n)⟩
        rw [R0]
        unfold rank
        simp only [setThread, upd, ↓reduceIte, Option.elim_some, rankOf, Bool.false_eq_true, Option.isNone_some, a]
        have p1 : ({ s with threads := upd s.threads i (some { frames := .runs c l :: fs, worker := w, waits := some [t] }) } : LSt M L V).pool c = false := hp
        rw [p1]; decide
  | waitAny ts k =>
    cases hf : ts.find? s.has with
    | some t => simp only [a, hf] at e0; cases e0; exact .inl (waitAny_there_done g h a hf)
    | none =>
      simp only [a, hf] at e0; cases e0
      obtain ⟨loc, gg⟩ := g.good
      refine .inr ⟨noWait_stays g h (.inr ⟨k, a⟩), ?_, fun j n => .inl (by rw [← with1_is]; exact with1_past gg hi (by exact rfl) (by exact rfl) n)⟩
      rw [R0]
      unfold rank
      simp only [setThread, upd, ↓reduceIte, Option.elim_some, rankOf, Bool.false_eq_true, Option.isNone_some, a]
      decide
  | phase t k =>
    cases hh : s.has t with
    | true => simp only [a, hh, ↓reduceIte] at e0; cases e0; exact .inl (finished_done g h a hh)
    | false =>
      cases hx : s.tasks t with
      | none => simp only [a, hh, hx, Bool.false_eq_true, ↓reduceIte] at e0; cases e0
      | some x =>
        have hv : x.val = none := by
          unfold LSt.has at hh; rw [hx] at hh
          cases h : x.val with
          | none => rfl
          | some v => simp [h] at hh
        cases hc : x.code with
        | none =>
          simp only [a, hh, hx, Option.bind_some, Bool.false_eq_true, ↓reduceIte, hc, Option.isNone_none] at e0
          cases e0; exact .inl (phase_running_done g h a hx hv hc)
        | some q =>
          have e2 : x.code.isNone = false := by rw [hc]; simp
          simp only [a, hh, hx, Option.bind_some, Bool.false_eq_true, ↓reduceIte, e2] at e0
          cases hx2 : s.locked.tasks t with
          | none => rw [hx2] at e0; cases e0
          | some x2 =>
            rw [hx2] at e0; cases e0
            have hv2 : x2.val = none := by
              have q := (locked_keeps s).val t
              rw [hx, hx2] at q; exact q.trans hv
            exact .inl (phase_done g h a hx2 hv2)
  | cancel t k =>
    cases hx : s.tasks t with
    | none => simp only [a, hx] at e0; cases e0
    | some x =>
      cases hv : x.val with
      | none =>
        have hn : x.val.isSome = false := by rw [hv]; rfl
        simp only [a, hx, Option.bind_some, hn, Bool.false_eq_true, ↓reduceIte] at e0; cases e0; exact .inl (cancel_done g h a hx hv)
      | some v => simp only [a, hx, Option.bind_some, hv, Option.isSome_some, ↓reduceIte] at e0; cases e0; exact .inl (cancel_there_done g h a (by unfold LSt.has; simp [hx, hv]))
  | canceled k => simp only [a] at e0; cases e0; exact .inl (canceled_done g h a)
  | drop t k =>
    cases hx : s.tasks t with
    | none => simp only [a, hx] at e0; cases e0
    | some x =>
      cases hv : x.val with
      | some v => simp only [a, hx, Option.bind_some, hv, Option.isSome_some, Bool.true_or, ↓reduceIte] at e0; cases e0; exact .inl (drop_there_done g h a (by unfold LSt.has; simp [hx, hv]))
      | none =>
        cases hd : x.dead with
        | true => exact some_ (drop_dead g h a hx hd)
        | false => cases hc : x.code with
          | none => exact some_ (drop_begun g h a hx hv hd hc)
          | some q => exact some_ (drop_locked g h a hx hv hd (by simp [hc]))
  | ret v => cases c with
    | none => simp only [a] at e0; cases e0; exact .inl (over_done g h a).1
    | some t => exact some_ (ends_done g h (.inl a) na)
  | retTask t1 => cases c with
    | none => simp only [a] at e0; cases e0
    | some t => cases hv : (s.tasks t1).bind (·.val) with
      | none => simp only [a, hv] at e0; cases e0; exact .inl (gives_task_done g h a hv)
      | some v => exact some_ (ends_done g h (.inr ⟨t1, a, hv⟩) na)
  | shut k => simp only [a] at e0; cases e0; exact .inl (shut_done g h a)
  | join k =>
    simp only [a] at e0
    split at e0
    · next q => cases e0; exact .inl (join_done g h a q)
    · cases e0

/-- One that has waited goes on, if it has been told. -/
theorem waited_done (g : s.Inv P) {h : LTh L} (hi : s.threads i = some h) {ts : List Tid} (hw : h.waits = some ts) (hq : h.asked = false)
    (e : Line.step P s i = some s1) : Done P i s s1 ∨ (Stays P s s1 ∧ s1.rank P i < s.rank P i ∧ Passes i s s1) := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i h hi
  have w := ok.waits
  unfold WaitsOk at w; rw [hw] at w
  obtain ⟨c, l, fs, hf, _, w⟩ := w
  have e0 := e
  unfold Line.step at e0
  simp only [hi, Option.bind_eq_bind, Option.bind_some, hw, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at e0
  split at e0
  · cases e0
  · next q =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at q
    have hl : h.lends = false := q.2
    cases hf1 : ts.find? s.has with
    | none => simp only [hf1] at e0; cases e0
    | some t =>
      simp only [hf1, hf] at e0
      have R2 : ∀ l', (s.goes i (.runs c l' :: fs)).rank P i = 2 := fun l' => by
        unfold rank; simp only [LSt.goes, goesAs, upd, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, Option.elim_some, rankOf, Option.isNone_none]
      rcases w with ⟨t0, k, a, _⟩ | ⟨⟨k, a⟩, _⟩
      · cases hv : (s.tasks t).bind (·.val) with
        | none => simp only [a, hv] at e0; cases e0
        | some v =>
          simp only [a, hv] at e0; cases e0
          rcases woken_wait g hi hf hw hl hq a hf1 hv with q | ⟨hp, q⟩
          · exact .inl q
          · refine .inr ⟨q, ?_, fun j n => .inl (by rw [goes_with1 hi]; exact with1_past gg hi (by exact hl.symm) (by exact rfl) n)⟩
            rw [R2]
            unfold rank; rw [hi]
            simp only [Option.elim_some, rankOf, hw, hf, a, hp, Bool.false_eq_true, ↓reduceIte, Option.isNone_some]; decide
      · simp only [a] at e0
        cases e0
        exact .inl (woken_any g hi hf hw hl hq a hf1)

/-- **All that a thread can do.** `hq`: it doesn't wait for good. `na`: nobody who does is told by it. -/
theorem thread_done (g : s.Inv P) (hq : ∀ h, s.threads i = some h → h.asked = false) (na : ∀ s1, Line.step P s i = some s1 → s1.UnTold)
    (e : Line.step P s i = some s1) : Done P i s s1 ∨ (Stays P s s1 ∧ s1.rank P i < s.rank P i ∧ Passes i s s1) := by
  obtain ⟨loc, gg⟩ := g.good
  have some_ : (∃ s2, Line.step P s i = some s2 ∧ Done P i s s2) → Done P i s s1 ∨ (Stays P s s1 ∧ s1.rank P i < s.rank P i ∧ Passes i s s1) := fun ⟨_, h1, h2⟩ => by rw [e] at h1; cases h1; exact .inl h2
  cases hi : s.threads i with
  | none => unfold Line.step at e; simp [hi] at e
  | some h =>
    have ok := gg.thread i h hi
    cases hw : h.waits with
    | some ts => exact waited_done g hi hw (hq h hi) e
    | none =>
     cases hr : h.ready with
     | false =>
      have : Line.step P s i = some (s.setThread i { h with ready := true }) := by
        unfold Line.step; simp only [hi, Option.bind_eq_bind, Option.bind_some, hr, hw, Option.isNone_none, Bool.not_false, Bool.and_self, ↓reduceIte]; rfl
      rw [this] at e; cases e
      refine .inr ⟨ready_stays g hi, ?_, fun j n => .inl (by rw [← with1_is]; exact with1_past gg hi (by exact rfl) (by exact rfl) n)⟩
      have R0 : s.rank P i = 10 := by unfold rank; rw [hi]; simp [rankOf, hr, hw]
      rw [R0]
      have : (s.setThread i { h with ready := true }).rank P i ≤ 3 := by
        unfold rank; simp only [setThread, upd, ↓reduceIte, Option.elim_some]; exact rank_le3 (.inl rfl)
      omega
     | true =>
        have w := ok.waits
        unfold WaitsOk at w; rw [hw] at w
        have hh := plain_thread hw w hr
        cases hf : h.frames with
        | nil => exact absurd hf ok.more
        | cons f fs =>
          rw [hf] at hh
          cases f with
          | runs c l => exact code_done g (h := by rw [hh] at hi; exact hi) na e
          | hands q => exact some_ (leftOver_done g hi hr hw hf na)
          | looked t t1 l =>
            cases hx : s.tasks t with
            | none =>
              have := gg.onTop hi hw hf (.inl ⟨l, rfl⟩)
              obtain ⟨x, hx', _⟩ := gg.task t _ this.place
              rw [hx] at hx'; cases hx'
            | some x => cases hd : x.dead with
              | true => exact some_ (looked_dead g hi hr hw hf hx hd na)
              | false => exact some_ (looked_alive g hi hr hw hf hx hd)
          | starts t =>
            obtain ⟨x, hx, _⟩ := gg.task t _ (gg.runs_there hi (by rw [hf]; exact List.mem_cons_self ..))
            cases hd : x.dead with
            | true => exact some_ (starts_dead g hi hr hw hf hx hd na)
            | false => exact some_ (starts_alive g hi hr hw hf hx hd)
          | adds t t1 =>
            cases hy : s.tasks t1 with
            | none =>
              have e0 := e
              unfold Line.step at e0
              simp only [hi, Option.bind_eq_bind, Option.bind_some, hr, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hw, hf, hy] at e0
              cases e0
            | some y => cases hv : y.val with
              | none => exact some_ (adds_waits g hi hr hw hf hy hv)
              | some v =>
                have hh : s.has t1 = true := by unfold LSt.has; simp [hy, hv]
                cases sy : s.isSync t with
                | true => exact some_ (adds_sync g hi hr hw hf hh sy)
                | false => exact some_ (adds_late g hi hr hw hf hh sy)

end Tasks.LSt

#print axioms Tasks.LSt.thread_done
