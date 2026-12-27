import TasksAsLeans.Regroup

/-!
# Every end is one thing: what's left in the thread's lists is handed on

`handsOn φ i fs`: `φ` has changed the tasks (a value is stored, or nothing), the thread `i` stands at `fs`, and all that's in the lists on top is handed on up to
the first `sync` one, which begins. slean's `end_` is that, for a value (`end_some`), for a dead task and for what an outer end had left (`end_none`).
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {i : Thr}

/-- The lists up to the first `sync` one: there's none, or `ls0` are through by then and `l1` stands before it in its own. -/
theorem upTo_is : ∀ (ls : List (List Tid)), (Line.upTo s ls = (ls.flatten, none) ∧ ∀ u ∈ ls.flatten, s.isSync u = false) ∨
    ∃ ls0 l1 t q ls', ls = ls0 ++ (l1 ++ t :: q) :: ls' ∧ Line.upTo s ls = (ls0.flatten ++ l1, some (t, q :: ls')) ∧ (∀ u ∈ ls0.flatten ++ l1, s.isSync u = false) ∧ s.isSync t = true
  | [] => .inl ⟨rfl, by simp⟩
  | l :: ls => by
    obtain ⟨a, b, h1, h2, h3, h4⟩ := span_is (fun t => !s.isSync t) l
    have ha : ∀ u ∈ a, s.isSync u = false := fun u hu => by simpa using h3 u hu
    cases b with
    | cons t q =>
      right
      refine ⟨[], a, t, q, ls, by simp [h2], ?_, by simpa using ha, by simpa using h4 t q rfl⟩
      unfold Line.upTo; rw [h1]; rfl
    | nil =>
      have e : l = a := by rw [h2, List.append_nil]
      subst e
      rcases upTo_is ls with ⟨u1, u2⟩ | ⟨ls0, l1, t, q, ls', e, u1, u2, u3⟩
      · left
        refine ⟨by unfold Line.upTo; rw [h1, u1]; rfl, fun u hu => ?_⟩
        rw [List.flatten_cons] at hu
        exact (List.mem_append.mp hu).elim (ha u) (u2 u)
      · right
        refine ⟨l :: ls0, l1, t, q, ls', by rw [e]; rfl, by unfold Line.upTo; rw [h1, u1]; simp, fun u hu => ?_, u3⟩
        rw [List.flatten_cons, List.append_assoc] at hu
        exact (List.mem_append.mp hu).elim (ha u) (u2 u)

theorem through1_all {l : List Tid} {ls : List (List Tid)} (h : ∀ u ∈ (l :: ls).flatten, s.isSync u = false) : Line.through1 s (l :: ls) = true :=
  through1_none l ls fun u hu => h u (by rw [List.flatten_cons]; exact List.mem_append_left _ hu)

theorem through1_cut {ls0 : List (List Tid)} {l1 q : List Tid} {t : Tid} {ls' : List (List Tid)} (h : ∀ u ∈ ls0.flatten ++ l1, s.isSync u = false) (ht : s.isSync t = true) :
    Line.through1 s (ls0 ++ (l1 ++ t :: q) :: ls') = !ls0.isEmpty := by
  cases ls0 with
  | nil =>
    simp only [List.nil_append, Line.through1, List.isEmpty_nil, Bool.not_true]
    rw [Bool.eq_false_iff]; intro c
    have := List.all_eq_true.mp c t (by simp)
    rw [ht] at this; cases this
  | cons l ls0 =>
    simp only [List.cons_append, List.isEmpty_cons, Bool.not_false]
    exact through1_none l _ fun u hu => h u (List.mem_append_left _ (by rw [List.flatten_cons]; exact List.mem_append_left _ hu))

/-- The entry for what stands before a `sync` one, if there's anything. -/
def cutEntry (now : List Tid) : List Entry := if now.isEmpty then [] else [{ free := now, settle := false }]

/-- See above. -/
def handsOn (s : LSt M L V) (φ : Tid → Option (Task L V) → Option (Task L V)) (i : Thr) (fs : List (LFr L)) : Option (LSt M L V) :=
  let s1 : LSt M L V := { s with tasks := fun d => φ d (s.tasks d) }
  let below := (Line.left fs).2
  match Line.upTo s (Line.left fs).1 with
  | (now, some (t, rest)) => (s1.begins t).map fun a =>
      ((({ a.1 with line := a.1.line ++ cutEntry now } : LSt M L V).goes i (.runs (some t) a.2 :: (rest.map .hands ++ below))).tells (Line.through1 s (Line.left fs).1)).tellsEarly true
  | (now, none) =>
    let se := below.isEmpty && s.isWorker i
    some ((({ s1 with line := s.line ++ endEntry now se } : LSt M L V).goesAs i below (s.isWorker i && !se)).tells (Line.through1 s (Line.left fs).1))

theorem line_nil (a : LSt M L V) : ({ a with line := a.line ++ [] } : LSt M L V) = a := by cases a; simp

/-- The two forms of what `end_` does, once the table is what `φ` makes of it. -/
theorem end_forms (s1 : LSt M L V) (φ : Tid → Option (Task L V) → Option (Task L V)) (st : s1 = { s with tasks := fun d => φ d (s.tasks d) }) (gs : List (LFr L)) :
    (match Line.upTo s (Line.left gs).1 with
      | (now, some (t, rest)) => (s1.begins t).bind fun a =>
          some (((if now.isEmpty then a.1.goes i (.runs (some t) a.2 :: (rest.map .hands ++ (Line.left gs).2)) else
            ({ a.1 with line := a.1.line ++ [{ free := now, settle := false }] } : LSt M L V).goes i (.runs (some t) a.2 :: (rest.map .hands ++ (Line.left gs).2))).tells (Line.through1 s (Line.left gs).1)).tellsEarly true)
      | (now, none) =>
        if (now.isEmpty && !((Line.left gs).2.isEmpty && s.isWorker i)) = true then
          some ((s1.goesAs i (Line.left gs).2 (s.isWorker i && !((Line.left gs).2.isEmpty && s.isWorker i))).tells (Line.through1 s (Line.left gs).1)) else
          some ((({ s1 with line := s.line ++ [{ free := now, settle := (Line.left gs).2.isEmpty && s.isWorker i }] } : LSt M L V).goesAs i (Line.left gs).2
            (s.isWorker i && !((Line.left gs).2.isEmpty && s.isWorker i))).tells (Line.through1 s (Line.left gs).1))) = s.handsOn φ i gs := by
  subst st
  unfold handsOn
  rcases Line.upTo s (Line.left gs).1 with ⟨now, _ | ⟨t', rest⟩⟩
  · dsimp only
    unfold endEntry
    cases h : (now.isEmpty && !((Line.left gs).2.isEmpty && s.isWorker i)) with
    | true =>
      simp only [↓reduceIte, Option.some.injEq]
      congr 2; simp
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only
    cases (({ s with tasks := fun d => φ d (s.tasks d) } : LSt M L V).begins t') with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.bind_some, Option.some.injEq]
      unfold cutEntry
      cases h : now.isEmpty with
      | true => simp only [↓reduceIte, line_nil]
      | false => simp only [Bool.false_eq_true, ↓reduceIte]

/-- A task's end with a value, in one step. -/
theorem end_some {t : Tid} {x : Task L V} (hx : s.tasks t = some x) (v : V) (fs : List (LFr L)) :
    Line.end_ s i fs t (some v) = s.handsOn (endTasks t x v) i (.hands x.deps :: fs) := by
  have dp : s.depsOf t = x.deps := by simp [depsOf, hx]
  rw [← end_forms (s.stores t v) (endTasks t x v) (stores_tasks hx v), ← dp]
  have ln : (s.stores t v).line = s.line := by rw [stores_tasks hx]
  unfold Line.end_
  simp only [Option.isSome_some, ↓reduceIte]
  rcases Line.upTo s (Line.left (.hands (s.depsOf t) :: fs)).1 with ⟨now, _ | ⟨t', rest⟩⟩
  · dsimp only
  · rfl

/-- No value: a dead task's, or what an outer end had left. -/
theorem end_none (t : Tid) (fs : List (LFr L)) : Line.end_ s i fs t none = s.handsOn (fun _ y => y) i fs := by
  rw [← end_forms s (fun _ y => y) rfl]
  unfold Line.end_
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rcases Line.upTo s (Line.left fs).1 with ⟨now, _ | ⟨t', rest⟩⟩
  · dsimp only
  · rfl

end Tasks.LSt

#print axioms Tasks.LSt.upTo_is
#print axioms Tasks.LSt.end_some
#print axioms Tasks.LSt.end_none
