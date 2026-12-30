import TasksAsLeans.Hands

/-!
# What a thread's step does to the counts, but for what it hands in

`step_counted`: nothing. (Each entry in the line says what's to be done yet, and the counts of a state have it in them.) But one that's dropped while it's queued counts no more.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s1 s2 S : LSt M L V} {i : Thr} {loc : Tid → Option Place} {ext : List Entry}

/-- From `s` to `s1` only the thread `i` has changed, as far as anything counts, and `ext` stands in the line more. -/
structure Own (i : Thr) (s s1 : LSt M L V) (ext : List Entry) : Prop where
  line : s1.line = s.line ++ ext
  rest : s1.queue = s.queue ∧ s1.made = s.made ∧ s1.max = s.max ∧ s1.shut = s.shut ∧ s.nextTask ≤ s1.nextTask
  others : ∀ j, j ≠ i → (s1.threads j).any (·.worker) = (s.threads j).any (·.worker) ∧ (s1.threads j).any (·.lends) = (s.threads j).any (·.lends) ∧
    (s1.threads j).any (fun h => h.worker && !h.lends) = (s.threads j).any (fun h => h.worker && !h.lends)
  worker : ((s1.threads i).any (·.worker)).toNat + s1.back + s1.coming = ((s.threads i).any (·.worker)).toNat + s.back + s.coming
  busy : ((s1.threads i).any (fun h => h.worker && !h.lends)).toNat + s1.back + s1.coming + s1.leaving = ((s.threads i).any (fun h => h.worker && !h.lends)).toNat + s.back + s.coming + s.leaving

namespace Own

theorem trans (g : Own i s s1 []) (k : Own i s1 s2 ext) : Own i s s2 ext := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := g.rest
  obtain ⟨t1, t2, t3, t4, t5⟩ := k.rest
  refine ⟨by rw [k.line, g.line, List.append_nil], ⟨t1.trans r1, t2.trans r2, t3.trans r3, t4.trans r4, Nat.le_trans r5 t5⟩, fun j n => ?_, k.worker.trans g.worker, k.busy.trans g.busy⟩
  obtain ⟨a1, a2, a3⟩ := g.others j n
  obtain ⟨b1, b2, b3⟩ := k.others j n
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩
theorem then_ (g : Own i s s1 ext) (k : Own i s1 s2 []) : Own i s s2 ext := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := g.rest
  obtain ⟨t1, t2, t3, t4, t5⟩ := k.rest
  refine ⟨by rw [k.line, g.line, List.append_nil], ⟨t1.trans r1, t2.trans r2, t3.trans r3, t4.trans r4, Nat.le_trans r5 t5⟩, fun j n => ?_, k.worker.trans g.worker, k.busy.trans g.busy⟩
  obtain ⟨a1, a2, a3⟩ := g.others j n
  obtain ⟨b1, b2, b3⟩ := k.others j n
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

/-- The tasks and the memory don't count. (Which queued ones live is `Dead`'s.) -/
theorem tasks (f : Tid → Option (Task L V)) (m : M) (n : Nat) : Own i s ({ s with tasks := f, mem := m, nextTask := s.nextTask + n } : LSt M L V) [] :=
  ⟨(List.append_nil _).symm, ⟨rfl, rfl, rfl, rfl, Nat.le_add_right _ _⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
theorem mem (m : M) : Own i s ({ s with mem := m } : LSt M L V) [] := ⟨(List.append_nil _).symm, ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
theorem refl : Own i s s [] := ⟨(List.append_nil _).symm, ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

end Own

/-- What stands in the line for these. -/
theorem coming_ext {s1 : LSt M L V} (h : s1.line = s.line ++ ext) : s1.coming = s.coming + (ext.filter (·.settle)).length ∧ s1.leaving = s.leaving + (ext.filter (·.waits)).length := by
  unfold coming leaving; rw [h, List.filter_append, List.filter_append, List.length_append, List.length_append]; exact ⟨rfl, rfl⟩

/-- **The thread `i` is another one,** and that and what it hands in go together: its end, or that it waits, is in the line, or it's one of those `b` who come back. -/
theorem Own.threadB {h0 : LTh L} (hi : s.threads i = some h0) (y : Option (LTh L)) (b : Nat) (e1 : (y.any (·.worker)).toNat + b + (ext.filter (·.settle)).length = h0.worker.toNat)
    (e2 : (y.any (fun h => h.worker && !h.lends)).toNat + b + (ext.filter (·.settle)).length + (ext.filter (·.waits)).length = (h0.worker && !h0.lends).toNat) :
    Own i s ({ s with threads := upd s.threads i y, line := s.line ++ ext, back := s.back + b } : LSt M L V) ext := by
  have c := coming_ext (s := s) (ext := ext) (s1 := ({ s with threads := upd s.threads i y, line := s.line ++ ext, back := s.back + b } : LSt M L V)) rfl
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, fun j n => ?_, ?_, ?_⟩
  · have : (upd s.threads i y) j = s.threads j := by simp [upd, n]
    show ((upd s.threads i y) j).any _ = _ ∧ ((upd s.threads i y) j).any _ = _ ∧ ((upd s.threads i y) j).any _ = _
    rw [this]; exact ⟨rfl, rfl, rfl⟩
  · rw [c.1]
    show (((upd s.threads i y) i).any _).toNat + (s.back + b) + _ = _
    simp only [upd, ↓reduceIte]; rw [hi, Option.any_some]; omega
  · rw [c.1, c.2]
    show (((upd s.threads i y) i).any _).toNat + (s.back + b) + _ + _ = _
    simp only [upd, ↓reduceIte]; rw [hi, Option.any_some]; omega
theorem Own.thread {h0 : LTh L} (hi : s.threads i = some h0) (y : Option (LTh L)) (e1 : (y.any (·.worker)).toNat + (ext.filter (·.settle)).length = h0.worker.toNat)
    (e2 : (y.any (fun h => h.worker && !h.lends)).toNat + (ext.filter (·.settle)).length + (ext.filter (·.waits)).length = (h0.worker && !h0.lends).toNat) :
    Own i s ({ s with threads := upd s.threads i y, line := s.line ++ ext } : LSt M L V) ext := Own.threadB hi y 0 e1 e2

theorem Own.thread0 {h0 : LTh L} (hi : s.threads i = some h0) (y : Option (LTh L)) (e1 : (y.any (·.worker)).toNat = h0.worker.toNat)
    (e2 : (y.any (fun h => h.worker && !h.lends)).toNat = (h0.worker && !h0.lends).toNat) : Own i s ({ s with threads := upd s.threads i y } : LSt M L V) [] := by
  have o := Own.thread (ext := []) hi y (by simpa using e1) (by simpa using e2)
  rw [List.append_nil] at o; exact o

/-- It goes on, with something left to do. -/
theorem Own.goes {h0 : LTh L} (hi : s.threads i = some h0) (hl : h0.lends = false) {f : LFr L} {fs : List (LFr L)} : Own i s (s.goes i (f :: fs)) [] := by
  refine Own.thread0 hi _ ?_ ?_ <;> simp [isWorker, hi, hl]
/-- And with an entry in the line that isn't its end. -/
theorem Own.goesOn {h0 : LTh L} (hi : s.threads i = some h0) (hl : h0.lends = false) {f : LFr L} {fs : List (LFr L)} {e : Entry} (h1 : e.settle = false) (h2 : e.waits = false) :
    Own i s (({ s with line := s.line ++ [e] } : LSt M L V).goes i (f :: fs)) [e] := by
  refine Own.thread hi _ ?_ ?_ <;> simp [isWorker, hi, hl, h1, h2]

theorem Own.tells (b : Bool) : Own i s (s.tells b) [] := by
  unfold LSt.tells; split
  · have th : ∀ (p : LTh L → Bool), (∀ h, p { h with told := true } = p h) → ∀ j, (((s.threads j).map fun h => if h.waits.any (·.any s.has) then { h with told := true } else h).any p) = (s.threads j).any p := fun p hp j => by
      cases s.threads j with
      | none => rfl
      | some h => simp only [Option.map_some, Option.any_some]; split; exact hp h; rfl
    exact ⟨(List.append_nil _).symm, ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, fun j _ => ⟨th (fun h => h.worker) (fun _ => rfl) j, th (fun h => h.lends) (fun _ => rfl) j, th (fun h => h.worker && !h.lends) (fun _ => rfl) j⟩,
      congrArg (fun b : Bool => b.toNat + s.back + s.coming) (th (fun h => h.worker) (fun _ => rfl) i), congrArg (fun b : Bool => b.toNat + s.back + s.coming + s.leaving) (th (fun h => h.worker && !h.lends) (fun _ => rfl) i)⟩
  · exact .refl
theorem Own.tellsEarly (b : Bool) : Own i s (s.tellsEarly b) [] := by
  unfold LSt.tellsEarly; split
  · have th : ∀ (p : LTh L → Bool), (∀ h, p { h with told := true } = p h) → ∀ j, (((s.threads j).map fun h => if h.waits.any (·.any s.has) && !h.lends then { h with told := true } else h).any p) = (s.threads j).any p := fun p hp j => by
      cases s.threads j with
      | none => rfl
      | some h => simp only [Option.map_some, Option.any_some]; split; exact hp h; rfl
    exact ⟨(List.append_nil _).symm, ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, fun j _ => ⟨th (fun h => h.worker) (fun _ => rfl) j, th (fun h => h.lends) (fun _ => rfl) j, th (fun h => h.worker && !h.lends) (fun _ => rfl) j⟩,
      congrArg (fun b : Bool => b.toNat + s.back + s.coming) (th (fun h => h.worker) (fun _ => rfl) i), congrArg (fun b : Bool => b.toNat + s.back + s.coming + s.leaving) (th (fun h => h.worker && !h.lends) (fun _ => rfl) i)⟩
  · exact .refl

/-! ## Which of them live -/

/-- Nobody dies. -/
def Dead (s s1 : LSt M L V) : Prop := ∀ u x, s.tasks u = some x → ∃ y, s1.tasks u = some y ∧ y.dead = x.dead

namespace Dead
theorem refl : Dead s s := fun _ x hx => ⟨x, hx, rfl⟩
theorem trans (g : Dead s s1) (k : Dead s1 s2) : Dead s s2 := fun u x hx => by
  obtain ⟨y, hy, e⟩ := g u x hx
  obtain ⟨z, hz, e'⟩ := k u y hy
  exact ⟨z, hz, e'.trans e⟩
theorem same (h : s1.tasks = s.tasks) : Dead s s1 := fun _ x hx => ⟨x, by rw [h]; exact hx, rfl⟩
theorem set {t : Tid} {y : Task L V} (h : ∀ x, s.tasks t = some x → y.dead = x.dead) : Dead s (s.setTask t y) := fun u x hx => by
  simp only [setTask, upd]; split
  · next e => subst e; exact ⟨y, rfl, h x hx⟩
  · exact ⟨x, hx, rfl⟩
theorem new_ {x : Task L V} (h : s.tasks s.nextTask = none) : Dead s (({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask x) :=
  (same rfl : Dead s ({ s with nextTask := s.nextTask + 1 } : LSt M L V)).trans (set fun y hy => by rw [show ({ s with nextTask := s.nextTask + 1 } : LSt M L V).tasks = s.tasks from rfl, h] at hy; cases hy)
theorem begins {t : Tid} {l : L} (h : s.begins t = some (s1, l)) : Dead s s1 := by
  simp only [LSt.begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, ⟨f, c⟩, _, h⟩ := h
  cases h; exact set fun y hy => by rw [hx] at hy; cases hy; rfl
theorem tells (b : Bool) : Dead s (s.tells b) := by unfold LSt.tells; split <;> exact same rfl
theorem tellsEarly (b : Bool) : Dead s (s.tellsEarly b) := by unfold LSt.tellsEarly; split <;> exact same rfl
end Dead

theorem Own.set (t : Tid) (x : Task L V) : Own i s (s.setTask t x) [] := Own.tasks (s := s) (upd s.tasks t (some x)) s.mem 0
theorem Own.new_ (x : Task L V) : Own i s (({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask x) [] := Own.tasks (s := s) (upd s.tasks s.nextTask (some x)) s.mem 1
theorem Own.begins {t : Tid} {l : L} (h : s.begins t = some (s1, l)) : Own i s s1 [] ∧ s1.threads = s.threads ∧ s1.line = s.line := by
  simp only [LSt.begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, ⟨f, c⟩, _, h⟩ := h
  cases h; exact ⟨.set t _, rfl, rfl⟩

/-! ## A step -/

/-- What a step hands in: nothing, or one entry. -/
def Handed1 (ext : List Entry) : Prop := ext = [] ∨ ∃ e, ext = [e] ∧ (e.waits = true → e.settle = false ∧ e.free = [])

/-- What a step of `i`'s from `s` to `s1` is for the counts. -/
def Counts1 (i : Thr) (s s1 : LSt M L V) : Prop := ∃ ext, Own i s s1 ext ∧ Dead s s1 ∧ Handed1 ext

theorem Counts1.after (g : Own i s s1 []) (d : Dead s s1) (k : Counts1 i s1 s2) : Counts1 i s s2 := by
  obtain ⟨ext, o, d', h⟩ := k; exact ⟨ext, g.trans o, d.trans d', h⟩
theorem Counts1.then_ (k : Counts1 i s s1) (g : Own i s1 s2 []) (d : Dead s1 s2) : Counts1 i s s2 := by
  obtain ⟨ext, o, d', h⟩ := k; exact ⟨ext, o.then_ g, d'.trans d, h⟩
theorem Counts1.goes {h0 : LTh L} (hi : s.threads i = some h0) (hl : h0.lends = false) {f : LFr L} {fs : List (LFr L)} : Counts1 i s (s.goes i (f :: fs)) := ⟨[], .goes hi hl, .same rfl, .inl rfl⟩
theorem Counts1.goesOn {h0 : LTh L} (hi : s.threads i = some h0) (hl : h0.lends = false) {f : LFr L} {fs : List (LFr L)} {e : Entry} (h1 : e.settle = false) (h2 : e.waits = false) :
    Counts1 i s (({ s with line := s.line ++ [e] } : LSt M L V).goes i (f :: fs)) := ⟨[e], .goesOn hi hl h1 h2, .same rfl, .inr ⟨e, rfl, fun h => by rw [h2] at h; cases h⟩⟩

/-- All that's handed on. -/
theorem Counts1.handsOn {φ : Tid → Option (Task L V) → Option (Task L V)} {h0 : LTh L} (hi : s.threads i = some h0) (hl : h0.lends = false)
    (hφ : ∀ t x, s.tasks t = some x → ∃ x', φ t (some x) = some x' ∧ x'.dead = x.dead) {fs : List (LFr L)} (h : s.handsOn φ i fs = some s1) : Counts1 i s s1 := by
  obtain ⟨S, hS⟩ : ∃ S : LSt M L V, S = { s with tasks := fun d => φ d (s.tasks d) } := ⟨_, rfl⟩
  have o0 : Own i s S [] := by rw [hS]; exact Own.tasks (s := s) (fun d => φ d (s.tasks d)) s.mem 0
  have d0 : Dead s S := fun t x hx => by obtain ⟨x', h1, h2⟩ := hφ t x hx; exact ⟨x', by rw [hS]; dsimp only; rw [hx]; exact h1, h2⟩
  have hi0 : S.threads i = some h0 := by rw [hS]; exact hi
  have l0 : S.line = s.line := by rw [hS]
  have w0 : s.isWorker i = h0.worker := by unfold isWorker; rw [hi]; rfl
  unfold LSt.handsOn at h
  rw [← hS] at h
  generalize Line.upTo s (Line.left fs).1 = u at h
  rcases u with ⟨now, _ | ⟨t, rest⟩⟩
  · dsimp only at h
    simp only [Option.some.injEq] at h
    rw [← h, ← l0, w0]
    refine Counts1.then_ (.after o0 d0 ?_) (.tells _) (.tells _)
    refine ⟨endEntry now ((Line.left fs).2.isEmpty && h0.worker), Own.thread hi0 _ ?_ ?_, .same rfl, ?_⟩
    · unfold endEntry
      cases h1 : (Line.left fs).2.isEmpty <;> cases h2 : h0.worker <;> cases h3 : now.isEmpty <;> simp
    · unfold endEntry
      rw [hl]
      cases h1 : (Line.left fs).2.isEmpty <;> cases h2 : h0.worker <;> cases h3 : now.isEmpty <;> simp
    · unfold endEntry; split
      · exact .inl rfl
      · exact .inr ⟨_, rfl, fun h => (by cases h)⟩
  · dsimp only at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨b1, b2, b3⟩ := Own.begins (i := i) ha
    rw [← h]
    refine Counts1.then_ (Counts1.then_ (.after (o0.trans b1) (d0.trans (.begins ha)) ?_) (.tells _) (.tells _)) (.tellsEarly _) (.tellsEarly _)
    unfold cutEntry; split
    · rw [line_nil]; exact .goes (b2 ▸ hi0) hl
    · exact .goesOn (b2 ▸ hi0) hl rfl rfl

theorem Counts1.end_ {h0 : LTh L} (hi : s.threads i = some h0) (hl : h0.lends = false) {fs : List (LFr L)} {t : Tid} {v : Option V} (ht : v.isSome = true → (s.tasks t).isSome = true)
    (h : Line.end_ s i fs t v = some s1) : Counts1 i s s1 := by
  cases v with
  | none => rw [end_none] at h; exact .handsOn hi hl (fun _ x _ => ⟨x, rfl, rfl⟩) h
  | some v =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (ht rfl)
    rw [end_some hx] at h
    refine .handsOn hi hl (fun u y hy => ?_) h
    by_cases q : u = t
    · subst q; rw [hx] at hy; cases hy
      obtain ⟨z, a1, _, _, a2⟩ := endTasks_own (t := u) (x := x) v (some x); exact ⟨z, a1, a2⟩
    · obtain ⟨z, a1, _, _, a2, _⟩ := endTasks_other (x := x) v q y; exact ⟨z, a1, a2⟩

theorem Counts1.same {h0 : LTh L} (hi : s.threads i = some h0) (y : LTh L) (e1 : y.worker = h0.worker) (e2 : y.lends = h0.lends) : Counts1 i s (s.setThread i y) :=
  ⟨[], Own.thread0 hi _ (by simp [e1]) (by simp [e1, e2]), .same rfl, .inl rfl⟩

/-- **A step does nothing to the counts but for what it hands in:** a task's drop apart, and the process's end, which is `Queue::ends`. -/
theorem step_counts (gi : s.Inv P) (hl : s.line = []) (e : Line.step P s i = some s1) (ns : ∀ c l fs w, s.At i c l fs w → (∀ k, P.act l ≠ .shut k) ∧ ∀ t k, P.act l ≠ .drop t k) : Counts1 i s s1 := by
  obtain ⟨loc, g⟩ := gi.good
  have lk : s.locked = s := by unfold LSt.locked; rw [hl]; rfl
  have fresh := (g.unused (Nat.le_refl s.nextTask)).2.1
  unfold Line.step at e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨h, hi, e⟩ := e
  have ok := g.thread i h hi
  cases hw : h.waits with
  | some ts =>
    simp only [hw, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at e
    split at e
    · cases e
    · next hn =>
      have hle : h.lends = false := by cases q : h.lends with | false => rfl | true => simp [q] at hn
      split at e
      · split at e
        · cases e; exact .goes (by exact hi) hle
        · cases e; exact .goes (by exact hi) hle
        · cases e
      · cases e
  | none =>
   have ww := ok.waits; unfold WaitsOk at ww; rw [hw] at ww
   have hle := ww.1
   split at e
   · cases e; exact (.same hi _ rfl rfl)
   · next hr0 =>
    have hr : h.ready = true := by cases h1 : h.ready with | true => rfl | false => simp [h1, hw] at hr0
    simp only [hw] at e
    cases hf : h.frames with
    | nil => rw [hf] at e; cases e
    | cons f fs =>
      simp only [hf] at e
      have st := ok.stack; rw [hf] at st
      cases f with
      | hands q => exact (.end_ hi hle (fun h => by cases h) e)
      | looked t t1 l =>
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨x, hx, e⟩ := e
        split at e
        · exact .end_ hi hle (fun h => by cases h) e
        · cases e; exact .after (.set t _) (.set fun y hy => by rw [hx] at hy; cases hy; rfl) (.goes (by exact hi) hle)
      | starts t =>
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨x, hx, e⟩ := e
        split at e
        · exact .end_ hi hle (fun h => by cases h) e
        · simp only [Option.bind_eq_some_iff] at e
          obtain ⟨a, ha, e⟩ := e
          obtain ⟨b1, b2, b3⟩ := Own.begins (i := i) ha
          cases e; exact .after b1 (.begins ha) (.goes (by rw [b2]; exact hi) hle)
      | adds t t1 =>
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨y, hy, e⟩ := e
        split at e
        · cases e
          obtain ⟨S, hS⟩ : ∃ S : LSt M L V, S = s.setTask t1 { y with deps := t :: y.deps } := ⟨_, rfl⟩
          have o1 : Own i s S [] := by rw [hS]; exact .set t1 _
          have d1 : Dead s S := by rw [hS]; exact .set fun z hz => by rw [hy] at hz; cases hz; rfl
          have hi' : S.threads i = some h := by rw [hS]; exact hi
          have bk : S.back = s.back := by rw [hS]; rfl
          rw [← hS, ← bk]
          refine .after o1 d1 ?_
          have o := Own.threadB (ext := []) hi' (if fs.isEmpty then none else some { frames := fs, worker := h.worker }) (if fs.isEmpty && h.worker then 1 else 0)
            (by cases fs.isEmpty <;> cases h.worker <;> rfl) (by rw [hle]; cases fs.isEmpty <;> cases h.worker <;> rfl)
          rw [List.append_nil] at o
          refine ⟨[], ?_, .same rfl, .inl rfl⟩
          have wk : S.isWorker i = h.worker := by unfold isWorker; rw [hi']; rfl
          have q : S.goes i fs = { S with threads := upd S.threads i (if fs.isEmpty then none else some { frames := fs, worker := h.worker }) } := by unfold LSt.goes LSt.goesAs; rw [wk]
          have q2 : (if (fs.isEmpty && h.worker) = true then S.back + 1 else S.back) = S.back + (if fs.isEmpty && h.worker then 1 else 0) := by split <;> rfl
          rw [q, q2]; exact o
        · split at e
          · simp only [Option.bind_eq_some_iff] at e
            obtain ⟨a, ha, e⟩ := e
            obtain ⟨b1, b2, b3⟩ := Own.begins (i := i) ha
            cases e; exact .after b1 (.begins ha) (.goes (by rw [b2]; exact hi) hle)
          · cases e
            refine ⟨[{ free := [t], settle := fs.isEmpty && h.worker, late := true }], Own.thread hi _ ?_ ?_, .same rfl, .inr ⟨_, rfl, fun h => (by cases h)⟩⟩
            · cases fs.isEmpty <;> cases h.worker <;> rfl
            · rw [hle]; cases fs.isEmpty <;> cases h.worker <;> rfl
      | runs c l =>
        have its : ∀ t, c = some t → (s.tasks t).isSome = true := fun t e => by
          obtain ⟨x, hx, _⟩ := g.task t _ (g.runs_there hi (by rw [hf, e]; exact List.mem_cons_self ..)); rw [hx]; rfl
        have hh := plain_thread hw ww hr
        rw [hf] at hh
        have at_ : s.At i c l fs h.worker := hi.trans (congrArg some hh)
        simp only at e
        cases a : P.act l <;> simp only [a] at e
        case mem f =>
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨⟨m, l'⟩, _, e⟩ := e
          cases e; exact (.after (.mem m) (.same rfl) (.goes (by exact hi) hle))
        case spawn kind code k =>
          split at e
          · simp only [Option.bind_eq_some_iff] at e
            obtain ⟨a, ha, e⟩ := e
            obtain ⟨b1, b2, b3⟩ := Own.begins (i := i) ha
            cases e; exact .after ((Own.new_ _).trans b1) ((Dead.new_ fresh).trans (.begins ha)) (.goes (by rw [b2]; exact hi) hle)
          · cases e; exact .after (Own.new_ _) (Dead.new_ fresh) (.goesOn (by exact hi) hle rfl rfl)
        case dep t1 kind code k =>
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨x, hx, e⟩ := e
          split at e
          · cases e
            refine .after ((Own.new_ _).trans (Own.set t1 _)) ((Dead.new_ fresh).trans (.set fun y hy => ?_)) (.goes (by exact hi) hle)
            have ne : t1 ≠ s.nextTask := fun e => by rw [e, fresh] at hx; cases hx
            simp only [LSt.setTask, upd, ne, ↓reduceIte] at hy
            rw [hx] at hy; cases hy; rfl
          · split at e
            · simp only [Option.bind_eq_some_iff] at e
              obtain ⟨a, ha, e⟩ := e
              obtain ⟨b1, b2, b3⟩ := Own.begins (i := i) ha
              cases e; exact .after ((Own.new_ _).trans b1) ((Dead.new_ fresh).trans (.begins ha)) (.goes (by rw [b2]; exact hi) hle)
            · cases e; exact .after (Own.new_ _) (Dead.new_ fresh) (.goesOn (by exact hi) hle rfl rfl)
        case promise k => cases e; exact (.after (Own.new_ _) (Dead.new_ fresh) (.goes (by exact hi) hle))
        case resolve t v k =>
          split at e
          · cases e
          · next hp =>
            split at e
            · cases e; exact .goes (by exact hi) hle
            · exact .end_ hi hle (fun _ => by cases h : s.tasks t with | none => simp [h] at hp | some _ => rfl) e
        case peek t k => cases e; exact (.goes (by exact hi) hle)
        case wait t k =>
          split at e
          · cases e; exact .goes (by exact hi) hle
          · split at e
            · cases e; exact .same hi _ rfl hle.symm
            · next hp =>
              have wk := (g.pool_worker at_ (by simpa using hp)).2
              cases e
              exact ⟨[{ free := [], settle := false, waits := true }], Own.thread hi _ (by simp) (by simp [wk, hle]), .same rfl, .inr ⟨_, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
        case waitAny ts k =>
          split at e
          · cases e; exact .goes (by exact hi) hle
          · cases e; exact .same hi _ rfl rfl
        case phase t k =>
          split at e
          · cases e; exact .goes (by exact hi) hle
          · simp only [Option.bind_eq_some_iff] at e
            obtain ⟨x, _, e⟩ := e
            split at e
            · cases e; exact .goes (by exact hi) hle
            · simp only [Option.bind_eq_some_iff] at e
              obtain ⟨x2, _, e⟩ := e
              rw [lk] at e
              cases e; exact .goes (by exact hi) hle
        case cancel t k =>
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨x, hx, e⟩ := e
          split at e
          · cases e; exact .goes (by exact hi) hle
          · cases e; exact .after (.set t _) (.set fun y hy => by rw [hx] at hy; cases hy; rfl) (.goes (by exact hi) hle)
        case canceled k => cases e; exact (.goes (by exact hi) hle)
        case drop t k => exact absurd a ((ns c l fs h.worker at_).2 t k)
        case ret v =>
          split at e
          · next hc =>
            cases e
            obtain ⟨q1, q2⟩ := st
            have wk : h.worker = false := by rw [ok.worker, q2]; rfl
            refine ⟨[], ?_, .same rfl, .inl rfl⟩
            rw [q1]; exact Own.thread0 hi _ (by rw [wk]; rfl) (by rw [wk]; rfl)
          · next t => exact .end_ hi hle (fun _ => its t rfl) e
        case retTask t1 =>
          split at e
          · cases e
          · next t _ _ => exact .end_ hi hle (fun _ => its t rfl) e
          · cases e; exact .goes (by exact hi) hle
        case shut k => exact absurd a ((ns c l fs h.worker at_).1 k)
        case join k =>
          rw [lk] at e
          split at e
          · cases e; exact .goes (by exact hi) hle
          · cases e

/-- **A task that's dropped:** nothing happens if it has a value or is dead, and else it's dead, with those that wait for it. -/
theorem drop_counts {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} {t : Tid} {k : L} (hl : s.line = []) (h : s.At i c l fs w) (a : P.act l = .drop t k) (e : Line.step P s i = some s1) :
    ∃ x, s.tasks t = some x ∧ (((x.val.isSome || x.dead) = true ∧ Counts1 i s s1) ∨
      (x.val = none ∧ x.dead = false ∧ Own i s s1 [] ∧ s1.line = [] ∧ s1.tasks = fun d => dies t x d (s.tasks d))) := by
  have lk : s.locked = s := by unfold LSt.locked; rw [hl]; rfl
  have hi : s.threads i = some { frames := .runs c l :: fs, worker := w } := h
  unfold Line.step at e
  simp only [hi, Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, a] at e
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨x, hx, e⟩ := e
  rw [lk] at e
  refine ⟨x, hx, ?_⟩
  have dr : ∀ {s2 : LSt M L V}, ¬ (x.val.isSome || x.dead) = true → some (({ s.setTask t { x with dead := true, canceled := true, code := none, deps := [] } with
      tasks := fun d => ((s.setTask t { x with dead := true, canceled := true, code := none, deps := [] }).tasks d).map fun y => if x.deps.contains d then { y with dead := true, code := none } else y } : LSt M L V).goes i (.runs c k :: fs)) = some s2 →
      x.val = none ∧ x.dead = false ∧ Own i s s2 [] ∧ s2.line = [] ∧ s2.tasks = fun d => dies t x d (s.tasks d) := fun {s2} n e => by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at n
    simp only [Option.some.injEq] at e
    refine ⟨n.1, n.2, ?_, ?_, ?_⟩
    · rw [← e]
      exact (Own.tasks (s := s) (fun d => ((s.setTask t { x with dead := true, canceled := true, code := none, deps := [] }).tasks d).map fun y => if x.deps.contains d then { y with dead := true, code := none } else y) s.mem 0).then_ (.goes (by exact hi) rfl)
    · rw [← e]; exact hl
    · rw [← e]; rfl
  split at e
  · next q => cases e; exact .inl ⟨q, .goes hi rfl⟩
  · next n =>
    split at e
    · exact .inr (dr n e)
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨x2, hx2, e⟩ := e
      rw [hx] at hx2; cases hx2
      exact .inr (dr n e)

end Tasks.LSt

#print axioms Tasks.LSt.Counts1.end_
#print axioms Tasks.LSt.step_counts
#print axioms Tasks.LSt.drop_counts
