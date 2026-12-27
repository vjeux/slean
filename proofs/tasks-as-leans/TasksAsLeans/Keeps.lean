import TasksAsLeans.There

/-!
# To work the line off changes nothing of a task but that it begins

So what a thread sees of a task without the lock (its value, whether it's canceled) is the same with the line worked off. And to work off one entry is no
step of official Lean's.
-/

namespace Tasks.LSt
variable {M L V : Type} {i : Thr}

/-- A task but for its code. -/
def bare (x : Task L V) : Task L V := { x with code := none }

def Keeps (s s' : LSt M L V) : Prop := ∀ t, (s'.tasks t).map bare = (s.tasks t).map bare

theorem Keeps.refl (s : LSt M L V) : Keeps s s := fun _ => rfl
theorem Keeps.trans {a b c : LSt M L V} (h : Keeps a b) (k : Keeps b c) : Keeps a c := fun t => (k t).trans (h t)
theorem Keeps.of_tasks {s s' : LSt M L V} (h : s'.tasks = s.tasks) : Keeps s s' := fun t => by rw [h]

theorem Keeps.val {s s' : LSt M L V} (h : Keeps s s') (t : Tid) : (s'.tasks t).bind (·.val) = (s.tasks t).bind (·.val) := by
  have := congrArg (Option.bind · (·.val)) (h t)
  cases h1 : s'.tasks t <;> cases h2 : s.tasks t <;> simp_all [bare]

theorem Keeps.canceled {s s' : LSt M L V} (h : Keeps s s') (t : Tid) : (s'.tasks t).any (·.canceled) = (s.tasks t).any (·.canceled) := by
  have := congrArg (Option.any (·.canceled)) (h t)
  cases h1 : s'.tasks t <;> cases h2 : s.tasks t <;> simp_all [bare]

theorem begins_keeps {s s' : LSt M L V} {t : Tid} {l : L} (h : s.begins t = some (s', l)) : Keeps s s' := by
  simp only [begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, ⟨f, c⟩, _, h⟩ := h
  cases h
  intro t'
  simp only [setTask, upd]
  split
  · next e => subst e; simp [hx, bare]
  · rfl

theorem first_tasks {s s' : LSt M L V} {t : Tid} (h : s.first = some (t, s')) : s'.tasks = s.tasks := by
  unfold first at h
  obtain ⟨p, _, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h
  · cases h; rfl

theorem one_tasks (s : LSt M L V) (new : Bool) (most : Nat) : (s.one new most).tasks = s.tasks := by unfold one; split <;> rfl

theorem hand_keeps (s : LSt M L V) (new : Bool) (t : Tid) {late : Bool} : Keeps s (s.hand new t late) := by
  unfold hand
  split
  · exact .refl s
  · split
    · exact .refl s
    · split
      · exact .of_tasks (one_tasks s new _)
      · split <;> exact .of_tasks rfl
      · exact .refl s

theorem hands_keeps (new : Bool) {late : Bool} : ∀ (ts : List Tid) (s : LSt M L V), Keeps s (ts.foldl (fun s t => s.hand new t late) s)
  | [], s => .refl s
  | t :: ts, s => (hand_keeps s new t).trans (hands_keeps new ts _)

theorem starts_go_keeps : ∀ (n : Nat) (s : LSt M L V), Keeps s (starts.go n s)
  | 0, s => .of_tasks (allLeave_tasks s)
  | n + 1, s => by
    unfold starts.go
    split
    · exact .refl s
    · split
      · exact .of_tasks (allLeave_tasks s)
      · next h =>
        have k := Keeps.of_tasks (first_tasks h)
        split
        · exact k.trans (starts_go_keeps n _)
        · split
          · next h' => exact k.trans ((begins_keeps h').trans (Keeps.trans (.of_tasks rfl) (starts_go_keeps n _)))
          · exact k

theorem spare_tasks (s : LSt M L V) (new : Bool) (e : Entry) : (s.spare new e).tasks = s.tasks := by
  unfold spare; split
  · exact one_tasks s new _
  · rfl

theorem works1_keeps (s : LSt M L V) (e : Entry) : Keeps s (s.works1 e) := by
  unfold works1
  dsimp only
  have h1 := (Keeps.of_tasks (spare_tasks s (s.none_ e.settle) e)).trans (hands_keeps (s.none_ e.settle) (late := e.late) e.free (s.spare (s.none_ e.settle) e))
  generalize e.free.foldl (fun s_1 t => s_1.hand (s.none_ e.settle) t e.late) (s.spare (s.none_ e.settle) e) = s1 at h1 ⊢
  exact h1.trans (starts_go_keeps _ _)

theorem go_keeps : ∀ (es : List Entry) (s : LSt M L V), Keeps s (locked.go es s)
  | [], s => .refl s
  | e :: es, s => Keeps.trans (b := ({ s with line := es } : LSt M L V).works1 e) (works1_keeps { s with line := es } e) (go_keeps es _)

theorem locked_keeps (s : LSt M L V) : Keeps s s.locked := go_keeps s.line s

/-- **To work off one entry is no step of official Lean's.** -/
theorem works1_abs (P : Prog M L V) {s : LSt M L V} {e : Entry} {es : List Entry} (h : s.line = e :: es) :
    (({ s with line := es } : LSt M L V).works1 e).abs P = s.abs P := by
  have : (({ s with line := es } : LSt M L V).works1 e).locked = s.locked := by
    unfold locked; rw [works1_line, h]; rfl
  unfold abs; rw [this]

/-- What only the thread `i` sees, as official Lean's state has it. -/
theorem goes_abs (P : Prog M L V) {s : LSt M L V} {c : Option Tid} {l l' : L} {fs : List (LFr L)} {w : Bool} (m : M)
    (g : s.Fresh i) (h : s.threads i = some { frames := .runs c l :: fs, worker := w }) :
    ((s.abs P).threads i = some { frames := .runs c l :: fs.filterMap LFr.abs, worker := w }) ∧
    (({ s with mem := m } : LSt M L V).goes i (.runs c l' :: fs)).abs P =
      ({ s.abs P with mem := m } : State M L V).goes i (.runs c l' :: fs.filterMap LFr.abs) := by
  have own : ({ s with mem := m } : LSt M L V).goes i (.runs c l' :: fs) = s.own (fun _ => m) i (fun _ => .runs c l' :: fs) := by
    simp only [goes, goesAs, LSt.own, isWorker, h]
    congr 1; funext j
    simp only [upd]
    split
    · next e => subst e; simp [h]
    · next n => cases s.threads j <;> simp
  have ⟨ht, _⟩ := locked_there g
  rw [own]
  unfold abs
  rw [locked_own g]
  generalize s.locked = s1 at ht ⊢
  rw [h] at ht
  have at_ : (s1.threads i).bind (s1.thread P) = some { frames := .runs c l :: fs.filterMap LFr.abs, worker := w } := by
    rw [ht]; simp [LSt.thread, LFr.abs]
  refine ⟨at_, ?_⟩
  simp only [State.goes, LSt.own, at_]
  congr 1
  funext j
  simp only [upd]
  split
  · next e => subst e; simp [ht, LSt.thread, LFr.abs]
  · next n => cases s1.threads j <;> simp <;> rfl

theorem goes_abs' (P : Prog M L V) {s : LSt M L V} {c : Option Tid} {l l' : L} {fs : List (LFr L)} {w : Bool}
    (g : s.Fresh i) (h : s.threads i = some { frames := .runs c l :: fs, worker := w }) :
    (s.goes i (.runs c l' :: fs)).abs P = (s.abs P).goes i (.runs c l' :: fs.filterMap LFr.abs) := by
  have hm : (s.abs P).mem = s.mem := (locked_there g).2
  have e : ({ s.abs P with mem := s.mem } : State M L V) = s.abs P := by rw [← hm]
  exact (goes_abs P (l' := l') s.mem g h).2.trans (congrArg (fun a => State.goes a i _) e)

/-- **A look at a value is that step of official Lean's.** -/
theorem peek_followed (P : Prog M L V) {s : LSt M L V} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}
    {t : Tid} {k : Option V → L} (g : s.Fresh i) (h : s.threads i = some { frames := .runs c l :: fs, worker := w }) (a : P.act l = .peek t k) :
    Official.moves P (s.abs P) (.thread i) = some ((s.goes i (.runs c (k ((s.tasks t).bind (·.val))) :: fs)).abs P) := by
  have ⟨at_, _⟩ := goes_abs P (l' := l) s.mem g h
  rw [goes_abs' P g h]
  simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, a]
  rw [show ((s.abs P).tasks t).bind (·.val) = (s.tasks t).bind (·.val) from (locked_keeps s).val t]
  rfl

end Tasks.LSt

#print axioms Tasks.LSt.works1_abs
#print axioms Tasks.LSt.peek_followed
