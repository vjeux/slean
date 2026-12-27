import TasksAsLeans.Keeps

/-!
# The steps that take no lock

A value that's there is seen without the lock, in slean as in official Lean: `peek`, a `wait` or `waitAny` that needs not wait, `IO.hasFinished` of what
has ended, `checkCanceled`, and `resolve`, `cancel` and the end of a reference where the value is there.
-/

namespace Tasks.LSt
variable {M L V : Type} {i : Thr} (P : Prog M L V)

section
variable {s : LSt M L V} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}

theorem abs_val (t : Tid) : ((s.abs P).tasks t).bind (·.val) = (s.tasks t).bind (·.val) := (locked_keeps s).val t

theorem has_iff (t : Tid) : s.has t = ((s.tasks t).bind (·.val)).isSome := by unfold has; cases s.tasks t <;> rfl

theorem abs_has (t : Tid) : ((s.abs P).tasks t).any (·.val.isSome) = s.has t := by
  have := abs_val P (s := s) t
  unfold has
  cases h1 : (s.abs P).tasks t <;> cases h2 : s.tasks t <;> simp_all

theorem abs_at (g : s.Fresh i) (h : s.threads i = some { frames := .runs c l :: fs, worker := w }) :
    (s.abs P).threads i = some { frames := .runs c l :: fs.filterMap LFr.abs, worker := w } := (goes_abs P (l' := l) s.mem g h).1

theorem wait_there_followed (g : s.Fresh i) (h : s.threads i = some { frames := .runs c l :: fs, worker := w })
    {t : Tid} {k : V → L} {v : V} (a : P.act l = .wait t k) (e : (s.tasks t).bind (·.val) = some v) :
    Official.moves P (s.abs P) (.thread i) = some ((s.goes i (.runs c (k v) :: fs)).abs P) := by
  rw [goes_abs' P g h]
  simp only [Official.moves, Official.step, abs_at P g h, Option.bind_eq_bind, Option.bind_some, a, abs_val, e]
  rfl

theorem waitAny_there_followed (g : s.Fresh i) (h : s.threads i = some { frames := .runs c l :: fs, worker := w })
    {ts : List Tid} {k : Tid → L} {t : Tid} (a : P.act l = .waitAny ts k) (e : ts.find? s.has = some t) :
    Official.moves P (s.abs P) (.thread i) = some ((s.goes i (.runs c (k t) :: fs)).abs P) := by
  have e' : ts.find? (fun t => ((s.abs P).tasks t).any (·.val.isSome)) = some t := by
    rw [← e]; congr 1; funext t; exact abs_has P t
  rw [goes_abs' P g h]
  simp only [Official.moves, Official.step, abs_at P g h, Option.bind_eq_bind, Option.bind_some, a, e']
  rfl

theorem finished_followed (g : s.Fresh i) (h : s.threads i = some { frames := .runs c l :: fs, worker := w })
    {t : Tid} {k : Phase → L} (a : P.act l = .phase t k) (e : s.has t = true) :
    Official.moves P (s.abs P) (.thread i) = some ((s.goes i (.runs c (k .finished) :: fs)).abs P) := by
  have e' := (abs_has P (s := s) t).trans e
  rw [goes_abs' P g h]
  simp only [Official.moves, Official.step, abs_at P g h, Option.bind_eq_bind, Option.bind_some, a]
  cases h1 : (s.abs P).tasks t with
  | none => simp [h1] at e'
  | some x => simp only [h1, Option.any_some] at e'; simp [e']

theorem resolve_there_followed (g : s.Fresh i) (h : s.threads i = some { frames := .runs c l :: fs, worker := w })
    {t : Tid} {v : V} {k : L} (a : P.act l = .resolve t v k) (e : s.has t = true) (pr : (s.tasks t).any (·.promise) = true) :
    Official.moves P (s.abs P) (.thread i) = some ((s.goes i (.runs c k :: fs)).abs P) := by
  have e' := (abs_has P (s := s) t).trans e
  have pr' : ((s.abs P).tasks t).any (·.promise) = true := by
    have := congrArg (Option.any (·.promise)) (locked_keeps s t)
    simp only [Option.any_map] at this
    exact this.trans pr
  rw [goes_abs' P g h]
  simp only [Official.moves, Official.step, abs_at P g h, Option.bind_eq_bind, Option.bind_some, a, e', pr']
  rfl

theorem cancel_there_followed (g : s.Fresh i) (h : s.threads i = some { frames := .runs c l :: fs, worker := w })
    {t : Tid} {k : L} (a : P.act l = .cancel t k) (e : s.has t = true) :
    Official.moves P (s.abs P) (.thread i) = some ((s.goes i (.runs c k :: fs)).abs P) := by
  have e' := (abs_has P (s := s) t).trans e
  rw [goes_abs' P g h]
  simp only [Official.moves, Official.step, abs_at P g h, Option.bind_eq_bind, Option.bind_some, a]
  cases h1 : (s.abs P).tasks t with
  | none => simp [h1] at e'
  | some x => simp only [h1, Option.any_some] at e'; simp [e']

theorem drop_there_followed (g : s.Fresh i) (h : s.threads i = some { frames := .runs c l :: fs, worker := w })
    {t : Tid} {k : L} (a : P.act l = .drop t k) (e : s.has t = true) :
    Official.moves P (s.abs P) (.thread i) = some ((s.goes i (.runs c k :: fs)).abs P) := by
  have e' := (abs_has P (s := s) t).trans e
  rw [goes_abs' P g h]
  simp only [Official.moves, Official.step, abs_at P g h, Option.bind_eq_bind, Option.bind_some, a]
  cases h1 : (s.abs P).tasks t with
  | none => simp [h1] at e'
  | some x => simp only [h1, Option.any_some] at e'; simp [e', show (s.abs P).lock = none from rfl]

theorem go_shut : ∀ (es : List Entry) (s : LSt M L V), (locked.go es s).shut = s.shut ∧ (locked.go es s).max = s.max ∧ (locked.go es s).nextTask = s.nextTask := by
  have one : ∀ (s : LSt M L V) new most, (s.one new most).shut = s.shut ∧ (s.one new most).max = s.max ∧ (s.one new most).nextTask = s.nextTask :=
    fun s new most => by unfold LSt.one; split <;> exact ⟨rfl, rfl, rfl⟩
  have first : ∀ {s s' : LSt M L V} {t}, s.first = some (t, s') → s'.shut = s.shut ∧ s'.max = s.max ∧ s'.nextTask = s.nextTask := fun {s s' t} h => by
    unfold LSt.first at h
    obtain ⟨p, _, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl⟩
  have begins : ∀ {s s' : LSt M L V} {t l}, s.begins t = some (s', l) → s'.shut = s.shut ∧ s'.max = s.max ∧ s'.nextTask = s.nextTask := fun {s s' t l} h => by
    simp only [LSt.begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, _, ⟨f, c⟩, _, h⟩ := h
    cases h; exact ⟨rfl, rfl, rfl⟩
  have tr : ∀ {a b c : LSt M L V}, (b.shut = a.shut ∧ b.max = a.max ∧ b.nextTask = a.nextTask) → (c.shut = b.shut ∧ c.max = b.max ∧ c.nextTask = b.nextTask) →
      (c.shut = a.shut ∧ c.max = a.max ∧ c.nextTask = a.nextTask) := fun h k => ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.trans h.2.2⟩
  have hand : ∀ (late new : Bool) (ts : List Tid) (s : LSt M L V), (ts.foldl (fun s t => s.hand new t late) s).shut = s.shut ∧
      (ts.foldl (fun s t => s.hand new t late) s).max = s.max ∧ (ts.foldl (fun s t => s.hand new t late) s).nextTask = s.nextTask := fun late new ts => by
    induction ts with
    | nil => exact fun s => ⟨rfl, rfl, rfl⟩
    | cons t ts ih =>
      intro s
      refine tr ?_ (ih (s.hand new t late))
      unfold LSt.hand
      split
      · exact ⟨rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl⟩
        · split
          · exact one s new _
          · split <;> exact ⟨rfl, rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl⟩
  have start : ∀ (n : Nat) (s : LSt M L V), (starts.go n s).shut = s.shut ∧ (starts.go n s).max = s.max ∧ (starts.go n s).nextTask = s.nextTask := fun n => by
    induction n with
    | zero => exact fun s => allLeave_shut s
    | succ n ih =>
      intro s
      unfold starts.go
      split
      · exact ⟨rfl, rfl, rfl⟩
      · split
        · exact allLeave_shut s
        · next h =>
          split
          · exact tr (first h) (ih _)
          · split
            · next h' => exact tr (first h) (tr (begins h') (ih _))
            · exact first h
  have works : ∀ (s : LSt M L V) (e : Entry), (s.works1 e).shut = s.shut ∧ (s.works1 e).max = s.max ∧ (s.works1 e).nextTask = s.nextTask := fun s e => by
    unfold works1
    dsimp only
    have h0 : (s.spare (s.none_ e.settle) e).shut = s.shut ∧ (s.spare (s.none_ e.settle) e).max = s.max ∧ (s.spare (s.none_ e.settle) e).nextTask = s.nextTask := by
      unfold spare; split
      · exact one ..
      · exact ⟨rfl, rfl, rfl⟩
    have h1 := tr h0 (hand e.late (s.none_ e.settle) e.free (s.spare (s.none_ e.settle) e))
    generalize e.free.foldl (fun s_1 t => s_1.hand (s.none_ e.settle) t e.late) (s.spare (s.none_ e.settle) e) = s1 at h1 ⊢
    exact tr h1 (start ..)
  intro es
  induction es with
  | nil => exact fun s => ⟨rfl, rfl, rfl⟩
  | cons e es ih => exact fun s => tr (works { s with line := es } e) (ih _)

theorem abs_shut : (s.abs P).shut = s.shut := (go_shut s.line s).1

theorem canceled_followed (g : s.Fresh i) (h : s.threads i = some { frames := .runs c l :: fs, worker := w })
    {k : Bool → L} (a : P.act l = .canceled k) :
    Official.moves P (s.abs P) (.thread i) = some ((s.goes i (.runs c (k (c.isSome && (s.shut || (c.bind s.tasks).any (·.canceled)))) :: fs)).abs P) := by
  have e : (c.bind (s.abs P).tasks).any (·.canceled) = (c.bind s.tasks).any (·.canceled) := by
    cases c with
    | none => rfl
    | some c => exact (locked_keeps s).canceled c
  rw [goes_abs' P g h]
  simp only [Official.moves, Official.step, abs_at P g h, Option.bind_eq_bind, Option.bind_some, a, abs_shut, e]
  rfl

end
end Tasks.LSt

#print axioms Tasks.LSt.wait_there_followed
#print axioms Tasks.LSt.waitAny_there_followed
#print axioms Tasks.LSt.finished_followed
#print axioms Tasks.LSt.resolve_there_followed
#print axioms Tasks.LSt.cancel_there_followed
#print axioms Tasks.LSt.drop_there_followed
#print axioms Tasks.LSt.canceled_followed
