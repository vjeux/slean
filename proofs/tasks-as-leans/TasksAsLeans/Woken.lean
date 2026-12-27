import TasksAsLeans.Turns
import TasksAsLeans.Made

/-!
# Whoever has waited goes on

One that had given up its place is on already for official Lean, since it has its place back (`Stays`). One that hadn't stands for a thread that asks only now.
(`asked`: only one that waits for good has that mark, so none that goes on.)
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place} {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} {h0 : LTh L}

/-- What the thread is that goes on. -/
theorem goes_with1 (hi : s.threads i = some h0) (l' : L) : s.goes i (.runs c l' :: fs) = s.with1 i { frames := .runs c l' :: fs, worker := h0.worker } := by
  rw [with1_is]; simp only [LSt.goes, goesAs, isWorker, hi, setThread, Option.any_some]; congr 1

theorem frames_goes (hf : h0.frames = .runs c l :: fs) (l' : L) : running (.runs c l' :: fs) = running h0.frames ∧ leftOver (.runs c l' :: fs) = leftOver h0.frames := by
  rw [hf]; cases c <;> exact ⟨rfl, rfl⟩

theorem ok_goes {T : Table L V} (ok : ThreadOk P T i h0) (hf : h0.frames = .runs c l :: fs) (l' : L) : ThreadOk P T i { frames := .runs c l' :: fs, worker := h0.worker } := by
  have o1 := ok.stack; have o2 := ok.calm; have o3 := ok.begun
  rw [hf] at o1 o2 o3
  exact ⟨by simp, by cases c <;> exact o1, o2, by cases c <;> exact o3, ok.worker, ⟨rfl, rfl, rfl⟩, ok.plain⟩

theorem woken_wait (g : s.Inv P) (hi : s.threads i = some h0) (hf : h0.frames = .runs c l :: fs) {ts : List Tid} (hw : h0.waits = some ts) (hl : h0.lends = false)
    (hq : h0.asked = false) {t0 : Tid} {k : V → L} (a : P.act l = .wait t0 k) {t : Tid} {v : V} (hs : ts.find? s.has = some t) (hv : (s.tasks t).bind (·.val) = some v) :
    Done P i s (s.goes i (.runs c (k v) :: fs)) ∨ (s.pool c = true ∧ Stays P s (s.goes i (.runs c (k v) :: fs))) := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i _ hi
  have ts1 : ts = [t0] := by
    have q := ok.waits
    unfold WaitsOk at q; rw [hw] at q
    obtain ⟨c', l', fs', hf', _, ⟨u, k', a', e, _⟩ | ⟨⟨k', a'⟩, _⟩⟩ := q
    · rw [hf] at hf'; cases hf'; rw [a] at a'; cases a'; exact e
    · rw [hf] at hf'; cases hf'; rw [a] at a'; cases a'
  have t1 : t = t0 := by have := List.mem_of_find?_eq_some hs; rw [ts1] at this; exact List.mem_singleton.mp this
  subst t1
  have ⟨r1, r2⟩ := frames_goes hf (k v)
  rw [goes_with1 hi]
  have pc : s.locked.pool c = s.pool c := by
    cases c with
    | none => rfl
    | some u =>
      obtain ⟨x, hx, _⟩ := gg.task u _ (gg.runs_there hi (by rw [hf]; simp [running]))
      have := congrArg (Option.map (·.kind)) (locked_keeps s u)
      unfold pool kindOf
      simp only [Option.bind_some]
      have e : (s.locked.tasks u).map (fun x => x.kind) = (s.tasks u).map (fun x => x.kind) := by
        cases h1 : s.locked.tasks u <;> cases h2 : s.tasks u <;> simp_all [bare]
      rw [e]
  have hv' : (s.locked.tasks t).bind (·.val) = some v := ((locked_keeps s).val t).trans hv
  cases hp : s.pool c with
  | true =>
    right
    refine ⟨rfl, ?_⟩
    refine with1_stays g hi hl.symm rfl r1 r2 (ok_goes ok hf (k v)) ?_
    simp [LSt.thread, hf, hw, hl, hq, LFr.abs, pc.trans hp, a, hv']
  | false =>
    left
    refine with1_done g hi hl.symm rfl r1 r2 (ok_goes ok hf (k v)) fun loc' g' hl' => ?_
    have at_ : (s.locked.raw P).threads i = some { frames := .runs c l :: fs.filterMap LFr.abs, worker := h0.worker } := by
      show (s.locked.threads i).bind _ = _
      rw [hl']; simp [LSt.thread, hf, hw, hl, hq, LFr.abs, pc.trans hp]
    have hv2 : ((s.locked.raw P).tasks t).bind (·.val) = some v := hv'
    simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, a, hv2]
    simp only [State.goes, at_, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.any_some]
    have th : s.locked.thread P { frames := .runs c (k v) :: fs, worker := h0.worker } = some { frames := .runs c (k v) :: fs.filterMap LFr.abs, worker := h0.worker } := by
      simp [LSt.thread, LFr.abs]
    rw [th]; rfl

theorem woken_any (g : s.Inv P) (hi : s.threads i = some h0) (hf : h0.frames = .runs c l :: fs) {ts : List Tid} (hw : h0.waits = some ts) (hl : h0.lends = false)
    (hq : h0.asked = false) {ts' : List Tid} {k : Tid → L} (a : P.act l = .waitAny ts' k) {t : Tid} (hs : ts.find? s.has = some t) :
    Done P i s (s.goes i (.runs c (k t) :: fs)) := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i _ hi
  have ts1 : ts' = ts := by
    have q := ok.waits
    unfold WaitsOk at q; rw [hw] at q
    obtain ⟨c', l', fs', hf', _, ⟨u, k', a', e, _⟩ | ⟨⟨k', a'⟩, _⟩⟩ := q
    · rw [hf] at hf'; cases hf'; rw [a] at a'; cases a'
    · rw [hf] at hf'; cases hf'; rw [a] at a'; cases a'; rfl
  subst ts1
  have ⟨r1, r2⟩ := frames_goes hf (k t)
  rw [goes_with1 hi]
  refine with1_done g hi hl.symm rfl r1 r2 (ok_goes ok hf (k t)) fun loc' g' hl' => ?_
  have hh : s.locked.has = s.has := by funext u; rw [has_iff, has_iff, (locked_keeps s).val]
  have at_ : (s.locked.raw P).threads i = some { frames := .runs c l :: fs.filterMap LFr.abs, worker := h0.worker } := by
    show (s.locked.threads i).bind _ = _
    rw [hl']
    simp only [Option.bind_some, LSt.thread, hf, hw, hl, hq, LFr.abs, List.filterMap_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.or_self, a]
    cases s.locked.pool c <;> rfl
  have hs' : (ts'.find? fun t => ((s.locked.raw P).tasks t).any (·.val.isSome)) = some t := by
    have : (fun t => ((s.locked.raw P).tasks t).any (·.val.isSome)) = s.locked.has := rfl
    rw [this, hh]; exact hs
  simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, a, hs']
  simp only [State.goes, at_, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.any_some]
  have th : s.locked.thread P { frames := .runs c (k t) :: fs, worker := h0.worker } = some { frames := .runs c (k t) :: fs.filterMap LFr.abs, worker := h0.worker } := by
    simp [LSt.thread, LFr.abs]
  rw [th]; rfl

/-- **A worker whose `bind` waits is there again.** -/
theorem returns_followed (g : s.Inv P) (p0 : 0 < s.back) : By P .back (s.abs P) (s.turns.abs P) ∧ s.turns.Inv P := by
  have st := g.locked
  obtain ⟨⟨loc, gg⟩, still⟩ := g
  have pos : 0 < s.locked.back := by rw [locked_back]; exact p0
  obtain ⟨loc', g'⟩ := gg.go s.line rfl
  have g' : s.locked.GoodAt P [] loc' := g'
  have line := locked_line s
  let S1 : LSt M L V := { s.locked with back := s.locked.back - 1 }
  have w1 : S1.withTask + 1 = s.locked.withTask := by
    show s.locked.count (·.worker) + (s.locked.back - 1) + s.locked.coming + 1 = s.locked.count (·.worker) + s.locked.back + s.locked.coming
    omega
  have g1 : S1.GoodAt P [] loc' := ⟨g'.mem, g'.nodup, g'.task, g'.own, g'.over, g'.promise, g'.dead, g'.nowhere, g'.there, g'.threads, g'.thread,
    Nat.le_of_succ_le (by rw [Nat.succ_eq_add_one, w1]; exact g'.made)⟩
  have l1 : S1.line = [] := line
  have one : ∀ (S : LSt M L V), S.line = [] → (({ S with line := [{ free := [], settle := true }] } : LSt M L V).locked) = starts.go S.queued S := fun S hS => by
    unfold LSt.locked
    simp only [locked.go]
    have q : ({ S with line := [] } : LSt M L V) = S := by cases S; simp only at hS; subst hS; rfl
    rw [q, works1_is]; rfl
  have e : s.turns.locked = starts.go S1.queued S1 := (turns_locked p0).trans (one S1 l1)
  refine ⟨?_, ⟨⟨loc, gg.turns p0⟩, fun h => ?_⟩⟩
  · rw [abs_raw P s, abs_raw P s.turns, e]
    have mv : Official.moves P (s.locked.raw P) .back = some (S1.raw P 0 (some .looker)) := by
      simp only [Official.moves, Official.returns]
      have p2 : 0 < (s.locked.raw P).back := pos
      simp only [show (s.locked.raw P).lock = none from rfl, Option.isNone_none, p2, decide_true, Bool.and_self, ↓reduceIte]
      rfl
    refine By.trans (.one mv (.inr (st.quiet g'.toShape line))) ((drain _ _ (Nat.le_refl _) g1.toShape g1.toQueue l1 0).2 ?_)
    have := g'.made
    show 0 + 1 ≤ s.locked.made - S1.withTask
    omega
  · have h : s.line ++ [_] = [] := h
    simp at h

end Tasks.LSt

#print axioms Tasks.LSt.woken_wait
#print axioms Tasks.LSt.woken_any
#print axioms Tasks.LSt.returns_followed
