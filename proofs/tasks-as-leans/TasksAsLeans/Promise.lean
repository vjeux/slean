import TasksAsLeans.Hide

/-! # `IO.Promise.new`: a task that's in no place -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place}

/-- A new task, whatever it is. -/
def put (t : Tid) (x : Task L V) : Tid → Option (Task L V) → Option (Task L V) := fun d y => if d = t then some x else y

theorem put_plain (t : Tid) (x : Task L V) : Plain (put t x) := fun f y => by unfold put; split <;> rfl

theorem put_later (g : s.GoodAt P [] loc) (x : Task L V) : TLater s.tasks (fun d => put s.nextTask x d (s.tasks d)) none := fun u y hy => by
  have n : u ≠ s.nextTask := fun e => by subst e; rw [(g.unused (Nat.le_refl _)).2.1] at hy; cases hy
  exact ⟨y, by simp [put, n, hy], rfl, id, fun _ => .refl y⟩

/-- A thread that goes on in its own code, with a new task there. -/
theorem put_hides (g : s.GoodAt P [] loc) {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) (x : Task L V) (l' : L) :
    s.Hides (put s.nextTask x) i (some { frames := .runs c l' :: fs, worker := w }) [] 1 0 where
  thread := ⟨_, h, by simp, by simp, by simp⟩
  no t a := by
    have n : t ≠ s.nextTask := fun e => absurd (g.has_thread a).2 (by rw [e]; exact Nat.lt_irrefl _)
    simp [put, n]
  yes t a y := by
    have n : t ≠ s.nextTask := fun e => absurd (g.has_thread a).2 (by rw [e]; exact Nat.lt_irrefl _)
    exact ⟨y, by simp [put, n], rfl, rfl, rfl, by simp [put, n]⟩
  plain := put_plain _ _
  val t y hy _ := by
    have n : t ≠ s.nextTask := fun e => by subst e; rw [(g.unused (Nat.le_refl _)).2.1] at hy; cases hy
    simp [put, n]
  places := rfl

/-- slean's thread `i` goes on with other frames, as what it was. -/
theorem goes_at1 {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) (φ : Tid → Option (Task L V) → Option (Task L V)) (f : LFr L)
    (gs : List (LFr L)) (δ β : Nat) (ext : List Entry) :
    ({ s with tasks := fun d => φ d (s.tasks d), nextTask := s.nextTask + δ, back := s.back + β, line := s.line ++ ext } : LSt M L V).goes i (f :: gs) =
      s.tr φ (at1 i (some { frames := f :: gs, worker := w })) id ext δ β := by
  have h' : s.threads i = _ := h
  simp only [LSt.goes, goesAs, isWorker, h', tr, id]
  congr 1

/-- The thread `i` goes on in its own code: that's right for any table that's later. -/
theorem GoodAt.goesOn (g : s.GoodAt P [] loc) {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) {T : Table L V} {t0 : Option Tid}
    (la : TLater s.tasks T t0) (n : ∀ u ∈ running (.runs c l :: fs), some u ≠ t0) (l' : L) : ThreadOk P T i { frames := .runs c l' :: fs, worker := w } := by
  have ok := la.thread (g.thread i _ h) n (fun u hu => by obtain ⟨y, hy, _⟩ := g.task u _ (g.runs_there h hu); simp [hy]) (g.its h)
  exact ⟨by simp, by cases c <;> exact ok.stack, ok.calm, by cases c <;> exact ok.begun, ok.worker, ⟨rfl, rfl, rfl⟩, ok.plain⟩

/-- Where the thread `i` goes on in its own code nobody runs or is left anything else than before. -/
theorem at_goes {i : Thr} {c : Option Tid} {l l' : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) {φ : Tid → Option (Task L V) → Option (Task L V)} {δ β : Nat} (pl : Place)
    (n : ∀ t, pl ≠ .dep t) : (s.tr φ (at1 i (some { frames := .runs c l' :: fs, worker := w })) id [] δ β).at_ [] pl = s.at_ [] pl := by
  have th : ∀ j (q : List (LFr L) → List Tid), q (.runs c l' :: fs) = q (.runs c l :: fs) →
      ((s.tr φ (at1 i (some { frames := .runs c l' :: fs, worker := w })) id [] δ β).threads j).elim [] (fun h => q h.frames) = (s.threads j).elim [] fun h => q h.frames := fun j q e => by
    show (at1 i _ j (s.threads j)).elim _ _ = _
    unfold at1
    split
    · next e' => subst e'; rw [show s.threads j = _ from h]; exact e
    · rfl
  cases pl with
  | dep t => exact absurd rfl (n t)
  | line => show (s.line ++ []).flatMap _ = _; rw [List.append_nil]; rfl
  | left j => exact th j leftOver rfl
  | runs j => exact th j running (by cases c <;> rfl)
  | _ => rfl

theorem promise_done (g : s.Inv P) {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} (h : s.At i c l fs w) {k : Tid → L} (a : P.act l = .promise k) :
    Done P i s ((({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask { kind := .queued 0, promise := true }).goes i (.runs c (k s.nextTask) :: fs)) := by
  have h' : s.threads i = _ := h
  have e1 : (({ s with nextTask := s.nextTask + 1 } : LSt M L V).setTask s.nextTask { kind := .queued 0, promise := true }).goes i (.runs c (k s.nextTask) :: fs) =
      s.tr (put s.nextTask { kind := .queued 0, promise := true }) (at1 i (some { frames := .runs c (k s.nextTask) :: fs, worker := w })) id [] 1 0 := by
    rw [← goes_at1 h]
    simp only [setTask, List.append_nil, Nat.add_zero]
    congr 1
  rw [e1]
  obtain ⟨⟨loc, gg⟩, st⟩ := g
  have hd := put_hides gg h { kind := .queued 0, promise := true } (k s.nextTask)
  obtain ⟨loc', g'⟩ := gg.go s.line rfl
  have g' : s.locked.GoodAt P [] loc' := g'
  have hl : s.locked.At i c l fs w := locked_thread gg h
  have nx : s.locked.nextTask = s.nextTask := (go_shut s.line s).2.2
  have free := gg.unused (Nat.le_refl s.nextTask)
  refine ⟨?_, ⟨⟨loc, ?_⟩, fun hl => ?_⟩, fun j n => .inl (hd.past gg n)⟩
  · -- official Lean's step
    rw [abs_raw, abs_raw, hd.locked gg]
    show By P _ _ (LSt.raw P ((s.locked.tr _ _ id [] 1 0)))
    refine .one ?_ (.inr (Settled.quiet g'.toShape (locked_line s) (Inv.locked ⟨⟨loc, gg⟩, st⟩))) (GoodAt.calm (S := s.locked) g' i (by rw [locked_thread gg h]; rfl))
    have la := put_later g' (x := { kind := .queued 0, promise := true })
    rw [nx] at la
    rw [raw_at1 _ fun j y n hj => g'.sameThread la (fun t y hy hv => by
      have n : t ≠ s.nextTask := fun e => by rw [e, ← nx] at hy; rw [(g'.unused (Nat.le_refl _)).2.1] at hy; cases hy
      show (put _ _ t (s.locked.tasks t)).bind _ = _
      simp [put, n, hy]) hj]
    have at_ : (s.locked.raw P).threads i = some { frames := .runs c l :: fs.filterMap LFr.abs, worker := w } := by
      show (s.locked.threads i).bind _ = _
      rw [show s.locked.threads i = _ from hl]; simp [LSt.thread, LFr.abs]
    simp only [Official.moves, Official.step, at_, Option.bind_eq_bind, Option.bind_some, a]
    simp only [State.goes, State.setTask, at_, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.any_some]
    have nr : (s.locked.raw P).nextTask = s.nextTask := nx
    rw [nr, nx]
    congr 2
  · have la := put_later gg (x := { kind := .queued 0, promise := true })
    have dp : ∀ t, (s.tr (put s.nextTask { kind := .queued 0, promise := true }) (at1 i (some { frames := .runs c (k s.nextTask) :: fs, worker := w })) id [] 1 0).depsOf t = s.depsOf t := fun t => by
      show (put _ _ t (s.tasks t)).elim [] _ = _
      unfold put depsOf
      split
      · next e => subst e; rw [free.2.1]; rfl
      · rfl
    have at' : ∀ pl, (s.tr (put s.nextTask { kind := .queued 0, promise := true }) (at1 i (some { frames := .runs c (k s.nextTask) :: fs, worker := w })) id [] 1 0).at_ [] pl = s.at_ [] pl := fun pl => by
      by_cases n : ∀ t, pl ≠ .dep t
      · exact at_goes h pl n
      · simp only [ne_eq, Classical.not_forall, Classical.not_not] at n
        obtain ⟨t, rfl⟩ := n; exact dp t
    refine gg.next (· = s.nextTask) none ⟨fun pl t => by rw [at']; exact gg.mem pl t, fun pl => by rw [at']; exact gg.nodup pl⟩ la (fun t e => by cases e) (Nat.le_succ _)
      (fun t n => ⟨rfl, fun e => by show put _ _ t (s.tasks t) = none; simp [put, n, e], fun x hx => ⟨x, by show put _ _ t (s.tasks t) = _; simp [put, n, hx], rfl, rfl, fun _ => id, fun _ => .inr rfl⟩⟩)
      (fun t e => ?_) (fun t h1 h2 => Nat.le_antisymm (Nat.le_of_lt_succ h2) h1) (fun j => ?_) ?_
    · subst e
      refine ⟨Nat.lt_succ_self _, { kind := .queued 0, promise := true }, by show put _ _ _ _ = _; simp [put], ?_⟩
      have none_ : ∀ pl, loc s.nextTask = some pl → False := fun pl hl => by rw [free.1] at hl; cases hl
      exact ⟨fun e => (nomatch e), fun _ => rfl, fun _ => rfl, fun _ => rfl, fun pl hl => (none_ pl hl).elim, fun pl hl => (none_ pl hl).elim⟩
    · by_cases ej : j = i
      · subst ej
        right
        have tj : (s.tr (put s.nextTask { kind := .queued 0, promise := true }) (at1 j (some { frames := .runs c (k s.nextTask) :: fs, worker := w })) id [] 1 0).threads j = some { frames := .runs c (k s.nextTask) :: fs, worker := w } := by
          show at1 j _ j _ = _; simp [at1]
        refine ⟨.inr (Nat.le_succ_of_le (Nat.le_of_not_lt fun q => by have := gg.threads j q; rw [h'] at this; cases this)), fun y hy => ?_, fun t _ e pl hl n => ?_⟩
        · rw [tj] at hy; cases hy; exact gg.goesOn h la (fun u _ => by simp) _
        · have := gg.own t pl hl (by rw [e]; exact n)
          rw [e, h'] at this; cases this
      · exact .inl ⟨by show at1 i _ j _ = _; simp [at1, ej], fun _ _ _ _ e => by cases e⟩
    · rw [(hd.sees gg).withTask]; exact gg.made
  · exact hd.settled gg (st (by simpa [tr] using hl))

end Tasks.LSt

#print axioms Tasks.LSt.promise_done
