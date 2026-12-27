import TasksAsLeans.Waits

/-!
# Steps in which only the thread itself changes

It's awake, it begins to wait without having given up a place, it goes on once it's told, a `bind`'s inner task has no value yet, the main thread is over.
Some of these are no step of official Lean's (`Stays`): its state stays the same.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place} {i : Thr} {h0 h : LTh L}

/-- No step of official Lean's. -/
def Stays (P : Prog M L V) (s s1 : LSt M L V) : Prop := s1.abs P = s.abs P ∧ s1.Inv P

/-- Only the thread `i` changes, and is `h` now. -/
abbrev with1 (s : LSt M L V) (i : Thr) (h : LTh L) : LSt M L V := s.then_ (fun _ x => x) i (some h) 0 0

theorem with1_is (s : LSt M L V) (i : Thr) (h : LTh L) : s.with1 i h = s.setThread i h := by
  simp only [with1, then_, tr, setThread, id, List.append_nil, Nat.add_zero]
  congr 1

theorem same_later (T : Table L V) : TLater T T none := fun _ y hy => ⟨y, hy, rfl, id, fun _ => .refl y⟩

theorem with1_hides (hi : s.threads i = some h0) (e1 : h.lends = h0.lends) (e2 : h.worker = h0.worker) : s.Hides (fun _ x => x) i (some h) [] 0 0 where
  thread := ⟨h0, hi, by simp [e1], by simp [e2], by simp [e1, e2]⟩
  no _ _ := rfl
  yes _ _ x := ⟨x, rfl, rfl, rfl, rfl, rfl⟩
  plain := fun _ _ => rfl
  val _ _ _ _ := rfl
  places := rfl

theorem with1_past (g : s.GoodAt P [] loc) (hi : s.threads i = some h0) (e1 : h.lends = h0.lends) (e2 : h.worker = h0.worker) {j : Thr} (n : j ≠ i) : Past j s (s.with1 i h) :=
  (with1_hides (h := h) hi e1 e2).past (m := id) g n

theorem with1_good (g : s.GoodAt P [] loc) (hi : s.threads i = some h0) (e1 : h.lends = h0.lends) (e2 : h.worker = h0.worker) (r1 : running h.frames = running h0.frames)
    (r2 : leftOver h.frames = leftOver h0.frames) (ok : ThreadOk P s.tasks i h) : (s.with1 i h).GoodAt P [] loc := by
  have at' : ∀ pl, (s.with1 i h).at_ [] pl = s.at_ [] pl := fun pl => by
    rw [then_at]
    cases pl with
    | left j => dsimp only; split
                · next e => subst e; simp only [at_, hi, Option.elim_some]; exact r2
                · rfl
    | runs j => dsimp only; split
                · next e => subst e; simp only [at_, hi, Option.elim_some]; exact r1
                · rfl
    | _ => rfl
  refine g.then_ hi (fun _ => False) none ⟨fun pl t => by rw [at']; exact g.mem pl t, fun pl => by rw [at']; exact g.nodup pl⟩ (same_later _) (fun _ e => by cases e)
    (fun d _ => ⟨rfl, rfl, fun y _ => ⟨y, rfl, rfl, rfl, fun _ => id, fun _ => .inr rfl⟩⟩) (fun _ e => e.elim) (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (fun y hy => ?_) ?_
  · cases hy; exact ok
  · rw [((with1_hides hi e1 e2).sees g).withTask]; exact g.made

/-- **Official Lean's state stays the same** if the thread stands for the same one of official Lean's. -/
theorem with1_stays (g : s.Inv P) (hi : s.threads i = some h0) (e1 : h.lends = h0.lends) (e2 : h.worker = h0.worker) (r1 : running h.frames = running h0.frames)
    (r2 : leftOver h.frames = leftOver h0.frames) (ok : ThreadOk P s.tasks i h) (same : s.locked.thread P h = s.locked.thread P h0) : Stays P s (s.with1 i h) := by
  obtain ⟨⟨loc, gg⟩, still⟩ := g
  have hd := with1_hides (h := h) hi e1 e2
  have hl := locked_thread gg hi
  refine ⟨?_, ⟨loc, with1_good gg hi e1 e2 r1 r2 ok⟩, fun l => hd.settled gg (still (by simpa [then_line] using l))⟩
  rw [abs_raw, abs_raw, hd.locked gg]
  show LSt.raw P (s.locked.with1 i h) = _
  rw [raw_at1 _ fun j y n hj => rfl]
  have : upd (s.locked.raw P).threads i ((some h).bind ((s.locked.with1 i h).thread P)) = (s.locked.raw P).threads := by
    funext j; simp only [upd]; split
    · next e =>
      subst e
      show s.locked.thread P h = (s.locked.threads j).bind _
      rw [hl]; exact same
    · rfl
  rw [this]; rfl

/-- **A step of official Lean's thread `i`.** -/
theorem with1_done (g : s.Inv P) (hi : s.threads i = some h0) (e1 : h.lends = h0.lends) (e2 : h.worker = h0.worker) (r1 : running h.frames = running h0.frames)
    (r2 : leftOver h.frames = leftOver h0.frames) (ok : ThreadOk P s.tasks i h)
    (step : ∀ loc, s.locked.GoodAt P [] loc → s.locked.threads i = some h0 →
      Official.moves P (s.locked.raw P) (.thread i) = some { s.locked.raw P with threads := upd (s.locked.raw P).threads i (s.locked.thread P h) }) :
    Done P i s (s.with1 i h) := by
  obtain ⟨loc0, g0⟩ := g.good
  have hl := locked_thread g0 hi
  refine Hides.done g (fun loc _ => with1_hides hi e1 e2) (fun loc gg => ⟨loc, with1_good gg hi e1 e2 r1 r2 ok⟩) fun loc g' nx => ?_
  rw [raw_at1 _ fun j y n hj => rfl, step loc g' hl]
  rfl

/-! ## It's awake -/

theorem ready_stays (g : s.Inv P) (hi : s.threads i = some h0) : Stays P s (s.setThread i { h0 with ready := true }) := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i h0 hi
  rw [← with1_is]
  exact with1_stays g hi rfl rfl rfl rfl ⟨ok.more, ok.stack, ok.calm, ok.begun, ok.worker, ok.waits, ok.plain⟩ rfl

/-! ## It waits, and nobody can tell yet whether it has asked -/

variable {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}

theorem keepsPool (gg : s.GoodAt P [] loc) (hi : s.At i c l fs w) : s.locked.pool c = s.pool c := by
  cases c with
  | none => rfl
  | some t =>
    obtain ⟨x, hx, _⟩ := gg.task t _ (gg.runs_there hi (by simp [running]))
    have := congrArg (Option.map (·.kind)) (locked_keeps s t)
    unfold pool kindOf
    simp only [Option.bind_some]
    have e : (s.locked.tasks t).map (fun x => x.kind) = (s.tasks t).map (fun x => x.kind) := by
      cases h1 : s.locked.tasks t <;> cases h2 : s.tasks t <;> simp_all [bare]
    rw [e]

theorem noWait_stays (g : s.Inv P) (hi : s.At i c l fs w) {ts : List Tid} (a : (∃ t k, P.act l = .wait t k ∧ ts = [t] ∧ s.pool c = false) ∨ ∃ k, P.act l = .waitAny ts k) :
    Stays P s (s.setThread i { frames := .runs c l :: fs, worker := w, waits := some ts }) := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i _ hi
  rw [← with1_is]
  refine with1_stays g hi rfl rfl rfl rfl ⟨by simp, ok.stack, ok.calm, ok.begun, ok.worker, ?_, ok.plain⟩ ?_
  · refine ⟨c, l, fs, rfl, fun e => (nomatch e), ?_⟩
    rcases a with ⟨t, k, a, e, p⟩ | ⟨k, a⟩
    · exact .inl ⟨t, k, a, e, fun e => (nomatch e), fun _ q => absurd (show s.pool c = true from q) (by rw [p]; simp)⟩
    · exact .inr ⟨⟨k, a⟩, rfl⟩
  · have hp := keepsPool gg hi
    unfold LSt.thread
    simp only [List.filterMap_cons, LFr.abs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.or_self, hp]
    rcases a with ⟨t, k, a, e, p⟩ | ⟨k, a⟩
    · rw [p]
    · rw [a]; cases s.pool c <;> rfl

/-- And one that waits for good has asked: that's a step of official Lean's. -/
theorem asks_done (g : s.Inv P) (hi : s.At i c l fs w) {ts : List Tid} (a : (∃ t k, P.act l = .wait t k ∧ ts = [t] ∧ s.pool c = false) ∨ ∃ k, P.act l = .waitAny ts k)
    (no : ts.find? s.has = none) : Done P i s (s.setThread i { frames := .runs c l :: fs, worker := w, waits := some ts, asked := true }) := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i _ hi
  rw [← with1_is]
  refine with1_done g hi rfl rfl rfl rfl ⟨by simp, ok.stack, ok.calm, ok.begun, ok.worker, ?_, ok.plain⟩ fun loc' g' hl => ?_
  · refine ⟨c, l, fs, rfl, fun e => (nomatch e), ?_⟩
    rcases a with ⟨t, k, a, e, p⟩ | ⟨k, a⟩
    · exact .inl ⟨t, k, a, e, fun e => (nomatch e), fun _ q => absurd (show s.pool c = true from q) (by rw [p]; simp)⟩
    · exact .inr ⟨⟨k, a⟩, rfl⟩
  · have hp := keepsPool gg hi
    have hl' : s.locked.At i c l fs w := hl
    have th : s.locked.thread P { frames := .runs c l :: fs, worker := w, waits := some ts, asked := true } =
        some { frames := .runs c l :: fs.filterMap LFr.abs, worker := w, waits := some ts } := by simp [LSt.thread, LFr.abs]
    have hs : s.locked.has = s.has := by funext t; rw [has_iff, has_iff, (locked_keeps s).val]
    have l0 : (s.locked.raw P).lock = none := rfl
    simp only [Official.moves, Official.step, raw_at hl', Option.bind_eq_bind, Option.bind_some, l0, th]
    rcases a with ⟨t, k, a, rfl, p⟩ | ⟨k, a⟩
    · have hn : ((s.locked.raw P).tasks t).bind (·.val) = none := by
        have q : s.locked.has t = false := by rw [hs]; simpa using no
        rw [has_iff] at q
        exact Option.isNone_iff_eq_none.mp (by rw [← Option.not_isSome]; exact by rw [show (s.locked.raw P).tasks = s.locked.tasks from rfl, q]; rfl)
      have np : (match (s.locked.raw P).kindOf c with | some (.queued _) => true | _ => false) = false := hp.trans p
      have key : ∀ q : Bool, q = false → (some (if (q && decide ((s.locked.raw P).idle = 0)) = true then
          ((s.locked.raw P).setThread i { frames := .runs c l :: fs.filterMap LFr.abs, worker := w, waits := some [t], lends := q, told := false }).spawns else
          (s.locked.raw P).setThread i { frames := .runs c l :: fs.filterMap LFr.abs, worker := w, waits := some [t], lends := q, told := false }) : Option (State M L V)) =
          some { s.locked.raw P with threads := upd (s.locked.raw P).threads i (some { frames := .runs c l :: fs.filterMap LFr.abs, worker := w, waits := some [t] }) } := fun q e => by
        subst e; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, State.setThread]
      simp only [a, hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact key _ np
    · have hn : (ts.find? fun t => ((s.locked.raw P).tasks t).any (·.val.isSome)) = none := by
        have : (fun t => ((s.locked.raw P).tasks t).any (·.val.isSome)) = s.locked.has := rfl
        rw [this, hs]; exact no
      simp only [a, hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, State.setThread]
      rfl

end Tasks.LSt

#print axioms Tasks.LSt.ready_stays
#print axioms Tasks.LSt.noWait_stays
#print axioms Tasks.LSt.asks_done
