import TasksAsLeans.Right

/-!
# The ring's steps are the line's

`Right`: nothing is in the line, and the counts are those of the state. `moves_right`: that stays so, and what a step makes of a state is what a step of the line's makes of it, with its entry worked off at once.
-/

namespace Tasks
open LSt
variable {M L V : Type} {P : Prog M L V} {r r1 : RSt M L V} {s s1 : LSt M L V} {i : Thr} {c : Counts}

/-- What holds of the ring's state between two steps. -/
structure Right (P : Prog M L V) (r : RSt M L V) : Prop where
  inv : r.s.Inv P
  unmarked : r.s.Unmarked
  line : r.s.line = []
  counted : r.s.Counted r.c

/-- **Where `Queue::closes` closes the word it may:** nothing is queued beside a free place, so one number says both, and that's never less than how many workers there may be, below 0. -/
theorem Right.closed (g : Right P r) (ha : r.c.above = 0) (ho : r.c.isOver = false) (hp : 0 ≤ r.c.places) (hi : r.c.places ≤ r.c.idle) : r.c.Closed ∧ -(r.s.max : Int) ≤ r.c.over := by
  have q0 : 0 ≤ r.c.queued := by rw [g.counted.queued]; omega
  have sh : r.s.shut = false := by rw [← g.counted.over]; exact ho
  have pl := g.counted.places sh
  refine ⟨⟨ha, ho, q0, hp, hi, ?_⟩, by unfold Counts.over; omega⟩
  obtain ⟨loc, gg⟩ := g.inv.good
  rcases g.inv.still g.line with q | q | q
  · have := g.counted.idle; have := gg.made; unfold idle at q; omega
  · have ret : r.s.returning = 0 := by unfold returning; rw [g.line]; rfl
    unfold room at q; rw [sh, ret] at q
    simp only [Bool.false_or, Nat.add_zero, decide_eq_false_iff_not, Nat.not_lt] at q
    omega
  · have := (none_living q.1).1; have := g.counted.queued; omega

/-- **And where it closes the other one it may:** what `Counts.Free` says is so, and no more may begin than there may be workers. -/
theorem Right.free (g : Right P r) (ha : r.c.above = 0) (hq : r.c.queued = 0) (ho : r.c.isOver = false) (hi : r.c.idle < r.c.places) : r.c.Free ∧ r.c.places ≤ r.s.max := by
  obtain ⟨loc, gg⟩ := g.inv.good
  have := g.counted.idle; have := gg.made; have := g.counted.places (by rw [← g.counted.over]; exact ho)
  exact ⟨⟨ha, hq, ho, by omega, by omega⟩, by omega⟩

/-- Once the process is over there's no idle one. -/
theorem over_idle (g : s.Inv P) (hl : s.line = []) (r : s.Counted c) (sh : s.shut = true) : c.idle = 0 := by
  obtain ⟨loc, gg⟩ := g.good
  have i0 : s.idle = 0 := by
    rcases g.still hl with q | q | q
    · exact q
    · unfold room at q; rw [sh] at q; simp at q
    · rw [sh] at q; cases q.2
  rw [r.idle]; unfold idle at i0; have := gg.made; omega

theorem moves_inv (g : s.Inv P) (u : s.Unmarked) {w : Line.Who} (e : Line.moves P s w = some s1) : s1.Inv P ∧ s1.Unmarked :=
  have u1 := moves_unmarked g u e
  ⟨(moves_link g (fun i h _ hi => u i h hi) u1.untold e).1, u1⟩

/-- **What a step hands in is worked off at once.** -/
theorem after_right {ext : List Entry} (g : s1.Inv P) (u : s1.Unmarked) (hl : s1.line = ext) (h : Handed1 ext) (r : s1.Counted c) (h0 : s1.shut = true → c.idle = 0) :
    Right P (Ring.after c s1) ∧ ((s1.line = [] ∧ (Ring.after c s1).s = s1) ∨ ((∃ e, s1.line = [e]) ∧ Line.moves P s1 .line = some (Ring.after c s1).s)) := by
  unfold Ring.after
  rcases h with rfl | ⟨e, rfl, hw⟩
  · rw [hl]; exact ⟨⟨g, u, hl, r⟩, .inl ⟨rfl, rfl⟩⟩
  · rw [hl]; dsimp only
    obtain ⟨loc, gg⟩ := g.good
    obtain ⟨a, b⟩ := hands_is gg hl hw r h0
    have m : Line.moves P s1 .line = some (Ring.hands s1 c e).s := by
      show Line.works s1 = _
      unfold Line.works; rw [hl]; dsimp only; rw [a]
    obtain ⟨g', u'⟩ := moves_inv g u m
    exact ⟨⟨g', u', by rw [a]; exact works1_line _ _, b⟩, .inr ⟨⟨e, rfl⟩, m⟩⟩

theorem next_at {o : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool} (h : s.At i o l fs w) : Ring.next P s i = some (o, P.act l, fs) := by
  unfold Ring.next; rw [show s.threads i = _ from h]; rfl

/-- Whose code that is. -/
theorem next_is {loc : Tid → Option Place} (g : s.GoodAt P [] loc) {o : Option Tid} {a : Act M L V} {fs : List (LFr L)} (h : Ring.next P s i = some (o, a, fs)) : ∃ l w, a = P.act l ∧ s.At i o l fs w := by
  unfold Ring.next at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, h⟩ := h
  split at h
  · next q =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at q
    split at h
    · next c l fs' hf =>
      cases h
      have ww := (g.thread i y hy).waits; unfold WaitsOk at ww; rw [q.2] at ww
      have hh := plain_thread q.2 ww q.1
      rw [hf] at hh
      exact ⟨l, y.worker, rfl, hy.trans (congrArg some hh)⟩
    · cases h
  · cases h

/-- Who of the line's moves, as somebody of the ring's does. -/
def Ring.Who.line : Ring.Who → Line.Who
  | .thread i => .thread i
  | .back => .back
  | .gives i => .gives i

/-- One step of the line's, or it and the entry that it has handed in. -/
def Two (P : Prog M L V) (s : LSt M L V) (w : Line.Who) (s2 : LSt M L V) : Prop :=
  ∃ s1, Line.moves P s w = some s1 ∧ ((s1.line = [] ∧ s2 = s1) ∨ ((∃ e, s1.line = [e]) ∧ Line.moves P s1 .line = some s2))

/-- **What a step makes of the ring's state is what one of the line's makes of it,** and the counts stay right. -/
theorem moves_right (h : Right P r) {w : Ring.Who} (e : Ring.moves P r w = some r1) : Right P r1 ∧ Two P r.s w.line r1.s := by
  obtain ⟨loc, g⟩ := h.inv.good
  have lk : r.s.locked = r.s := by unfold LSt.locked; rw [h.line]; rfl
  cases w with
  | thread i =>
    have e : Ring.step P r i = some r1 := e
    -- a step that hands in what `Line.step` hands in
    have usual : ∀ {c : Counts} {s1 : LSt M L V}, Line.step P r.s i = some s1 → Counts1 i r.s s1 → c = r.c → Ring.after c s1 = r1 → Right P r1 ∧ Two P r.s (.thread i) r1.s := fun {c s1} e1 k ec ea => by
      subst ec
      obtain ⟨ext, o, d, hd⟩ := k
      have il : i ≤ r.s.nextTask := Nat.le_of_not_lt fun q => by
        have := g.threads i q
        unfold Line.step at e1; rw [this] at e1; cases e1
      obtain ⟨g1, u1⟩ := moves_inv h.inv h.unmarked (w := .thread i) e1
      have cn := h.counted.after o d g il
      have ln : s1.line = ext := by rw [o.line, h.line, List.nil_append]
      obtain ⟨a, b⟩ := after_right g1 u1 ln hd cn fun q => over_idle h.inv h.line h.counted (by rw [← o.rest.2.2.2.1]; exact q)
      rw [ea] at a b
      exact ⟨a, s1, e1, b⟩
    unfold Ring.step at e
    split at e
    · -- the process ends
      next o k fs hn =>
      obtain ⟨l, w, ha, at_⟩ := next_is g hn
      cases e
      have e1 : Line.step P r.s i = some (({ r.s with shut := true } : LSt M L V).goes i (.runs o k :: fs)).starts := by
        unfold Line.step
        have hi : r.s.threads i = some { frames := .runs o l :: fs, worker := w } := at_
        simp only [hi, Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ← ha]
        rw [lk]; rfl
      obtain ⟨g1, u1⟩ := moves_inv h.inv h.unmarked (w := .thread i) e1
      -- as it goes on, before what's queued begins
      obtain ⟨⟨loc1, gg⟩, _⟩ := h.inv.goes' k at_
      have gW : (({ r.s with shut := true } : LSt M L V).goes i (.runs o k :: fs)).GoodAt P [] loc1 := ⟨gg.mem, gg.nodup, gg.task, gg.own, gg.over, gg.promise, gg.dead, gg.nowhere, gg.there, gg.threads, gg.thread, gg.made⟩
      obtain ⟨q1, q2, _⟩ := ends_right (b := r.s.shut) (c := r.c) gW h.line rfl (counted_shut h.counted (i := i) at_ rfl g)
      have ln : (Ring.ends (({ r.s with shut := true } : LSt M L V).goes i (.runs o k :: fs)) r.c).s.line = [] := by rw [q1]; exact (starts_line _).trans h.line
      rw [← q1] at g1 u1 e1
      exact ⟨⟨g1, u1, ln, q2⟩, _, e1, .inl ⟨ln, rfl⟩⟩
    · -- a task is dropped
      next o t k fs hn =>
      obtain ⟨l, w, ha, at_⟩ := next_is g hn
      simp only [Option.map_eq_some_iff] at e
      obtain ⟨s1, e1, ea⟩ := e
      obtain ⟨x, hx, ⟨q, k1⟩ | ⟨q1, q2, o1, l1, e2⟩⟩ := drop_counts h.line at_ ha.symm e1
      · exact usual e1 k1 (g.kills_none hx q) ea
      · have il : i ≤ r.s.nextTask := Nat.le_of_not_lt fun q => by
          have := g.threads i q
          unfold Line.step at e1; rw [this] at e1; cases e1
        obtain ⟨g1, u1⟩ := moves_inv h.inv h.unmarked (w := .thread i) e1
        have cn := h.counted.drops g il hx q2 o1 e2
        have e3 : Ring.after (Ring.kills r.s r.c t) s1 = ⟨s1, Ring.kills r.s r.c t⟩ := by unfold Ring.after; rw [l1]
        rw [e3] at ea; subst ea
        exact ⟨⟨g1, u1, l1, cn⟩, s1, e1, .inl ⟨l1, rfl⟩⟩
    · -- any other step
      next n1 n2 =>
      simp only [Option.map_eq_some_iff] at e
      obtain ⟨s1, e1, ea⟩ := e
      refine usual e1 (step_counts h.inv h.line e1 fun o l fs w at_ => ⟨fun k ha => ?_, fun t k ha => ?_⟩) rfl ea
      · exact n1 o k fs (by rw [next_at at_, ha])
      · exact n2 o t k fs (by rw [next_at at_, ha])
  | back =>
    have e : (Line.returns r.s).map (Ring.after r.c) = some r1 := e
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨s1, e1, ea⟩ := e
    have m : Line.moves P r.s .back = some s1 := e1
    obtain ⟨g1, u1⟩ := moves_inv h.inv h.unmarked m
    unfold Line.returns at e1
    split at e1
    · next p =>
      cases e1
      have ln : r.s.turns.line = [{ free := [], settle := true }] := by unfold turns; rw [h.line]; rfl
      have cm := Empty.coming h.line
      have lv := Empty.leaving h.line
      have cm' : r.s.turns.coming = 1 := by unfold coming; rw [ln]; rfl
      have lv' : r.s.turns.leaving = 0 := by unfold leaving; rw [ln]; rfl
      have cn : r.s.turns.Counted r.c := by
        refine h.counted.of ⟨rfl, rfl⟩ ⟨?_, ?_⟩ ⟨rfl, rfl, rfl⟩
        · unfold withTask; rw [cm, cm']; show r.s.count _ + (r.s.back - 1) + 1 = r.s.count _ + r.s.back + 0; omega
        · unfold busy; rw [cm, cm', lv, lv']; show r.s.count _ + (r.s.back - 1) + 1 + 0 = r.s.count _ + r.s.back + 0 + 0; omega
      obtain ⟨a, b⟩ := after_right g1 u1 ln (.inr ⟨_, rfl, fun h => (by cases h)⟩) cn fun q => over_idle h.inv h.line h.counted q
      rw [ea] at a b
      exact ⟨a, _, m, b⟩
    · cases e1
  | gives i =>
    have e : Ring.gives r i = some r1 := e
    unfold Ring.gives at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨y, hy, e⟩ := e
    split at e
    · next q =>
      simp only [Bool.and_eq_true] at q
      cases e
      have m : Line.moves P r.s (.gives i) = some (r.s.comeBack i y) := by
        show Line.ends r.s i = _
        unfold Line.ends
        have qq : (y.told && y.lends) = true := by rw [q.1, q.2]; rfl
        simp only [hy, Option.bind_eq_bind, Option.bind_some, qq, ↓reduceIte]; rfl
      obtain ⟨g1, u1⟩ := moves_inv h.inv h.unmarked m
      have ln : (r.s.comeBack i y).line = [{ free := [], settle := false, places := 1 }] := by unfold comeBack; rw [h.line]; rfl
      have bk := comeBack_locked g (by rw [lk]; exact h.inv.still h.line) hy q.2
      rw [lk] at bk
      have m2 : Line.moves P (r.s.comeBack i y) .line = some (r.s.gives i y) := by
        show Line.works _ = _
        rw [← bk]
        unfold Line.works locked; rw [ln]; rfl
      obtain ⟨g2, u2⟩ := moves_inv g1 u1 m2
      have wk := g.lends_worker hy q.2
      have il : i < r.s.nextTask + 1 := Nat.lt_succ_of_le (Nat.le_of_not_lt fun q => by have := g.threads i q; rw [this] at hy; cases hy)
      refine ⟨⟨g2, u2, h.line, ?_⟩, _, m, .inr ⟨⟨_, ln⟩, m2⟩⟩
      -- one more computes
      have w1 : (r.s.gives i y).withTask = r.s.withTask := withTask_same (gives_any hy (fun h => h.worker) rfl) rfl rfl rfl
      have b1 : (r.s.gives i y).busy = r.s.busy + 1 := by
        have := count_set (fun j => (r.s.threads j).any fun h => h.worker && !h.lends) i true (r.s.nextTask + 1) il
        rw [hy] at this
        simp only [Option.any_some, wk, q.2, Bool.not_true, Bool.and_false, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at this
        have e : (r.s.gives i y).count (fun h => h.worker && !h.lends) = r.s.count (fun h => h.worker && !h.lends) + 1 := by
          unfold count
          rw [← this]
          show ((List.range (r.s.nextTask + 1)).filter fun j => (upd r.s.threads i (some { y with lends := false }) j).any _).length = _
          congr 2; funext j; simp only [upd]; split
          · simp [wk]
          · rfl
        unfold busy
        rw [e]; show _ + 1 + r.s.back + r.s.coming + r.s.leaving = _; omega
      have k := h.counted
      exact ⟨k.queued, k.above, by show r.c.idle = (r.s.made : Int) - ((r.s.gives i y).withTask : Nat); rw [w1]; exact k.idle,
        fun q => by show r.c.places - 1 = (r.s.max : Int) - ((r.s.gives i y).busy : Nat); rw [k.places q, b1]; omega, k.over⟩
    · cases e

end Tasks

#print axioms Tasks.moves_right
