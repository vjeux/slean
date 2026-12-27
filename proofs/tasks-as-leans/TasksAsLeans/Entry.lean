import TasksAsLeans.Steps

/-! # The invariant through one entry of the line -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place}

/-- A dead one is dropped. -/
theorem GoodAt.drop {t : Tid} {lim : List Tid} (g : s.GoodAt P (t :: lim) loc) (hd : ∀ x, s.tasks t = some x → x.dead = true) : s.GoodAt P lim (upd loc t none) := by
  have pm := placed_gone (a := s.at_ (t :: lim)) (a' := s.at_ lim) (loc := loc) g.mem g.nodup (t := t) (src := .limbo) ⟨[], lim, by simp [at_], by simp [at_]⟩
    fun pl n => by cases pl <;> first | rfl | exact absurd rfl n
  refine ⟨pm.1, pm.2, fun u pl hu => ?_, fun u pl hu hn => ?_, g.over, g.promise, g.dead, fun u y hy hu => ?_, g.there, g.threads, g.thread, g.made⟩
  · simp only [upd] at hu; split at hu
    · cases hu
    · exact g.task u pl hu
  · simp only [upd] at hu; split at hu
    · cases hu
    · exact g.own u pl hu hn
  · simp only [upd] at hu; split at hu
    · next e => subst e; exact g.dead u y hy (hd y hy)
    · exact g.nowhere u y hy hu

/-- More workers may have been made. -/
theorem GoodAt.one {lim : List Tid} (g : s.GoodAt P lim loc) (new : Bool) (most : Nat) : (s.one new most).GoodAt P lim loc := by
  unfold LSt.one; split
  · exact ⟨g.mem, g.nodup, g.task, g.own, g.over, g.promise, g.dead, g.nowhere, g.there, g.threads, g.thread, Nat.le_succ_of_le g.made⟩
  · exact g

theorem GoodAt.spare {lim : List Tid} (g : s.GoodAt P lim loc) (new : Bool) (e : Entry) : (s.spare new e).GoodAt P lim loc := by
  unfold LSt.spare; split
  · exact g.one new _
  · exact g

/-- One is queued. -/
theorem GoodAt.push {t : Tid} {lim : List Tid} {p : Nat} (g : s.GoodAt P (t :: lim) loc) (hk : ∀ x, s.tasks t = some x → x.kind = .queued p) :
    ({ s with queue := upd s.queue p (s.queue p ++ [t]) } : LSt M L V).GoodAt P lim (upd loc t (some (.queue p))) := by
  have lt : loc t = some .limbo := (g.mem .limbo t).mp (by simp [at_])
  obtain ⟨x, hx, hv, hpr, hc⟩ := g.task t _ lt
  have pm := placed_move (a := s.at_ (t :: lim)) (a' := ({ s with queue := upd s.queue p (s.queue p ++ [t]) } : LSt M L V).at_ lim) (loc := loc) g.mem g.nodup (t := t)
    (src := .limbo) (to := .queue p) (by simp) ⟨[], lim, by simp [at_], by simp [at_]⟩ ⟨s.queue p, [], by simp [at_], by simp [at_, upd]⟩ fun pl n1 n2 => by
      cases pl with
      | limbo => exact absurd rfl n1
      | queue p' => have : p' ≠ p := fun e => n2 (e ▸ rfl); simp [at_, upd, this]
      | _ => rfl
  refine ⟨pm.1, pm.2, fun u pl hu => ?_, fun u pl hu hn => ?_, g.over, g.promise, g.dead, fun u y hy hu => ?_, g.there, g.threads, g.thread, g.made⟩
  · simp only [upd] at hu; split at hu
    · next e => subst e; cases hu; exact ⟨x, hx, hv, hpr, hk x hx, hc⟩
    · exact g.task u pl hu
  · simp only [upd] at hu; split at hu
    · next e => subst e; exact g.own u _ lt (by simp)
    · exact g.own u pl hu hn
  · simp only [upd] at hu; split at hu
    · cases hu
    · exact g.nowhere u y hy hu

theorem GoodAt.nolive {t : Tid} {lim : List Tid} (g : s.GoodAt P (t :: lim) loc) : ∃ x, s.tasks t = some x ∧ (x.dead = false → x.code.isSome = true) ∧ s.threads (t + 1) = none := by
  have lt : loc t = some .limbo := (g.mem .limbo t).mp (by simp [at_])
  obtain ⟨x, hx, _, _, hc⟩ := g.task t _ lt
  refine ⟨x, hx, fun hd => ?_, g.own t _ lt (by simp)⟩
  rcases hc with h | ⟨f, c, h, _⟩
  · rw [h] at hd; cases hd
  · rw [h]; rfl

/-- **One that's handed on, and isn't `sync` or is dead.** -/
theorem GoodAt.hand {t : Tid} {lim : List Tid} (g : s.GoodAt P (t :: lim) loc) (new : Bool) (ns : s.isSync t = false) {late : Bool} :
    ∃ loc', (s.hand new t late).GoodAt P lim loc' ∧ (s.hand new t late).withTask = s.withTask ∧ s.made ≤ (s.hand new t late).made := by
  obtain ⟨x, hx, live, no⟩ := g.nolive
  -- one that's queued, dead or not
  have pushed : ∀ p, x.kind = .queued p → ∃ loc', ({ s.one new (s.max + s.lent) with queue := upd s.queue p (s.queue p ++ [t]) } : LSt M L V).GoodAt P lim loc' ∧
      ({ s.one new (s.max + s.lent) with queue := upd s.queue p (s.queue p ++ [t]) } : LSt M L V).withTask = s.withTask ∧
      s.made ≤ ({ s.one new (s.max + s.lent) with queue := upd s.queue p (s.queue p ++ [t]) } : LSt M L V).made := fun p hk => by
    have ot : (s.one new (s.max + s.lent)).queue = s.queue ∧ (s.one new (s.max + s.lent)).withTask = s.withTask ∧ s.made ≤ (s.one new (s.max + s.lent)).made := by
      unfold LSt.one; split
      · exact ⟨rfl, rfl, Nat.le_succ _⟩
      · exact ⟨rfl, rfl, Nat.le_refl _⟩
    have g1 := g.one new (s.max + s.lent)
    have g2 := g1.push (p := p) fun y hy => by rw [one_tasks, hx] at hy; cases hy; exact hk
    rw [ot.1] at g2
    exact ⟨_, g2, ot.2.1, ot.2.2⟩
  cases hd : x.dead with
  | true =>
    by_cases hl : (late && x.kind.isQueued) = true
    · have hq : x.kind.isQueued = true := (Bool.and_eq_true_iff.mp hl).2
      cases hk : x.kind with
      | queued p =>
        have : s.hand new t late = { s.one new (s.max + s.lent) with queue := upd s.queue p (s.queue p ++ [t]) } := by unfold LSt.hand; simp [hx, hk, (Bool.and_eq_true_iff.mp hl).1, Kind.isQueued]
        rw [this]; exact pushed p hk
      | _ => rw [hk] at hq; cases hq
    · have : s.hand new t late = s := by
        unfold LSt.hand
        simp only [hx, hd, show (late && x.kind.isQueued) = false by simpa using hl, Bool.not_false, Bool.and_self, ↓reduceIte]
      rw [this]; exact ⟨_, g.drop (fun y hy => by rw [hx] at hy; cases hy; exact hd), rfl, Nat.le_refl _⟩
  | false =>
    cases hk : x.kind with
    | sync => simp [LSt.isSync, hx, hd, hk] at ns
    | queued p =>
      have : s.hand new t late = { s.one new (s.max + s.lent) with queue := upd s.queue p (s.queue p ++ [t]) } := by unfold LSt.hand; simp [hx, hd, hk]
      rw [this]; exact pushed p hk
    | dedicated =>
      have hc := live hd
      have hh : s.hand new t late = s.ownThread t := by unfold LSt.hand; simp [hx, hd, hk, hc]
      have wt : (s.ownThread t).withTask = s.withTask := by
        refine withTask_same (fun j => ?_) rfl rfl rfl
        simp only [LSt.ownThread, upd]; split
        · next e => subst e; rw [no]; rfl
        · rfl
      rw [hh]
      exact ⟨_, g.ownThread (by simp [Table.pool, hx, hk]) (by simp [hx, hk]), wt, Nat.le_refl _⟩

theorem GoodAt.hands (new : Bool) {late : Bool} : ∀ (ts : List Tid) {s : LSt M L V} {loc : Tid → Option Place} {lim : List Tid}, s.GoodAt P (ts ++ lim) loc → (∀ t ∈ ts, s.isSync t = false) →
    ∃ loc', (ts.foldl (fun s t => s.hand new t late) s).GoodAt P lim loc' ∧ (ts.foldl (fun s t => s.hand new t late) s).withTask = s.withTask ∧
      s.made ≤ (ts.foldl (fun s t => s.hand new t late) s).made
  | [], _, loc, _, g, _ => ⟨loc, g, rfl, Nat.le_refl _⟩
  | t :: ts, s, _, _, g, ns => by
    obtain ⟨l1, g1, w1, m1⟩ := g.hand new (ns t (List.mem_cons_self ..)) (late := late)
    obtain ⟨l2, g2, w2, m2⟩ := GoodAt.hands new ts g1 fun u hu => ((hand_keeps s new t).isSync u).trans (ns u (List.mem_cons_of_mem _ hu))
    exact ⟨l2, g2, w2.trans w1, Nat.le_trans m1 m2⟩

/-- Those that have no task leave. -/
theorem GoodAt.allLeave {lim : List Tid} (g : s.GoodAt P lim loc) : s.allLeave.GoodAt P lim loc := by
  unfold LSt.allLeave; split
  · exact ⟨g.mem, g.nodup, g.task, g.own, g.over, g.promise, g.dead, g.nowhere, g.there, g.threads, g.thread, Nat.le_min.mpr ⟨g.made, Nat.le_refl _⟩⟩
  · exact g

/-- What starts at the end of a hold. -/
theorem GoodAt.starts : ∀ (n : Nat) {s : LSt M L V} {loc : Tid → Option Place}, s.GoodAt P [] loc → ∃ loc', (starts.go n s).GoodAt P [] loc'
  | 0, _, loc, g => ⟨loc, g.allLeave⟩
  | n + 1, s, loc, g => by
    unfold starts.go
    split
    · exact ⟨loc, g⟩
    · next hi =>
      cases hf : s.first with
      | none => exact ⟨loc, g.allLeave⟩
      | some b =>
        obtain ⟨t, s1⟩ := b
        have g1 := g.first hf
        obtain ⟨p, ts, _, eq, e1⟩ := first_is hf
        obtain ⟨h1, h2, h3, h4, h5, _⟩ := first_rest hf
        dsimp only
        split
        · next hd => exact GoodAt.starts n (g1.drop fun y hy => by rw [hy] at hd; exact hd)
        · next hd =>
          obtain ⟨x, hx, live, no⟩ := g1.nolive
          have hd' : x.dead = false := by simpa [hx] using hd
          obtain ⟨⟨f, c⟩, hc⟩ := Option.isSome_iff_exists.mp (live hd')
          have hb : s1.begins t = some (s1.setTask t { x with code := none }, c (f.bind fun f => (s1.tasks f).bind (·.val))) := by simp [LSt.begins, hx, hc]
          rw [hb]
          have lq : loc t = some (.queue p) := (g.mem (.queue p) t).mp (by simp [at_, eq])
          have hk : x.kind = .queued p := by
            obtain ⟨y, hy, _, _, hk, _⟩ := g.task t _ lq
            rw [← first_tasks hf, hx] at hy; cases hy; exact hk
          have room : ((s1.setTask t { x with code := none }).add t (c (f.bind fun f => (s1.tasks f).bind (·.val))) true false).withTask ≤ s1.made := by
            have i0 : s.idle ≠ 0 := by simp at hi; exact hi.1
            have w1 : s1.withTask = s.withTask := withTask_eq h1 h3 h4 h5
            have := count_add_le (s := s1.setTask t { x with code := none }) t (c (f.bind fun f => (s1.tasks f).bind (·.val))) false (·.worker)
            have w2 : (s1.setTask t { x with code := none }).withTask = s1.withTask := rfl
            unfold LSt.idle at i0
            unfold LSt.withTask LSt.coming at *
            show _ + s1.back + _ ≤ _
            simp only [LSt.add, setTask] at this w2 ⊢
            omega
          exact GoodAt.starts n (g1.add hb (by simp [Table.pool, hx, hk]) (by simp [hx, hk]) room)

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.hands
#print axioms Tasks.LSt.GoodAt.starts
