import TasksAsLeans.Later

/-! # The invariant through the pieces of a hold -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place}

/-- The table with `t` begun. -/
theorem begins_table {s1 : LSt M L V} {t : Tid} {l : L} {x : Task L V} (hx : s.tasks t = some x) (h : s.begins t = some (s1, l)) :
    s1.tasks = upd s.tasks t (some { x with code := none }) := by
  simp only [begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, ⟨f, c⟩, _, h⟩ := h
  rw [hx] at hy; cases hy; cases h; rfl

theorem begins_later {t : Tid} {x : Task L V} (hx : s.tasks t = some x) : TLater s.tasks (upd s.tasks t (some { x with code := none })) (some t) := fun u y hy => by
  by_cases e : u = t
  · subst e; rw [hx] at hy; cases hy
    exact ⟨{ x with code := none }, by simp [upd], rfl, id, fun n => absurd rfl n⟩
  · exact ⟨y, by simp [upd, e, hy], rfl, id, fun _ => .refl y⟩

theorem GoodAt.runs_there {lim : List Tid} (g : s.GoodAt P lim loc) {i : Thr} {h : LTh L} (e : s.threads i = some h) {u : Tid} (m : u ∈ running h.frames) :
    loc u = some (.runs i) := (g.mem (.runs i) u).mp (by simp [at_, e, m])

theorem GoodAt.its {lim : List Tid} (g : s.GoodAt P lim loc) {i : Thr} {h : LTh L} (e : s.threads i = some h) (n : i ≠ 0) : (s.tasks (i - 1)).isSome = true := by
  rw [g.there]
  have : i ≤ s.nextTask := Nat.le_of_not_lt fun c => by rw [g.threads i c] at e; cases e
  have n' : (i : Nat) ≠ 0 := n
  exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero n') Nat.one_pos) this

/-- **A task out of the limbo begins on a thread of its own.** `w`: it's a worker's. -/
theorem GoodAt.add {s1 : LSt M L V} {t : Tid} {l : L} {lim : List Tid} (g : s.GoodAt P (t :: lim) loc) (hb : s.begins t = some (s1, l)) {w b : Bool}
    (hw : w = Table.pool s.tasks (some t)) (ns : (s.tasks t).any (·.kind == .sync) = false) (room : (s1.add t l w b).withTask ≤ s1.made) :
    (s1.add t l w b).GoodAt P lim (upd loc t (some (.runs (t + 1)))) := by
  have lt : loc t = some .limbo := (g.mem .limbo t).mp (by simp [at_])
  obtain ⟨x, hx, hv, hpr, hc⟩ := g.task t _ lt
  have tab := begins_table hx hb
  have tl := begins_later (s := s) hx
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := begins_threads hb
  have no : s.threads (t + 1) = none := g.own t _ lt (by simp)
  have ltn : t < s.nextTask := (g.there t).mp (by simp [hx])
  have dp : ∀ u, (s1.add t l w b).depsOf u = s.depsOf u := fun u => by
    show (s1.tasks u).elim [] _ = _
    rw [tab]; simp only [upd]; split
    · next e => subst e; simp [depsOf, hx]
    · rfl
  have th : ∀ j, j ≠ t + 1 → (s1.add t l w b).threads j = s.threads j := fun j ne => by simp [LSt.add, upd, ne, b1]
  have tht : (s1.add t l w b).threads (t + 1) = some { frames := [.runs (some t) l], worker := w, ready := b } := by simp [LSt.add, upd]
  have pm := placed_move (a := s.at_ (t :: lim)) (a' := (s1.add t l w b).at_ lim) (loc := loc) g.mem g.nodup (t := t) (src := .limbo) (to := .runs (t + 1)) (by simp)
    ⟨[], lim, by simp [at_], by simp [at_]⟩ ⟨[], [], by simp [at_, no], by simp [at_, tht, running]⟩ fun pl n1 n2 => by
      cases pl with
      | limbo => exact absurd rfl n1
      | queue p => show s1.queue p = _; rw [b2]; rfl
      | line => show s1.line.flatMap _ = _; rw [b5]; rfl
      | dep u => exact dp u
      | left i =>
        simp only [at_]
        by_cases e : i = t + 1
        · subst e; rw [tht, no]; rfl
        · rw [th i e]
      | runs i =>
        have e : i ≠ t + 1 := fun e => n2 (e ▸ rfl)
        simp only [at_]; rw [th i e]
  constructor
  · exact pm.1
  · exact pm.2
  · intro u pl hu
    simp only [upd] at hu
    show ∃ y, s1.tasks u = some y ∧ _ ∧ _ ∧ InPlace s1.tasks y pl
    rw [tab]
    split at hu
    · next e => subst e; cases hu; exact ⟨{ x with code := none }, by simp [upd], hv, hpr, trivial⟩
    · next e =>
      obtain ⟨y, hy, a1, a2, a3⟩ := g.task u pl hu
      exact ⟨y, by simp [upd, e, hy], a1, a2, tl.place (.refl y) a3⟩
  · intro u pl hu hn
    simp only [upd] at hu
    split at hu
    · next e => subst e; cases hu; exact absurd rfl hn
    · next e => rw [th (u + 1) (fun e' => e (Nat.succ.inj e'))]; exact g.own u pl hu hn
  · intro u y hy hv'
    have hy' : upd s.tasks t (some { x with code := none }) u = some y := tab ▸ hy
    simp only [upd] at hy'
    split at hy'
    · cases hy'; rw [show ({ x with code := none } : Task L V).val = x.val from rfl, hv] at hv'; cases hv'
    · exact g.over u y hy' hv'
  · intro u y hy hp
    have hy' : upd s.tasks t (some { x with code := none }) u = some y := tab ▸ hy
    simp only [upd] at hy'
    split at hy'
    · cases hy'; rfl
    · exact g.promise u y hy' hp
  · intro u y hy hp
    have hy' : upd s.tasks t (some { x with code := none }) u = some y := tab ▸ hy
    simp only [upd] at hy'
    split at hy'
    · cases hy'; rfl
    · exact g.dead u y hy' hp
  · intro u y hy hu
    have hy' : upd s.tasks t (some { x with code := none }) u = some y := tab ▸ hy
    simp only [upd] at hy' hu
    split at hu
    · cases hu
    · next e => simp only [e, ↓reduceIte] at hy'; exact g.nowhere u y hy' hu
  · intro u
    show (s1.tasks u).isSome ↔ u < s1.nextTask
    rw [tab, b6]; simp only [upd]; split
    · next e => subst e; simp [ltn]
    · exact g.there u
  · intro i hi
    have hi' : s.nextTask < i := b6 ▸ hi
    have ne : i ≠ t + 1 := fun e => by
      have a : s.nextTask < t + 1 := e ▸ hi'
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le a (Nat.succ_le_of_lt ltn))
    rw [th i ne]; exact g.threads i hi'
  · intro i h hi
    show ThreadOk P s1.tasks i h
    rw [tab]
    by_cases e : i = t + 1
    · subst e
      rw [tht] at hi; cases hi
      refine ⟨by simp, ⟨.inr ⟨rfl, rfl⟩, trivial⟩, by simp, ?_, ?_, ⟨rfl, rfl, rfl⟩, fun _ => ?_⟩
      · intro u hu
        simp only [running, List.mem_singleton] at hu; subst hu
        exact ⟨{ x with code := none }, by simp [upd], rfl⟩
      · show w = _
        rw [tl.pool (c := some (t + 1 - 1)) fun u hu => by cases hu; simp [hx], hw]
        simp
      · show (upd s.tasks t (some { x with code := none }) (t + 1 - 1)).any _ = false
        rw [hx] at ns; simp only [Nat.add_sub_cancel, upd, ↓reduceIte]; exact ns
    · rw [th i e] at hi
      refine tl.thread (g.thread i h hi) (fun u hu c => ?_) (fun u hu => ?_) (g.its hi)
      · cases c; have := g.runs_there hi hu; rw [lt] at this; simp at this
      · obtain ⟨y, hy, _⟩ := g.task u _ (g.runs_there hi hu); simp [hy]
  · exact room

/-- **A task out of the limbo gets a thread for itself,** which begins it later. -/
theorem GoodAt.ownThread {t : Tid} {lim : List Tid} (g : s.GoodAt P (t :: lim) loc) (hw : Table.pool s.tasks (some t) = false) (ns : (s.tasks t).any (·.kind == .sync) = false) :
    (s.ownThread t).GoodAt P lim (upd loc t (some (.runs (t + 1)))) := by
  have lt : loc t = some .limbo := (g.mem .limbo t).mp (by simp [at_])
  obtain ⟨x, hx, hv, hpr, hc⟩ := g.task t _ lt
  have no : s.threads (t + 1) = none := g.own t _ lt (by simp)
  have ltn : t < s.nextTask := (g.there t).mp (by simp [hx])
  have th : ∀ j, j ≠ t + 1 → (s.ownThread t).threads j = s.threads j := fun j ne => by simp [LSt.ownThread, upd, ne]
  have tht : (s.ownThread t).threads (t + 1) = some { frames := [.starts t] } := by simp [LSt.ownThread, upd]
  have pm := placed_move (a := s.at_ (t :: lim)) (a' := (s.ownThread t).at_ lim) (loc := loc) g.mem g.nodup (t := t) (src := .limbo) (to := .runs (t + 1)) (by simp)
    ⟨[], lim, by simp [at_], by simp [at_]⟩ ⟨[], [], by simp [at_, no], by simp [at_, tht, running]⟩ fun pl n1 n2 => by
      cases pl with
      | limbo => exact absurd rfl n1
      | queue p | line | dep u => rfl
      | left i =>
        simp only [at_]
        by_cases e : i = t + 1
        · subst e; rw [tht, no]; rfl
        · rw [th i e]
      | runs i =>
        have e : i ≠ t + 1 := fun e => n2 (e ▸ rfl)
        simp only [at_]; rw [th i e]
  constructor
  · exact pm.1
  · exact pm.2
  · intro u pl hu
    simp only [upd] at hu
    split at hu
    · next e => subst e; cases hu; exact ⟨x, hx, hv, hpr, trivial⟩
    · exact g.task u pl hu
  · intro u pl hu hn
    simp only [upd] at hu
    split at hu
    · next e => subst e; cases hu; exact absurd rfl hn
    · next e => rw [th (u + 1) (fun e' => e (Nat.succ.inj e'))]; exact g.own u pl hu hn
  · exact g.over
  · exact g.promise
  · exact g.dead
  · intro u y hy hu
    simp only [upd] at hu
    split at hu
    · cases hu
    · exact g.nowhere u y hy hu
  · exact g.there
  · intro i hi
    have ne : i ≠ t + 1 := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (show s.nextTask < t + 1 from e ▸ hi) (Nat.succ_le_of_lt ltn))
    rw [th i ne]; exact g.threads i hi
  · intro i h hi
    by_cases e : i = t + 1
    · subst e
      rw [tht] at hi; cases hi
      refine ⟨by simp, ⟨rfl, rfl⟩, by simp, ⟨⟨x, hx, hc⟩, fun u hu => by cases hu⟩, ?_, ⟨rfl, rfl, rfl⟩, fun _ => ns⟩
      show false = (t + 1 != 0 && Table.pool s.tasks (some t))
      rw [hw]; simp
    · rw [th i e] at hi; exact g.thread i h hi
  · have : (s.ownThread t).withTask = s.withTask := withTask_same (fun j => by
      simp only [LSt.ownThread, upd]; split
      · next e => subst e; rw [no]; rfl
      · rfl) rfl rfl rfl
    rw [this]; exact g.made

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.add
