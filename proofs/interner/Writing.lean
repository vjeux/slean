import Tables

/-! # The writes of the thread that has the lock -/

set_option linter.unusedSectionVars false

namespace Interner

variable {N : Type} [DecidableEq N] {hash : N → UInt64} {M : Mem N}

/-- Each name whose adding is done with is in the last table. -/
theorem Good.last (h : Good hash M) {x} (hx : x < M.ins) : ∃ p, M.isIn M.cur p x := by
  rcases h.there x M.cur hx (Nat.le_refl _) with h1 | ⟨p, h1, _⟩
  · omega
  · exact ⟨p, h1⟩

theorem curT_le (h : Good hash M) {k} (hk : k ≤ M.cur) : M.curT k ≤ M.now := by
  rcases Nat.eq_zero_or_pos k with h1 | h1
  · rw [h1, h.cur0]; omega
  · exact (h.curs k h1 hk).1

/-! ## A name -/

theorem Good.cell (h : Good hash M) (q : Quiet M) {n} (hn : ∀ i m t, M.cell i = some (m, t) → m ≠ n) (hl : M.len + 1 < 2 ^ 32) :
    let M' : Mem N := { M.tick with cell := upd M.cell M.len (some ((M.cell M.len).getD (n, M.now + 1))) }
    Good hash M' ∧ Grow M M' ∧ Holds M' (.count n M.len) := by
  have e : M.cell M.len = none := by
    cases h1 : M.cell M.len with
    | none => rfl
    | some c => have := q.cell M.len c.1 c.2 h1; have := q.len; omega
  have keep : ∀ i n' t, M.cell i = some (n', t) → upd M.cell M.len (some (n, M.now + 1)) i = some (n', t) := fun i n' t h1 => by
    rw [upd_ne _ _ (fun e' => by rw [e', e] at h1; cases h1)]; exact h1
  rw [e]
  refine ⟨⟨fun i hi => ?_, fun i j m t t' hi hj => ?_, fun i m t hi => ?_, h.noTab, fun k s hs => Nat.le_succ_of_le (h.tabT k s hs),
    fun k p hp => ?_, h.once, h.path, h.told, h.cur0, fun k h1 h2 => ⟨Nat.le_succ_of_le (h.curs k h1 h2).1, (h.curs k h1 h2).2⟩,
    h.up, fun x hx => Nat.le_succ_of_le (h.readyT x hx), h.there, h.half⟩,
    ⟨Nat.le_succ _, keep, fun _ _ h => h, fun _ _ _ => ⟨rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _,
      fun _ _ => rfl, fun x h1 h2 => absurd h2 (Nat.not_lt.2 h1)⟩,
    q.len, q.len, ⟨M.now + 1, by simp⟩, fun i m t hi => ?_, q.tab, q.first⟩
  · obtain ⟨m, t, h1⟩ := h.cells i hi; exact ⟨m, t, keep i m t h1⟩
  · change upd M.cell M.len (some (n, M.now + 1)) i = _ at hi
    change upd M.cell M.len (some (n, M.now + 1)) j = _ at hj
    by_cases h1 : i = M.len <;> by_cases h2 : j = M.len
    · rw [h1, h2]
    · rw [h1, upd_same] at hi; cases hi; rw [upd_ne _ _ h2] at hj; exact absurd rfl (hn j _ _ hj)
    · rw [h2, upd_same] at hj; cases hj; rw [upd_ne _ _ h1] at hi; exact absurd rfl (hn i _ _ hi)
    · rw [upd_ne _ _ h1] at hi; rw [upd_ne _ _ h2] at hj; exact h.one i j m t t' hi hj
  · change upd M.cell M.len (some (n, M.now + 1)) i = _ at hi
    by_cases h1 : i = M.len
    · rw [h1, upd_same] at hi; cases hi; exact ⟨Nat.le_refl _, by rw [h1]; exact hl⟩
    · rw [upd_ne _ _ h1] at hi; exact ⟨Nat.le_succ_of_le (h.cellT i m t hi).1, (h.cellT i m t hi).2⟩
  · obtain ⟨h1, h2, h3, m, t, h4, h5⟩ := h.slots k p hp
    exact ⟨h1, Nat.le_succ_of_le h2, h3, m, t, keep _ m t h4, h5⟩
  · change upd M.cell M.len (some (n, M.now + 1)) i = _ at hi
    by_cases h1 : i = M.len
    · rw [h1]; exact Nat.le_of_eq q.len
    · rw [upd_ne _ _ h1] at hi; exact Nat.le_of_lt (q.cell i m t hi)

/-! ## A table -/

theorem grows_iff (M : Mem N) : M.grows = true ↔ 2 ^ (M.cur + 10) < M.len := by
  simp only [Mem.grows, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul, gt_iff_lt]

theorem not_grows {M : Mem N} (h : M.grows = false) : M.len ≤ 2 ^ (M.cur + 10) := by
  rcases Nat.lt_or_ge (2 ^ (M.cur + 10)) M.len with h1 | h1
  · rw [(grows_iff M).2 h1] at h; cases h
  · exact h1

/-- What the last table has, whoever adds a name finds in the table that the entry goes to. -/
theorem Good.hasRoom (h : Good hash M) {n id s} (hs : M.tab M.room = some s) (hh : Holds M (.room n id)) :
    Holds M (.put n id M.room M.grows) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
  have hg : M.grows = false := by
    cases hg : M.grows with
    | false => rfl
    | true => rw [h5 M.room (by simp [Mem.room, hg])] at hs; cases hs
  have hr : M.room = M.cur := by simp [Mem.room, hg]
  rw [hr] at hs
  rw [hr, hg]
  exact ⟨h1, h2, h3, h4, h5, by simp, ⟨s, hs⟩, fun p hp => (h.told _ p (Nat.le_refl _) hp).1, fun x hx => h.last hx,
    by have := not_grows hg; omega⟩

/-- The new table that is made is whole before others get to it, and it can be made. -/
theorem Good.makes (h : Good hash M) {n id} (hs : M.tab M.room = none) (hh : Holds M (.room n id)) :
    ∃ T, grown (M.slot (M.room - 1)) M.room = some T ∧
      (let M' : Mem N := { M.tick with tab := upd M.tab M.room (some (M.now + 1)), slot := upd M.slot M.room T,
                                       slotT := upd M.slotT M.room fun _ => M.now + 1 }
       Good hash M' ∧ Grow M M' ∧ Holds M' (.put n id M.room M.grows)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
  -- what `grown` gives: the entries of the last table, if there is one
  have key : ∃ T, grown (M.slot (M.room - 1)) M.room = some T ∧ Table M.room T ∧
      (∀ p, T p ≠ 0 → ∃ q, M.slot M.cur q = T p) ∧ (∀ x, x < M.ins → ∃ p, T p ≠ 0 ∧ idOf (T p) = x) ∧
      (M.room ≤ M.cur → ∀ p, T p = 0) ∧ M.ins + 1 ≤ 2 ^ (M.room + 10) := by
    cases hg : M.grows with
    | false =>
      have hr : M.room = M.cur := by simp [Mem.room, hg]
      rw [hr] at hs ⊢
      have h0 : M.cur = 0 := by
        rcases Nat.eq_zero_or_pos M.cur with h7 | h7
        · exact h7
        · obtain ⟨_, s, h8, _⟩ := h.curs M.cur h7 (Nat.le_refl _); rw [hs] at h8; cases h8
      have h7 := h6 hs
      rw [h0]
      exact ⟨_, rfl, .empty 0, fun p hp => absurd rfl hp, fun x hx => by omega, fun _ _ => rfl,
        by have := not_grows hg; rw [h0] at this; omega⟩
    | true =>
      have hr : M.room = M.cur + 1 := by simp [Mem.room, hg]
      rw [hr]
      have h8 : M.ins < size (M.cur + 1) := by
        have := lt_size h.half; rw [size_succ]; omega
      obtain ⟨T, h9, h10, h11, h12⟩ := copy_ok (k := M.cur + 1) (h.table M.cur).once
        (fun p hp => (h.told _ p (Nat.le_refl _) hp).1) h8 (size M.cur)
      refine ⟨T, h9, h10, fun p hp => ?_, fun x hx => ?_, fun h13 => by omega, ?_⟩
      · obtain ⟨q, _, h13⟩ := h11 p hp; exact ⟨q, h13⟩
      · obtain ⟨p, h13, h14⟩ := h.last hx
        obtain ⟨q, h15⟩ := h12 p (h.slots _ p h13).1 h13
        exact ⟨q, by rw [h15]; exact h13, by rw [h15]; exact h14⟩
      · have h13 := h.half
        have : 2 ^ (M.cur + 1 + 10) = 2 * 2 ^ (M.cur + 10) := by
          rw [show M.cur + 1 + 10 = (M.cur + 10) + 1 by omega, Nat.pow_succ]; omega
        have : 0 < 2 ^ (M.cur + 10) := Nat.pow_pos (by omega)
        omega
  obtain ⟨T, hT, tT, fromT, allT, newT, roomT⟩ := key
  have old : ∀ k p, k ≠ M.room → upd M.slot M.room T k p = M.slot k p ∧ (upd M.slotT M.room fun _ => M.now + 1) k p = M.slotT k p :=
    fun k p hk => by rw [upd_ne _ _ hk, upd_ne _ _ hk]; exact ⟨rfl, rfl⟩
  have none0 : ∀ p, M.slot M.room p = 0 := h.noTab _ hs
  -- what a slot has that a reader can get to is as it was
  have told : ∀ k p, k ≤ M.cur → upd M.slot M.room T k p ≠ 0 → k ≠ M.room := fun k p hk hp e => by
    rw [e, upd_same] at hp; exact hp (newT (by omega) p)
  have keep : ∀ k s, M.tab k = some s → upd M.tab M.room (some (M.now + 1)) k = some s := fun k s h7 => by
    rw [upd_ne _ _ (fun e => by rw [e, hs] at h7; cases h7)]; exact h7
  refine ⟨T, hT, ⟨h.cells, h.one, fun i m t hi => ⟨Nat.le_succ_of_le (h.cellT i m t hi).1, (h.cellT i m t hi).2⟩, fun k hk p => ?_,
    fun k s hk => ?_, fun k p hp => ?_, fun k p q x hp hq => ?_, fun k p hp => ?_, fun k p hk hp => ?_, h.cur0, fun k h7 h8 => ?_,
    h.up, fun x hx => Nat.le_succ_of_le (h.readyT x hx), fun x k hx hk => ?_, h.half⟩,
    ⟨Nat.le_succ _, fun _ _ _ h => h, keep, fun k p hp => old k p fun e => hp (by rw [e]; exact none0 p), Nat.le_refl _, fun _ _ => rfl,
      Nat.le_refl _, fun _ _ => rfl, fun x h7 h8 => absurd h8 (Nat.not_lt.2 h7)⟩,
    h1, h2, h3, h4, fun j hj => ?_, rfl, ⟨M.now + 1, by simp⟩, fun p hp => ?_, fun x hx => ?_, roomT⟩
  · change upd M.tab M.room (some (M.now + 1)) k = none at hk
    have e : k ≠ M.room := fun e => by rw [e, upd_same] at hk; cases hk
    rw [upd_ne _ _ e] at hk
    show upd M.slot M.room T k p = 0
    rw [(old k p e).1]; exact h.noTab k hk p
  · change upd M.tab M.room (some (M.now + 1)) k = some s at hk
    by_cases e : k = M.room
    · rw [e, upd_same] at hk; cases hk; exact Nat.le_refl _
    · rw [upd_ne _ _ e] at hk; exact Nat.le_succ_of_le (h.tabT k s hk)
  · change upd M.slot M.room T k p ≠ 0 at hp
    show p < size k ∧ (upd M.slotT M.room fun _ => M.now + 1) k p ≤ M.now + 1 ∧
      (∃ s, upd M.tab M.room (some (M.now + 1)) k = some s ∧ s ≤ (upd M.slotT M.room fun _ => M.now + 1) k p) ∧
      ∃ n t, M.cell (idOf (upd M.slot M.room T k p)) = some (n, t) ∧ t ≤ (upd M.slotT M.room fun _ => M.now + 1) k p ∧
        hi (upd M.slot M.room T k p) = hi (hash n)
    by_cases e : k = M.room
    · subst e
      rw [upd_same] at hp ⊢; rw [upd_same, upd_same]
      obtain ⟨q, h7⟩ := fromT p hp
      obtain ⟨_, h8, _, m, t, h9, h10, h11⟩ := h.slots M.cur q (by rw [h7]; exact hp)
      rw [h7] at h9 h11
      exact ⟨tT.lt p hp, Nat.le_refl _, ⟨_, rfl, Nat.le_refl _⟩, m, t, h9, by omega, h11⟩
    · rw [(old k p e).1] at hp ⊢; rw [(old k p e).2]
      obtain ⟨h7, h8, ⟨s, h9, h10⟩, m, t, h11⟩ := h.slots k p hp
      exact ⟨h7, by omega, ⟨s, keep k s h9, h10⟩, m, t, h11⟩
  · change upd M.slot M.room T k p ≠ 0 ∧ idOf (upd M.slot M.room T k p) = x at hp
    change upd M.slot M.room T k q ≠ 0 ∧ idOf (upd M.slot M.room T k q) = x at hq
    by_cases e : k = M.room
    · subst e; rw [upd_same] at hp hq; exact tT.once p q hp.1 hq.1 (by rw [hp.2, hq.2])
    · rw [(old k p e).1] at hp; rw [(old k q e).1] at hq; exact h.once k p q x hp hq
  · change upd M.slot M.room T k p ≠ 0 at hp
    show ∃ i, i < size k ∧ place k (upd M.slot M.room T k p) i = p ∧ ∀ j, j < i →
      upd M.slot M.room T k (place k (upd M.slot M.room T k p) j) ≠ 0 ∧
      (upd M.slotT M.room fun _ => M.now + 1) k (place k (upd M.slot M.room T k p) j) ≤ (upd M.slotT M.room fun _ => M.now + 1) k p
    by_cases e : k = M.room
    · subst e; rw [upd_same] at hp ⊢; rw [upd_same]
      obtain ⟨i, h7, h8, h9⟩ := tT.path p hp
      exact ⟨i, h7, h8, fun j hj => ⟨h9 j hj, Nat.le_refl _⟩⟩
    · rw [(old k p e).1] at hp ⊢
      obtain ⟨i, h7, h8, h9⟩ := h.path k p hp
      exact ⟨i, h7, h8, fun j hj => by rw [(old k _ e).1, (old k _ e).2, (old k p e).2]; exact h9 j hj⟩
  · have e := told k p hk hp
    change upd M.slot M.room T k p ≠ 0 at hp
    show idOf (upd M.slot M.room T k p) < M.ins ∧
      M.ready (idOf (upd M.slot M.room T k p)) ≤ max (M.curT k) ((upd M.slotT M.room fun _ => M.now + 1) k p)
    rw [(old k p e).1] at hp ⊢; rw [(old k p e).2]; exact h.told k p hk hp
  · obtain ⟨h9, s, h10, h11⟩ := h.curs k h7 h8
    exact ⟨Nat.le_succ_of_le h9, s, keep k s h10, h11⟩
  · rcases h.there x k hx hk with h7 | ⟨p, h7, h8⟩
    · exact .inl h7
    · have e : k ≠ M.room := fun e => h7.1 (by rw [e]; exact none0 p)
      refine .inr ⟨p, ?_, ?_⟩
      · show upd M.slot M.room T k p ≠ 0 ∧ idOf (upd M.slot M.room T k p) = x
        rw [(old k p e).1]; exact h7
      · show (upd M.slotT M.room fun _ => M.now + 1) k p ≤ _
        rw [(old k p e).2]; exact h8
  · show upd M.tab M.room (some (M.now + 1)) j = none
    rw [upd_ne _ _ (by omega)]
    exact h5 j (by have : M.cur ≤ M.room := by simp [Mem.room]
                   omega)
  · change upd M.slot M.room T M.room p ≠ 0 at hp
    show idOf (upd M.slot M.room T M.room p) < M.ins
    rw [upd_same] at hp ⊢
    obtain ⟨q, h7⟩ := fromT p hp
    rw [← h7]; exact (h.told _ q (Nat.le_refl _) (by rw [h7]; exact hp)).1
  · obtain ⟨p, h7⟩ := allT x hx
    exact ⟨p, by show upd M.slot M.room T M.room p ≠ 0 ∧ idOf (upd M.slot M.room T M.room p) = x; rw [upd_same]; exact h7⟩

end Interner
