import Writing

/-! # An entry is written, and `table` stored -/

set_option linter.unusedSectionVars false

namespace Interner

variable {N : Type} [DecidableEq N] {hash : N → UInt64} {M : Mem N}

/-- The memory with the entry `e` in slot `p` of table `k`, written now. -/
def Mem.entered (M : Mem N) (k p : Nat) (e : UInt64) : Mem N :=
  { M.tick with slot := upd M.slot k (upd (M.slot k) p e), slotT := upd M.slotT k (upd (M.slotT k) p (M.now + 1)) }

theorem entered_at (M : Mem N) (k p e) : (M.entered k p e).slot k p = e ∧ (M.entered k p e).slotT k p = M.now + 1 := by
  simp [Mem.entered]

theorem entered_ne (M : Mem N) {k p} (e) {k' p'} (h : ¬ (k' = k ∧ p' = p)) :
    (M.entered k p e).slot k' p' = M.slot k' p' ∧ (M.entered k p e).slotT k' p' = M.slotT k' p' := by
  by_cases h1 : k' = k
  · subst h1
    have h2 : p' ≠ p := fun h2 => h ⟨rfl, h2⟩
    simp [Mem.entered, upd_ne _ _ h2]
  · simp [Mem.entered, upd_ne _ _ h1]

/-- What an entry's writing changes of a table: nothing that was there. -/
theorem Good.entered (h : Good hash M) {n id k p t s} (hid : id = M.ins) (hc : M.cell id = some (n, t)) (hk : M.tab k = some s)
    (hn : ∀ q, M.slot k q ≠ 0 → idOf (M.slot k q) < M.ins) (hf : free k (M.slot k) (entry (hash n) id) (size k) 0 = some p) :
    let M' := M.entered k p (entry (hash n) id)
    M.slot k p = 0 ∧ (∀ k' q, M.slot k' q ≠ 0 → M'.slot k' q = M.slot k' q ∧ M'.slotT k' q = M.slotT k' q) ∧
    M'.isIn k p id ∧ M'.slotT k p = M.now + 1 ∧
    (∀ k' q, M'.slot k' q ≠ 0 → k' = k ∧ q = p ∨ M.slot k' q ≠ 0 ∧ M'.slot k' q = M.slot k' q ∧ M'.slotT k' q = M.slotT k' q) ∧
    (∀ k' q, M'.slot k' q ≠ 0 → q < size k' ∧ M'.slotT k' q ≤ M.now + 1 ∧ (∃ s, M.tab k' = some s ∧ s ≤ M'.slotT k' q) ∧
      ∃ n t, M.cell (idOf (M'.slot k' q)) = some (n, t) ∧ t ≤ M'.slotT k' q ∧ hi (M'.slot k' q) = hi (hash n)) ∧
    (∀ k' q r x, M'.isIn k' q x → M'.isIn k' r x → q = r) ∧
    (∀ k' q, M'.slot k' q ≠ 0 → ∃ i, i < size k' ∧ place k' (M'.slot k' q) i = q ∧
      ∀ j, j < i → M'.slot k' (place k' (M'.slot k' q) j) ≠ 0 ∧ M'.slotT k' (place k' (M'.slot k' q) j) ≤ M'.slotT k' q) ∧
    (∀ k', M.tab k' = none → ∀ q, M'.slot k' q = 0) := by
  intro M'
  have hb := (h.cellT id n t hc).2
  have he : entry (hash n) id ≠ 0 := entry_ne hb
  have hi1 : idOf (entry (hash n) id) = id := idOf_entry hb
  have hn' : ∀ q, M.slot k q ≠ 0 → idOf (M.slot k q) ≠ idOf (entry (hash n) id) := fun q hq e => by
    have := hn q hq; rw [e, hi1] at this; omega
  obtain ⟨tab', h0, i, h1, h2, h3⟩ := (h.table k).put he hn' hf
  have new := entered_at M k p (entry (hash n) id)
  have keep : ∀ k' q, M.slot k' q ≠ 0 → M'.slot k' q = M.slot k' q ∧ M'.slotT k' q = M.slotT k' q := fun k' q hq =>
    entered_ne M _ fun e => hq (by rw [e.1, e.2]; exact h0)
  have cases' : ∀ k' q, M'.slot k' q ≠ 0 →
      k' = k ∧ q = p ∨ M.slot k' q ≠ 0 ∧ M'.slot k' q = M.slot k' q ∧ M'.slotT k' q = M.slotT k' q := fun k' q hq => by
    by_cases e : k' = k ∧ q = p
    · exact .inl e
    · have := entered_ne M (entry (hash n) id) e
      exact .inr ⟨by rw [← this.1]; exact hq, this⟩
  refine ⟨h0, keep, ⟨by rw [new.1]; exact he, by rw [new.1]; exact hi1⟩, new.2, cases', fun k' q hq => ?_, fun k' q r x hq hr => ?_,
    fun k' q hq => ?_, fun k' hk' q => ?_⟩
  · rcases cases' k' q hq with ⟨e1, e2⟩ | ⟨h4, h5, h6⟩
    · subst e1; subst e2
      rw [new.1, new.2, hi1]
      exact ⟨by rw [← h2]; exact place_lt .., Nat.le_refl _, ⟨s, hk, Nat.le_succ_of_le (h.tabT _ s hk)⟩, n, t, hc,
        Nat.le_succ_of_le (h.cellT id n t hc).1, hi_entry hb⟩
    · obtain ⟨h7, h8, h9, h10⟩ := h.slots k' q h4
      rw [h5, h6]; exact ⟨h7, Nat.le_succ_of_le h8, h9, h10⟩
  · have old : ∀ {q}, M.slot k' q ≠ 0 → M'.slot k' q = M.slot k' q → k' = k → M'.isIn k' q x → x = id → False := fun h4 h5 e hq' hx => by
      subst e; have := hn _ h4; rw [← h5, hq'.2] at this; omega
    rcases cases' k' q hq.1 with ⟨e1, e2⟩ | ⟨h4, h5, _⟩ <;> rcases cases' k' r hr.1 with ⟨e3, e4⟩ | ⟨h7, h8, _⟩
    · rw [e2, e4]
    · refine (old h7 h8 e1 hr ?_).elim
      rw [← hq.2, e1, e2, new.1, hi1]
    · refine (old h4 h5 e3 hq ?_).elim
      rw [← hr.2, e3, e4, new.1, hi1]
    · exact h.once k' q r x ⟨h4, by rw [← h5]; exact hq.2⟩ ⟨h7, by rw [← h8]; exact hr.2⟩
  · rcases cases' k' q hq with ⟨e1, e2⟩ | ⟨h4, h5, h6⟩
    · subst e1; subst e2
      rw [new.1, new.2]
      refine ⟨i, h1, h2, fun j hj => ?_⟩
      have h4 := h3 j hj
      rw [(keep _ _ h4).1, (keep _ _ h4).2]
      exact ⟨h4, Nat.le_succ_of_le (h.slots _ _ h4).2.1⟩
    · obtain ⟨i', h7, h8, h9⟩ := h.path k' q h4
      rw [h5, h6]
      exact ⟨i', h7, h8, fun j hj => by rw [(keep _ _ (h9 j hj).1).1, (keep _ _ (h9 j hj).1).2]; exact h9 j hj⟩
  · have e : ¬ (k' = k ∧ q = p) := fun e => by rw [e.1, hk] at hk'; cases hk'
    rw [(entered_ne M _ e).1]; exact h.noTab k' hk' q

/-- The entry goes to the last table: others find the name from now on. -/
theorem Good.put (h : Good hash M) {n id k p} (hh : Holds M (.put n id k false))
    (hf : free k (M.slot k) (entry (hash n) id) (size k) 0 = some p) :
    let M' : Mem N := { M.entered k p (entry (hash n) id) with ins := M.ins + 1, ready := upd M.ready id (M.now + 1) }
    Good hash M' ∧ Grow M M' ∧ Holds M' (.unlock n id) := by
  obtain ⟨h1, h2, ⟨t, h3⟩, h4, h5, h6, ⟨s, h7⟩, h8, h9, h10⟩ := hh
  have h6 : k = M.cur := by simpa using h6
  obtain ⟨e0, keep, new, newT, cases', slots, once, path, noTab⟩ := h.entered h1 h3 h7 h8 hf
  have rd : ∀ x, x < M.ins → upd M.ready id (M.now + 1) x = M.ready x := fun x hx => upd_ne _ _ (by omega)
  refine ⟨⟨fun i hi => ?_, h.one, fun i m t hi => ⟨Nat.le_succ_of_le (h.cellT i m t hi).1, (h.cellT i m t hi).2⟩, noTab,
    fun k s hs => Nat.le_succ_of_le (h.tabT k s hs), slots, once, path, fun k' q hk hq => ?_, h.cur0,
    fun k' h11 h12 => ⟨Nat.le_succ_of_le (h.curs k' h11 h12).1, (h.curs k' h11 h12).2⟩, h.up, fun x hx => ?_, fun x k' hx hk => ?_, ?_⟩,
    ⟨Nat.le_succ _, fun _ _ _ h => h, fun _ _ h => h, keep, Nat.le_refl _, fun _ _ => rfl, Nat.le_succ _, rd, fun x h11 h12 => ?_⟩,
    ⟨h2, fun i m t hi => Nat.lt_succ_of_le (h4 i m t hi), fun j hj => h5 j (by rw [h6]; exact hj), fun h11 => ?_⟩,
    by show id < M.ins + 1; omega, t, h3⟩
  · rcases Nat.lt_or_ge i M.ins with h11 | h11
    · exact h.cells i h11
    · have : i = id := by have : i < M.ins + 1 := hi; omega
      rw [this]; exact ⟨n, t, h3⟩
  · show idOf _ < M.ins + 1 ∧ upd M.ready id (M.now + 1) (idOf _) ≤ max (M.curT k') _
    rcases cases' k' q hq with ⟨e1, e2⟩ | ⟨h11, h12, h13⟩
    · subst e1; subst e2
      show idOf ((M.entered k' q (entry (hash n) id)).slot k' q) < _ ∧ _
      rw [new.2, upd_same]
      exact ⟨by omega, by show _ ≤ max _ ((M.entered k' q (entry (hash n) id)).slotT k' q); rw [newT]; omega⟩
    · show idOf ((M.entered k p (entry (hash n) id)).slot k' q) < _ ∧ upd M.ready id (M.now + 1) (idOf ((M.entered k p (entry (hash n) id)).slot k' q)) ≤
        max _ ((M.entered k p (entry (hash n) id)).slotT k' q)
      rw [h12, h13]
      obtain ⟨h14, h15⟩ := h.told k' q hk h11
      exact ⟨by omega, by rw [rd _ h14]; exact h15⟩
  · show upd M.ready id (M.now + 1) x ≤ M.now + 1
    by_cases e : x = id
    · rw [e, upd_same]; omega
    · have : x < M.ins := by have : x < M.ins + 1 := hx; omega
      rw [rd x this]; exact Nat.le_succ_of_le (h.readyT x this)
  · show k' < M.cur ∧ M.curT (k' + 1) ≤ upd M.ready id (M.now + 1) x ∨ ∃ q, (M.entered k p (entry (hash n) id)).isIn k' q x ∧
      (M.entered k p (entry (hash n) id)).slotT k' q ≤ max (upd M.ready id (M.now + 1) x) (M.curT k')
    by_cases e : x = id
    · rw [e, upd_same]
      rcases Nat.lt_or_ge k' M.cur with h11 | h11
      · exact .inl ⟨h11, Nat.le_succ_of_le (curT_le h h11)⟩
      · have : k' = k := by have : k' ≤ M.cur := hk; omega
        subst this
        exact .inr ⟨p, new, by rw [newT]; omega⟩
    · have hx' : x < M.ins := by have : x < M.ins + 1 := hx; omega
      rw [rd x hx']
      rcases h.there x k' hx' hk with h11 | ⟨q, ⟨h11, h12⟩, h13⟩
      · exact .inl h11
      · exact .inr ⟨q, ⟨by rw [(keep _ _ h11).1]; exact h11, by rw [(keep _ _ h11).1]; exact h12⟩, by rw [(keep _ _ h11).2]; exact h13⟩
  · show M.ins + 1 ≤ 2 ^ (M.cur + 10)
    rw [← h6]; exact h10
  · have : x < M.ins + 1 := h12
    have : x = id := by omega
    show M.now < upd M.ready id (M.now + 1) x
    rw [this, upd_same]; omega
  · change M.tab M.cur = none at h11
    rw [← h6, h7] at h11; cases h11

/-- The entry goes to a new table, which nobody else gets to yet. -/
theorem Good.putNew (h : Good hash M) {n id k p} (hh : Holds M (.put n id k true))
    (hf : free k (M.slot k) (entry (hash n) id) (size k) 0 = some p) :
    let M' : Mem N := M.entered k p (entry (hash n) id)
    Good hash M' ∧ Grow M M' ∧ Holds M' (.store n id k) := by
  obtain ⟨h1, h2, ⟨t, h3⟩, h4, h5, h6, ⟨s, h7⟩, h8, h9, h10⟩ := hh
  have h6 : k = M.cur + 1 := by simpa using h6
  obtain ⟨e0, keep, new, newT, cases', slots, once, path, noTab⟩ := h.entered h1 h3 h7 h8 hf
  refine ⟨⟨h.cells, h.one, fun i m t hi => ⟨Nat.le_succ_of_le (h.cellT i m t hi).1, (h.cellT i m t hi).2⟩, noTab,
    fun k s hs => Nat.le_succ_of_le (h.tabT k s hs), slots, once, path, fun k' q hk hq => ?_, h.cur0,
    fun k' h11 h12 => ⟨Nat.le_succ_of_le (h.curs k' h11 h12).1, (h.curs k' h11 h12).2⟩, h.up,
    fun x hx => Nat.le_succ_of_le (h.readyT x hx), fun x k' hx hk => ?_, h.half⟩,
    ⟨Nat.le_succ _, fun _ _ _ h => h, fun _ _ h => h, keep, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl,
      fun x h11 h12 => absurd h12 (Nat.not_lt.2 h11)⟩,
    h1, h2, ⟨t, h3⟩, h4, h5, h6, ⟨s, h7⟩, fun q hq => ?_, fun x hx => ?_, h10⟩
  · have hk : k' ≤ M.cur := hk
    rcases cases' k' q hq with ⟨e1, _⟩ | ⟨h11, h12, h13⟩
    · omega
    · show idOf ((M.entered k p (entry (hash n) id)).slot k' q) < M.ins ∧ M.ready (idOf ((M.entered k p (entry (hash n) id)).slot k' q)) ≤
        max (M.curT k') ((M.entered k p (entry (hash n) id)).slotT k' q)
      rw [h12, h13]; exact h.told k' q hk h11
  · rcases h.there x k' hx hk with h11 | ⟨q, ⟨h11, h12⟩, h13⟩
    · exact .inl h11
    · exact .inr ⟨q, ⟨by rw [(keep _ _ h11).1]; exact h11, by rw [(keep _ _ h11).1]; exact h12⟩, by
        show (M.entered k p (entry (hash n) id)).slotT k' q ≤ max (M.ready x) (M.curT k'); rw [(keep _ _ h11).2]; exact h13⟩
  · show idOf ((M.entered k p (entry (hash n) id)).slot k q) ≤ M.ins
    rcases cases' k q hq with ⟨_, e2⟩ | ⟨h11, h12, _⟩
    · subst e2; rw [new.2]; omega
    · rw [h12]; exact Nat.le_of_lt (h8 q h11)
  · by_cases e : x = id
    · subst e; exact ⟨p, new⟩
    · obtain ⟨q, h11, h12⟩ := h9 x (by have : x ≤ M.ins := hx; omega)
      exact ⟨q, by rw [(keep _ _ h11).1]; exact h11, by rw [(keep _ _ h11).1]; exact h12⟩

/-- Others are sent to the new table. -/
theorem Good.store (h : Good hash M) {n id k} (hh : Holds M (.store n id k)) :
    let M' : Mem N := { M.tick with cur := k, curT := upd M.curT k (M.now + 1), ins := M.ins + 1,
                                    ready := upd M.ready id (M.now + 1) }
    Good hash M' ∧ Grow M M' ∧ Holds M' (.unlock n id) := by
  obtain ⟨h1, h2, ⟨t, h3⟩, h4, h5, h6, ⟨s, h7⟩, h8, h9, h10⟩ := hh
  have rd : ∀ x, x < M.ins → upd M.ready id (M.now + 1) x = M.ready x := fun x hx => upd_ne _ _ (by omega)
  have ct : ∀ j, j ≤ M.cur → upd M.curT k (M.now + 1) j = M.curT j := fun j hj => upd_ne _ _ (by omega)
  have sT : ∀ x, x < M.ins + 1 → upd M.ready id (M.now + 1) x ≤ M.now + 1 := fun x hx => by
    by_cases e : x = id
    · rw [e, upd_same]; omega
    · have : x < M.ins := by omega
      rw [rd x this]; exact Nat.le_succ_of_le (h.readyT x this)
  refine ⟨⟨fun i hi => ?_, h.one, fun i m t hi => ⟨Nat.le_succ_of_le (h.cellT i m t hi).1, (h.cellT i m t hi).2⟩, h.noTab,
    fun k s hs => Nat.le_succ_of_le (h.tabT k s hs), fun k' q hq => ?_, h.once, h.path, fun k' q hk hq => ?_, ?_, fun k' h11 h12 => ?_,
    fun i j hij hj => ?_, sT, fun x k' hx hk => ?_, ?_⟩,
    ⟨Nat.le_succ _, fun _ _ _ h => h, fun _ _ h => h, fun _ _ _ => ⟨rfl, rfl⟩, by show M.cur ≤ k; omega, ct, Nat.le_succ _, rd,
      fun x h11 h12 => ?_⟩,
    ⟨h2, fun i m t hi => Nat.lt_succ_of_le (h4 i m t hi), h5, fun h11 => ?_⟩, by show id < M.ins + 1; omega, t, h3⟩
  · rcases Nat.lt_or_ge i M.ins with h11 | h11
    · exact h.cells i h11
    · have : i = id := by have : i < M.ins + 1 := hi; omega
      rw [this]; exact ⟨n, t, h3⟩
  · obtain ⟨h11, h12, h13⟩ := h.slots k' q hq
    exact ⟨h11, Nat.le_succ_of_le h12, h13⟩
  · show idOf (M.slot k' q) < M.ins + 1 ∧ upd M.ready id (M.now + 1) (idOf (M.slot k' q)) ≤
      max (upd M.curT k (M.now + 1) k') (M.slotT k' q)
    by_cases e : k' = k
    · subst e
      have := h8 q hq
      rw [upd_same]
      exact ⟨by omega, Nat.le_trans (sT _ (by omega)) (Nat.le_max_left _ _)⟩
    · have hk : k' ≤ M.cur := by have : k' ≤ k := hk; omega
      obtain ⟨h11, h12⟩ := h.told k' q hk hq
      rw [ct k' hk, rd _ h11]; exact ⟨by omega, h12⟩
  · show upd M.curT k (M.now + 1) 0 = 0
    rw [ct 0 (by omega)]; exact h.cur0
  · show upd M.curT k (M.now + 1) k' ≤ M.now + 1 ∧ ∃ s, M.tab k' = some s ∧ s ≤ upd M.curT k (M.now + 1) k'
    by_cases e : k' = k
    · subst e; rw [upd_same]; exact ⟨Nat.le_refl _, s, h7, Nat.le_succ_of_le (h.tabT _ s h7)⟩
    · have hk : k' ≤ M.cur := by have : k' ≤ k := h12; omega
      rw [ct k' hk]; obtain ⟨h13, h14⟩ := h.curs k' h11 hk; exact ⟨Nat.le_succ_of_le h13, h14⟩
  · show upd M.curT k (M.now + 1) i < upd M.curT k (M.now + 1) j
    have hj : j ≤ k := hj
    rw [ct i (by omega)]
    by_cases e : j = k
    · subst e; rw [upd_same]; have := curT_le h (k := i) (by omega); omega
    · rw [ct j (by omega)]; exact h.up i j hij (by omega)
  · show k' < k ∧ upd M.curT k (M.now + 1) (k' + 1) ≤ upd M.ready id (M.now + 1) x ∨ ∃ p, M.isIn k' p x ∧
      M.slotT k' p ≤ max (upd M.ready id (M.now + 1) x) (upd M.curT k (M.now + 1) k')
    have hx : x < M.ins + 1 := hx
    have hk : k' ≤ k := hk
    by_cases e : k' = k
    · subst e
      obtain ⟨p, h11⟩ := h9 x (by omega)
      exact .inr ⟨p, h11, by rw [upd_same]; have := (h.slots _ p h11.1).2.1; omega⟩
    · by_cases e1 : x = id
      · refine .inl ⟨by omega, ?_⟩
        rw [e1, upd_same]
        by_cases e2 : k' + 1 = k
        · rw [e2, upd_same]; omega
        · rw [ct _ (by omega)]; exact Nat.le_succ_of_le (curT_le h (by omega))
      · have hx' : x < M.ins := by omega
        rw [rd x hx', ct k' (by omega)]
        rcases h.there x k' hx' (by omega) with ⟨h11, h12⟩ | h11
        · exact .inl ⟨by omega, by rw [ct _ (by omega)]; exact h12⟩
        · exact .inr h11
  · exact h10
  · have : x < M.ins + 1 := h12
    have : x = id := by omega
    show M.now < upd M.ready id (M.now + 1) x
    rw [this, upd_same]; omega
  · change M.tab k = none at h11
    rw [h7] at h11; cases h11

end Interner
