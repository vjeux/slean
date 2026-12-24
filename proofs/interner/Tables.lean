import Reading

/-! # A table by itself: `put` and `grown` keep it in order, and find a free slot -/

set_option linter.unusedSectionVars false

namespace Interner

structure Table (k : Nat) (T : Nat → UInt64) : Prop where
  lt : ∀ p, T p ≠ 0 → p < size k
  once : ∀ p q, T p ≠ 0 → T q ≠ 0 → idOf (T p) = idOf (T q) → p = q
  path : ∀ p, T p ≠ 0 → ∃ i, i < size k ∧ place k (T p) i = p ∧ ∀ j, j < i → T (place k (T p) j) ≠ 0

theorem Table.empty (k : Nat) : Table k fun _ => 0 :=
  ⟨fun _ h => absurd rfl h, fun _ _ h => absurd rfl h, fun _ h => absurd rfl h⟩

/-- A table with room has a free slot from any place on. -/
theorem Table.room {k T m} (h : Table k T) (hm : ∀ p, T p ≠ 0 → idOf (T p) < m) (h1 : m < size k) (e : UInt64) :
    ∃ p, free k T e (size k) 0 = some p := by
  cases hf : free k T e (size k) 0 with
  | some p => exact ⟨p, rfl⟩
  | none =>
    have h2 := free_none hf
    have := pigeons (n := size k) (fun j => idOf (T (place k e j))) (fun j hj => hm _ (h2 j (by omega) (by omega)))
      (fun i j hi hj h3 => place_inj hi hj (h.once _ _ (h2 i (by omega) (by omega)) (h2 j (by omega) (by omega)) h3))
    omega

theorem Table.put {k T e p} (h : Table k T) (_he : e ≠ 0) (hn : ∀ q, T q ≠ 0 → idOf (T q) ≠ idOf e)
    (hf : free k T e (size k) 0 = some p) :
    Table k (upd T p e) ∧ T p = 0 ∧ ∃ i, i < size k ∧ place k e i = p ∧ ∀ j, j < i → T (place k e j) ≠ 0 := by
  obtain ⟨i, _, h1, h2, h3, h4⟩ := free_some hf
  have h4 : ∀ j, j < i → T (place k e j) ≠ 0 := fun j hj => h4 j (by omega) hj
  have keep : ∀ q, T q ≠ 0 → upd T p e q = T q := fun q hq => upd_ne _ _ fun h5 => hq (by rw [h5]; exact h3)
  refine ⟨⟨fun q hq => ?_, fun q r hq hr h5 => ?_, fun q hq => ?_⟩, h3, i, by omega, h2, h4⟩
  · by_cases h5 : q = p
    · rw [h5, ← h2]; exact place_lt ..
    · rw [upd_ne _ _ h5] at hq; exact h.lt q hq
  · by_cases h6 : q = p <;> by_cases h7 : r = p
    · rw [h6, h7]
    · rw [h6, upd_same, upd_ne _ _ h7] at h5; rw [upd_ne _ _ h7] at hr; exact absurd h5.symm (hn r hr)
    · rw [h7, upd_same, upd_ne _ _ h6] at h5; rw [upd_ne _ _ h6] at hq; exact absurd h5 (hn q hq)
    · rw [upd_ne _ _ h6] at h5 hq; rw [upd_ne _ _ h7] at h5 hr; exact h.once q r hq hr h5
  · by_cases h5 : q = p
    · rw [h5, upd_same]
      exact ⟨i, by omega, h2, fun j hj => by rw [keep _ (h4 j hj)]; exact h4 j hj⟩
    · rw [upd_ne _ _ h5] at hq ⊢
      obtain ⟨i', h6, h7, h8⟩ := h.path q hq
      exact ⟨i', h6, h7, fun j hj => by rw [keep _ (h8 j hj)]; exact h8 j hj⟩

/-- `grown` gives a table with the same entries. -/
theorem copy_ok {k T m} (h : ∀ p q, T p ≠ 0 → T q ≠ 0 → idOf (T p) = idOf (T q) → p = q)
    (hm : ∀ p, T p ≠ 0 → idOf (T p) < m) (h1 : m < size k) (n : Nat) :
    ∃ T', copy k T n = some T' ∧ Table k T' ∧ (∀ p, T' p ≠ 0 → ∃ q, q < n ∧ T q = T' p) ∧
      ∀ q, q < n → T q ≠ 0 → ∃ p, T' p = T q := by
  induction n with
  | zero => exact ⟨_, rfl, .empty k, fun _ h => absurd rfl h, fun q hq => by omega⟩
  | succ n ih =>
    obtain ⟨T', h2, h3, h4, h5⟩ := ih
    rw [copy, h2]
    show ∃ T'', (if T n = 0 then some T' else put k T' (T n)) = some T'' ∧ _
    split
    · rename_i h0
      refine ⟨T', rfl, h3, fun p hp => ?_, fun q hq h6 => ?_⟩
      · obtain ⟨q, h6, h7⟩ := h4 p hp; exact ⟨q, by omega, h7⟩
      · refine h5 q ?_ h6
        have : q ≠ n := fun e => h6 (by rw [e]; exact h0)
        omega
    · rename_i h0
      have h6 : ∀ p, T' p ≠ 0 → idOf (T' p) < m := fun p hp => by
        obtain ⟨q, _, h7⟩ := h4 p hp; rw [← h7]; exact hm q (by rw [h7]; exact hp)
      have h7 : ∀ p, T' p ≠ 0 → idOf (T' p) ≠ idOf (T n) := fun p hp e => by
        obtain ⟨q, h8, h9⟩ := h4 p hp
        have := h q n (by rw [h9]; exact hp) h0 (by rw [h9]; exact e)
        omega
      obtain ⟨p, hp⟩ := h3.room h6 h1 (T n)
      obtain ⟨h8, h9, _⟩ := h3.put h0 h7 hp
      refine ⟨_, by rw [put, hp]; rfl, h8, fun q hq => ?_, fun q hq h10 => ?_⟩
      · by_cases e : q = p
        · rw [e, upd_same]; exact ⟨n, by omega, rfl⟩
        · rw [upd_ne _ _ e] at hq ⊢; obtain ⟨r, h10, h11⟩ := h4 q hq; exact ⟨r, by omega, h11⟩
      · by_cases e : q = n
        · exact ⟨p, by rw [upd_same, e]⟩
        · obtain ⟨r, h11⟩ := h5 q (by omega) h10
          exact ⟨r, by rw [upd_ne _ _ (fun e => h10 (by rw [← h11, e]; exact h9))]; exact h11⟩

variable {N : Type} [DecidableEq N] {hash : N → UInt64} {M : Mem N}

theorem Good.table (h : Good hash M) (k : Nat) : Table k (M.slot k) :=
  ⟨fun p hp => (h.slots k p hp).1, fun p q hp hq e => h.once k p q _ ⟨hp, rfl⟩ ⟨hq, e.symm⟩, fun p hp => by
    obtain ⟨i, h1, h2, h3⟩ := h.path k p hp; exact ⟨i, h1, h2, fun j hj => (h3 j hj).1⟩⟩

theorem lt_size {m k : Nat} (h : m ≤ 2 ^ (k + 10)) : m < size k := by
  have h1 : size k = 2 * 2 ^ (k + 10) := by rw [size, Nat.shiftLeft_eq]
  have : 0 < 2 ^ (k + 10) := Nat.pow_pos (by omega)
  omega

end Interner
