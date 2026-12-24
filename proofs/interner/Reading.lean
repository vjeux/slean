import Holds

/-! # Steps that write nothing, and what a write leaves as it was for the others -/

set_option linter.unusedSectionVars false

namespace Interner

variable {N : Type} [DecidableEq N] {hash : N → UInt64} {M M' : Mem N} {S : Sys N}

theorem Ahead.grow (g : Grow M M') (hM : Good hash M) {a : Ask N} {s b k i} (hs : s ≤ M.now) (h : Ahead M a s b k i) :
    Ahead M' a s b k i := by
  intro x n t hx hr hc hn
  have hx' : x < M.ins := by
    rcases Nat.lt_or_ge x M.ins with h1 | h1
    · exact h1
    · have := g.newer x h1 hx; omega
  obtain ⟨n', t', h1⟩ := hM.cells x hx'
  have h2 := g.cell x n' t' h1
  rw [h2] at hc; cases hc
  obtain ⟨j, h3, h4, ⟨h5, h6⟩, h7⟩ := h x n t hx' (by rw [← g.ready x hx']; exact hr) h1 hn
  refine ⟨j, h3, h4, ⟨?_, ?_⟩, fun j' hj' => ?_⟩
  · rw [(g.slot _ _ h5).1]; exact h5
  · rw [(g.slot _ _ h5).1]; exact h6
  · obtain ⟨h8, h9⟩ := h7 j' hj'
    rw [(g.slot _ _ h8).1, (g.slot _ _ h8).2]; exact ⟨h8, h9⟩

theorem Seeks.grow (g : Grow M M') (hM : Good hash M) {c : Call N} {s b} (hs : s ≤ M.now) {pc : Pc N}
    (h : Seeks hash M c s b pc) : Seeks hash M' c s b pc := by
  have cur : ∀ {k}, k ≤ M.cur → M.curT k ≤ b → k ≤ M'.cur ∧ M'.curT k ≤ b := fun h1 h2 =>
    ⟨Nat.le_trans h1 g.cur, by rw [g.curT _ h1]; exact h2⟩
  cases pc with
  | get _ k => exact ⟨(cur h.1 h.2.1).1, (cur h.1 h.2.1).2, fun hf => (h.2.2 hf).grow g hM hs⟩
  | probe _ k i => exact ⟨(cur h.1 h.2.1).1, (cur h.1 h.2.1).2, fun hf => (h.2.2 hf).grow g hM hs⟩
  | check _ k i id =>
    obtain ⟨h1, h2, h3, h4, m, t, h5, h6, h7⟩ := h
    exact ⟨(cur h1 h2).1, (cur h1 h2).2, Nat.lt_of_lt_of_le h3 g.ins, by rw [g.ready _ h3]; exact h4, m, t, g.cell _ _ _ h5, h6,
      fun h8 hf => (h7 h8 hf).grow g hM hs⟩
  | _ => trivial

theorem Right.grow (g : Grow M M') (hM : Good hash M) {a : Answer N} (h : Right hash M a) : Right hash M' a := by
  cases a with
  | gave n id b =>
    obtain ⟨h1, h2, t, h3, h4⟩ := h
    exact ⟨Nat.lt_of_lt_of_le h1 g.ins, by rw [g.ready _ h1]; exact h2, t, g.cell _ _ _ h3, h4⟩
  | found a s b r =>
    cases r with
    | some id => obtain ⟨h1, n, t, h2, h3⟩ := h; exact ⟨Nat.lt_of_lt_of_le h1 g.ins, n, t, g.cell _ _ _ h2, h3⟩
    | none =>
      refine ⟨Nat.le_trans h.1 g.now, fun hf x n t hx hr hc => ?_⟩
      have hx' : x < M.ins := by
        rcases Nat.lt_or_ge x M.ins with h1 | h1
        · exact h1
        · have := g.newer x h1 hx; have := h.1; omega
      obtain ⟨n', t', h1⟩ := hM.cells x hx'
      have h2 := g.cell x n' t' h1
      rw [h2] at hc; cases hc
      exact h.2 hf x n t hx' (by rw [← g.ready x hx']; exact hr) h1

@[simp] theorem at_same (S : Sys N) (t T) : (S.at t T).thr t = T := by simp [Sys.at]
theorem at_ne (S : Sys N) {t u} (T) (h : u ≠ t) : (S.at t T).thr u = S.thr u := by simp [Sys.at, upd_ne _ _ h]

theorem if_self {α} (u : Nat) (a b : α) : (if u = u then a else b) = a := by simp

/-- A step of `t` that writes nothing. -/
theorem Inv.thread (h : Inv hash S) {t T log} (hlog : ∀ a, a ∈ log → Right hash S.mem a)
    (h1 : T.start ≤ T.bound ∧ T.bound ≤ S.mem.now)
    (h2 : ∀ c, T.pc.call? = some c → Seeks hash S.mem c T.start T.bound T.pc) (h3 : T.pc ≠ .panicked)
    (h4 : T.pc.holds = (S.thr t).pc.holds) (h5 : S.holder = some t → T.bound = S.mem.now ∧ Holds S.mem T.pc)
    (h6 : ∀ c, S.holder = some t → T.pc.call? = some c → T.start = S.mem.now) :
    Inv hash { S.at t T with log := log } := by
  have thr : ∀ u, ({ S.at t T with log := log } : Sys N).thr u = if u = t then T else S.thr u := fun u => by
    by_cases e : u = t
    · subst e; simp
    · simp only [e, ite_false]; exact at_ne S T e
  refine ⟨h.mem, fun u => ?_, fun u c => ?_, fun u => ?_, fun u => ?_, fun u hu => ?_, fun u c hu => ?_, h.free, hlog⟩ <;>
    rw [thr] <;> split
  · exact h1
  · exact h.bound u
  · exact h2 c
  · exact h.seeks u c
  · exact h3
  · exact h.fine u
  · rename_i e; subst e; rw [h4]; exact h.holder u
  · exact h.holder u
  · rename_i e; subst e; exact h5 hu
  · exact h.sees u hu
  · rename_i e; subst e; exact h6 c hu
  · exact h.again u c hu

/-- A write by whoever has the lock. -/
theorem Inv.write (h : Inv hash S) {t T M'} (ht : S.holder = some t) (g : Grow S.mem M') (hM : Good hash M')
    (h1 : T.start ≤ T.bound) (h2 : T.bound = M'.now) (h3 : T.pc.call? = none) (h4 : T.pc ≠ .panicked) (h5 : T.pc.holds = true)
    (h6 : Holds M' T.pc) : Inv hash { S.at t T with mem := M' } := by
  have thr : ∀ u, ({ S.at t T with mem := M' } : Sys N).thr u = if u = t then T else S.thr u := fun u => by
    by_cases e : u = t
    · subst e; simp
    · simp only [e, ite_false]; exact at_ne S T e
  have other : ∀ u, S.holder = some u → u = t := fun u hu => by rw [ht] at hu; cases hu; rfl
  refine ⟨hM, fun u => ?_, fun u c => ?_, fun u => ?_, fun u => ?_, fun u hu => ?_, fun u c hu => ?_, fun hu => ?_,
    fun a ha => (h.log a ha).grow g h.mem⟩
  · rw [thr]; split
    · exact ⟨h1, Nat.le_of_eq h2⟩
    · exact ⟨(h.bound u).1, Nat.le_trans (h.bound u).2 g.now⟩
  · rw [thr]; split
    · intro h7; rw [h3] at h7; cases h7
    · intro h7; exact (h.seeks u c h7).grow g h.mem (Nat.le_trans (h.bound u).1 (h.bound u).2)
  · rw [thr]; split
    · exact h4
    · exact h.fine u
  · rw [thr]; split
    · rename_i e; subst e; exact ⟨fun _ => h5, fun _ => ht⟩
    · exact h.holder u
  · have := other u hu; subst this
    rw [thr, if_self]; exact ⟨h2, h6⟩
  · have := other u hu; subst this
    rw [thr, if_self, h3]; intro h7; cases h7
  · change S.holder = none at hu; rw [ht] at hu; cases hu

theorem holds_call {pc : Pc N} {c} (h : pc.call? = some c) : pc.holds = c.locked := by
  cases pc <;> simp only [Pc.call?, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

theorem holds_quiet {pc : Pc N} {c} (h : pc.call? = some c) (h1 : Holds M pc) : Quiet M := by
  cases pc <;> simp only [Pc.call?, reduceCtorEq] at h <;> exact h1

/-- A `find` answers. -/
theorem Inv.answer (h : Inv hash S) {t b r c} (hc : (S.thr t).pc.call? = some c) (h1 : (S.thr t).bound ≤ b) (h2 : b ≤ S.mem.now)
    (hs : ∀ id, r = some id → id < S.mem.ins ∧ S.mem.ready id ≤ b ∧
      ∃ m s, S.mem.cell id = some (m, s) ∧ s ≤ b ∧ (c.ask hash).is m = true)
    (hn : r = none → (c.ask hash).fair hash → ∀ x n s, x < S.mem.ins → S.mem.ready x ≤ (S.thr t).start →
      S.mem.cell x = some (n, s) → (c.ask hash).is n = false) :
    Inv hash (S.answer t b r c) := by
  have hb := h.bound t
  have hbs : (S.thr t).start ≤ b := Nat.le_trans hb.1 h1
  have hh := holds_call hc
  cases c with
  | interned a =>
    refine h.thread (fun x hx => ?_) ⟨hbs, h2⟩ (fun c h3 => by cases h3) (by simp) (by rw [hh]; rfl)
      (fun h3 => by rw [(h.holder t).1 h3] at hh; cases hh) (fun c _ h3 => by cases h3)
    rcases List.mem_cons.1 hx with rfl | hx
    · cases r with
      | some id => obtain ⟨h3, _, m, s, h4, h5, h6⟩ := hs id rfl; exact ⟨h3, m, s, h4, h5, h6⟩
      | none => exact ⟨Nat.le_trans hb.1 hb.2, hn rfl⟩
    · exact h.log x hx
  | intern n locked =>
    have is : ∀ m, ((Call.intern n locked).ask hash).is m = decide (m = n) := fun _ => rfl
    cases locked with
    | false =>
      have hno : S.holder = some t → False := fun h3 => by rw [(h.holder t).1 h3] at hh; cases hh
      cases r with
      | some id =>
        refine h.thread (fun x hx => ?_) ⟨hbs, h2⟩ (fun c h3 => by cases h3) (by simp) (by rw [hh]; rfl)
          (fun h3 => (hno h3).elim) (fun c _ h3 => by cases h3)
        rcases List.mem_cons.1 hx with rfl | hx
        · obtain ⟨h3, h4, m, s, h5, h7, h6⟩ := hs id rfl
          rw [is] at h6; simp only [decide_eq_true_eq] at h6; subst h6; exact ⟨h3, h4, s, h5, h7⟩
        · exact h.log x hx
      | none =>
        exact h.thread h.log ⟨hbs, h2⟩ (fun c h3 => by cases h3) (by simp) (by rw [hh]; rfl) (fun h3 => (hno h3).elim)
          (fun c _ h3 => by cases h3)
    | true =>
      have ht : S.holder = some t := (h.holder t).2 hh
      obtain ⟨h3, h4⟩ := h.sees t ht
      have quiet := holds_quiet hc h4
      have h5 : b = S.mem.now := by omega
      cases r with
      | some id =>
        refine h.thread h.log ⟨hbs, h2⟩ (fun c h3 => by cases h3) (by simp) (by rw [hh]; rfl) (fun _ => ⟨h5, quiet, ?_⟩)
          (fun c _ h3 => by cases h3)
        obtain ⟨h3, h4, m, s, h5, _, h6⟩ := hs id rfl
        rw [is] at h6; simp only [decide_eq_true_eq] at h6; subst h6; exact ⟨h3, s, h5⟩
      | none =>
        refine h.thread h.log ⟨hbs, h2⟩ (fun c h3 => by cases h3) (by simp) (by rw [hh]; rfl) (fun _ => ⟨h5, quiet, ?_⟩)
          (fun c _ h3 => by cases h3)
        intro i m s h6 e
        have h7 := hn rfl (fair _ fun a h => by cases h) i m s (quiet.cell i m s h6)
          (by rw [h.again t _ ht hc]; exact h.mem.readyT i (quiet.cell i m s h6)) h6
        rw [is, e] at h7; simp at h7

end Interner
