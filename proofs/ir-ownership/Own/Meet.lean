import Own.Branch

/-! # Where both codes jump

A state that tells of the one both have got to is as good, if the two blocks are compared from it. -/

namespace Own

section
variable {P Q : Prog} {H Hv H' : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e e' : Env} {s en : Two} {m : List Nat}

theorem quiet_sound {p : St} (h : quiet p = true) : NoDeps p := by
  intro r hr t hm
  simp only [quiet, List.all_eq_true, Bool.not_eq_true'] at h
  rcases Nat.lt_or_ge t p.objs.length with h1 | h1
  · have : p.get t ∈ p.objs := by
      simp only [St.get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]; exact List.getElem_mem h1
    have := h _ this r hm; rw [hr] at this; cases this
  · rw [St.get_ge _ h1] at hm; cases hm

theorem raise_counted {d d' H} (h : ∀ a c, H a = some c → c.count ≠ 0 → d a = d' a) : raise d H = raise d' H := by
  funext a
  cases hc : H a with
  | none => simp [raise, hc]
  | some c =>
    simp only [raise, hc, Option.map_some]
    by_cases h0 : c.count = 0
    · simp [h0]
    · rw [h a c hc h0]

theorem dueAt_perm {l l' : List (Nat × Nat)} (h : l.Perm l') (a) : dueAt α l a = dueAt α l' a := by
  induction h with
  | nil => rfl
  | cons x _ ih => obtain ⟨r, n⟩ := x; simp only [dueAt, ih]
  | swap x y l => obtain ⟨r, n⟩ := x; obtain ⟨r', n'⟩ := y; simp only [dueAt]; omega
  | trans _ _ h1 h2 => rw [h1, h2]

theorem dueAt_map {g : Nat → Nat} {l : List (Nat × Nat)} (a) : dueAt α (l.map fun d => (g d.1, d.2)) a = dueAt (fun t => α (g t)) l a := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨r, n⟩ := x; simp only [List.map_cons, dueAt, ih]

/-- Only what is due of an object that is counted makes a difference. -/
theorem dues_ok (hr : Rel P s H Hv H' e e' F top W α) {a c} (hc : Hv a = some c) (h0 : c.count ≠ 0) :
    dueAt α (dues s) a = dueAt α s.due a := by
  have hd := hr.dueOk
  unfold dues
  generalize s.due = l at hd ⊢
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨r, n⟩ := x
    have ih := ih fun r n h => hd r n (List.mem_cons_of_mem _ h)
    rw [List.filter_cons]
    split
    · simp only [dueAt, ih]
    · rename_i hn
      simp only [dueAt, ih]
      suffices (if α r = .ptr a then n else 0) = 0 by omega
      split
      · rename_i ha
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_and, Bool.not_eq_false] at hn
        rcases Nat.eq_zero_or_pos n with hz | hz
        · exact hz
        · have hu := hn (by omega)
          have hl := (hd r n (List.mem_cons_self ..)).1
          simp only [uncounted, Bool.or_eq_true] at hu
          rcases hu with hu | hu
          · obtain ⟨k, h3, _⟩ := (hr.sat.objs r hl).imm hu; rw [ha] at h3; cases h3
          · obtain ⟨d, h3, h4⟩ := (hr.sat.objs r hl).pers hu a ha
            rw [hc] at h3; cases h3; exact absurd h4 h0
      · rfl

/-- **A state that tells of the one both are in** is one that they are in. -/
theorem told_ok (hr : Rel P s H Hv H' e e' F top W α) (h : told en s m = true) (ho : en.ok = true) (hq : quiet en.p = true) :
    RelX P en H H' e e' := by
  simp only [told, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h5 := List.isPerm_iff.1 h5
  obtain ⟨L, st⟩ := entails_ok hr.sat h1
  simp only [entails, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨m1, _⟩, m2⟩, _⟩, _⟩, _⟩ := h1
  have hm : ∀ {t r : Nat}, m[t]? = some r → m.getD t 0 = r ∧ t < en.p.objs.length ∧ r < s.p.objs.length := by
    intro t r ht
    refine ⟨by simp [ht], ?_, m2 r (List.mem_iff_getElem?.2 ⟨t, ht⟩)⟩
    rcases Nat.lt_or_ge t m.length with h | h
    · omega
    · rw [List.getElem?_eq_none h] at ht; cases ht
  refine ⟨Hv, F, top, _, _, st, quiet_sound hq, ?_, ?_, ?_, ?_, ?_⟩
  · intro k u hk
    have h6 := h2 (k, u) hk
    cases k with
    | old x =>
      refine ⟨?_, fun _ h => by cases h⟩
      simp only [holds, Bool.or_eq_true] at h6
      rcases h6 with h6 | h6
      · exact named_ok hr.names h6
      · obtain ⟨w, h7, h8⟩ := Option.any_eq_true _ _ |>.1 h6
        exact valIs_ok hr.sat hr.names h8 (hr.sat.env x w h7)
    | obj t =>
      simp only [holds] at h6
      obtain ⟨r, h7, h8⟩ := Option.any_eq_true _ _ |>.1 h6
      obtain ⟨m3, m4, m5⟩ := hm h7
      refine ⟨?_, fun _ h => by cases h; exact m4⟩
      rw [valIs_ok hr.sat hr.names h8 (v := α r) ⟨m5, rfl⟩]; simp only [den, m3]
    | num n => exact ⟨numIs_ok hr.sat hr.names h6, fun _ h => by cases h⟩
  · rw [hr.due]
    refine raise_counted fun a c hc h0 => ?_
    rw [← dues_ok hr hc h0, ← dueAt_perm h5]; exact dueAt_map (g := fun t => m.getD t 0) a
  · intro t n ht
    have h6 : (m.getD t 0, n) ∈ dues s := h5.mem_iff.1 (List.mem_map.2 ⟨(t, n), ht, rfl⟩)
    have h7 := (List.mem_filter.1 h6).1
    exact ⟨by have := h4 _ ht; simp only at this; omega, (hr.dueOk _ _ h7).2⟩
  · refine hr.waits.mono fun r i a hw ha => ?_
    have h6 := h3 (r, i) hw
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists] at h6
    obtain ⟨t, i', h7, h8, h9⟩ := h6
    subst h8
    exact ⟨t, h7, by rw [(hm h9).1]; exact ha⟩
  · intro t i hw
    exact List.all_eq_true.1 ho (t, i) hw

/-- Both jump, to blocks that are compared from a state they are in. -/
theorem met_ok (hr : RelX P s H H' e e') {c : Both} {is t js u} (h : met c s is t js u = true)
    (hck : ∀ j l en, ((j, l), en) ∈ c.meets → en.ok = true ∧ quiet en.p = true) :
    ∃ j ys l zs en b b', is = [] ∧ t = .jmp j ys ∧ js = [] ∧ u = .jmp l zs ∧ ((j, l), en) ∈ c.meets ∧
      c.olds.find? (·.j == j) = some b ∧ c.news.find? (·.j == l) = some b' ∧ b.params.length = ys.length ∧ b'.params.length = zs.length ∧
      RelX P en H H' (bindAll e b.params (ys.map e.arg)) (bindAll e' b'.params (zs.map e'.arg)) := by
  unfold met at h
  split at h
  · rename_i j ys l zs
    split at h
    · rename_i s1 js1 u1 h1
      split at h
      · rename_i s2 is2 t2 h2
        obtain ⟨b', k1, k2, _, _, r1⟩ := newJump hr h1
        obtain ⟨b, k3, k4, _, _, r2⟩ := oldJump r1 h2
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists] at h
        obtain ⟨j', l', en, hm, h3, h4⟩ := h
        cases h3
        obtain ⟨k5, k6⟩ := hck _ _ _ hm
        obtain ⟨Hv, F, top, W, α, r2⟩ := r2
        exact ⟨j, ys, l, zs, en, b, b', rfl, rfl, rfl, rfl, hm, k3, k1, k4, k2, told_ok r2 h4 k5 k6⟩
      · cases h
    · cases h
  · cases h

end
end Own
