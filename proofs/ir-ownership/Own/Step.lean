import Own.Eval

/-! # The other instructions -/

namespace Own

section
variable {P : Prog} {H H' : Heap} {F F' : Nat → List V} {W : Outside} {top top' : Nat} {gv gv' : List V}
  {α : Nat → V} {e : Env} {p q : St}

/-- A variable is bound. -/
theorem bind_env (h : Sat P H F top W gv α e p) {x w v} (hv : VRel H α p.objs.length w v) :
    Sat P H F top W gv α (upd e x v) (p.bind x w) := by
  refine h.env_le (env' := (x, w) :: p.env) fun y w' hy => ?_
  simp only [lookup] at hy
  split at hy
  · rename_i e'; cases hy; subst e'; simpa using hv
  · rename_i e'; rw [upd_ne _ _ e']; exact h.env y w' hy

/-- The object to be changed is the function's alone. -/
theorem own1_ok (h : Sat P H F top W gv α e p) {x s} (hq : own1 p x = .ok s) :
    (p.get s).opened = true ∧ ∃ a c, e x = .ptr a ∧ α s = .ptr a ∧ H a = some c ∧ c.count = 1 := by
  simp only [own1] at hq
  obtain ⟨w, h1, hq⟩ := bind_ok hq
  have hw := var_ok h h1
  split at hq
  · split at hq
    · rename_i hop
      cases hq
      obtain ⟨a, c, ha, hc, h2, _⟩ := h.opened_one hop
      exact ⟨hop, a, c, by rw [hw.2, ha], ha, hc, h2⟩
    · cases hq
  · cases hq

/-- The state in which an object is changed: nothing is said to depend on it. -/
theorem quiet_ok (h : Sat P H F top W gv α e p) :
    Sat P H F top W gv α e (tidy (noFlags p)) ∧ NoDeps (tidy (noFlags p)) ∧ NoFlags (tidy (noFlags p)) ∧
      (tidy (noFlags p)).objs.length = p.objs.length ∧
      ∀ s, ((tidy (noFlags p)).get s).opened = (p.get s).opened := by
  obtain ⟨s0, f0, o0⟩ := noFlags_ok h
  obtain ⟨s1, m1⟩ := tidy_ok s0
  exact ⟨s1, tidy_nodeps _, f0.same m1, by rw [m1.len, o0], fun s => by rw [tidy_get]; rfl⟩

theorem lookup_filter {β} {l : List (Nat × β)} {i j w} (h : lookup j (l.filter (·.1 != i)) = some w) :
    j ≠ i ∧ lookup j l = some w := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨k, v⟩ := a
    simp only [List.filter_cons] at h
    split at h
    · rename_i hk
      simp only [lookup] at h ⊢
      split at h
      · rename_i e; subst e; exact ⟨by simpa using hk, by simp [h]⟩
      · rename_i e; exact ⟨(ih h).1, by simp [e, (ih h).2]⟩
    · rename_i hk
      have hk : k = i := by simpa using hk
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨h1, by simp only [lookup]; rw [ite_eq_right (by omega)]; exact h2⟩

theorem Lent.set_le {m m' : List Nat} {fs : List V} {i : Nat} {v} (hi : i ∈ m') (h : ∀ j, j ≠ i → (j ∈ m' ↔ j ∈ m))
    (b) : cnt b (Lent m' (fs.set i v)) ≤ cnt b (Lent m fs) := by
  have e : Lent m' (fs.set i v) = Lent m' fs := by
    apply List.ext_getElem?; intro j
    rw [Lent.get, Lent.get, List.getElem?_set]
    by_cases e : i = j
    · subst e; simp only [hi, ite_true]
      by_cases h2 : i < fs.length
      · simp [h2]
      · simp [h2]
    · simp [e]
  rw [e]
  by_cases hm : i ∈ m
  · have : Lent m' fs = Lent m fs := by
      apply List.ext_getElem?; intro j; rw [Lent.get, Lent.get]
      by_cases e : j = i
      · subst e; simp [hi, hm]
      · simp [h j e]
    rw [this]; exact Nat.le_refl _
  · have h3 : Lent m' fs = Lent (i :: m) fs := by
      apply List.ext_getElem?; intro j; rw [Lent.get, Lent.get]
      by_cases e : j = i
      · subst e; simp [hi]
      · simp [h j e, e]
    rw [h3]
    cases hv : fs[i]? with
    | some v => have := Lent.cons hm hv b; omega
    | none =>
      have : Lent (i :: m) fs = Lent m fs := by
        apply List.ext_getElem?; intro j; rw [Lent.get, Lent.get]
        by_cases e : j = i
        · subst e; simp [hv]
        · simp [e]
      rw [this]; exact Nat.le_refl _

theorem not_immediate (h : Sat P H F top W gv α e p) {s a} (hs : s < p.objs.length) (ha : α s = .ptr a) :
    (p.get s).immediate = false := by
  cases h1 : (p.get s).immediate with
  | false => rfl
  | true => obtain ⟨n, hn, _⟩ := (h.objs s hs).imm h1; rw [ha] at hn; cases hn

variable {sigs : List (String × Sig)} {find : String → List (String × Sig) → Option Sig}

theorem set_ok (h : Sat P H F top W [] α e p) {x i y a c} (hq : step sigs find p (.set x i y) = .ok q)
    (hx : e x = .ptr a) (hc : H a = some c) (hi : i < c.fields.length) :
    ∃ F', Sat P (H.set a (some { c with fields := c.fields.set i (e.arg y) })) F' top W [] α e q ∧
      Adv W H F (H.set a (some { c with fields := c.fields.set i (e.arg y) })) F' := by
  simp only [step] at hq
  obtain ⟨s, h1, hq⟩ := bind_ok hq
  obtain ⟨w, h2, hq⟩ := bind_ok hq
  cases hq
  obtain ⟨hop, a', c', hx', ha, hc', _⟩ := own1_ok h h1
  rw [hx] at hx'; cases hx'; rw [hc] at hc'; cases hc'
  obtain ⟨s1, d1, f1, l1, o1⟩ := quiet_ok h
  have hop1 : ((tidy (noFlags p)).get s).opened = true := by rw [o1]; exact hop
  have hs := s1.opened_lt hop1
  have hw := arg_ok h h2
  obtain ⟨b, d, hb, hd, _, hF, hown, _⟩ := s1.opened_one hop1
  rw [ha] at hb; cases hb; rw [hc] at hd; cases hd
  have aliveS : Alive (tidy (noFlags p)) s := .base (by simp [Obj.base, hown])
  have okS := s1.objs s hs
  generalize tidy (noFlags p) = p1 at *
  refine change_ok s1 d1 f1 hop1 ha hc rfl (fun b => ?_) rfl hop1 rfl rfl rfl rfl (fun t ht => ?_) (fun j w' hj => ?_)
  · rw [hF]
    refine Lent.set_le ?_ (fun j hj => ?_) b
    · show i ∈ (if _ then _ else _); split
      · rename_i h3; simpa using h3
      · exact List.mem_cons_self ..
    · show j ∈ (if _ then _ else _) ↔ _; split
      · exact Iff.rfl
      · simp [hj]
  · obtain ⟨b, d, hb, hd, h3⟩ := okS.tag aliveS (not_immediate s1 hs ha) t ht
    rw [ha] at hb; cases hb; rw [hc] at hd; cases hd; exact h3
  · simp only [lookup] at hj
    split at hj
    · rename_i e'; cases hj; subst e'
      exact ⟨e.arg y, by simp [hi], by rw [l1]; exact hw.noFlag, noFlag_ne w⟩
    · obtain ⟨h3, h4⟩ := lookup_filter hj
      obtain ⟨b, d, v, hb, hd, h5, h6, h7⟩ := okS.slot aliveS j w' h4
      rw [ha] at hb; cases hb; rw [hc] at hd; cases hd
      exact ⟨v, by simp only [List.getElem?_set]; rw [ite_eq_right (fun e => h3 e.symm)]; exact h5, h6, h7⟩

theorem setTag_ok (h : Sat P H F top W [] α e p) {x k a c} (hq : step sigs find p (.setTag x k) = .ok q)
    (hx : e x = .ptr a) (hc : H a = some c) :
    ∃ F', Sat P (H.set a (some { c with tag := k })) F' top W [] α e q ∧
      Adv W H F (H.set a (some { c with tag := k })) F' := by
  simp only [step] at hq
  obtain ⟨s, h1, hq⟩ := bind_ok hq
  cases hq
  obtain ⟨hop, a', c', hx', ha, hc', _⟩ := own1_ok h h1
  rw [hx] at hx'; cases hx'; rw [hc] at hc'; cases hc'
  obtain ⟨s1, d1, f1, l1, o1⟩ := quiet_ok h
  have hop1 : ((tidy (noFlags p)).get s).opened = true := by rw [o1]; exact hop
  have hs := s1.opened_lt hop1
  obtain ⟨b, d, hb, hd, _, hF, hown, _⟩ := s1.opened_one hop1
  rw [ha] at hb; cases hb; rw [hc] at hd; cases hd
  have aliveS : Alive (tidy (noFlags p)) s := .base (by simp [Obj.base, hown])
  have okS := s1.objs s hs
  generalize tidy (noFlags p) = p1 at *
  refine change_ok s1 d1 f1 hop1 ha hc rfl (fun b => ?_) rfl hop1 rfl rfl rfl rfl (fun t ht => ?_) (fun j w' hj => ?_)
  · rw [hF]; exact Nat.le_refl _
  · simpa using ht
  · obtain ⟨b, d, v, hb, hd, h5, h6, h7⟩ := okS.slot aliveS j w' hj
    rw [ha] at hb; cases hb; rw [hc] at hd; cases hd
    exact ⟨v, h5, h6, h7⟩

/-- What counting does, if the checker says yes. -/
theorem inc_step (h : Sat P H F top W [] α e p) {x n} (hq : step sigs find p (.inc x n) = .ok q) :
    (∀ m, e x = .imm m → ∃ F', Sat P H F' top W [] α e q ∧ Adv W H F H F') ∧
    (∀ a, e x = .ptr a → ∃ c, H a = some c ∧
      (c.count = 0 → ∃ F', Sat P H F' top W [] α e q ∧ Adv W H F H F') ∧
      (c.count ≠ 0 → ∃ F', Sat P (H.set a (some { c with count := c.count + n })) F' top W [] α e q ∧
        Adv W H F (H.set a (some { c with count := c.count + n })) F')) := by
  simp only [step] at hq
  obtain ⟨w, h1, hq⟩ := bind_ok hq
  have hw := var_ok h h1
  have num : isPtr (e x) = false → q = p → (∀ m, e x = .imm m → ∃ F', Sat P H F' top W [] α e q ∧ Adv W H F H F') ∧
    (∀ a, e x = .ptr a → ∃ c, H a = some c ∧
      (c.count = 0 → ∃ F', Sat P H F' top W [] α e q ∧ Adv W H F H F') ∧
      (c.count ≠ 0 → ∃ F', Sat P (H.set a (some { c with count := c.count + n })) F' top W [] α e q ∧
        Adv W H F (H.set a (some { c with count := c.count + n })) F')) := by
    intro h2 e1; subst e1
    exact ⟨fun _ _ => ⟨F, h, .refl ..⟩, fun a ha => by rw [ha] at h2; cases h2⟩
  cases w with
  | imm k => cases hq; exact num (by cases k <;> simp_all [VRel, isPtr]) rfl
  | flag s =>
    cases hq
    exact num (by obtain ⟨_, h2 | ⟨h2, _⟩⟩ := hw <;> simp [h2, isPtr]) rfl
  | gone => simp only [St.var] at h1; split at h1 <;> simp_all
  | ref s =>
    obtain ⟨hs, hx⟩ := hw
    simp only at hq
    split at hq
    · rename_i hip
      cases hq
      refine ⟨fun _ _ => ⟨F, h, .refl ..⟩, fun a ha => ?_⟩
      simp only [Bool.or_eq_true] at hip
      rcases hip with hip | hip
      · obtain ⟨m, hm, _⟩ := (h.objs s hs).imm hip; rw [← hx, ha] at hm; cases hm
      · obtain ⟨c, hc, h0⟩ := (h.objs s hs).pers hip a (by rw [← hx, ha])
        exact ⟨c, hc, fun _ => ⟨F, h, .refl ..⟩, fun h2 => absurd h0 h2⟩
    · obtain ⟨p1, h2, hq⟩ := bind_ok hq
      split at hq
      · rename_i hal
        cases hq
        obtain ⟨s0, f0, o0⟩ := noFlags_ok h
        obtain ⟨F1, s1, a1, m1, ho1⟩ := (close_ok (fuel p)).1 s0 h2
        obtain ⟨s2, m2⟩ := tidy_ok s1
        have hal := alive_sound hal
        have hno : ((tidy p1).get s).opened = false := by rw [tidy_get]; exact ho1
        obtain ⟨i1, i2, i3⟩ := inc_ok (n := n) s2 (tidy_nodeps _) ((f0.same m1).same m2) hal hno
        refine ⟨fun m hm => ⟨F1, i1 m (by rw [← hx, hm]), a1⟩, fun a ha => ?_⟩
        have ha' : α s = .ptr a := by rw [← hx, ha]
        obtain ⟨c, hc⟩ := s2.live hal ha'
        exact ⟨c, hc, fun h0 => ⟨F1, i2 a c ha' hc h0, a1⟩, fun h0 =>
          ⟨F1, (i3 a c ha' hc h0).1, h.trans' a1 (i3 a c ha' hc h0).2⟩⟩
      · cases hq

theorem consumeN_ok {n w v} (h : Sat P H F top W gv α e p) (hv : VRel H α p.objs.length w v)
    (hq : consumeN n p w = .ok q) :
    ∃ F', Sat P H F' top W (List.replicate n v ++ gv) α e q ∧ Adv W H F H F' ∧ Same p q := by
  induction n generalizing p F gv with
  | zero => simp only [consumeN] at hq; cases hq; exact ⟨F, h, .refl .., .refl _⟩
  | succ n ih =>
    simp only [consumeN] at hq
    obtain ⟨p1, h1, hq⟩ := bind_ok hq
    obtain ⟨F1, s1, a1, m1⟩ := consume_ok h hv h1
    obtain ⟨F2, s2, a2, m2⟩ := ih s1 (by rw [m1.len]; exact hv) hq
    exact ⟨F2, s2.gv_congr fun a => by simp only [List.replicate_succ, List.cons_append, cnt, cnt_append]; omega,
      h.trans' a1 a2, m1.trans m2⟩

theorem dec_step (h : Sat P H F top W [] α e p) {x n r} (hq : step sigs find p (.dec x n) = .ok q)
    (hr : Drop H (List.replicate n (e x)) r) :
    ∃ H' F', r = some H' ∧ Sat P H' F' top W [] α e q ∧ Adv W H F H' F' := by
  simp only [step] at hq
  obtain ⟨w, h1, hq⟩ := bind_ok hq
  obtain ⟨p1, h2, hq⟩ := bind_ok hq
  cases hq
  have hw := var_ok h h1
  obtain ⟨s0, f0, o0⟩ := noFlags_ok h
  obtain ⟨F1, s1, a1, m1⟩ := consumeN_ok s0 (by rw [o0]; exact hw) h2
  have s1 : Sat P H F1 top W (List.replicate n (e x)) α e p1 := s1.gv_congr fun a => by simp
  obtain ⟨H', F', e1, s2, a2⟩ := drop_ok s1 (f0.same m1) hr
  exact ⟨H', F', e1, (tidy_ok s2).1, h.trans' a1 a2⟩

theorem del_step (h : Sat P H F top W [] α e p) {x} (hq : step sigs find p (.del x) = .ok q) :
    (∀ m, e x = .imm m → Sat P H F top W [] α e q) ∧
    (∀ a, e x = .ptr a → (∃ c, H a = some c ∧ c.count = 1) ∧
      ∃ F', Sat P (H.set a none) F' top W [] α e q ∧ Adv W H F (H.set a none) F') := by
  simp only [step] at hq
  obtain ⟨w, h1, hq⟩ := bind_ok hq
  have hw := var_ok h h1
  have num : isPtr (e x) = false → q = p → (∀ m, e x = .imm m → Sat P H F top W [] α e q) ∧
    (∀ a, e x = .ptr a → (∃ c, H a = some c ∧ c.count = 1) ∧
      ∃ F', Sat P (H.set a none) F' top W [] α e q ∧ Adv W H F (H.set a none) F') := by
    intro h2 e1; subst e1
    exact ⟨fun _ _ => h, fun a ha => by rw [ha] at h2; cases h2⟩
  cases w with
  | imm k => cases hq; exact num (by cases k <;> simp_all [VRel, isPtr]) rfl
  | flag s =>
    cases hq
    exact num (by obtain ⟨_, h2 | ⟨h2, _⟩⟩ := hw <;> simp [h2, isPtr]) rfl
  | gone => simp only [St.var] at h1; split at h1 <;> simp_all
  | ref s =>
    obtain ⟨hs, hx⟩ := hw
    simp only at hq
    split at hq
    · rename_i hip
      cases hq
      refine num ?_ rfl
      obtain ⟨m, hm, _⟩ := (h.objs s hs).imm hip; rw [hx, hm]; rfl
    · split at hq
      · rename_i hop
        cases hq
        obtain ⟨a, c, ha, hc, h2, _⟩ := h.opened_one hop
        obtain ⟨s1, d1, f1, l1, o1⟩ := quiet_ok h
        obtain ⟨F1, s2, a2⟩ := free_ok s1 d1 f1 (s := s) (a := a) (by rw [o1]; exact hop) ha
        refine ⟨fun m hm => (by rw [hx, ha] at hm; cases hm), fun b hb => ?_⟩
        rw [hx, ha] at hb; cases hb
        exact ⟨⟨c, hc, h2⟩, F1, s2, a2⟩
      · cases hq

end

end Own
