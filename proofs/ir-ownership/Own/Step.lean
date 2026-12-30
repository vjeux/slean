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

/-- What is to be changed is the function's alone. -/
theorem own1_opened (h : Sat P H F top W gv α e p) {x s} (hq : own1 p x = .ok s) : (p.get s).opened = true ∧ e x = α s := by
  simp only [own1] at hq
  obtain ⟨w, h1, hq⟩ := bind_ok hq
  have hw := var_ok h h1
  split at hq
  · split at hq
    · rename_i hop; cases hq; exact ⟨hop, hw.2⟩
    · cases hq
  · cases hq

/-- (The run finds an object there, or goes no further.) -/
theorem own1_ok (h : Sat P H F top W gv α e p) {x s a} (hq : own1 p x = .ok s) (hx : e x = .ptr a) :
    (p.get s).opened = true ∧ α s = .ptr a ∧ ∃ c, H a = some c ∧ c.count = 1 := by
  obtain ⟨hop, h1⟩ := own1_opened h hq
  have ha := h1.symm.trans hx
  obtain ⟨c, hc, h2, _⟩ := h.opened_one hop ha
  exact ⟨hop, ha, c, hc, h2⟩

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
      have hn : ¬j = k := by omega
      exact ⟨h1, by simp only [lookup, hn, ↓reduceIte]; exact h2⟩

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

variable {sigs : List (String × Sig)} {find : String → List (String × Sig) → Option Sig}

theorem set_ok (h : Sat P H F top W [] α e p) {x i y a c} (hq : step sigs find p (.set x i y) = .ok q)
    (hx : e x = .ptr a) (hc : H a = some c) (hi : i < c.fields.length) :
    ∃ F', Sat P (H.set a (some { c with fields := c.fields.set i (e.arg y) })) F' top W [] α e q ∧
      Adv W H F (H.set a (some { c with fields := c.fields.set i (e.arg y) })) F' := by
  simp only [step] at hq
  obtain ⟨s, h1, hq⟩ := bind_ok hq
  obtain ⟨w, h2, hq⟩ := bind_ok hq
  cases hq
  obtain ⟨hop, ha, c', hc', _⟩ := own1_ok h h1 hx
  rw [hc] at hc'; cases hc'
  obtain ⟨s1, d1, f1, l1, o1⟩ := quiet_ok h
  have hop1 : ((tidy (noFlags p)).get s).opened = true := by rw [o1]; exact hop
  have hs := s1.opened_lt hop1
  have hw := arg_ok h h2
  obtain ⟨d, hd, _, hF, hown, _⟩ := s1.opened_one hop1 ha
  rw [hc] at hd; cases hd
  have aliveS : Alive (tidy (noFlags p)) s := .base (by simp [Obj.base, hown])
  have okS := s1.objs s hs
  generalize tidy (noFlags p) = p1 at *
  refine change_ok s1 d1 f1 hop1 ha hc rfl (fun b => ?_) rfl hop1 rfl rfl rfl rfl (fun t ht => ?_) (fun j w' hj => ?_) (fun k h3 => ?_)
  rotate_right
  · -- (a number's cell has no field to write)
    obtain ⟨b, d, hb, hd, h4, h5⟩ := okS.boxed aliveS k h3
    rw [ha] at hb; cases hb; rw [hc] at hd; cases hd
    rw [h5] at hi; cases hi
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
      exact ⟨v, by simp only [List.getElem?_set, show ¬i = j from fun e => h3 e.symm, ↓reduceIte]; exact h5, h6, h7⟩

theorem setTag_ok (h : Sat P H F top W [] α e p) {x k a c} (hq : step sigs find p (.setTag x k) = .ok q)
    (hx : e x = .ptr a) (hc : H a = some c) :
    ∃ F', Sat P (H.set a (some { c with tag := (k, c.tag.2) })) F' top W [] α e q ∧
      Adv W H F (H.set a (some { c with tag := (k, c.tag.2) })) F' := by
  simp only [step] at hq
  obtain ⟨s, h1, hq⟩ := bind_ok hq
  cases hq
  obtain ⟨hop, ha, c', hc', _⟩ := own1_ok h h1 hx
  rw [hc] at hc'; cases hc'
  obtain ⟨s1, d1, f1, l1, o1⟩ := quiet_ok h
  have hop1 : ((tidy (noFlags p)).get s).opened = true := by rw [o1]; exact hop
  have hs := s1.opened_lt hop1
  obtain ⟨d, hd, _, hF, hown, _⟩ := s1.opened_one hop1 ha
  rw [hc] at hd; cases hd
  have aliveS : Alive (tidy (noFlags p)) s := .base (by simp [Obj.base, hown])
  have okS := s1.objs s hs
  generalize tidy (noFlags p) = p1 at *
  refine change_ok s1 d1 f1 hop1 ha hc rfl (fun b => ?_) rfl hop1 rfl rfl rfl rfl (fun t ht => ?_) (fun j w' hj => ?_) (fun _ h3 => by cases h3)
  · rw [hF]; exact Nat.le_refl _
  · simp only [Option.map_eq_some_iff] at ht
    obtain ⟨t', ht', e'⟩ := ht
    obtain ⟨b, d, hb, hd, h3⟩ := okS.tag aliveS (not_immediate s1 hs ha) t' ht'
    rw [ha] at hb; cases hb; rw [hc] at hd; cases hd
    rw [← e', ← h3]
  · obtain ⟨b, d, v, hb, hd, h5, h6, h7⟩ := okS.slot aliveS j w' hj
    rw [ha] at hb; cases hb; rw [hc] at hd; cases hd
    exact ⟨v, h5, h6, h7⟩

/-- The numbers in a cell of the function's own change: nothing said of the heap depends on them. -/
theorem nums_ok (h : Sat P H F top W gv α e p) {a c w} (hnp : ¬ W.priv a) (hc : H a = some c) : Sat P (H.set a (some { c with nums := w })) F top W gv α e p ∧
      (¬ Prot H F W.rest a → Adv W H F (H.set a (some { c with nums := w })) F) := by
  have others : ∀ b, b ≠ a → (H.set a (some { c with nums := w })) b = H b := fun b e => Heap.set_ne _ _ e
  have fwd : ∀ {b d}, H b = some d → ∃ d', (H.set a (some { c with nums := w })) b = some d' ∧
      d'.count = d.count ∧ d'.tag = d.tag ∧ d'.fields = d.fields := by
    intro b d hb
    by_cases e : b = a
    · subst e; rw [hc] at hb; cases hb; exact ⟨_, Heap.set_same .., rfl, rfl, rfl⟩
    · exact ⟨d, by rw [Heap.set_ne _ _ e]; exact hb, rfl, rfl, rfl⟩
  have bwd : ∀ {b d'}, (H.set a (some { c with nums := w })) b = some d' → ∃ d, H b = some d ∧
      d'.count = d.count ∧ d'.fields = d.fields := by
    intro b d' hb
    by_cases e : b = a
    · subst e; rw [Heap.set_same] at hb; cases hb; exact ⟨c, hc, rfl, rfl⟩
    · rw [Heap.set_ne _ _ e] at hb; exact ⟨d', hb, rfl, rfl⟩
  have non : ∀ {b}, H b = none → (H.set a (some { c with nums := w })) b = none := by
    intro b hb
    by_cases e : b = a
    · subst e; rw [hc] at hb; cases hb
    · rw [Heap.set_ne _ _ e]; exact hb
  have non' : ∀ {b}, (H.set a (some { c with nums := w })) b = none → H b = none := by
    intro b hb
    cases h1 : H b with
    | none => rfl
    | some d => obtain ⟨d', h2, _⟩ := fwd h1; rw [hb] at h2; cases h2
  have priv' : ∀ b, W.priv b → (H.set a (some { c with nums := w })) b = H b := by
    intro b hb; exact Heap.set_ne _ _ fun e => hnp (by rw [← e]; exact hb)
  generalize H.set a (some { c with nums := w }) = H' at *
  have rel : ∀ {n w v}, VRel H α n w v → VRel H' α n w v := by
    intro n w v h1
    match w, h1 with
    | .imm none, h1 => exact h1
    | .imm (some _), h1 => exact h1
    | .ref _, h1 => exact h1
    | .gone, _ => trivial
    | .flag _, ⟨h1, .inl h2⟩ => exact ⟨h1, .inl h2⟩
    | .flag _, ⟨h1, .inr ⟨h2, b, d, h3, h4, h5⟩⟩ =>
      obtain ⟨d', h6, h7, _⟩ := fwd h4
      exact ⟨h1, .inr ⟨h2, b, d', h3, h6, h7.trans h5⟩⟩
  refine ⟨⟨⟨fun b hb => non (h.inv.bound b hb), fun b hb => h.inv.dead b (non' hb), fun b d hb => ?_, fun b d hb hne => ?_,
    fun b hb => ?_, fun b d hb h0 x hx => ?_⟩, fun b d hb hne => ?_, fun x w hx => rel (h.env x w hx), fun t ht => ?_,
    ⟨fun f b hb => ?_, h.const.held⟩, fun b hb => ?_⟩, fun hnr => ⟨fun b hp d hb => ?_, priv'⟩⟩
  · obtain ⟨d1, h1, _, h3⟩ := bwd hb; rw [h3]; exact h.inv.mask b d1 h1
  · obtain ⟨d1, h1, h2, h3⟩ := bwd hb; rw [h3] at hne; rw [h2]; exact h.inv.full b d1 h1 hne
  · obtain ⟨d1, h1, h2⟩ := h.inv.acc b hb
    obtain ⟨d', h3, h4, _⟩ := fwd h1
    exact ⟨d', h3, by rw [h4]; exact h2⟩
  · obtain ⟨d1, h1, h2, h3⟩ := bwd hb
    rw [h2] at h0; rw [h3] at hx
    obtain ⟨d2, h4, h5⟩ := h.inv.pers b d1 h1 h0 x hx
    obtain ⟨d', h6, h7, _⟩ := fwd h4
    exact ⟨d', h6, h7.trans h5⟩
  · obtain ⟨d1, h1, _, h3⟩ := bwd hb; rw [h3] at hne; exact h.full b d1 h1 hne
  · have ok := h.objs t ht
    have prot : ∀ b, Prot H F W.rest b → Prot H' F W.rest b := fun b ⟨r, h2, h3⟩ => by
      refine ⟨r, ?_, h3⟩
      rcases h2 with h2 | ⟨d, h2, h4⟩
      · exact .inl h2
      · obtain ⟨d', h5, h6, _⟩ := fwd h2; exact .inr ⟨d', h5, h6.trans h4⟩
    refine ⟨ok.imm, fun h1 b hb => ?_, fun h1 b hb => prot b (ok.outer h1 b hb),
      fun l hl => ⟨(ok.lend l hl).1, fun h1 b hb => ((ok.lend l hl).2 h1 b hb).imp_right (prot b)⟩,
      fun h1 => ?_, fun h1 h2 k hk => ?_, fun h1 i w hi => ?_, ok.asked, fun h1 k h2 => ?_,
      fun h1 => ⟨(ok.once h1).1, fun b hb => by
        obtain ⟨d, h2, h3⟩ := (ok.once h1).2 b hb; obtain ⟨d', h4, h5, _⟩ := fwd h2; exact ⟨d', h4, h5.trans h3⟩⟩⟩
    rotate_right
    · obtain ⟨b, d, h3, h4, h5, h6⟩ := ok.boxed h1 k h2
      obtain ⟨d', h7, _, h8, h9⟩ := fwd h4
      exact ⟨b, d', h3, h7, h8.trans h5, h9.trans h6⟩
    · obtain ⟨d, h2, h3⟩ := ok.pers h1 b hb; obtain ⟨d', h4, h5, _⟩ := fwd h2; exact ⟨d', h4, h5.trans h3⟩
    · obtain ⟨h2, h3⟩ := ok.opened h1
      refine ⟨h2, fun b hb => ?_⟩
      obtain ⟨d, h4, h5, h6⟩ := h3 b hb
      obtain ⟨d', h7, h8, _, h9⟩ := fwd h4
      exact ⟨d', h7, h8.trans h5, by rw [h9]; exact h6⟩
    · obtain ⟨b, d, h3, h4, h5⟩ := ok.tag h1 h2 k hk
      obtain ⟨d', h7, _, h8, _⟩ := fwd h4
      exact ⟨b, d', h3, h7, h8.trans h5⟩
    · obtain ⟨b, d, v, h3, h4, h5, h6, h7⟩ := ok.slot h1 i w hi
      obtain ⟨d', h8, _, _, h9⟩ := fwd h4
      exact ⟨b, d', v, h3, h8, by rw [h9]; exact h5, rel h6, h7⟩
  · obtain ⟨d, h1, h2⟩ := h.const.pers f b hb; obtain ⟨d', h3, h4, _⟩ := fwd h1; exact ⟨d', h3, h4.trans h2⟩
  · obtain ⟨h1, h2, ⟨d, h3, h4⟩, h5⟩ := h.priv b hb
    obtain ⟨d', h6, h7, _⟩ := fwd h3
    exact ⟨h1, h2, ⟨d', h6, by rw [h7]; exact h4⟩, h5⟩
  · exact ⟨rfl, d, by rw [others b fun e => hnr (e ▸ hp)]; exact hb, rfl, rfl, Iff.rfl, rfl⟩

theorem sset_ok (h : Sat P H F top W [] α e p) {x k y a c w} (hq : step sigs find p (.sset x k y) = .ok q)
    (hx : e x = .ptr a) (hc : H a = some c) :
    ∃ F', Sat P (H.set a (some { c with nums := w })) F' top W [] α e q ∧
      Adv W H F (H.set a (some { c with nums := w })) F' := by
  simp only [step] at hq
  obtain ⟨s, h1, hq⟩ := bind_ok hq
  cases hq
  obtain ⟨hop, ha, _⟩ := own1_ok h h1 hx
  obtain ⟨d, hd, h1, _, _, hz, hr, _⟩ := h.opened_one hop ha
  rw [hc] at hd; cases hd
  obtain ⟨s1, a1⟩ := nums_ok h (w := w) (fun hp => by have := (h.priv a hp).2.1; omega) hc
  exact ⟨F, s1, a1 (not_prot h.inv (rest := W.rest) h.rest_le hc (by omega) hz hr)⟩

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
    split at hq
    · cases hq
    · rename_i hnu
      obtain ⟨p1, h2, hq⟩ := bind_ok hq
      split at hq
      · rename_i hal
        cases hq
        obtain ⟨s0, f0, o0⟩ := noFlags_ok h
        obtain ⟨F1, s1, a1, m1, ho1⟩ := (close_ok (fuel p)).1 s0 h2
        obtain ⟨s2, m2⟩ := tidy_ok s1
        have hal := alive_sound hal
        have hno : ((tidy p1).get s).opened = false := by rw [tidy_get]; exact ho1
        have hnu : ((tidy p1).get s).untouched = false := by
          rw [m2.untouched, m1.untouched]; simpa [St.get, o0] using hnu
        obtain ⟨i1, i2, i3⟩ := inc_ok (n := n) s2 (tidy_nodeps _) ((f0.same m1).same m2) hal hno hnu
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
        obtain ⟨s1, d1, f1, l1, o1⟩ := quiet_ok h
        refine ⟨fun m hm => scalar_set s1 (.base ?_) (by rw [← hx, hm]) (fun _ h => by cases h) (by simp) (by simp) rfl (by simp) (by simp) (by simp),
          fun a ha => ?_⟩
        · have := s1.opened_own (show ((tidy (noFlags p)).get s).opened = true by rw [o1]; exact hop)
          simp [Obj.base, this]
        · have ha' : α s = .ptr a := by rw [← hx, ha]
          obtain ⟨c, hc, h2, _⟩ := h.opened_one hop ha'
          exact ⟨⟨c, hc, h2⟩, free_ok s1 d1 f1 (s := s) (a := a) (by rw [o1]; exact hop) ha'⟩
      · cases hq

end

end Own
