import Own.Enter

/-! # Jumps: a state seen as one of the certificate's -/

namespace Own

section
variable {P : Prog} {H H' : Heap} {F F' : Nat → List V} {W : Outside} {top top' : Nat} {gv gv' : List V}
  {α : Nat → V} {e : Env} {p q : St} {m : List Nat}

/-- Different indices' terms are at most the whole sum. -/
theorem sum_le_sumTo {n f} : ∀ {m : List Nat}, m.Nodup → (∀ s, s ∈ m → s < n) → (m.map f).sum ≤ sumTo n f
  | [], _, _ => Nat.zero_le _
  | s :: m, hn, hl => by
    simp only [List.nodup_cons] at hn
    have ih := sum_le_sumTo (n := n) (f := upd f s 0) hn.2 fun t ht => hl t (List.mem_cons_of_mem _ ht)
    have e : m.map (upd f s 0) = m.map f := List.map_congr_left fun t ht =>
      upd_ne _ _ fun e => hn.1 (by subst e; exact ht)
    have := sumTo_upd (f := f) (g := upd f s 0) (hl s (List.mem_cons_self ..)) fun j hj => upd_ne _ _ hj
    simp only [upd_same] at this
    rw [e] at ih
    simp only [List.map_cons, List.sum_cons]; omega

theorem sumTo_list (f : Nat → Nat) : ∀ (n : Nat) (m : List Nat), m.length = n →
    sumTo n (fun t => f (m.getD t 0)) = (m.map f).sum
  | 0, m, h => by have := List.eq_nil_of_length_eq_zero h; subst this; rfl
  | n + 1, m, h => by
    obtain ⟨m', s, e⟩ : ∃ m' s, m = m' ++ [s] := by
      rcases List.eq_nil_or_concat m with e | ⟨m', s, e⟩
      · subst e; simp at h
      · exact ⟨m', s, by simpa using e⟩
    subst e
    have h : m'.length = n := by simpa using h
    have ih := sumTo_list f n m' h
    simp only [sumTo, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [← ih]
    congr 1
    · refine sumTo_congr fun i hi => ?_
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [h]

theorem lendsTo_ok (h : ∀ s, s < p.objs.length → ObjOk H F W.rest α p s (p.get s)) {n l s}
    (hl : lendsTo p n l s = true) :
    l < p.objs.length ∧ (Alive p l → Alive p s ∧ ∀ a, α s = .ptr a → Kept H F W.rest α l a) := by
  induction n generalizing s with
  | zero => simp [lendsTo] at hl
  | succ n ih =>
    simp only [lendsTo, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
    obtain ⟨k, hk, hl⟩ := hl
    have hs : s < p.objs.length := by
      rcases Nat.lt_or_ge s p.objs.length with h2 | h2
      · exact h2
      · rw [p.get_ge h2] at hk; cases hk
    obtain ⟨h1, h2⟩ := (h s hs).lend k hk
    rcases hl with e | hl
    · subst e; exact ⟨h1, fun hal => ⟨.lent hk hal, h2 hal⟩⟩
    · obtain ⟨h3, h4⟩ := ih hl
      refine ⟨h3, fun hal => ?_⟩
      obtain ⟨h5, h6⟩ := h4 hal
      refine ⟨.lent hk h5, fun a ha => ?_⟩
      rcases h2 h5 a ha with ⟨b, hb, hr⟩ | hp
      · exact (h6 b hb).imp (fun ⟨d, hd, hr'⟩ => ⟨d, hd, hr.after hr'.reach⟩) fun hp => hp.reach hr.reach
      · exact .inr hp

theorem valLe_ok (hm : m.length = q.objs.length) {w w' v} (h : valLe p m w w' = true)
    (himm : ∀ s, (p.get s).immediate = true → s < p.objs.length → ∃ n, α s = .imm n)
    (hv : VRel H α p.objs.length w v) : VRel H (fun t => α (m.getD t 0)) q.objs.length w' v := by
  have hmt : ∀ {s t : Nat}, m[t]? = some s → t < q.objs.length ∧ α (m.getD t 0) = α s := by
    intro s t ht
    refine ⟨?_, by rw [List.getD_eq_getElem?_getD, ht]; rfl⟩
    rcases Nat.lt_or_ge t m.length with h1 | h1
    · omega
    · rw [List.getElem?_eq_none h1] at ht; cases ht
  cases w' with
  | gone => trivial
  | imm k' =>
    cases w with
    | imm k =>
      cases k' with
      | none => cases k <;> simp_all [VRel, isPtr]
      | some k' =>
        simp only [valLe, decide_eq_true_eq] at h
        subst h; exact hv
    | ref s =>
      cases k' with
      | none =>
        obtain ⟨n, hn⟩ := himm s (by simpa [valLe] using h) hv.1
        simp only [VRel]; rw [hv.2, hn]; rfl
      | some k' => simp [valLe] at h
    | flag s =>
      cases k' with
      | none => obtain ⟨_, h1 | ⟨h1, _⟩⟩ := hv <;> simp [VRel, h1, isPtr]
      | some k' => simp [valLe] at h
    | gone => cases k' <;> simp [valLe] at h
  | ref t =>
    cases w with
    | ref s =>
      obtain ⟨h1, h2⟩ := hmt (by simpa [valLe] using h)
      exact ⟨h1, by rw [hv.2]; exact h2.symm⟩
    | imm k => cases k <;> simp [valLe] at h
    | flag s => simp [valLe] at h
    | gone => simp [valLe] at h
  | flag t =>
    cases w with
    | flag s =>
      obtain ⟨h1, h2⟩ := hmt (by simpa [valLe] using h)
      exact ⟨h1, by simp only [h2]; exact hv.2⟩
    | imm k => cases k <;> simp [valLe] at h
    | ref s => simp [valLe] at h
    | gone => simp [valLe] at h

/-- A state that `p` entails tells the truth where `p` does. -/
theorem entails_ok (h : Sat P H F top W [] α e p) (hq : entails p q m = true) :
    ∃ L : Nat → Nat, Sat P H F top ⟨fun a => W.rest a + L a, W.priv⟩ [] (fun t => α (m.getD t 0)) e q := by
  simp only [entails, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_eq_mem] at hq
  obtain ⟨⟨⟨⟨⟨hm, hnd⟩, hlt⟩, henv⟩, hopen⟩, hobj⟩ := hq
  have mt : ∀ t, t < q.objs.length → m[t]? = some (m.getD t 0) := fun t ht => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have mlt : ∀ t, t < q.objs.length → m.getD t 0 < p.objs.length := fun t ht =>
    hlt _ (List.mem_iff_getElem?.2 ⟨t, mt t ht⟩)
  have objs : ∀ t, t < q.objs.length → _ := fun t ht => by
    have := hobj t ht
    simp only [objLe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, Option.isNone_iff_eq_none] at this
    replace this := this.1.1.1.1
    exact this
  have asks : ∀ t, t < q.objs.length → (q.get t).asked = true → ∃ a, α (m.getD t 0) = .ptr a := fun t ht h1 => by
    have := hobj t ht
    simp only [objLe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this.1.1.2 with (h2 | h2) | h2
    · rw [h1] at h2; cases h2
    · exact (h.objs _ (mlt t ht)).asked h2
    · exact isObject_ok h (.base h2.1) h2.2
  have boxes : ∀ t, t < q.objs.length → ∀ k, (q.get t).boxed = some k → (p.get (m.getD t 0)).boxed = some k := fun t ht k h1 => by
    have := hobj t ht
    simp only [objLe, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    rcases this.1.2 with h2 | h2
    · rw [h1] at h2; cases h2
    · rw [← h2]; exact h1
  have onces : ∀ t, t < q.objs.length → (q.get t).once = true → (p.get (m.getD t 0)).once = true ∧ 0 < (q.get t).own := fun t ht h1 => by
    have := hobj t ht
    simp only [objLe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    rcases this.2 with h2 | h2
    · rw [h1] at h2; cases h2
    · exact h2
  have himm : ∀ s, (p.get s).immediate = true → s < p.objs.length → ∃ n, α s = .imm n := fun s h1 h2 => by
    obtain ⟨n, hn, _⟩ := (h.objs s h2).imm h1; exact ⟨n, hn⟩
  -- what `q` says is there is there
  have hal : ∀ t, Alive q t → Alive p (m.getD t 0) := by
    intro t ht
    induction ht with
    | @base t hb =>
      have htl := (Alive.base hb).lt
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, _⟩ := objs t htl
      refine .base ?_
      simp only [Obj.base, Bool.or_eq_true, decide_eq_true_eq] at hb ⊢
      rcases hb with ((hb | hb) | hb) | hb
      · exact .inl (.inl (.inl (by omega)))
      · rcases h2 with h2 | h2
        · rw [hb] at h2; cases h2
        · exact .inl (.inl (.inr h2))
      · rcases h3 with (h3 | h3) | h3
        · rw [hb] at h3; cases h3
        · exact .inl (.inr h3)
        · exact .inl (.inl (.inr h3))
      · rcases h4 with h4 | h4
        · rw [hb] at h4; cases h4
        · exact .inr h4
    | @lent t l hl hal ih =>
      have htl := (Alive.lent hl hal).lt
      obtain ⟨⟨_, h11⟩, _⟩ := objs t htl
      have := h11 l hl
      rw [mt l hal.lt] at this
      exact ((lendsTo_ok h.objs (by simpa using this)).2 ih).1
  have hheld : ∀ a, held q (fun t => α (m.getD t 0)) a ≤ held p α a := by
    intro a
    have h1 := sum_le_sumTo (f := fun s => if α s = .ptr a then (p.get s).own else 0) hnd hlt
    rw [← sumTo_list _ _ _ hm] at h1
    refine Nat.le_trans (sumTo_le fun t ht => ?_) h1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := objs t ht
    simp only; split
    · exact h1
    · exact Nat.le_refl _
  refine ⟨fun a => held p α a - held q (fun t => α (m.getD t 0)) a, ?_, ?_, ?_, ?_, h.const.more _, ?_⟩
  · refine h.inv.congr fun a => ?_
    have := hheld a; dsimp only; omega
  · intro a c hc hne
    refine (h.full a c hc hne).imp (fun ⟨h1, h2⟩ => ⟨h1, fun t ht => h2 _ (mlt t ht)⟩) fun ⟨s, h1, h2⟩ => ?_
    rcases hopen s (h.opened_lt h1) with h3 | h3
    · rw [h1] at h3; simp at h3
    · obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 h3
      have htl : t < q.objs.length := by
        rcases Nat.lt_or_ge t m.length with h4 | h4
        · omega
        · rw [List.getElem?_eq_none h4] at ht; cases ht
      have e : m.getD t 0 = s := by have := mt t htl; rw [ht] at this; exact (Option.some.inj this).symm
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h5⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := objs t htl
      exact ⟨t, by rw [h5, e]; exact h1, by rw [e]; exact h2⟩
  · intro x w' hx
    have := henv (x, w') (lookup_mem hx)
    simp only [Option.any_eq_true] at this
    obtain ⟨w, h1, h2⟩ := this
    exact valLe_ok hm h2 himm (h.env x w h1)
  · intro t ht
    have ok := h.objs _ (mlt t ht)
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, _⟩ := objs t ht
    have tagle : ∀ k, (q.get t).tag = some k → (p.get (m.getD t 0)).tag = some k := by
      intro k hk; rcases h8 with h8 | h8
      · rw [hk] at h8; cases h8
      · rw [← h8]; exact hk
    refine ⟨fun h12 => ?_, fun h12 => ?_, fun h12 a ha => ?_, fun l hl => ?_, fun h12 => ?_, fun h12 h13 k hk => ?_,
      fun h12 i w' hw => ?_, asks t ht, fun h12 k h13 => ok.boxed (hal t h12) k (boxes t ht k h13),
      fun h12 => ⟨(onces t ht h12).2, (ok.once (onces t ht h12).1).2⟩⟩
    · rcases h4 with h4 | h4
      · rw [h12] at h4; cases h4
      · obtain ⟨n, hn, h13⟩ := ok.imm h4
        exact ⟨n, hn, fun k hk => h13 k (tagle k hk)⟩
    · rcases h2 with h2 | h2
      · rw [h12] at h2; cases h2
      · exact ok.pers h2
    · have mono : ∀ {b}, Prot H F W.rest b → Prot H F (fun a => W.rest a +
          (held p α a - held q (fun t => α (m.getD t 0)) a)) b := fun h => h.mono fun a => Nat.le_add_right _ _
      rcases h3 with (h3 | h3) | h3
      · rw [h12] at h3; cases h3
      · exact mono (ok.outer h3 a ha)
      · exact ⟨a, .inr (ok.pers h3 a ha), .refl a⟩
    · have := h11 l hl
      simp only [Option.any_eq_true] at this
      obtain ⟨s, h12, h13⟩ := this
      have hlq : l < q.objs.length := by
        rcases Nat.lt_or_ge l m.length with h14 | h14
        · omega
        · rw [List.getElem?_eq_none h14] at h12; cases h12
      rw [mt l hlq] at h12; cases h12
      exact ⟨hlq, fun h14 a ha => (((lendsTo_ok h.objs h13).2 (hal l h14)).2 a ha).imp_right (·.mono fun b => Nat.le_add_right _ _)⟩
    · rw [h5] at h12
      rcases h6 with h6 | h6
      · rw [h5, h12] at h6; simp at h6
      · exact ⟨h6, by rw [h7]; exact (ok.opened h12).2⟩
    · refine ok.tag (hal t h12) ?_ k (tagle k hk)
      rcases h9 with (h9 | h9) | h9
      · exact h9
      · rw [h13] at h9; cases h9
      · rw [hk] at h9; cases h9
    · have := h10 (i, w') (lookup_mem hw)
      simp only [Option.any_eq_true] at this
      obtain ⟨w, h13, h14⟩ := this
      obtain ⟨a, c, v, h15, h16, h17, h18, h19⟩ := ok.slot (hal t h12) i w h13
      refine ⟨a, c, v, h15, h16, h17, valLe_ok hm h14 himm h18, fun j e => ?_⟩
      subst e
      cases w with
      | flag s => exact h19 s rfl
      | imm k => cases k <;> simp [valLe] at h14
      | ref s => simp [valLe] at h14
      | gone => simp [valLe] at h14
  · intro a ha
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.priv a ha
    refine ⟨h1, by show 0 < W.rest a + _; omega, h3, h4, fun t ht e => ?_⟩
    rw [(objs t ht).2]; exact h5 _ (mlt t ht) e

theorem bindParams_ok {ps ws vs} (h : Sat P H F top W gv α e p) (hv : VRels H α p.objs.length ws vs) :
    Sat P H F top W gv α (bindAll e ps vs) (bindParams p ps ws) := by
  induction ps generalizing p e ws vs with
  | nil => cases hv <;> exact h
  | cons a ps ih =>
    cases hv with
    | nil => exact h
    | cons h1 h2 => exact ih (bind_env h h1) h2

theorem wholeAs_ok : ∀ {xs : List (Nat × Val)} {F p p1}, Sat P H F top W gv α e p → wholeAs p q xs = .ok p1 → ∃ F', Sat P H F' top W gv α e p1 ∧ Adv W H F H F'
  | [], F, p, p1, h, hq => by cases hq; exact ⟨F, h, .refl ..⟩
  | (x, w) :: xs, F, p, p1, h, hq => by
    simp only [wholeAs] at hq
    obtain ⟨p2, h1, h2⟩ := bind_ok hq
    have key : ∃ F', Sat P H F' top W gv α e p2 ∧ Adv W H F H F' := by
      unfold wholeOne at h1
      split at h1
      · split at h1
        · cases h1; exact ⟨F, h, .refl ..⟩
        · obtain ⟨F', s1, a1, _⟩ := (close_ok (fuel p)).1 h h1; exact ⟨F', s1, a1⟩
      · cases h1; exact ⟨F, h, .refl ..⟩
    obtain ⟨F1, s1, a1⟩ := key
    obtain ⟨F2, s2, a2⟩ := wholeAs_ok s1 h2
    exact ⟨F2, s2, h.trans' a1 a2⟩

/-- A state that the certificate's `q` tells of can be seen as `q`. -/
theorem tellsOf_ok (h : Sat P H F top W [] α e p) (hq : tellsOf q p = true) :
    ∃ F', ∃ L : Nat → Nat, ∃ α', Adv W H F H F' ∧ Sat P H F' top ⟨fun a => W.rest a + L a, W.priv⟩ [] α' e q := by
  simp only [tellsOf, Bool.or_eq_true] at hq
  rcases hq with hq | hq
  · obtain ⟨L, h1⟩ := entails_ok h hq; exact ⟨F, L, _, .refl .., h1⟩
  · split at hq
    · rename_i p1 h1
      obtain ⟨F1, s1, a1⟩ := wholeAs_ok h h1
      obtain ⟨L, h2⟩ := entails_ok s1 hq; exact ⟨F1, L, _, a1, h2⟩
    · cases hq

/-- A jump the checker says yes to enters its block in a state of the certificate. -/
theorem jump_ok (h : Sat P H F top W [] α e p) {S blocks j ys b} (hq : jump S blocks p j ys = .ok ())
    (hb : blocks.find? (·.j == j) = some b) :
    ∃ q, ∃ F', ∃ L : Nat → Nat, ∃ α', (j, q) ∈ S ∧ Adv W H F H F' ∧ Sat P H F' top ⟨fun a => W.rest a + L a, W.priv⟩ [] α' (bindAll e b.params (ys.map e.arg)) q := by
  simp only [jump, hb] at hq
  obtain ⟨ws, h1, hq⟩ := bind_ok hq
  split at hq
  · cases hq
  · split at hq
    · rename_i hS
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hS
      obtain ⟨⟨k, q⟩, h2, h3, h4⟩ := hS
      subst h3
      obtain ⟨F', L, α', a1, h5⟩ := tellsOf_ok (bindParams_ok (ps := b.params) h (args_ok h h1)) h4
      exact ⟨q, F', L, α', h2, a1, h5⟩
    · cases hq

end

end Own
