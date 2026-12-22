import Own.Expr

/-! # Every expression the checker says yes to -/

namespace Own

section
variable {P : Prog} {H H' : Heap} {F F' : Nat → List V} {W : Outside} {top top' : Nat} {gv gv' : List V}
  {α : Nat → V} {e : Env} {p q : St}

theorem var_ok (h : Sat P H F top W gv α e p) {x w} (hw : p.var x = .ok w) : VRel H α p.objs.length w (e x) :=
  arg_ok (a := .var x) h hw

theorem refs_cnt {n ws vs} (h : VRels H α n ws vs) : ws.length = vs.length := h.length

/-- What evaluating anything but a call does, when the checker says yes. -/
theorem eval_ok {sigs find obj ex w} (h : Sat P H F top W [] α e p) (hd : NoDeps p)
    (hq : expr sigs find p obj ex = .ok (q, w)) {r} (hr : Eval P H e ex r) :
    r ≠ .bad ∧ ∀ H' v, r = .ok H' v → (isPtr v = true → obj = true) →
      ∃ F' top' α', Sat P H' F' top' W [] α' e q ∧ Adv W H F H' F' ∧ VRel H' α' q.objs.length w v := by
  have same : ∀ {v}, q = p → VRel H α p.objs.length w v →
      ∃ F' top' α', Sat P H F' top' W [] α' e q ∧ Adv W H F H F' ∧ VRel H α' q.objs.length w v := by
    intro v e1 hv; subst e1; exact ⟨F, top, α, h, .refl .., hv⟩
  cases hr with
  | imm =>
    simp only [expr] at hq; cases hq
    exact ⟨by simp, fun H' v he _ => by cases he; exact same rfl rfl⟩
  | @ctor t ys a ha =>
    simp only [expr] at hq
    obtain ⟨ws, h1, hq⟩ := bind_ok hq
    cases hq
    have hws := args_ok h h1
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    have hl : ws.length = (ys.map e.arg).length := hws.length
    obtain ⟨s1, a1⟩ := alloc_ok (gv' := []) (t := t) (vs := ys.map e.arg) (Fa := Lent (List.range ws.length) (ys.map e.arg))
      (o := { own := 1, opened := true, masked := List.range ws.length, tag := some t, slots := slotsOf 0 ws })
      h ha (Lent.masked _ _) (fun b => by rw [hl, Lent.range]; simp) rfl (fun _ => rfl) (by
        refine ⟨by simp, by simp, by simp, by simp, fun _ => ⟨by simp, a, ⟨1, t, ys.map e.arg⟩, by simp, by simp, rfl, by simp⟩,
          fun _ _ k hk => ?_, fun _ i w hw => ?_⟩
        · simp at hk; subst hk; exact ⟨a, ⟨1, t, ys.map e.arg⟩, by simp, by simp, rfl⟩
        · obtain ⟨_, v, h2, h3, h4⟩ := slotsOf_ok hws 0 hw
          refine ⟨a, ⟨1, t, ys.map e.arg⟩, v, by simp, by simp, by simpa using h2, ?_, h4⟩
          rw [St.len_push]
          refine VRel.refnf (H := H) ?_ h4 _
          exact h3.push fun _ _ h => h)
    exact ⟨_, _, _, s1, a1, ⟨by simp, by simp⟩⟩
  | @proj i x a c v hx hc hv =>
    refine ⟨by simp, fun H' v' he hobj => ?_⟩
    cases he
    simp only [expr] at hq
    obtain ⟨w0, h1, hq⟩ := bind_ok hq
    have hw0 := var_ok h h1
    rw [hx] at hw0
    split at hq
    · rename_i s
      obtain ⟨hs, hs'⟩ := hw0
      split at hq
      · cases hq
      · split at hq
        · cases hq
        · rename_i hal
          have hal : Alive p s := alive_sound (by simpa using hal)
          have okS := h.objs s hs
          split at hq
          · cases hq
          · rename_i w1 _ hl
            cases hq
            obtain ⟨a', c', v', h2, h3, h4, h5, h6⟩ := okS.slot hal i w hl
            rw [← hs'] at h2; cases h2; rw [hc] at h3; cases h3; rw [hv] at h4; cases h4
            exact same rfl h5
          · rename_i hl
            split at hq
            · -- a number
              rename_i hno
              cases hq
              have hnp : isPtr v = false := by
                cases h2 : isPtr v with
                | false => rfl
                | true => simp [hobj h2] at hno
              refine ⟨F, top, α, know_ok h hs fun _ j w hw => ?_, .refl .., hnp⟩
              simp only [lookup] at hw
              split at hw
              · rename_i e; cases hw; subst e; exact ⟨a, c, v, hs'.symm, hc, hv, hnp, by simp⟩
              · exact okS.slot hal j w hw
            · split at hq
              · rename_i hp
                cases hq
                exact ⟨F, top, _, field_ok h hd hal hs'.symm hc hv (.inl ⟨hp, rfl⟩), .refl .., by simp [VRel, St.push]⟩
              · split at hq
                · -- an opened object: the field's reference is the function's now
                  rename_i hop
                  split at hq
                  · cases hq
                  · rename_i hm
                    cases hq
                    obtain ⟨F1, s1, a1⟩ := lend_ok h hd hop hs'.symm hc hv (by simpa using hm)
                    have s2 := take_ok s1
                    rw [St.setObj_push _ _ _ hs] at s2
                    have hsl : s < (p.push { own := 1 }).objs.length := by simp; omega
                    have s3 := know_ok s2 (s := s) (sl := (i, .ref p.objs.length) :: (p.get s).slots)
                      (by simpa using hsl) (by
                        intro _ j w hw
                        simp only [lookup] at hw
                        split at hw
                        · rename_i e; cases hw; subst e
                          exact ⟨a, c, v, by rw [upd_ne _ _ (by simp; omega)]; exact hs'.symm, hc, hv,
                            ⟨by simp, by simp⟩, by simp⟩
                        · obtain ⟨a', c', v', h2, h3, h4, h5, h6⟩ := okS.slot hal j w hw
                          exact ⟨a', c', v', by rw [upd_ne _ _ (by simp; omega)]; exact h2, h3, h4,
                            by simpa using h5.push fun _ _ h => h, h6⟩)
                    rw [St.setObj_setObj, St.get_setObj_same _ hsl, ← St.setObj_push _ _ _ hs] at s3
                    simp only [St.len_setObj] at s3
                    exact ⟨F1, top, _, s3, a1, by simp [VRel]⟩
                · rename_i hop
                  have hop : (p.get s).opened = false := by simpa using hop
                  split at hq
                  · rename_i ho
                    cases hq
                    exact ⟨F, top, _, field_ok h hd hal hs'.symm hc hv (.inr (.inl ⟨hop, ho, rfl⟩)), .refl ..,
                      by simp [VRel, St.push]⟩
                  · cases hq
                    exact ⟨F, top, _, field_ok h hd hal hs'.symm hc hv (.inr (.inr ⟨hop, rfl⟩)), .refl ..,
                      by simp [VRel, St.push]⟩
    · cases hq
  | @projDead i x a hx hc =>
    exfalso
    simp only [expr] at hq
    obtain ⟨w0, h1, hq⟩ := bind_ok hq
    have hw0 := var_ok h h1
    rw [hx] at hw0
    split at hq
    · split at hq
      · cases hq
      · split at hq
        · cases hq
        · rename_i hal
          obtain ⟨c, hc'⟩ := h.live (alive_sound (by simpa using hal)) hw0.2.symm
          rw [hc] at hc'; cases hc'
    · cases hq
  | projNone => exact ⟨by simp, fun _ _ he => by cases he⟩
  | projImm => exact ⟨by simp, fun _ _ he => by cases he⟩
  | scalar hx hc =>
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    simp only [expr] at hq
    obtain ⟨w0, _, hq⟩ := bind_ok hq
    split at hq
    · cases hq; exact same rfl rfl
    · cases hq
  | scalarImm hx =>
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    simp only [expr] at hq
    obtain ⟨w0, _, hq⟩ := bind_ok hq
    split at hq
    · cases hq; exact same rfl rfl
    · cases hq
  | @scalarDead x a hx hc =>
    exfalso
    simp only [expr] at hq
    obtain ⟨w0, h1, hq⟩ := bind_ok hq
    have hw0 := var_ok h h1
    rw [hx] at hw0
    split at hq
    · rename_i hal
      cases w0 with
      | imm k => cases k <;> simp [VRel, isPtr] at hw0
      | flag s => simp [VRel] at hw0
      | gone => simp [aliveV] at hal
      | ref s =>
        obtain ⟨c, hc'⟩ := h.live (aliveV_sound hal rfl) hw0.2.symm
        rw [hc] at hc'; cases hc'
    · cases hq
  | @const f =>
    refine ⟨by simp, fun H' v he hobj => ?_⟩
    cases he
    simp only [expr, result] at hq
    split at hq
    · cases hq
      refine ⟨F, top, _, push_zero h (v := P.const f) rfl (fun a ha e => ?_) ?_, .refl .., by simp [VRel]⟩
      · obtain ⟨c, hc, h0⟩ := h.const f a e
        obtain ⟨_, _, ⟨d, hd', h1⟩, _⟩ := h.priv a ha
        rw [hc] at hd'; cases hd'; exact h1 h0
      · refine ⟨by simp, fun _ a ha => ?_, by simp, by simp, by simp, by simp, by simp [lookup]⟩
        simp at ha; exact h.const f a ha
    · rename_i hno
      cases hq
      have : isPtr (P.const f) = false := by
        cases h2 : isPtr (P.const f) with
        | false => rfl
        | true => exact absurd (hobj h2) (by simpa using hno)
      exact same rfl this
  | @pap f ys a ha =>
    simp only [expr] at hq
    obtain ⟨ws, h1, hq⟩ := bind_ok hq
    obtain ⟨p1, h2, hq⟩ := bind_ok hq
    cases hq
    have hws := args_ok h h1
    obtain ⟨s0, f0, o0⟩ := noFlags_ok h
    obtain ⟨F1, s1, a1, m1⟩ := consumeAll_ok (by rw [o0]; exact hws) s0 h2
    obtain ⟨s2, m2⟩ := tidy_ok s1
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    obtain ⟨s3, a3⟩ := alloc_ok (gv' := []) (t := 245) (vs := ys.map e.arg) (Fa := ys.map e.arg)
      (o := { own := 1, tag := some 245 }) s2 ha (.refl _) (fun b => by simp [cnt_append]) rfl (fun h => absurd rfl h) (by
        refine ⟨by simp, by simp, by simp, by simp, by simp, fun _ _ k hk => ?_, by simp [lookup]⟩
        simp at hk; subst hk; exact ⟨a, ⟨1, 245, ys.map e.arg⟩, by simp, by simp, rfl⟩)
    have hl : p.objs.length = (tidy p1).objs.length := by rw [m2.len, m1.len, o0]
    refine ⟨_, _, _, s3, h.trans' a1 a3, ?_⟩
    simp [VRel, hl]
  | @leaf a t ha =>
    simp only [expr] at hq
    cases hq
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    obtain ⟨s3, a3⟩ := alloc_ok (gv' := []) (t := t) (vs := []) (Fa := []) (o := { own := 1 }) h ha (.refl _)
      (fun b => by simp) rfl (fun h => absurd rfl h) (.own _ rfl rfl rfl rfl rfl rfl rfl)
    exact ⟨_, _, _, s3, a3, by simp [VRel]⟩
  | num =>
    simp only [expr] at hq; cases hq
    exact ⟨by simp, fun H' v he _ => by cases he; exact same rfl rfl⟩
  | any =>
    simp only [expr] at hq; cases hq
    exact ⟨by simp, fun H' v he _ => by cases he; exact same rfl rfl⟩
  | @isShared x a c hx hc =>
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    simp only [expr] at hq
    obtain ⟨w0, h1, hq⟩ := bind_ok hq
    have hw0 := var_ok h h1
    rw [hx] at hw0
    split at hq
    · rename_i s
      split at hq
      · cases hq
      · split at hq
        · cases hq
        · split at hq
          · rename_i hop
            cases hq
            obtain ⟨b, d, hb, hd', h2, _⟩ := h.opened_one hop
            rw [← hw0.2] at hb; cases hb; rw [hc] at hd'; cases hd'
            exact same rfl (by simp [VRel, h2])
          · cases hq
            refine same rfl ⟨hw0.1, ?_⟩
            by_cases h2 : c.count = 1
            · exact .inr ⟨by simp [h2], a, c, hw0.2.symm, hc, h2⟩
            · exact .inl (by simp [h2])
    · cases hq
  | @isSharedDead x a hx hc =>
    exfalso
    simp only [expr] at hq
    obtain ⟨w0, h1, hq⟩ := bind_ok hq
    have hw0 := var_ok h h1
    rw [hx] at hw0
    split at hq
    · split at hq
      · cases hq
      · split at hq
        · cases hq
        · rename_i hal
          obtain ⟨c, hc'⟩ := h.live (alive_sound (by simpa using hal)) hw0.2.symm
          rw [hc] at hc'; cases hc'
    · cases hq
  | isSharedImm => exact ⟨by simp, fun _ _ he => by cases he⟩

end

end Own
