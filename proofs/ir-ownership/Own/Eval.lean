import Own.Expr

/-! # Every expression the checker says yes to -/

namespace Own

section
variable {P : Prog} {H H' : Heap} {F F' : Nat → List V} {W : Outside} {top top' : Nat} {gv gv' : List V}
  {α : Nat → V} {e : Env} {p q : St}

theorem var_ok (h : Sat P H F top W gv α e p) {x w} (hw : p.var x = .ok w) : VRel H α p.objs.length w (e x) :=
  arg_ok (a := .var x) h hw

theorem refs_cnt {n ws vs} (h : VRels H α n ws vs) : ws.length = vs.length := h.length

theorem not_immediate (h : Sat P H F top W gv α e p) {s a} (hs : s < p.objs.length) (ha : α s = .ptr a) :
    (p.get s).immediate = false := by
  cases h1 : (p.get s).immediate with
  | false => rfl
  | true => obtain ⟨n, hn, _⟩ := (h.objs s hs).imm h1; rw [ha] at hn; cases hn

/-- The state in which an object is changed: nothing is said to depend on it. -/
theorem quiet_ok (h : Sat P H F top W gv α e p) :
    Sat P H F top W gv α e (tidy (noFlags p)) ∧ NoDeps (tidy (noFlags p)) ∧ NoFlags (tidy (noFlags p)) ∧
      (tidy (noFlags p)).objs.length = p.objs.length ∧
      ∀ s, ((tidy (noFlags p)).get s).opened = (p.get s).opened := by
  obtain ⟨s0, f0, o0⟩ := noFlags_ok h
  obtain ⟨s1, m1⟩ := tidy_ok s0
  exact ⟨s1, tidy_nodeps _, f0.same m1, by rw [m1.len, o0], fun s => by rw [tidy_get]; rfl⟩

/-- An object made of the values `ws` say, at a free address. -/
theorem make_ok (h : Sat P H F top W [] α e p) {H0 ws vs a} {nums : Nat → Nat} {t : Kind} (hws : VRels H0 α p.objs.length ws vs)
    (ha : H a = none) :
    ∃ F' top' α', Sat P (H.set a (some ⟨1, t, vs, nums⟩)) F' top' W [] α' e
        (p.push { own := 1, opened := true, masked := List.range ws.length, tag := some t, slots := slotsOf 0 ws }) ∧
      Adv W H F (H.set a (some ⟨1, t, vs, nums⟩)) F' ∧ α' p.objs.length = .ptr a ∧ ∀ s, s < p.objs.length → α' s = α s := by
  have hl : ws.length = vs.length := hws.length
  obtain ⟨s1, a1⟩ := alloc_ok (gv' := []) (t := t) (vs := vs) (Fa := Lent (List.range ws.length) vs)
    (o := { own := 1, opened := true, masked := List.range ws.length, tag := some t, slots := slotsOf 0 ws })
    (nums := nums) h ha (Lent.masked _ _) (fun b => by rw [hl, Lent.range]; simp) rfl (fun _ => rfl) (by
      refine ⟨by simp, by simp, by simp, by simp, fun _ => ⟨by simp, a, ⟨1, t, vs, nums⟩, by simp, by simp, rfl, by simp⟩,
        fun _ _ k hk => ?_, fun _ i w hw => ?_⟩
      · simp only [Option.some.injEq] at hk; subst hk; exact ⟨a, ⟨1, t, vs, nums⟩, by simp, by simp, rfl⟩
      · obtain ⟨_, v, h2, h3, h4⟩ := slotsOf_ok hws 0 hw
        refine ⟨a, ⟨1, t, vs, nums⟩, v, by simp, by simp, by simpa using h2, ?_, h4⟩
        rw [St.len_push]
        refine VRel.refnf (H := H0) ?_ h4 _
        exact h3.push fun _ _ h => h)
  exact ⟨_, _, _, s1, a1, by simp, fun s hs => upd_ne _ _ (by omega)⟩

/-- What evaluating anything but a call does, when the checker says yes. -/
theorem eval_ok {sigs find obj ex w} (h : Sat P H F top W [] α e p) (hd : NoDeps p)
    (hq : expr sigs find p obj ex = .ok (q, w)) {r} (hr : Eval P H e ex r) :
    r ≠ .bad ∧ ∀ H' v, r = .ok H' v → (isPtr v = true → obj = true) →
      ∃ F' top' α', Sat P H' F' top' W [] α' e q ∧ Adv W H F H' F' ∧ VRel H' α' q.objs.length w v ∧ Grows α p α' q := by
  have same : ∀ {v}, q = p → VRel H α p.objs.length w v →
      ∃ F' top' α', Sat P H F' top' W [] α' e q ∧ Adv W H F H F' ∧ VRel H α' q.objs.length w v ∧ Grows α p α' q := by
    intro v e1 hv; subst e1; exact ⟨F, top, α, h, .refl .., hv, .refl ..⟩
  cases hr with
  | imm =>
    simp only [expr] at hq; cases hq
    exact ⟨by simp, fun H' v he _ => by cases he; exact same rfl rfl⟩
  | @ctor t ys a nums ha =>
    simp only [expr] at hq
    obtain ⟨ws, h1, hq⟩ := bind_ok hq
    cases hq
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    obtain ⟨F1, top1, α1, s1, a1, h2, g1⟩ := make_ok (nums := nums) h (args_ok h h1) (t := t) ha
    exact ⟨F1, top1, α1, s1, a1, by simp [VRel, h2], by simp, g1⟩
  | @reuseNew x t ys n a nums hx ha =>
    simp only [expr] at hq
    obtain ⟨ws, h1, hq⟩ := bind_ok hq
    obtain ⟨w0, h2, hq⟩ := bind_ok hq
    have hw0 := var_ok h h2
    rw [hx] at hw0
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    obtain ⟨F1, top1, α1, s1, a1, h3, g1⟩ := make_ok (nums := nums) h (args_ok h h1) (t := t) ha
    split at hq
    · split at hq
      · cases hq; exact ⟨F1, top1, α1, s1, a1, by simp [VRel, h3], by simp, g1⟩
      · split at hq
        · cases hq
        · rename_i hop
          obtain ⟨b, _, hb, _⟩ := h.opened_one (by simpa using hop)
          rw [← hw0.2] at hb; cases hb
    · cases hq; exact ⟨F1, top1, α1, s1, a1, by simp [VRel, h3], by simp, g1⟩
  | @reuse x t ys a c hx hc h0 hz =>
    simp only [expr] at hq
    obtain ⟨ws, h1, hq⟩ := bind_ok hq
    obtain ⟨w0, h2, hq⟩ := bind_ok hq
    have hw0 := var_ok h h2
    rw [hx] at hw0
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    split at hq
    · rename_i s
      split at hq
      · rename_i hi
        obtain ⟨n, hn, _⟩ := (h.objs s hw0.1).imm hi
        rw [← hw0.2] at hn; cases hn
      · split at hq
        · cases hq
        · rename_i hop
          have hop : (p.get s).opened = true := by simpa using hop
          split at hq
          · cases hq
          · cases hq
            obtain ⟨s1, d1, f1, l1, o1⟩ := quiet_ok h
            obtain ⟨F1, s2, a2⟩ := free_ok s1 d1 f1 (s := s) (a := a) (by rw [o1]; exact hop) hw0.2.symm
            obtain ⟨F2, top2, α2, s3, a3, h3, g3⟩ := make_ok s2 (ws := ws) (vs := ys.map e.arg) (H0 := H) (t := t)
              (a := a) (by rw [St.len_setObj, l1]; exact args_ok h h1) (by simp)
            have e1 : (H.set a none).set a (some ⟨1, t, ys.map e.arg, c.nums⟩) =
                H.set a (some ⟨1, t, ys.map e.arg, c.nums⟩) := by
              funext b; by_cases e : b = a <;> simp [Heap.set, e]
            rw [e1] at s3 a3
            refine ⟨F2, top2, α2, s3, h.trans' a2 a3, ?_⟩
            simp only [St.len_setObj, l1] at h3
            exact ⟨by simp [VRel, h3, l1], by simp [l1], fun s hs => g3 s (by simp [l1]; exact hs)⟩
    · rename_i hn
      exfalso
      cases w0 with
      | imm k => cases k <;> simp [VRel, isPtr] at hw0
      | flag s => simp [VRel] at hw0
      | gone => simp only [St.var] at h2; split at h2 <;> simp_all
      | ref s => exact hn s rfl
  | @reuseBad x t ys a hx hc =>
    exfalso
    simp only [expr] at hq
    obtain ⟨ws, h1, hq⟩ := bind_ok hq
    obtain ⟨w0, h2, hq⟩ := bind_ok hq
    have hw0 := var_ok h h2
    rw [hx] at hw0
    split at hq
    · rename_i s
      have hs : α s = .ptr a := hw0.2.symm
      split at hq
      · rename_i hi
        obtain ⟨n, hn, _⟩ := (h.objs s hw0.1).imm hi
        rw [hs] at hn; cases hn
      · split at hq
        · cases hq
        · rename_i hop
          split at hq
          · cases hq
          · rename_i ht
            obtain ⟨b, c, hb, hc', h3, _, hown, _⟩ := h.opened_one (by simpa using hop)
            rw [hs] at hb; cases hb
            cases hk : (p.get s).tag with
            | none => rw [hk] at ht; simp at ht
            | some k =>
              rw [hk] at ht
              obtain ⟨b, d, hb, hd, h4⟩ := (h.objs s hw0.1).tag (.base (by simp [Obj.base, hown]))
                (not_immediate h hw0.1 hs) k hk
              rw [hs] at hb; cases hb; rw [hc'] at hd; cases hd
              exact hc c hc' h3 (by rw [h4]; simpa using ht)
    · rename_i hn
      cases w0 with
      | imm k => cases k <;> simp [VRel, isPtr] at hw0
      | flag s => simp [VRel] at hw0
      | gone => simp only [St.var] at h2; split at h2 <;> simp_all
      | ref s => exact hn s rfl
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
              refine ⟨F, top, α, know_ok h hs fun _ j w hw => ?_, .refl .., hnp, .len (by simp)⟩
              simp only [lookup] at hw
              split at hw
              · rename_i e; cases hw; subst e; exact ⟨a, c, v, hs'.symm, hc, hv, hnp, by simp⟩
              · exact okS.slot hal j w hw
            · split at hq
              · rename_i hp
                cases hq
                exact ⟨F, top, _, field_ok h hd hal hs'.symm hc hv (.inl ⟨hp, rfl⟩), .refl .., by simp [VRel, St.push], .push' rfl (St.len_setObj ..)⟩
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
                    exact ⟨F1, top, _, s3, a1, by simp [VRel], .push' rfl (St.len_setObj ..)⟩
                · rename_i hop
                  have hop : (p.get s).opened = false := by simpa using hop
                  split at hq
                  · rename_i ho
                    cases hq
                    exact ⟨F, top, _, field_ok h hd hal hs'.symm hc hv (.inr (.inl ⟨hop, ho, rfl⟩)), .refl ..,
                      by simp [VRel, St.push], .push' rfl (St.len_setObj ..)⟩
                  · cases hq
                    exact ⟨F, top, _, field_ok h hd hal hs'.symm hc hv (.inr (.inr ⟨hop, rfl⟩)), .refl ..,
                      by simp [VRel, St.push], .push' rfl (St.len_setObj ..)⟩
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
  | @elem x i a c n v hx hc _ hv =>
    have hv := List.mem_of_getElem? hv
    refine ⟨by simp, fun H' v' he hobj => ?_⟩
    cases he
    simp only [expr] at hq
    obtain ⟨w0, h1, hq⟩ := bind_ok hq
    have hw0 := var_ok h h1
    rw [hx] at hw0
    split at hq
    · rename_i s
      obtain ⟨p1, h2, hq⟩ := bind_ok hq
      obtain ⟨F1, s1, a1, m1, ho⟩ := (close_ok (fuel p)).1 h h2
      obtain ⟨s2, m2⟩ := tidy_ok s1
      have hno : ((tidy p1).get s).opened = false := by rw [tidy_get]; exact ho
      have hd2 := tidy_nodeps p1
      generalize tidy p1 = p2 at *
      split at hq
      · cases hq
      · rename_i hal
        have hal : Alive p2 s := alive_sound (by simpa using hal)
        split at hq
        · rename_i hob
          cases hq
          have hnp : isPtr v = false := by
            cases h3 : isPtr v with
            | false => rfl
            | true => simp [hobj h3] at hob
          exact ⟨F1, top, α, s2, a1, hnp, .len (m2.len.trans m1.len)⟩
        · split at hq
          · rename_i hp
            cases hq
            exact ⟨F1, top, _, elem_ok s2 hd2 hal hw0.2.symm hc hv (.inl ⟨hp, rfl⟩), a1, by simp [VRel], .push (m2.len.trans m1.len)⟩
          · split at hq
            · rename_i hou
              cases hq
              exact ⟨F1, top, _, elem_ok s2 hd2 hal hw0.2.symm hc hv (.inr (.inl ⟨hno, hou, rfl⟩)), a1, by simp [VRel], .push (m2.len.trans m1.len)⟩
            · cases hq
              exact ⟨F1, top, _, elem_ok s2 hd2 hal hw0.2.symm hc hv (.inr (.inr ⟨hno, rfl⟩)), a1, by simp [VRel], .push (m2.len.trans m1.len)⟩
    · cases hq
  | @elemDead x i a hx hc =>
    exfalso
    simp only [expr] at hq
    obtain ⟨w0, h1, hq⟩ := bind_ok hq
    have hw0 := var_ok h h1
    rw [hx] at hw0
    split at hq
    · rename_i s
      obtain ⟨p1, h2, hq⟩ := bind_ok hq
      obtain ⟨F1, s1, a1, m1, ho⟩ := (close_ok (fuel p)).1 h h2
      split at hq
      · cases hq
      · rename_i hal
        obtain ⟨c, hc'⟩ := (tidy_ok s1).1.live (alive_sound (by simpa using hal)) hw0.2.symm
        rw [hc] at hc'; cases hc'
    · cases hq
  | elemNone => exact ⟨by simp, fun _ _ he => by cases he⟩
  | elemBig => exact ⟨by simp, fun _ _ he => by cases he⟩
  | elemImm => exact ⟨by simp, fun _ _ he => by cases he⟩
  | scalar hx hc =>
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    simp only [expr] at hq
    obtain ⟨w0, _, hq⟩ := bind_ok hq
    split at hq
    · cases hq; exact same rfl rfl
    · cases hq
  | scalarNone => exact ⟨by simp, fun _ _ he => by cases he⟩
  | scalarImm hx =>
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    simp only [expr] at hq
    obtain ⟨w0, _, hq⟩ := bind_ok hq
    split at hq
    · cases hq; exact same rfl rfl
    · cases hq
  | @scalarDead _ x a hx hc =>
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
      refine ⟨F, top, _, push_zero h (v := P.const f) rfl (fun a ha e => ?_) ?_, .refl .., by simp [VRel], .push rfl⟩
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
    obtain ⟨s3, a3⟩ := alloc_ok (gv' := []) (nums := P.lit f) (t := (245, 0)) (vs := ys.map e.arg) (Fa := ys.map e.arg)
      (o := { own := 1 }) s2 ha (.refl _) (fun b => by simp) rfl (fun h => absurd rfl h)
      (.own _ rfl rfl rfl rfl rfl rfl rfl)
    have hl : p1.objs.length = p.objs.length := by rw [m1.len, o0]
    exact ⟨_, _, _, s3, h.trans' a1 a3, by simp [VRel, hl, m2.len], .push' (m2.len.trans hl) (m2.len.trans hl)⟩
  | @leaf _ a t ha =>
    simp only [expr] at hq
    cases hq
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    obtain ⟨s3, a3⟩ := alloc_ok (gv' := []) (t := t) (vs := []) (Fa := []) (o := { own := 1 }) h ha (.refl _)
      (fun b => by simp) rfl (fun h => absurd rfl h) (.own _ rfl rfl rfl rfl rfl rfl rfl)
    exact ⟨_, _, _, s3, a3, by simp [VRel], .push rfl⟩
  | num =>
    simp only [expr] at hq; cases hq
    exact ⟨by simp, fun H' v he _ => by cases he; exact same rfl rfl⟩
  | @papOnce f =>
    simp only [expr, args] at hq
    obtain ⟨ws, h1, hq⟩ := bind_ok hq
    cases h1
    obtain ⟨p1, h2, hq⟩ := bind_ok hq
    simp only [consumeAll] at h2
    cases h2; cases hq
    obtain ⟨s0, _, o0⟩ := noFlags_ok h
    obtain ⟨s2, m2⟩ := tidy_ok s0
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    exact ⟨F, top, _, push_const s2 (s2.const ("closure " ++ f)), .refl .., by simp [VRel], .push (by simp [m2.len, o0])⟩
  | @leafOnce s =>
    simp only [expr] at hq
    cases hq
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    exact ⟨F, top, _, push_const h (h.const ("literal " ++ s)), .refl .., by simp [VRel], .push rfl⟩
  | @boxed x n a hx ha =>
    simp only [expr] at hq
    cases hq
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    obtain ⟨s3, a3⟩ := alloc_ok (gv' := []) (t := (0, 0)) (vs := []) (Fa := []) (o := { own := 1 }) h ha (.refl _)
      (fun b => by simp) rfl (fun h => absurd rfl h) (.own _ rfl rfl rfl rfl rfl rfl rfl)
    exact ⟨_, _, _, s3, a3, by simp [VRel], .push rfl⟩
  | boxedPtr => exact ⟨by simp, fun _ _ he => by cases he⟩
  | small =>
    simp only [expr] at hq; cases hq
    exact ⟨by simp, fun H' v he _ => by cases he; exact same rfl rfl⟩
  | smallPtr => exact ⟨by simp, fun _ _ he => by cases he⟩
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
