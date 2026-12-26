import Own.SameRest

/-! # Bringing a state to the form of the loop's -/

namespace Own

section
variable {P : Prog} {Hv H' : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e e' : Env} {s : Two}

/-- `s` tells of the two runs, all counts of the old code's made. -/
structure Fit (P : Prog) (s : Two) (Hv H' : Heap) (e e' : Env) (F : Nat → List V) (top : Nat) (W : Outside) (α : Nat → V) : Prop where
  sat : Sat P Hv F top W [] α e s.p
  names : Names α e e' s.p s.names
  waits : Waits α s.wait Hv H'
  low : ∀ r i, (r, i) ∈ s.wait → r < s.p.objs.length

theorem Fit.step (h : Fit P s Hv H' e e' F top W α) {q : St} {F1 α1} (h1 : Sat P Hv F1 top W [] α1 e q) (hg : Grows α s.p α1 q) :
    Fit P { s with p := q } Hv H' e e' F1 top W α1 :=
  ⟨h1, h.names.grows hg, h.waits.mono fun r i a hm ha => ⟨r, hm, by rw [hg.2 r (h.low r i hm)]; exact ha⟩,
    fun r i hm => Nat.lt_of_lt_of_le (h.low r i hm) hg.1⟩

/-- A second name of the checker's for what object `a` is. -/
theorem Fit.also (h : Fit P s Hv H' e e' F top W α) {a b} (hb : b < s.p.objs.length) (hab : α b = α a) :
    Fit P { s with names := (s.names.filterMap fun (k, u) => if s.isRef a k then some (Key.obj b, u) else none) ++ s.names }
      Hv H' e e' F top W α := by
  refine ⟨h.sat, ?_, h.waits, h.low⟩
  intro k u hm
  rcases List.mem_append.1 hm with hm | hm
  · simp only [List.mem_filterMap, Prod.exists] at hm
    obtain ⟨k', u', hm, h1⟩ := hm
    split at h1
    · rename_i hk
      cases h1
      exact ⟨by rw [isRef_ok h.sat h.names hm hk]; exact hab.symm, fun r h3 => by cases h3; exact hb⟩
    · cases h1
  · exact h.names k u hm

/-- One more object with what is known of another. -/
theorem copy_ok {H : Heap} {rest : Nat → Nat} {p q : St} {α' : Nat → V} {a b : Nat} {o o' : Obj} (ok : ObjOk H F rest α p a o)
    (hal : Alive q b → Alive p a) (hal' : ∀ l, l < p.objs.length → Alive q l → Alive p l)
    (hb : α' b = α a) (hα : ∀ t, t < p.objs.length → α' t = α t) (hlen : p.objs.length ≤ q.objs.length)
    (h1 : o'.immediate = o.immediate) (h2 : o'.persistent = o.persistent) (h3 : o'.lenders = o.lenders) (h4 : o'.tag = o.tag)
    (h5 : o'.slots = o.slots)
    (h6 : o'.opened = true → 0 < o'.own ∧ ∀ c, α a = .ptr c → ∃ d, H c = some d ∧ d.count = 1 ∧ F c = Lent o'.masked d.fields)
    (h7 : o'.outer = true → ∀ c, α a = .ptr c → Prot H F rest c) (h8 : o'.asked = o.asked ∧ o'.boxed = o.boxed := by exact ⟨rfl, rfl⟩)
    (h9 : o'.once = true → 0 < o'.own ∧ ∀ c, α a = .ptr c → ∃ d, H c = some d ∧ d.count = 1 := by exact fun h => (by cases h)) :
    ObjOk H F rest α' q b o' := by
  refine ⟨by rw [h1, h4, hb]; exact ok.imm, by rw [h2, hb]; exact ok.pers, by rw [hb]; exact h7, ?_, by rw [hb]; exact h6, ?_, ?_,
    by rw [h8.1, hb]; exact ok.asked, by rw [h8.2, hb]; exact fun h => ok.boxed (hal h), by rw [hb]; exact h9⟩
  · rw [h3, hb]; intro l hl
    obtain ⟨h8, h9⟩ := ok.lend l hl
    exact ⟨by omega, fun h10 c hc => by simp only [Kept, hα l h8]; exact h9 (hal' l h8 h10) c hc⟩
  · rw [h1, h4, hb]; exact fun h => ok.tag (hal h)
  · rw [h5, hb]; intro h i w hw
    obtain ⟨c, d, v, h8, h9, h10, h11, h12⟩ := ok.slot (hal h) i w hw
    refine ⟨c, d, v, h8, h9, h10, ?_, h12⟩
    cases w with
    | flag t => exact absurd rfl (h12 t)
    | imm k => cases k <;> exact h11
    | ref t => exact ⟨by have := h11.1; omega, by rw [hα t h11.1]; exact h11.2⟩
    | gone => trivial

theorem lenders_lt (h : Sat P Hv F top W gv α e p) : ∀ s, s < p.objs.length → ∀ l, l ∈ (p.get s).lenders → l < p.objs.length :=
  fun s hs l hl => ((h.objs s hs).lend l hl).1

/-- A number gets a name. -/
theorem fit_num (h : Fit P s Hv H' e e' F top W α) (k) :
    Fit P { s with p := s.p.push { own := 1, outer := true, immediate := true, tag := some (k, 0) } } Hv H' e e' F top W
      (upd α s.p.objs.length (.imm k)) := by
  have hs := h.sat
  refine h.step (push_ok (gv' := []) hs (v := .imm k) (o := { own := 1, outer := true, immediate := true, tag := some (k, 0) })
    (hs.inv.congr fun a => by simp) (fun _ _ h => h)
    (fun _ _ => rfl) (fun a c h1 h2 => by rw [h1] at h2; cases h2) (fun a ha => ?_) (by simp) ?_).1 (.push' rfl rfl)
  · obtain ⟨h1, _⟩ := hs.priv a ha; exact ⟨by simp, by simp, h1⟩
  · refine ⟨fun _ => ⟨k, by simp, fun t ht => by cases ht; rfl⟩, by simp, fun _ a ha => by simp at ha, by simp, by simp, by simp,
      fun _ i w hw => by simp [lookup] at hw, by simp, by simp, by simp⟩

/-- An object nobody counts gets another name. -/
theorem fit_uncounted (h : Fit P s Hv H' e e' F top W α) {a} (ha : a < s.p.objs.length) (hu : uncounted s.p a = true) :
    Fit P { s with p := s.p.push { s.p.get a with own := 1, outer := true } } Hv H' e e' F top W (upd α s.p.objs.length (α a)) := by
  have hs := h.sat
  have ok := hs.objs a ha
  simp only [uncounted, Bool.or_eq_true] at hu
  have hp : ∀ c, α a = .ptr c → ∃ d, Hv c = some d ∧ d.count = 0 := fun c hc => by
    rcases hu with hu | hu
    · obtain ⟨n, h1, _⟩ := ok.imm hu; rw [hc] at h1; cases h1
    · exact ok.pers hu c hc
  -- (opened, it is no object)
  have hop : (s.p.get a).opened = true → 0 < 1 ∧ ∀ c, α a = .ptr c →
      ∃ d, Hv c = some d ∧ d.count = 1 ∧ F c = Lent (s.p.get a).masked d.fields := fun h1 => by
    refine ⟨Nat.one_pos, fun c hc => ?_⟩
    obtain ⟨d, h3, h4, _⟩ := (ok.opened h1).2 c hc
    obtain ⟨d', h5, h6⟩ := hp c hc
    rw [h3] at h5; cases h5; omega
  have hal : Alive s.p a := .base (by simp only [Obj.base, Bool.or_eq_true]; rcases hu with hu | hu <;> simp [hu])
  refine h.step (push_ok (gv' := []) hs (v := α a) (o := { s.p.get a with own := 1, outer := true })
    (hs.inv.addPers (fun b => by simp only; omega) fun b => ?_) (fun _ _ h => h)
    (fun _ _ => rfl) (fun a c h1 h2 => by rw [h1] at h2; cases h2) (fun b hb => ?_)
    (fun b d hp hb hne => hs.nameless hp hb hne a ha) ?_).1 (.push' rfl rfl)
  · by_cases e1 : α a = .ptr b
    · exact .inl (hp b e1)
    · right; simp [e1]
  · obtain ⟨h1, _, _, _, h5⟩ := hs.priv b hb; exact ⟨by simp, h5 a ha, h1⟩
  · refine copy_ok ok (fun _ => hal) (fun l hl h1 => h1.push (lenders_lt hs) hl) (by simp) (fun t ht => upd_ne _ _ (by omega))
      (by simp) rfl rfl rfl rfl rfl hop (fun _ c hc => ⟨c, .inr (hp c hc), .refl c⟩) (h9 := fun h1 => ⟨Nat.one_pos, (ok.once h1).2⟩)

/-- The function's reference to an object, or none, goes under another name. -/
theorem fit_split (h : Fit P s Hv H' e e' F top W α) {a} (ha : a < s.p.objs.length) (hu : uncounted s.p a = false)
    (hno : (s.p.get a).opened = false) (hun : (s.p.get a).untouched = true → (s.p.get a).own = 0) :
    Fit P { s with p := ((s.p.setObj a { s.p.get a with own := (s.p.get a).own - min 1 (s.p.get a).own, once := false }).push
      { s.p.get a with own := min 1 (s.p.get a).own }) } Hv H' e e' F top W (upd α s.p.objs.length (α a)) := by
  have hs := h.sat
  have ok := hs.objs a ha
  have hal2 : ∀ {m n : Nat}, m ≤ (s.p.get a).own → n ≤ (s.p.get a).own → ∀ {t},
      Alive ((s.p.setObj a { s.p.get a with own := m, once := false }).push { s.p.get a with own := n }) t →
      (t < s.p.objs.length → Alive s.p t) ∧ (t = s.p.objs.length → Alive s.p a) := by
    intro m n hm hn t ht
    have hle : ∀ k, k ≤ (s.p.get a).own → ({ s.p.get a with own := k } : Obj).base = true → Alive s.p a := fun k hk hb => by
      refine .base ?_
      simp only [Obj.base, Bool.or_eq_true, decide_eq_true_eq] at hb ⊢
      rcases hb with ((hb | hb) | hb) | hb
      · exact .inl (.inl (.inl (by omega)))
      · exact .inl (.inl (.inr hb))
      · exact .inl (.inr hb)
      · exact .inr hb
    have len : (s.p.setObj a { s.p.get a with own := m, once := false }).objs.length = s.p.objs.length := by simp
    induction ht with
    | @base t hb =>
      rw [St.get_push, len] at hb
      refine ⟨fun hl => ?_, fun e1 => ?_⟩
      · rw [ite_eq_right (by omega)] at hb
        by_cases e2 : t = a
        · subst e2; rw [St.get_setObj_same _ hl] at hb; exact hle m hm hb
        · rw [St.get_setObj_ne _ e2] at hb; exact .base hb
      · rw [ite_eq_left e1] at hb; exact hle n hn hb
    | @lent t l hl _ ih =>
      rw [St.get_push, len] at hl
      refine ⟨fun h1 => ?_, fun e1 => ?_⟩
      · rw [ite_eq_right (by omega)] at hl
        have hl' : l ∈ (s.p.get t).lenders := by
          by_cases e2 : t = a
          · subst e2; rw [St.get_setObj_same _ h1] at hl; exact hl
          · rw [St.get_setObj_ne _ e2] at hl; exact hl
        exact .lent hl' (ih.1 (lenders_lt hs t h1 l hl'))
      · rw [ite_eq_left e1] at hl
        exact .lent hl (ih.1 (lenders_lt hs a ha l hl))
  have copy : ∀ {m n : Nat}, m ≤ (s.p.get a).own → n ≤ (s.p.get a).own → n = min 1 (s.p.get a).own →
      ObjOk Hv F W.rest (upd α s.p.objs.length (α a)) ((s.p.setObj a { s.p.get a with own := m, once := false }).push { s.p.get a with own := n })
        s.p.objs.length { s.p.get a with own := n } := fun hm hn he =>
    copy_ok ok (fun h1 => (hal2 hm hn h1).2 rfl) (fun l hl h1 => (hal2 hm hn h1).1 hl) (by simp) (fun t ht => upd_ne _ _ (by omega))
      (by simp) rfl rfl rfl rfl rfl (fun h1 => by simp [hno] at h1) (fun h1 => ok.outer h1)
      (h9 := fun h1 => ⟨by have := (ok.once h1).1; simp only; omega, (ok.once h1).2⟩)
  simp only [uncounted, Bool.or_eq_false_iff] at hu
  by_cases h0 : (s.p.get a).own = 0
  · -- borrowed
    have e1 : s.p.setObj a { s.p.get a with own := (s.p.get a).own - min 1 (s.p.get a).own, once := false } = s.p := by
      rw [h0]
      have : ({ s.p.get a with own := 0 - min 1 0, once := false } : Obj) = s.p.get a := by
        have h1 : (s.p.get a).once = false := by
          cases h1 : (s.p.get a).once with
          | false => rfl
          | true => have := (ok.once h1).1; omega
        rw [show 0 - min 1 0 = 0 from rfl, ← h0, ← h1]
      rw [this]; show ({ s.p with objs := s.p.objs.set a ((s.p.objs[a]?).getD {}) } : St) = s.p
      have : s.p.objs.set a ((s.p.objs[a]?).getD {}) = s.p.objs := by
        apply List.ext_getElem?; intro i
        by_cases e2 : i = a
        · subst e2; rw [List.getElem?_set_self ha]; simp [ha]
        · rw [List.getElem?_set_ne (Ne.symm e2)]
      simp only [this]
    have e2 : min 1 (s.p.get a).own = 0 := by rw [h0]; rfl
    have hc := copy (m := (s.p.get a).own - min 1 (s.p.get a).own) (n := min 1 (s.p.get a).own) (by omega) (by omega) rfl
    rw [e1] at hc ⊢
    exact h.step (push_zero hs e2 (fun b hb => (hs.priv b hb).2.2.2.2 a ha)
      (fun b d hp hb hne => hs.nameless hp hb hne a ha) hc) (.push' rfl rfl)
  · have e2 : min 1 (s.p.get a).own = 1 := by omega
    rw [e2]
    have hun : (s.p.get a).untouched = false := by
      cases h1 : (s.p.get a).untouched with
      | false => rfl
      | true => exact absurd (hun h1) h0
    have hnp : ∀ b, W.priv b → α a ≠ .ptr b := fun b hb e => by
      have := (hs.priv b hb).2.2.2.2 a ha e; rw [hun] at this; cases this
    have s1 : Sat P Hv F top W [α a] α e (s.p.setObj a { s.p.get a with own := (s.p.get a).own - 1, once := false }) := by
      have hl : ∀ {t}, Alive (s.p.setObj a { s.p.get a with own := (s.p.get a).own - 1, once := false }) t → Alive s.p t := fun {t} h1 => by
        refine alive_setObj (o := { s.p.get a with own := (s.p.get a).own - 1, once := false }) (fun hb => ?_) (fun l h1 h2 => .lent h1 h2) h1
        refine .base ?_
        simp only [Obj.base, Bool.or_eq_true, decide_eq_true_eq] at hb ⊢
        rcases hb with ((hb | hb) | hb) | hb
        · exact .inl (.inl (.inl (by omega)))
        · exact .inl (.inl (.inr hb))
        · exact .inl (.inr hb)
        · exact .inr hb
      refine ⟨hs.inv.congr fun b => ?_, ?_, by simpa using hs.env, ?_, hs.const, ?_⟩
      · have := held_setObj (p := s.p) (α := α) (o := { s.p.get a with own := (s.p.get a).own - 1, once := false }) (a := b) ha
        simp only [cnt]
        by_cases e3 : α a = .ptr b
        · simp only [e3, ite_true] at this ⊢; omega
        · simp only [e3, ite_false] at this ⊢; omega
      · intro b d hb hne
        refine (hs.full b d hb hne).imp (fun h1 => by simpa using h1) fun ⟨t, h3, h4⟩ => ⟨t, ?_, h4⟩
        rw [St.get_setObj_ne _ (fun e3 => by subst e3; rw [hno] at h3; cases h3)]; exact h3
      · intro t ht
        simp only [St.len_setObj] at ht
        have okt := hs.objs t ht
        have hlend : ∀ l, l ∈ (s.p.get t).lenders → l < (s.p.setObj a { s.p.get a with own := (s.p.get a).own - 1, once := false }).objs.length ∧
            (Alive (s.p.setObj a { s.p.get a with own := (s.p.get a).own - 1, once := false }) l → ∀ a, α t = .ptr a → Kept Hv F W.rest α l a) :=
          fun l h3 => by obtain ⟨h4, h5⟩ := okt.lend l h3; exact ⟨by simpa using h4, fun h6 => h5 (hl h6)⟩
        by_cases e3 : t = a
        · subst e3; rw [St.get_setObj_same _ ht]
          exact okt.ghost rfl rfl rfl rfl rfl hl (by simp) (fun _ h => h) hlend fun h3 => by rw [show ({ s.p.get t with own := (s.p.get t).own - 1, once := false } : Obj).opened = _ from rfl, hno] at h3; cases h3
        · rw [St.get_setObj_ne _ e3]
          exact okt.ghost rfl rfl rfl rfl rfl hl (by simp) (fun _ h => h) hlend okt.opened
      · intro b hb
        obtain ⟨h3, h4, h5, h6, h7⟩ := hs.priv b hb
        refine ⟨h3, h4, h5, ?_, fun t ht e => (s.p.untouched_setObj (by rfl) t).trans (h7 t (by simpa using ht) e)⟩
        simp only [List.mem_singleton]; exact fun e3 => hnp b hb e3.symm
    refine h.step ?_ (.push' rfl (q := s.p.setObj a { s.p.get a with own := (s.p.get a).own - 1, once := false }) (by simp))
    have := (push_ok (gv' := []) s1 (v := α a) (o := { s.p.get a with own := 1 }) (s1.inv.congr fun b => ?_) (fun _ _ h => h)
      (fun _ _ => rfl) (fun a c h1 h2 => by rw [h1] at h2; cases h2) (fun b hb => ?_) (fun b _ hb _ _ => hnp b hb) ?_).1
    · simpa using this
    · simp only [cnt]; omega
    · exact ⟨by simp, fun e => absurd e (hnp b hb), (s1.priv b hb).1⟩
    · have := copy (m := (s.p.get a).own - 1) (n := 1) (by omega) (by omega) (by omega)
      simpa using this

/-- The lent fields named in another order. -/
theorem remask_ok (h : Sat P Hv F top W gv α e p) {a m} (hm : ∀ i, i ∈ m ↔ i ∈ (p.get a).masked) :
    Sat P Hv F top W gv α e (p.setObj a { p.get a with masked := m }) := by
  have hL : ∀ fs, Lent m fs = Lent (p.get a).masked fs := fun fs => by
    apply List.ext_getElem?; intro i; rw [Lent.get, Lent.get]; simp only [hm i]
  have hl : ∀ {t}, Alive (p.setObj a { p.get a with masked := m }) t → Alive p t := fun {t} h1 =>
    alive_setObj (o := { p.get a with masked := m }) (fun hb => .base (by simpa [Obj.base] using hb)) (fun l h1 h2 => .lent h1 h2) h1
  refine ⟨h.inv.congr fun b => by rw [held_setObj_own (by rfl)], ?_, by simpa using h.env, ?_, h.const, fun b hb => ?_⟩
  rotate_right
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.priv b hb
    exact ⟨h1, h2, h3, h4, fun t ht e => (p.untouched_setObj (by rfl) t).trans (h5 t (by simpa using ht) e)⟩
  · intro b d hb hne
    refine (h.full b d hb hne).imp (fun h1 => by simpa using h1) fun ⟨t, h3, h4⟩ => ⟨t, ?_, h4⟩
    rw [St.get_setObj]; split
    · rename_i h5; rw [h5.1] at h3; exact h3
    · exact h3
  · intro t ht
    simp only [St.len_setObj] at ht
    have okt := h.objs t ht
    have hlend : ∀ l, l ∈ (p.get t).lenders → l < (p.setObj a { p.get a with masked := m }).objs.length ∧
        (Alive (p.setObj a { p.get a with masked := m }) l → ∀ a, α t = .ptr a → Kept Hv F W.rest α l a) :=
      fun l h3 => by obtain ⟨h4, h5⟩ := okt.lend l h3; exact ⟨by simpa using h4, fun h6 => h5 (hl h6)⟩
    by_cases e3 : t = a
    · subst e3; rw [St.get_setObj_same _ ht]
      refine okt.ghost rfl rfl rfl rfl rfl hl (by simp) (fun _ h => h) hlend fun h3 => ?_
      obtain ⟨h4, h5⟩ := okt.opened h3
      refine ⟨h4, fun c hc => ?_⟩
      obtain ⟨d, h6, h7, h8⟩ := h5 c hc
      exact ⟨d, h6, h7, by rw [h8]; exact (hL _).symm⟩
    · rw [St.get_setObj_ne _ e3]
      exact okt.ghost rfl rfl rfl rfl rfl hl (by simp) (fun _ h => h) hlend okt.opened

theorem VRel.grows {H : Heap} {α α' : Nat → V} {p q : St} {w v} (h : VRel H α p.objs.length w v) (hg : Grows α p α' q) : VRel H α' q.objs.length w v := by
  have hl := hg.1
  cases w with
  | imm k => cases k <;> exact h
  | ref t => exact ⟨by have := h.1; omega, by rw [hg.2 t h.1]; exact h.2⟩
  | flag t => exact ⟨by have := h.1; omega, by rw [hg.2 t h.1]; exact h.2⟩
  | gone => trivial

theorem VRels.grows {H : Heap} {α α' : Nat → V} {p q : St} {ws vs} (h : VRels H α p.objs.length ws vs) (hg : Grows α p α' q) : VRels H α' q.objs.length ws vs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.grows hg) ih

theorem closeV_ok (h : Sat P Hv F top W gv α e p) {w q} (hq : closeV p w = .ok q) :
    ∃ F', Sat P Hv F' top W gv α e q ∧ Same p q := by
  unfold closeV at hq
  split at hq
  · obtain ⟨F1, h1, _, h2, _⟩ := (close_ok _).1 h hq; exact ⟨F1, h1, h2⟩
  · cases hq; exact ⟨F, h, .refl _⟩

/-- What `fitV` and `fitF` do: the state still tells of the runs, and what a value is called, it is. -/
theorem fit_ok (q : St) (n) :
    (∀ {s : Two} {w t s1 w1 F α v}, Fit P s Hv H' e e' F top W α → VRel Hv α s.p.objs.length w v → fitV q n s w t = .ok (s1, w1) →
      ∃ F1 α1, Fit P s1 Hv H' e e' F1 top W α1 ∧ VRel Hv α1 s1.p.objs.length w1 v ∧ Grows α s.p α1 s1.p ∧ s1.wait = s.wait ∧
        ((∀ t, w ≠ .flag t) → ∀ t, w1 ≠ .flag t)) ∧
    (∀ {s : Two} {o' a is s1 F α}, Fit P s Hv H' e e' F top W α → fitF q n o' s a is = .ok s1 →
      ∃ F1 α1, Fit P s1 Hv H' e e' F1 top W α1 ∧ Grows α s.p α1 s1.p ∧ s1.wait = s.wait) := by
  induction n with
  | zero =>
    refine ⟨fun {s w t s1 w1 F α v} h hv hq => ?_, fun _ hq => by simp [fitF] at hq⟩
    cases t <;> simp [fitV] at hq
  | succ n ih =>
    refine ⟨fun {s w t s1 w1 F α v} h hv hq => ?_, fun {s o' a is s1 F α} h hq => ?_⟩
    · have same : Except.ok (s, w) = (Except.ok (s1, w1) : R _) → ∃ F1 α1, Fit P s1 Hv H' e e' F1 top W α1 ∧ VRel Hv α1 s1.p.objs.length w1 v ∧
          Grows α s.p α1 s1.p ∧ s1.wait = s.wait ∧ ((∀ t, w ≠ .flag t) → ∀ t, w1 ≠ .flag t) := fun h1 => by
        cases h1; exact ⟨F, α, h, hv, .refl .., rfl, fun h => h⟩
      cases t with
      | imm _ => simp only [fitV] at hq; exact same hq
      | flag _ => simp only [fitV] at hq; exact same hq
      | gone => simp only [fitV] at hq; exact same hq
      | ref t =>
        cases w with
        | flag _ => simp only [fitV] at hq; exact same hq
        | gone => simp only [fitV] at hq; exact same hq
        | imm k =>
          cases k with
          | none => simp only [fitV] at hq; exact same hq
          | some k =>
            simp only [fitV] at hq
            cases hq
            exact ⟨F, _, fit_num h k, ⟨by simp, by simp; exact hv⟩, .push' rfl rfl, rfl, fun _ t => by simp⟩
        | ref a =>
          obtain ⟨ha, hva⟩ := hv
          simp only [fitV] at hq
          split at hq
          · rename_i hu
            cases hq
            exact ⟨F, _, (fit_uncounted h ha hu).also (a := a) (by simp) (by simp [upd_ne _ _ (Nat.ne_of_lt ha)]),
              ⟨by simp, by simp [hva]⟩, .push' rfl rfl, rfl, fun _ t => by simp⟩
          · rename_i hu
            have hu : uncounted s.p a = false := by simpa using hu
            split at hq
            · rename_i hno
              split at hq
              · cases hq
              rename_i hun
              cases hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hun
              exact ⟨F, _, (fit_split h ha hu (by simpa using hno) fun h1 => by have := hun h1; omega).also (a := a) (by simp) (by simp [upd_ne _ _ (Nat.ne_of_lt ha)]),
                ⟨by simp, by simp [hva]⟩, .push' rfl (by simp), rfl, fun _ t => by simp⟩
            · split at hq
              · obtain ⟨q1, h1, hq⟩ := bind_ok hq
                cases hq
                obtain ⟨F1, h2, _, h3, _⟩ := (close_ok _).1 h.sat h1
                exact ⟨F1, α, h.step h2 (.len h3.len), ⟨by simp only [h3.len]; exact ha, hva⟩, .len h3.len, rfl, fun h => h⟩
              · obtain ⟨s2, h1, hq⟩ := bind_ok hq
                obtain ⟨F1, α1, h2, h3, h4⟩ := ih.2 h h1
                split at hq
                · rename_i hm
                  cases hq
                  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hm
                  refine ⟨F1, α1, h2.step (remask_ok h2.sat fun i => ⟨fun h5 => hm.2 i h5, fun h5 => hm.1.2 i h5⟩) (.len (by simp)),
                    ⟨by simp only [St.len_setObj]; exact Nat.lt_of_lt_of_le ha h3.1, by rw [h3.2 a ha]; exact hva⟩,
                    h3.trans (.len (by simp)), h4, fun h => h⟩
                · cases hq
    · cases is with
      | nil => simp only [fitF] at hq; cases hq; exact ⟨F, α, h, .refl .., rfl⟩
      | cons i is =>
        simp only [fitF] at hq
        split at hq
        · cases hq
        · rename_i hop
          have hop : (s.p.get a).opened = true := by simpa using hop
          split at hq
          · rename_i w hw
            split at hq
            · obtain ⟨⟨s2, w2⟩, h1, hq⟩ := bind_ok hq
              have ha := h.sat.opened_lt hop
              obtain ⟨b, d, v, hb, hd, h4, h5, h6⟩ := (h.sat.objs a ha).slot
                (.base (by have := h.sat.opened_own hop; simp [Obj.base, this])) i w hw
              obtain ⟨F1, α1, h7, h8, h9, h10, h11⟩ := ih.1 h h5 h1
              have ha2 : a < s2.p.objs.length := Nat.lt_of_lt_of_le ha h9.1
              have h12 : Fit P { s2 with p := s2.p.setObj a { s2.p.get a with slots := (i, w2) :: (s2.p.get a).slots } } Hv H' e e' F1 top W α1 := by
                refine h7.step (know_ok h7.sat ha2 fun hal j w' hj => ?_) (.len (by simp))
                simp only [lookup] at hj
                split at hj
                · rename_i e1; cases hj; subst e1
                  exact ⟨b, d, v, by rw [h9.2 a ha]; exact hb, hd, h4, h8, h11 h6⟩
                · exact (h7.sat.objs a ha2).slot hal j w' hj
              obtain ⟨F2, α2, h13, h14, h15⟩ := ih.2 h12 hq
              exact ⟨F2, α2, h13, h9.trans (.trans (.len (by simp)) h14), h15.trans h10⟩
            · obtain ⟨q1, h1, hq⟩ := bind_ok hq
              obtain ⟨q2, h2, hq⟩ := bind_ok hq
              obtain ⟨F1, h3, h4⟩ := closeV_ok h.sat h1
              obtain ⟨F2, h5, _, h6, _⟩ := giveBack_ok h3 h2
              have hl : q2.objs.length = s.p.objs.length := by rw [h6.len, h4.len]
              obtain ⟨F3, α3, h7, h8, h9⟩ := ih.2 (h.step h5 (.len hl)) hq
              exact ⟨F3, α3, h7, .trans (.len hl) h8, h9⟩
          · cases hq

theorem fitAll_ok {q : St} : ∀ {ps : List Param} {ws : List Val} {vs : List V} {s : Two} {s1 ws1 F α}, Fit P s Hv H' e e' F top W α →
    VRels Hv α s.p.objs.length ws vs → fitAll q s ps ws = .ok (s1, ws1) → ps.length = ws.length →
    ∃ F1 α1, Fit P s1 Hv H' e e' F1 top W α1 ∧ VRels Hv α1 s1.p.objs.length ws1 vs ∧ Grows α s.p α1 s1.p ∧ s1.wait = s.wait
  | [], [], _, s, s1, ws1, F, α, h, hv, hq, _ => by
    cases hv; simp only [fitAll] at hq; cases hq; exact ⟨F, α, h, .nil, .refl .., rfl⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hl => by simp at hl
  | p :: ps, w :: ws, _, s, s1, ws1, F, α, h, .cons hv hvs, hq, hl => by
    simp only [fitAll] at hq
    obtain ⟨⟨s2, w2⟩, h1, hq⟩ := bind_ok hq
    obtain ⟨⟨s3, ws3⟩, h2, hq⟩ := bind_ok hq
    cases hq
    obtain ⟨F1, α1, h3, h4, h5, h6, _⟩ := (fit_ok q _).1 h hv h1
    obtain ⟨F2, α2, h7, h8, h9, h10⟩ := fitAll_ok h3 (hvs.grows h5) h2 (by simpa using hl)
    exact ⟨F2, α2, h7, .cons (h4.grows h9) h8, h5.trans h9, h10.trans h6⟩

end
end Own
