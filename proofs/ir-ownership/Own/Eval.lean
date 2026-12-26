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
    (ha : H a = none) (u : Bool) (z : Option Nat) :
    ∃ F' top' α', Sat P (H.set a (some ⟨1, t, vs, nums⟩)) F' top' W [] α' e
        (p.push { own := 1, opened := true, masked := List.range ws.length, tag := some t, slots := slotsOf 0 ws, untouched := u, place := z }) ∧
      Adv W H F (H.set a (some ⟨1, t, vs, nums⟩)) F' ∧ α' p.objs.length = .ptr a ∧ ∀ s, s < p.objs.length → α' s = α s := by
  have hl : ws.length = vs.length := hws.length
  obtain ⟨s1, a1⟩ := alloc_ok (gv' := []) (t := t) (vs := vs) (Fa := Lent (List.range ws.length) vs)
    (o := { own := 1, opened := true, masked := List.range ws.length, tag := some t, slots := slotsOf 0 ws, untouched := u, place := z })
    (nums := nums) h ha (Lent.masked _ _) (fun b => by rw [hl, Lent.range]; simp) rfl (fun _ => rfl) (by
      refine ⟨by simp, by simp, by simp, by simp,
        fun _ => ⟨by simp, fun b hb => by simp at hb; subst hb; exact ⟨⟨1, t, vs, nums⟩, by simp, rfl, by simp⟩⟩,
        fun _ _ k hk => ?_, fun _ i w hw => ?_, by simp, by simp, by simp⟩
      · simp only [Option.some.injEq] at hk; subst hk; exact ⟨a, ⟨1, t, vs, nums⟩, by simp, by simp, rfl⟩
      · obtain ⟨_, v, h2, h3, h4⟩ := slotsOf_ok hws 0 hw
        refine ⟨a, ⟨1, t, vs, nums⟩, v, by simp, by simp, by simpa using h2, ?_, h4⟩
        rw [St.len_push]
        refine VRel.refnf (H := H0) ?_ h4 _
        exact h3.push fun _ _ h => h)
  exact ⟨_, _, _, s1, a1, by simp, fun s hs => upd_ne _ _ (by omega)⟩

theorem no_ptr {obj : IsObj} {v} (h : obj = false) (hobj : isPtr v = true → obj = true) : isPtr v = false := by
  cases h1 : isPtr v with
  | false => rfl
  | true => rw [hobj h1] at h; cases h

/-- What the checker says yes to of an array's element read: the array is there, with all its fields; and what stands for an
element it has not is a number or persistent, or an object that may be counted. -/
theorem elem_read (h : Sat P H F top W [] α e p) {sigs find obj d x i a w} (hx : e x = .ptr a)
    (hq : expr sigs find p obj (.elem d x i) = .ok (q, w)) :
    ∃ s p2 F1 wd, p.arg d = .ok wd ∧ Sat P H F1 top W [] α e p2 ∧ Adv W H F H F1 ∧ NoDeps p2 ∧ Alive p2 s ∧ α s = .ptr a ∧
      p2.objs.length = p.objs.length ∧ (p2.get s).opened = false ∧
      (fixed p wd = true → ∀ b, e.arg d = .ptr b → ∃ c, H b = some c ∧ c.count = 0) ∧
      (fixed p wd = false → NoFlags p2 ∧ ∀ b, e.arg d = .ptr b →
        ∃ t, α t = .ptr b ∧ Alive p2 t ∧ (p2.get t).opened = false ∧ (p2.get t).untouched = false ∧ (p2.get t).once = false) ∧
      (obj = false ∧ q = p2 ∧ w = .imm none ∨ ∃ o, q = p2.push o ∧ w = .ref p2.objs.length ∧
        ((p2.get s).persistent = true ∧ (fixed p wd = true ∧ o = { persistent := true } ∨ o = { outer := true }) ∨
          (p2.get s).opened = false ∧ (p2.get s).outer = true ∧ o = { outer := true } ∨
          (p2.get s).opened = false ∧ o = { lenders := [s] })) := by
  simp only [expr] at hq
  obtain ⟨wd, h0, hq⟩ := bind_ok hq
  have hwd := arg_ok h h0
  obtain ⟨w0, h1, hq⟩ := bind_ok hq
  have hw0 := var_ok h h1
  rw [hx] at hw0
  have hdef : fixed p wd = true → ∀ b, e.arg d = .ptr b → ∃ c, H b = some c ∧ c.count = 0 := by
    intro hfix b hb
    rw [hb] at hwd
    cases wd with
    | gone => simp [fixed] at hfix
    | imm k => cases k <;> simp [VRel, isPtr] at hwd
    | flag t => simp [VRel] at hwd
    | ref t =>
      have him := not_immediate h hwd.1 hwd.2.symm
      exact (h.objs t hwd.1).pers (by simpa [fixed, him] using hfix) b hwd.2.symm
  split at hq
  · rename_i s
    split at hq
    · cases hq
    -- nothing the default holds is lent any more, and nobody was told that it is held once
    obtain ⟨p1, h2, hq⟩ := bind_ok hq
    have h3 : ∃ F1, Sat P H F1 top W [] α e p1 ∧ Adv W H F H F1 ∧ p1.objs.length = p.objs.length ∧
        (fixed p wd = false → NoFlags p1) := by
      have close {q0 : St} (s0 : Sat P H F top W [] α e q0) (h2 : closeV q0 wd = .ok p1) :
          ∃ F1, Sat P H F1 top W [] α e p1 ∧ Adv W H F H F1 ∧ Same q0 p1 := by
        unfold closeV at h2; split at h2
        · obtain ⟨F1, s1, a1, m1, _⟩ := (close_ok (fuel q0)).1 s0 h2; exact ⟨F1, s1, a1, m1⟩
        · cases h2; exact ⟨F, s0, .refl .., .refl _⟩
      split at h2
      · rename_i hf
        obtain ⟨F1, s1, a1, m1⟩ := close h h2
        exact ⟨F1, s1, a1, m1.len, fun h => by rw [hf] at h; cases h⟩
      · obtain ⟨s0, f0, o0⟩ := noFlags_ok h
        obtain ⟨F1, s1, a1, m1⟩ := close s0 h2
        exact ⟨F1, s1, a1, m1.len.trans (by rw [o0]), fun _ => f0.same m1⟩
    obtain ⟨F1, s1, a1, l1, f1⟩ := h3
    obtain ⟨p2, h4, hq⟩ := bind_ok hq
    obtain ⟨F2, s2, a2, m2, ho⟩ := (close_ok (fuel p1)).1 s1 h4
    obtain ⟨s3, m3⟩ := tidy_ok s2
    have hno : ((tidy p2).get s).opened = false := by rw [tidy_get]; exact ho
    have hd3 := tidy_nodeps p2
    have hlen : (tidy p2).objs.length = p.objs.length := m3.len.trans (m2.len.trans l1)
    have f3 : fixed p wd = false → NoFlags (tidy p2) := fun hf => ((f1 hf).same m2).same m3
    have a3 := h.trans' a1 a2
    -- (an element that isn't there is counted by the array's reader, and isn't known to be held once after it)
    obtain ⟨sh, so⟩ : Shared (tidy p2) (if fixed p wd = true then tidy p2 else shareV (tidy p2) wd) ∧
        (fixed p wd = false → ∀ t, wd = .ref t → ((if fixed p wd = true then tidy p2 else shareV (tidy p2) wd).get t).once = false) := by
      cases fixed p wd with
      | true => exact ⟨.refl _, fun h => by cases h⟩
      | false => exact ⟨(shareV_ok _ wd).1, fun _ => (shareV_ok _ wd).2⟩
    replace s3 := sh.ok s3
    replace hno : _ = false := (congrArg Obj.opened (sh.get s)).trans hno
    replace hd3 := sh.nodeps hd3
    replace hlen := sh.len.trans hlen
    replace f3 := fun hf => (f3 hf).same sh.same
    clear sh m3
    generalize (if fixed p wd = true then tidy p2 else shareV (tidy p2) wd) = p3 at *
    split at hq
    · cases hq
    · rename_i hal
      split at hq
      · cases hq
      rename_i hfix
      refine ⟨s, p3, F2, wd, h0, s3, a3, hd3, alive_sound (by simpa using hal), hw0.2.symm, hlen, hno, hdef, fun hf => ⟨f3 hf, fun b hb => ?_⟩, ?_⟩
      · rw [hb] at hwd
        have hc : countable p3 wd = true := by simpa [hf] using hfix
        cases wd with
        | gone => simp [countable] at hc
        | imm k => cases k <;> simp [VRel, isPtr] at hwd
        | flag t => simp [VRel] at hwd
        | ref t =>
          simp only [countable, Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact ⟨t, hwd.2.symm, alive_sound hc.2, hc.1.1, hc.1.2, so hf t rfl⟩
      · split at hq
        · rename_i hob
          cases hq; exact .inl ⟨by simpa using hob, rfl, rfl⟩
        · split at hq
          · rename_i hp
            simp only [Bool.and_eq_true] at hp
            cases hq; exact .inr ⟨_, rfl, rfl, .inl ⟨hp.1, .inl ⟨hp.2, rfl⟩⟩⟩
          · split at hq
            · rename_i hou
              cases hq
              rcases Bool.or_eq_true _ _ ▸ hou with hou | hou
              · exact .inr ⟨_, rfl, rfl, .inl ⟨hou, .inr rfl⟩⟩
              · exact .inr ⟨_, rfl, rfl, .inr (.inl ⟨hno, hou, rfl⟩)⟩
            · cases hq; exact .inr ⟨_, rfl, rfl, .inr (.inr ⟨hno, rfl⟩)⟩
  · cases hq

/-- What stands for an element that is not there, `v`, is counted, for nobody: then it is there whatever this function does. -/
theorem elem_else (s2 : Sat P H F top W [] α e p) (hd : NoDeps p) {f : Bool} {v}
    (hf : f = true → ∀ b, v = .ptr b → ∃ c, H b = some c ∧ c.count = 0)
    (hn : f = false → NoFlags p ∧ ∀ b, v = .ptr b →
      ∃ t, α t = .ptr b ∧ Alive p t ∧ (p.get t).opened = false ∧ (p.get t).untouched = false ∧ (p.get t).once = false) :
    ∃ (H1 : Heap) (L : Nat → Nat), oneMore H v = some H1 ∧
      Sat P H1 F top ⟨fun b => W.rest b + L b, W.priv⟩ [] α e p ∧ Adv W H F H1 F ∧
      ∀ b, v = .ptr b → Prot H1 F (fun b => W.rest b + L b) b ∧ ¬ W.priv b := by
  cases v with
  | imm n => exact ⟨H, fun _ => 0, rfl, s2, .refl .., fun b hb => by cases hb⟩
  | ptr b =>
    have never : ∀ c, H b = some c → c.count = 0 → ∃ (H1 : Heap) (L : Nat → Nat), oneMore H (.ptr b) = some H1 ∧
        Sat P H1 F top ⟨fun b => W.rest b + L b, W.priv⟩ [] α e p ∧ Adv W H F H1 F ∧
        ∀ b', V.ptr b = .ptr b' → Prot H1 F (fun b => W.rest b + L b) b' ∧ ¬ W.priv b' := by
      intro c hc h0
      refine ⟨H, fun _ => 0, by simp [oneMore, hc, h0], s2, .refl .., fun b' e => ?_⟩
      cases e
      refine ⟨⟨b, .inr ⟨c, hc, h0⟩, .refl b⟩, fun hp => ?_⟩
      obtain ⟨_, _, ⟨d, hd, h1⟩, _⟩ := s2.priv b hp
      rw [hc] at hd; cases hd; exact h1 h0
    cases f with
    | true => obtain ⟨c, hc, h0⟩ := hf rfl b rfl; exact never c hc h0
    | false =>
      obtain ⟨hflag, hn⟩ := hn rfl
      obtain ⟨t, ht, hal, hno, hnu, hn1⟩ := hn b rfl
      obtain ⟨c, hc⟩ := s2.live hal ht
      by_cases h0 : c.count = 0
      · exact never c hc h0
      · obtain ⟨s3, a3⟩ := nobody_ok s2 hd hflag hal hno hnu hn1 ht hc h0
        refine ⟨_, _, by simp [oneMore, hc, h0], s3, a3, fun b' e => ?_⟩
        cases e
        refine ⟨⟨b, .inl (by simp), .refl b⟩, fun hp => ?_⟩
        have := (s2.priv b hp).2.2.2.2 t hal.lt ht
        rw [hnu] at this; cases this

theorem VRels.get {n} {ws : List Val} {vs : List V} (h : VRels H α n ws vs) : ∀ {i : Nat} {w : Val}, ws[i]? = some w → ∃ v, vs[i]? = some v ∧ VRel H α n w v := by
  induction h with
  | nil => intro i w h; simp at h
  | @cons w0 v ws vs h1 _ ih =>
    intro i w h
    cases i with
    | zero => simp at h; subst h; exact ⟨v, by simp, h1⟩
    | succ i => simp at h ⊢; exact ih h

/-- A field that is said to be what `ws` has there is that. -/
theorem same_field {o : Obj} {s a c ws vs n i}
    (h : ∀ i w, lookup i o.slots = some w → ∃ a c v, α s = .ptr a ∧ H a = some c ∧ c.fields[i]? = some v ∧ VRel H α n w v ∧
      ∀ t, w ≠ .flag t) (hs : α s = .ptr a) (hc : H a = some c) (hw : VRels H α n ws vs) (hf : sameField o ws i = true) :
    c.fields[i]? = vs[i]? := by
  unfold sameField at hf
  split at hf
  · rename_i r r' h1 h2
    obtain ⟨b, d, v, h3, h4, h5, h6, _⟩ := h i _ h1
    rw [hs] at h3; cases h3; rw [hc] at h4; cases h4
    obtain ⟨v', h7, h8⟩ := hw.get h2
    have : r = r' := by simpa using hf
    subst this
    rw [h5, h7, h6.2, h8.2]
  · rename_i k k' h1 h2
    obtain ⟨b, d, v, h3, h4, h5, h6, _⟩ := h i _ h1
    rw [hs] at h3; cases h3; rw [hc] at h4; cases h4
    obtain ⟨v', h7, h8⟩ := hw.get h2
    have : k = k' := by simpa using hf
    subst this
    simp only [VRel] at h6 h8
    rw [h5, h7, h6, h8]
  · cases hf

/-- What the check has asked where it says yes to a `reuse`: there is no cell, and one is made; or it is this function's alone, of the
new object's layout, and has what is left there. -/
theorem reuse_asked {sigs find obj x t ys l w} (hq : expr sigs find p obj (.reuse x t ys l) = .ok (q, w)) :
    ∃ ws w0, args p ys = .ok ws ∧ p.var x = .ok w0 ∧ w = .ref p.objs.length ∧
      ((l.cell = false ∧ q = p.push { own := 1, opened := true, masked := List.range ws.length, tag := some t, slots := slotsOf 0 ws } ∧
          ∀ s, w0 = .ref s → (p.get s).immediate = true) ∨
        ∃ s k, w0 = .ref s ∧ (p.get s).immediate = false ∧ (p.get s).opened = true ∧ (p.get s).tag = some k ∧ k.2 = t.2 ∧
          (l.tag = true → k = t) ∧ (∀ i, i ∈ l.fields → sameField (p.get s) ws i = true) ∧
          q = ((tidy (noFlags p)).setObj s {}).push
            { own := 1, opened := true, masked := List.range ws.length, tag := some t, slots := slotsOf 0 ws }) := by
  simp only [expr] at hq
  obtain ⟨ws, h1, hq⟩ := bind_ok hq
  obtain ⟨w0, h2, hq⟩ := bind_ok hq
  refine ⟨ws, w0, h1, h2, ?_⟩
  split at hq
  · rename_i s
    split at hq
    · rename_i hi
      split at hq
      · cases hq
      · rename_i hl; cases hq
        exact ⟨rfl, .inl ⟨by simpa using hl, rfl, fun s' e => by cases e; exact hi⟩⟩
    rename_i hi
    split at hq
    · cases hq
    rename_i ho
    split at hq
    · cases hq
    split at hq
    · cases hq
    rename_i hk
    split at hq
    · cases hq
    rename_i ht
    split at hq
    · cases hq
    rename_i hf
    cases hq
    refine ⟨rfl, .inr ?_⟩
    cases hk' : (p.get s).tag with
    | none => rw [hk'] at hk; simp at hk
    | some k =>
      rw [hk'] at hk ht
      exact ⟨s, k, rfl, by simpa using hi, by simpa using ho, hk', by simpa using hk, fun h => by simpa [h] using ht,
        by simpa [List.all_eq_true] using hf, rfl⟩
  · rename_i hn
    split at hq
    · cases hq
    · rename_i hl; cases hq
      exact ⟨rfl, .inl ⟨by simpa using hl, rfl, fun s e => absurd e (hn s)⟩⟩

/-- What a `reuse` does, when the checker says yes. -/
theorem reuse_ok {sigs find obj x t ys l w} (h : Sat P H F top W [] α e p)
    (hq : expr sigs find p obj (.reuse x t ys l) = .ok (q, w)) {r} (hr : Eval P H e (.reuse x t ys l) r) :
    r ≠ .bad ∧ ∀ H' v, r = .ok H' v → (isPtr v = true → obj = true) →
      ∃ F' top' α', Sat P H' F' top' W [] α' e q ∧ Adv W H F H' F' ∧ VRel H' α' q.objs.length w v ∧ Grows α p α' q := by
  obtain ⟨ws, w0, h1, h2, e0, hq'⟩ := reuse_asked hq
  clear hq; subst e0
  have hw0 := var_ok h h2
  -- what `x` holds where the check knows a cell
  have cell : ∀ {s k}, w0 = .ref s → (p.get s).immediate = false → (p.get s).opened = true → (p.get s).tag = some k →
      ∃ a c, e x = .ptr a ∧ α s = .ptr a ∧ H a = some c ∧ c.count = 1 ∧ c.tag = k ∧ Alive p s := fun {s k} e1 hi ho hk => by
    subst e1
    have hown := h.opened_own ho
    have there : Alive p s := .base (by simp [Obj.base, hown])
    obtain ⟨a, c, ha, hc, ht⟩ := (h.objs s hw0.1).tag there hi k hk
    obtain ⟨d, hd, h3, _⟩ := h.opened_one ho ha
    rw [hc] at hd; cases hd
    exact ⟨a, c, by rw [hw0.2, ha], ha, hc, h3, ht, there⟩
  rcases hq' with ⟨hl, rfl, hn⟩ | ⟨s, k, e1, hi, ho, hk, hz, ht, hf, rfl⟩
  · -- there is none
    have none : ∃ n, e x = .imm n := by
      cases hx : e x with
      | imm n => exact ⟨n, rfl⟩
      | ptr a =>
        rw [hx] at hw0
        cases w0 with
        | imm k => cases k <;> simp [VRel, isPtr] at hw0
        | flag s => simp [VRel] at hw0
        | gone => simp only [St.var] at h2; split at h2 <;> simp_all
        | ref s =>
          obtain ⟨n, h3, _⟩ := (h.objs s hw0.1).imm (hn s rfl)
          rw [← hw0.2] at h3; cases h3
    obtain ⟨n, hx⟩ := none
    cases hr with
    | reuseNew _ _ ha =>
      refine ⟨by simp, fun H' v he _ => ?_⟩
      cases he
      obtain ⟨F1, top1, α1, s1, a1, h3, g1⟩ := make_ok h (args_ok h h1) (t := t) ha false none
      exact ⟨F1, top1, α1, s1, a1, by simp [VRel, h3], by simp, g1⟩
    | reuse h3 => rw [hx] at h3; cases h3
    | reuseBad h3 => rw [hx] at h3; cases h3
    | reuseNone _ h3 => rw [hl] at h3; cases h3
    | reuseOther h3 => rw [hx] at h3; cases h3
  · obtain ⟨a, c, hx, hs, hc, h3, hc', there⟩ := cell e1 hi ho hk
    subst e1
    cases hr with
    | reuseNew h4 => rw [hx] at h4; cases h4
    | reuseNone h4 => rw [hx] at h4; cases h4
    | reuseBad h4 h5 => rw [hx] at h4; cases h4; exact absurd (by rw [hc']; exact hz) (h5 c hc h3)
    | reuseOther h4 h5 h6 =>
      rw [hx] at h4; cases h4; rw [hc] at h5; cases h5
      exact absurd ⟨fun h7 => by rw [hc', ht h7], fun i h7 =>
        same_field ((h.objs s hw0.1).slot there) hs hc (args_ok h h1) (hf i h7)⟩ h6
    | reuse h4 h5 h6 h7 h8 =>
      rw [hx] at h4; cases h4; rw [hc] at h5; cases h5
      refine ⟨by simp, fun H' v he _ => ?_⟩
      cases he
      obtain ⟨s1, d1, f1, l1, o1⟩ := quiet_ok h
      obtain ⟨F1, s2, a2⟩ := free_ok s1 d1 f1 (s := s) (a := a) (by rw [o1]; exact ho) hs
      obtain ⟨F2, top2, α2, s3, a3, h3, g3⟩ := make_ok s2 (ws := ws) (vs := ys.map e.arg) (H0 := H) (t := t)
        (a := a) (by rw [St.len_setObj, l1]; exact args_ok h h1) (by simp) false none
      have e1 : (H.set a none).set a (some ⟨1, t, ys.map e.arg, c.nums⟩) = H.set a (some ⟨1, t, ys.map e.arg, c.nums⟩) := by
        funext b; by_cases e : b = a <;> simp [Heap.set, e]
      rw [e1] at s3 a3
      refine ⟨F2, top2, α2, s3, h.trans' a2 a3, ?_⟩
      simp only [St.len_setObj, l1] at h3
      exact ⟨by simp [VRel, h3, l1], by simp [l1], fun s hs => g3 s (by simp [l1]; exact hs)⟩

/-- What evaluating anything but a call or a read of an array's element does, when the checker says yes. -/
theorem eval_ok' {sigs find obj ex w} (h : Sat P H F top W [] α e p) (hd : NoDeps p)
    (hs : ∀ f σ, find f sigs = some σ → P.sig f = σ) (hel : ∀ d x i, ex ≠ .elem d x i)
    (hq : expr sigs find p obj ex = .ok (q, w)) {r} (hr : Eval P H e ex r) :
    r ≠ .bad ∧ ∀ H' v, r = .ok H' v → (isPtr v = true → obj = true) →
      ∃ F' top' α', Sat P H' F' top' W [] α' e q ∧ Adv W H F H' F' ∧ VRel H' α' q.objs.length w v ∧ Grows α p α' q := by
  have same : ∀ {v}, q = p → VRel H α p.objs.length w v →
      ∃ F' top' α', Sat P H F' top' W [] α' e q ∧ Adv W H F H F' ∧ VRel H α' q.objs.length w v ∧ Grows α p α' q := by
    intro v e1 hv; subst e1; exact ⟨F, top, α, h, .refl .., hv, .refl ..⟩
  have hr0 := hr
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
    obtain ⟨F1, top1, α1, s1, a1, h2, g1⟩ := make_ok (nums := nums) h (args_ok h h1) (t := t) ha false none
    exact ⟨F1, top1, α1, s1, a1, by simp [VRel, h2], by simp, g1⟩
  | @frame x t ys a nums ha =>
    simp only [expr] at hq
    obtain ⟨ws, h1, hq⟩ := bind_ok hq
    split at hq
    · cases hq
    cases hq
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    obtain ⟨F1, top1, α1, s1, a1, h2, g1⟩ := make_ok (nums := nums) h (args_ok h h1) (t := t) ha true (some x)
    exact ⟨F1, top1, α1, s1, a1, by simp [VRel, h2], by simp, g1⟩
  | @reuseNew x t ys l => exact reuse_ok h hq hr0
  | @reuse x t ys l => exact reuse_ok h hq hr0
  | @reuseBad x t ys l => exact reuse_ok h hq hr0
  | @reuseNone x t ys l => exact reuse_ok h hq hr0
  | @reuseOther x t ys l => exact reuse_ok h hq hr0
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
  | elem | elemElse | elemElseDead | elemDead | elemImm => exact absurd rfl (hel _ _ _)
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
      refine ⟨F, top, _, push_zero h (v := P.const f) rfl (fun a ha e => ?_) (fun a c _ hc hne e => ?_) ?_, .refl ..,
        by simp [VRel], .push rfl⟩
      · obtain ⟨c, hc, h0⟩ := h.const.pers f a e
        obtain ⟨_, _, ⟨d, hd', h1⟩, _⟩ := h.priv a ha
        rw [hc] at hd'; cases hd'; exact absurd h0 h1
      · obtain ⟨d, hd', h0⟩ := h.const.pers f a e; rw [hc] at hd'; cases hd'; exact hne (h.pers_full hc h0)
      · refine ⟨by simp, fun _ a ha => ?_, by simp, by simp, by simp, by simp, by simp [lookup], by simp, by simp, by simp⟩
        simp at ha; exact h.const.pers f a ha
    · rename_i hno
      cases hq
      have : isPtr (P.const f) = false := by
        cases h2 : isPtr (P.const f) with
        | false => rfl
        | true => exact absurd (hobj h2) (by simpa using hno)
      exact same rfl this
  | @interp f =>
    refine ⟨by simp, fun H' v he hobj => ?_⟩
    cases he
    simp only [expr, result] at hq
    split at hq
    · cases hq
      refine ⟨F, top, _, push_zero h (v := P.interp f) rfl (fun a ha e => absurd ha (h.const.held f a e).2)
        (fun a c ha _ _ e => absurd ha (h.const.held f a e).2) ?_, .refl .., by simp [VRel], .push rfl⟩
      refine ⟨by simp, by simp, fun _ a ha => ?_, by simp, by simp, by simp, by simp [lookup], by simp, by simp, by simp⟩
      simp at ha; exact ⟨a, .inl (h.const.held f a ha).1, .refl a⟩
    · rename_i hno
      cases hq
      have : isPtr (P.interp f) = false := by
        cases h2 : isPtr (P.interp f) with
        | false => rfl
        | true => exact absurd (hobj h2) (by simpa using hno)
      exact same rfl this
  | @papHeld f ys hb =>
    simp only [expr] at hq
    split at hq
    · cases hq
    · rename_i σ hσ
      rw [← hs f σ hσ, hb] at hq; simp at hq
  | @pap f ys a ha =>
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    simp only [expr] at hq
    split at hq
    · cases hq
    split at hq
    · cases hq
    cases ys with
    | nil =>
      cases hq
      obtain ⟨s3, a3⟩ := alloc_ok (gv' := []) (nums := P.lit f) (t := (245, 0)) (vs := []) (Fa := []) (o := { own := 1 }) h ha
        (.refl _) (fun b => by simp) rfl (fun h => absurd rfl h) (.own _ rfl rfl rfl rfl rfl rfl rfl rfl)
      exact ⟨_, _, _, s3, a3, by simp [VRel], .push rfl⟩
    | cons y ys =>
      obtain ⟨ws, h1, hq⟩ := bind_ok hq
      cases hq
      obtain ⟨F1, top1, α1, s1, a1, h2, g1⟩ := make_ok (nums := P.lit f) h (args_ok h h1) (t := (245, 0)) ha false none
      exact ⟨F1, top1, α1, s1, a1, by simp [VRel, h2], by simp, g1⟩
  | @leaf _ a t ha =>
    simp only [expr] at hq
    cases hq
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    obtain ⟨s3, a3⟩ := alloc_ok (gv' := []) (t := t) (vs := []) (Fa := []) (o := { own := 1 }) h ha (.refl _)
      (fun b => by simp) rfl (fun h => absurd rfl h) (.own _ rfl rfl rfl rfl rfl rfl rfl rfl)
    exact ⟨_, _, _, s3, a3, by simp [VRel], .push rfl⟩
  | num =>
    simp only [expr] at hq; cases hq
    exact ⟨by simp, fun H' v he _ => by cases he; exact same rfl rfl⟩
  | @papOnce f =>
    simp only [expr] at hq
    split at hq
    · cases hq
    split at hq
    · cases hq
    cases hq
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    exact ⟨F, top, _, push_const h (h.const.pers ("closure " ++ f)), .refl .., by simp [VRel], .push rfl⟩
  | @leafOnce s =>
    simp only [expr] at hq
    cases hq
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    exact ⟨F, top, _, push_const h (h.const.pers ("literal " ++ s)), .refl .., by simp [VRel], .push rfl⟩
  | @boxed l k x n a nums hx ha hn =>
    simp only [expr] at hq
    cases hq
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    obtain ⟨s3, a3⟩ := alloc_ok (gv' := []) (t := (0, l)) (vs := []) (Fa := []) (o := { own := 1, boxed := some l }) (nums := nums) h ha
      (.refl _) (fun b => by simp) rfl (fun h => absurd rfl h)
      ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp [lookup], by simp,
        fun _ _ hk => by cases hk; exact ⟨a, ⟨1, (0, l), [], nums⟩, by simp, by simp, rfl, rfl⟩, by simp⟩
    exact ⟨_, _, _, s3, a3, by simp [VRel], .push rfl⟩
  | boxedPtr => exact ⟨by simp, fun _ _ he => by cases he⟩
  | @unbox l k x a c hx hc ht =>
    refine ⟨by simp, fun H' v he _ => ?_⟩
    cases he
    simp only [expr] at hq
    obtain ⟨w0, h1, hq⟩ := bind_ok hq
    have hw0 := var_ok h h1
    split at hq
    · cases hq
    · cases w0 with
      | ref s =>
        simp only at hq
        split at hq
        · cases hq; exact same rfl rfl
        · cases hq
          rw [hx] at hw0
          have len : (p.setObj s { p.get s with boxed := some l }).objs.length = p.objs.length := by simp
          exact ⟨F, top, α, boxed_ok h hw0.1 hw0.2.symm hc ht, .refl .., rfl, .len len⟩
      | _ => cases hq; exact same rfl rfl
  | @unboxDead l k x a hx hc =>
    exfalso
    simp only [expr] at hq
    obtain ⟨w0, h1, hq⟩ := bind_ok hq
    have hw0 := var_ok h h1
    rw [hx] at hw0
    split at hq
    · cases hq
    · rename_i hal
      have hal : aliveV p w0 = true := by simpa using hal
      cases w0 with
      | imm k => cases k <;> simp [VRel, isPtr] at hw0
      | flag s => simp [VRel] at hw0
      | gone => simp [aliveV] at hal
      | ref s =>
        obtain ⟨c, hc'⟩ := h.live (aliveV_sound hal rfl) hw0.2.symm
        rw [hc] at hc'; cases hc'
  | unboxOther => exact ⟨by simp, fun _ _ he => by cases he⟩
  | unboxImm => exact ⟨by simp, fun _ _ he => by cases he⟩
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
          · cases hq
          · cases hq
            have len : (p.setObj s { p.get s with asked := true }).objs.length = p.objs.length := by simp
            refine ⟨F, top, α, asked_ok h hw0.1 hw0.2.symm, .refl .., ?_, .len len⟩
            rw [len]; split
            · rename_i hop
              obtain ⟨d, hd', h2, _⟩ := h.opened_one hop hw0.2.symm
              rw [hc] at hd'; cases hd'
              simp [VRel, h2]
            · refine ⟨hw0.1, ?_⟩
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
        · split at hq
          · cases hq
          · rename_i hal
            obtain ⟨c, hc'⟩ := h.live (alive_sound (by simpa using hal)) hw0.2.symm
            rw [hc] at hc'; cases hc'
    · cases hq
  | isSharedImm => exact ⟨by simp, fun _ _ he => by cases he⟩

/-- What evaluating anything but a call does, when the checker says yes. `L`: references that nobody has any more. -/
theorem eval_ok {sigs find obj ex w} (h : Sat P H F top W [] α e p) (hd : NoDeps p)
    (hs : ∀ f σ, find f sigs = some σ → P.sig f = σ)
    (hq : expr sigs find p obj ex = .ok (q, w)) {r} (hr : Eval P H e ex r) :
    r ≠ .bad ∧ ∀ H' v, r = .ok H' v → (isPtr v = true → obj = true) →
      ∃ F' top' α', ∃ L : Nat → Nat, Sat P H' F' top' ⟨fun a => W.rest a + L a, W.priv⟩ [] α' e q ∧ Adv W H F H' F' ∧
        VRel H' α' q.objs.length w v ∧ Grows α p α' q := by
  by_cases hel : ∀ d x i, ex ≠ .elem d x i
  · obtain ⟨h1, h2⟩ := eval_ok' h hd hs hel hq hr
    refine ⟨h1, fun H' v e ho => ?_⟩
    obtain ⟨F', top', α', h3⟩ := h2 H' v e ho
    exact ⟨F', top', α', fun _ => 0, h3⟩
  obtain ⟨d, x, i, rfl⟩ : ∃ d x i, ex = .elem d x i := by
    cases ex with
    | elem d x i => exact ⟨d, x, i, rfl⟩
    | _ => exact absurd (by intro _ _ _ h; cases h) hel
  cases hr with
  | @elem _ _ _ a c n v hx hc hi hv =>
    refine ⟨by simp, fun H' v' he hobj => ?_⟩
    cases he
    obtain ⟨s, p2, F1, wd, _, s2, a1, hd2, hal, hs, hlen, _, _, _, h3⟩ := elem_read h hx hq
    rcases h3 with ⟨h3, h4, h5⟩ | ⟨o, h4, h5, ho⟩ <;> subst h4 <;> subst h5
    · exact ⟨F1, top, α, fun _ => 0, s2, a1, no_ptr h3 hobj, .len hlen⟩
    · exact ⟨F1, top, _, fun _ => 0, elem_ok s2 hd2 hal hs hc (List.mem_of_getElem? hv) (ho.imp_left (·.imp_right (·.imp_left (·.2)))), a1,
        by simp [VRel], .push hlen⟩
  | @elemElse _ _ _ a c H1 hx hc hi hv =>
    refine ⟨by simp, fun H' v' he hobj => ?_⟩
    cases he
    obtain ⟨s, p2, F1, wd, _, s2, a1, hd2, hal, hs, hlen, _, hfix, hnot, h3⟩ := elem_read h hx hq
    obtain ⟨H2, L, h4, s3, a2, hp⟩ := elem_else s2 hd2 hfix hnot
    rw [hv] at h4; cases h4
    have a3 := h.trans' a1 a2
    rcases h3 with ⟨h3, h4, h5⟩ | ⟨o, h4, h5, ho⟩ <;> subst h4 <;> subst h5
    · exact ⟨F1, top, α, L, s3, a3, no_ptr h3 hobj, .len hlen⟩
    · refine ⟨F1, top, _, L, default_ok s3 hal.lt hp ?_, a3, by simp [VRel], .push hlen⟩
      rcases ho with ⟨_, ⟨h6, h7⟩ | h6⟩ | ⟨_, _, h6⟩ | ⟨_, h6⟩
      · refine .inl ⟨fun b hb => ?_, h7⟩
        obtain ⟨k, hk, h0⟩ := hfix h6 b hb
        rw [hb] at hv; simp only [oneMore, hk, h0, Option.map_some, ite_true, Option.some.injEq] at hv
        exact ⟨k, hv ▸ hk, h0⟩
      · exact .inr (.inl h6)
      · exact .inr (.inl h6)
      · exact .inr (.inr h6)
  | @elemElseDead _ _ _ a c hx hc hi hv =>
    exfalso
    obtain ⟨s, p2, F1, wd, _, s2, _, hd2, _, _, _, _, hfix, hnot, _⟩ := elem_read h hx hq
    obtain ⟨H2, L, h4, _⟩ := elem_else s2 hd2 hfix hnot
    rw [hv] at h4; cases h4
  | @elemDead _ _ _ a hx hc =>
    exfalso
    obtain ⟨s, p2, F1, wd, _, s2, _, _, hal, hs, _⟩ := elem_read h hx hq
    obtain ⟨c, hc'⟩ := s2.live hal hs
    rw [hc] at hc'; cases hc'
  | elemImm => exact ⟨by simp, fun _ _ he => by cases he⟩

end

end Own
