import Own.Step

/-! # Matching on a value -/

namespace Own

section
variable {P : Prog} {H H' : Heap} {F F' : Nat → List V} {W : Outside} {top top' : Nat} {gv gv' : List V}
  {α : Nat → V} {e : Env} {p q : St}

theorem upd_self (e : Env) (x) : upd e x (e x) = e := by
  funext y; by_cases h : y = x
  · subst h; simp
  · exact upd_ne _ _ h

theorem rebind (h : Sat P H F top W gv α e p) {x w} (hv : VRel H α p.objs.length w (e x)) :
    Sat P H F top W gv α e (p.bind x w) := by
  have := bind_env (x := x) h hv; rwa [upd_self] at this

/-- More is known of what an object is. -/
theorem relabel_ok (h : Sat P H F top W gv α e p) {s o'} (hal : Alive p s)
    (h1 : ∀ a, α s = .ptr a → o'.own = (p.get s).own) (h2 : o'.lenders = (p.get s).lenders)
    (h3 : o'.outer = (p.get s).outer) (h4 : o'.persistent = (p.get s).persistent)
    (h5 : o'.opened = (p.get s).opened) (h6 : o'.masked = (p.get s).masked) (h7 : o'.slots = (p.get s).slots)
    (himm : o'.immediate = true → ∃ n, α s = .imm n ∧ ∀ t, o'.tag = some t → (n, 0) = t)
    (htag : o'.immediate = false → ∀ t, o'.tag = some t → ∃ a c, α s = .ptr a ∧ H a = some c ∧ c.tag = t) :
    Sat P H F top W gv α e (p.setObj s o') := by
  have hs := hal.lt
  have hal' : ∀ t, Alive (p.setObj s o') t → Alive p t := fun t =>
    alive_setObj (fun _ => hal) (fun l hl h => .lent (by rw [← h2]; exact hl) h)
  have hheld : ∀ b, held (p.setObj s o') α b = held p α b := by
    intro b
    have := held_setObj (p := p) (α := α) (o := o') (a := b) hs
    by_cases e : α s = .ptr b
    · rw [h1 b e] at this; omega
    · simp only [e, ite_false] at this; omega
  refine ⟨h.inv.congr fun b => by rw [hheld b], ?_, by simpa using h.env, ?_, h.const, by simpa using h.priv⟩
  · intro b d hb hne
    refine (h.full b d hb hne).imp_right fun ⟨t, h8, h9⟩ => ⟨t, ?_, h9⟩
    rw [St.get_setObj]; split
    · rename_i h10; rw [h5, ← h10.1]; exact h8
    · exact h8
  · intro t ht
    simp only [St.len_setObj] at ht
    have ok := h.objs t ht
    have hl : ∀ l, l ∈ (p.get t).lenders → l < (p.setObj s o').objs.length ∧
        (Alive (p.setObj s o') l → ∀ a, α t = .ptr a → ∃ b, α l = .ptr b ∧ Reach F b a) := fun l hl => by
      obtain ⟨h8, h9⟩ := ok.lend l hl; exact ⟨by simpa using h8, fun h10 => h9 (hal' l h10)⟩
    by_cases e : t = s
    · subst e; rw [p.get_setObj_same hs]
      refine ⟨himm, by rw [h4]; exact ok.pers, by rw [h3]; exact ok.outer, by rw [h2]; exact hl, ?_,
        fun _ => htag, ?_⟩
      · rw [h5, h6]; intro h8
        obtain ⟨h9, a, c, ha, h10⟩ := ok.opened h8
        exact ⟨by rw [h1 a ha]; exact h9, a, c, ha, h10⟩
      · rw [h7]; intro _ i w hw; simpa using ok.slot hal i w hw
    · rw [p.get_setObj_ne e]
      exact ok.ghost rfl rfl rfl rfl rfl (hal' t) (by simp) (fun _ h => h) hl ok.opened

/-- Something else that keeps `s` alive holds a second reference to it. -/
theorem not_alone (h : Sat P H F top W gv α e p) {s a c} (ha : α s = .ptr a) (hs : s < p.objs.length)
    (hc : H a = some c) (h1 : c.count = 1) (ho : 0 < (p.get s).own) : alone p s = true := by
  have one := h.one hs ha hc h1 ho
  have key : ∀ t, Alive (p.setObj s { p.get s with own := 0, lenders := [] }) t → ∀ b, α t = .ptr b → ¬ Reach F b a := by
    intro t ht
    induction ht with
    | @base t hb =>
      intro b hb' hr
      have e := h.reach_zero one.2.1 hr
      subst e
      have hb : t ≠ s ∧ 0 < (p.get t).own ∨ (p.get t).persistent = true ∨ (p.get t).outer = true ∨
          (p.get t).immediate = true := by
        rw [St.get_setObj] at hb
        split at hb
        · rename_i h2; rw [h2.1]; simp only [Obj.base, Bool.or_eq_true, decide_eq_true_eq] at hb
          rcases hb with ((hb | hb) | hb) | hb
          · exact absurd hb (Nat.lt_irrefl 0)
          · exact .inr (.inl hb)
          · exact .inr (.inr (.inl hb))
          · exact .inr (.inr (.inr hb))
        · rename_i h2
          simp only [Obj.base, Bool.or_eq_true, decide_eq_true_eq] at hb
          rcases hb with ((hb | hb) | hb) | hb
          · exact .inl ⟨fun e => h2 ⟨e, hs⟩, hb⟩
          · exact .inr (.inl hb)
          · exact .inr (.inr (.inl hb))
          · exact .inr (.inr (.inr hb))
      have htl : t < p.objs.length := by
        rcases Nat.lt_or_ge t p.objs.length with h2 | h2
        · exact h2
        · rw [p.get_ge h2] at hb; simp at hb
      have ok := h.objs t htl
      rcases hb with ⟨h2, hb⟩ | hb | hb | hb
      · have := held_ge2 hs htl (Ne.symm h2) ha hb'; omega
      · obtain ⟨d, hd, h0⟩ := ok.pers hb b hb'; rw [hc] at hd; cases hd; omega
      · exact not_prot h.inv (rest := W.rest) h.rest_le hc (by omega) one.2.1 one.2.2.1 (ok.outer hb b hb')
      · obtain ⟨n, hn, _⟩ := ok.imm hb; rw [hn] at hb'; cases hb'
    | @lent t l hl hal ih =>
      intro b hb' hr
      rw [St.get_setObj] at hl
      split at hl
      · cases hl
      · have htl : t < p.objs.length := by
          rcases Nat.lt_or_ge t p.objs.length with h2 | h2
          · exact h2
          · rw [p.get_ge h2] at hl; cases hl
        have hal' : Alive p l := alive_setObj (o := { p.get s with own := 0, lenders := [] })
          (fun _ => .base (by simp [Obj.base, ho])) (fun l hl => by cases hl) hal
        obtain ⟨d, hd, hr'⟩ := ((h.objs t htl).lend l hl).2 hal' b hb'
        exact ih d hd (hr'.trans hr)
  unfold alone
  simp only [Bool.not_eq_true', List.any_eq_false]
  intro l hl hal
  have hal := alive_sound hal
  have hal' : Alive p l := alive_setObj (o := { p.get s with own := 0, lenders := [] })
    (fun _ => .base (by simp [Obj.base, ho])) (fun l hl => by cases hl) hal
  obtain ⟨d, hd, hr⟩ := ((h.objs s hs).lend l hl).2 hal' a ha
  exact key l hal d hd hr

/-- The state an alternative naming tag `k` is entered in. -/
theorem enter_ctor (h : Sat P H F top W [] α e p) {x w names k r o} (hv : VRel H α p.objs.length w (e x))
    (hq : enter p x w names (some (k, r)) = .ok o) (ht : tagOf H (e x) = some (k, r)) :
    ∃ q F', o = some q ∧ Sat P H F' top W [] α e q ∧ Adv W H F H F' := by
  cases w with
  | gone => simp [enter] at hq
  | imm n =>
    cases n with
    | none =>
      simp only [enter] at hq
      obtain ⟨m, hm⟩ : ∃ m, e x = .imm m := by
        cases h1 : e x with
        | imm m => exact ⟨m, rfl⟩
        | ptr a => simp [VRel, h1, isPtr] at hv
      rw [hm] at ht; simp only [tagOf, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨h1, h2⟩ := ht; subst h1; subst h2
      cases hq
      exact ⟨_, F, rfl, rebind h (by simp [VRel, hm]), .refl ..⟩
    | some n =>
      simp only [enter] at hq
      simp only [VRel] at hv
      rw [hv] at ht; simp only [tagOf, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨h1, h2⟩ := ht; subst h1; subst h2
      simp at hq; subst hq
      exact ⟨_, F, rfl, h, .refl ..⟩
  | flag s =>
    obtain ⟨hs, hv⟩ := hv
    have hr : r = false := by
      rcases hv with h1 | ⟨h1, _⟩ <;> rw [h1] at ht <;> simp [tagOf] at ht <;> simp [ht]
    subst hr
    simp only [enter, Bool.false_eq_true, ite_false] at hq
    split at hq
    · cases hq
      refine ⟨_, F, rfl, rebind h ?_, .refl ..⟩
      rcases hv with h1 | ⟨h1, _⟩ <;> rw [h1] at ht ⊢ <;> simp only [tagOf, Option.some.injEq, Prod.mk.injEq] at ht <;>
        simp [VRel, ← ht.1]
    · rename_i hk
      have hk : k.1 = 0 := by simpa using hk
      have hv : e x = .imm 0 ∧ ∃ a c, α s = .ptr a ∧ H a = some c ∧ c.count = 1 := by
        rcases hv with h1 | h1
        · rw [h1] at ht; simp only [tagOf, Option.some.injEq, Prod.mk.injEq] at ht
          rw [← ht.1] at hk; cases hk
        · exact h1
      obtain ⟨hx, a, c, ha, hc, h1⟩ := hv
      have h' := rebind h (x := x) (w := .imm (some 0)) (by simp [VRel, hx])
      split at hq
      · cases hq; exact ⟨_, F, rfl, h', .refl ..⟩
      · rename_i hop
        have hop : (p.get s).opened = false := by simpa using hop
        split at hq
        · rename_i h2
          exfalso
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
          rcases h2 with h2 | h2
          · obtain ⟨d, hd, h0⟩ := (h.objs s hs).pers h2 a ha; rw [hc] at hd; cases hd; omega
          · have := h.one hs ha hc h1 (by omega); omega
        · split at hq
          · rename_i ho
            rw [not_alone h' ha (by simpa using hs) hc h1 (by simp; omega)] at hq
            simp only [ite_true] at hq
            cases hq
            obtain ⟨F', s1, a1, _⟩ := open_ok h' (s := s) (by simpa using hs) ha hc h1 (by simp; omega) (by simpa using hop)
            exact ⟨_, F', rfl, s1, a1⟩
          · cases hq; exact ⟨_, F, rfl, h', .refl ..⟩
  | ref s =>
    obtain ⟨hs, hv⟩ := hv
    have ok := h.objs s hs
    simp only [enter] at hq
    split at hq
    · cases hq
    · rename_i hal
      have hal : Alive p s := alive_sound (by simpa using hal)
      split at hq
      · rename_i hi
        obtain ⟨n, hn, h1⟩ := ok.imm hi
        rw [hv, hn] at ht; simp only [tagOf, Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨h2, h3⟩ := ht; subst h2; subst h3
        split at hq
        · rename_i m hm
          have := h1 m hm; subst this
          simp at hq; subst hq
          exact ⟨_, F, rfl, h, .refl ..⟩
        · simp at hq; subst hq
          refine ⟨_, F, rfl, relabel_ok h hal (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
            (fun _ => ⟨n, hn, fun t ht => by simpa using ht⟩) (fun h2 => by simp [hi] at h2), .refl ..⟩
      · rename_i hi
        have hi : (p.get s).immediate = false := by simpa using hi
        split at hq
        · rename_i m hm
          obtain ⟨a, c, ha, hc, h1⟩ := ok.tag hal hi m hm
          rw [hv, ha] at ht; simp only [tagOf, hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨h2, h3⟩ := ht; subst h3; rw [h1] at h2; subst h2
          simp at hq; subst hq
          exact ⟨_, F, rfl, h, .refl ..⟩
        · split at hq
          · rename_i hr
            subst hr
            cases hq
            obtain ⟨a, c, ha, hc, h1⟩ : ∃ a c, α s = .ptr a ∧ H a = some c ∧ c.tag = k := by
              rw [hv] at ht
              cases h2 : α s with
              | imm n => rw [h2] at ht; simp [tagOf] at ht
              | ptr a =>
                rw [h2] at ht; simp only [tagOf, Option.map_eq_some_iff] at ht
                obtain ⟨c, hc, h3⟩ := ht; cases h3; exact ⟨a, c, rfl, hc, rfl⟩
            exact ⟨_, F, rfl, relabel_ok h hal (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
              (fun h2 => by simp [hi] at h2) (fun _ t h3 => ⟨a, c, ha, hc, by simpa [h1] using h3⟩), .refl ..⟩
          · rename_i hr
            have hr : r = false := by simpa using hr
            subst hr
            have hn : α s = .imm k.1 ∧ k = (k.1, 0) := by
              rw [hv] at ht
              cases h2 : α s with
              | imm n =>
                rw [h2] at ht; simp only [tagOf, Option.some.injEq, Prod.mk.injEq] at ht
                rw [← ht.1]; exact ⟨rfl, rfl⟩
              | ptr a => rw [h2] at ht; simp [tagOf] at ht
            obtain ⟨hn, hk⟩ := hn
            split at hq
            · rename_i hop
              obtain ⟨a, _, ha, _⟩ := h.opened_one hop
              rw [hn] at ha; cases ha
            · cases hq
              exact ⟨_, F, rfl, relabel_ok h hal (fun a ha => by rw [hn] at ha; cases ha) rfl rfl rfl rfl rfl rfl
                (fun _ => ⟨k.1, hn, fun t ht => by rw [← hk]; simpa using ht⟩) (fun h2 => by simp at h2), .refl ..⟩

/-- The state the default alternative is entered in: none of `names` is the tag. -/
theorem enter_default (h : Sat P H F top W [] α e p) {x w names t r o} (hv : VRel H α p.objs.length w (e x))
    (hq : enter p x w names none = .ok o) (ht : tagOf H (e x) = some (t, r)) (hn : t.1 ∉ names) :
    ∃ q F', o = some q ∧ Sat P H F' top W [] α e q ∧ Adv W H F H F' := by
  have same : o = some p → ∃ q F', o = some q ∧ Sat P H F' top W [] α e q ∧ Adv W H F H F' :=
    fun e => ⟨p, F, e, h, .refl ..⟩
  cases w with
  | gone => simp [enter] at hq
  | imm n =>
    cases n with
    | none => simp only [enter] at hq; cases hq; exact same rfl
    | some n =>
      simp only [enter] at hq
      simp only [VRel] at hv
      rw [hv] at ht; simp only [tagOf, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨h1, _⟩ := ht; subst h1
      split at hq
      · rename_i h2; exact absurd (by simpa using h2) hn
      · cases hq; exact same rfl
  | flag s =>
    simp only [enter] at hq
    have h01 : t = (0, 0) ∧ r = false ∨ t = (1, 0) ∧ r = false := by
      obtain ⟨_, h1 | ⟨h1, _⟩⟩ := hv <;> rw [h1] at ht <;> simp only [tagOf, Option.some.injEq, Prod.mk.injEq] at ht <;>
        simp [← ht.1, ← ht.2]
    split at hq
    · rename_i h2
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h2
      rcases h01 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> subst h3
      · exact absurd h2.1 hn
      · exact absurd h2.2 hn
    · split at hq
      · rename_i h2
        rcases h01 with ⟨h3, h4⟩ | ⟨h3, _⟩ <;> subst h3
        · subst h4; exact enter_ctor (names := names) h hv (by simp only [enter]; exact hq) ht
        · exact absurd (by simpa using h2) hn
      · cases hq; exact same rfl
  | ref s =>
    obtain ⟨hs, hv⟩ := hv
    have ok := h.objs s hs
    simp only [enter] at hq
    split at hq
    · cases hq
    · rename_i hal
      have hal : Alive p s := alive_sound (by simpa using hal)
      split at hq
      · rename_i m hm
        have : t = m := by
          cases hi : (p.get s).immediate with
          | true =>
            obtain ⟨n, h1, h2⟩ := ok.imm hi
            rw [hv, h1] at ht; simp [tagOf] at ht; rw [← ht.1]; exact h2 m hm
          | false =>
            obtain ⟨a, c, ha, hc, h1⟩ := ok.tag hal hi m hm
            rw [hv, ha] at ht; simp [tagOf, hc] at ht; rw [← ht.1, h1]
        subst this
        split at hq
        · rename_i h2; exact absurd (by simpa using h2) hn
        · cases hq; exact same rfl
      · cases hq; exact same rfl

end

end Own
