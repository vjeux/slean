import Own.Rel

/-! # Closing, opening and giving away: the checker's own bookkeeping, the heap as it was -/

namespace Own

theorem VRel.mono {H α n n' w v} (h : VRel H α n w v) (hn : n ≤ n') : VRel H α n' w v := by
  unfold VRel at *
  split <;> simp_all
  all_goals omega

theorem Reach.sub {F F' : Nat → List V} (h : ∀ b x, V.ptr x ∈ F b → V.ptr x ∈ F' b) {a b} (hr : Reach F a b) :
    Reach F' a b := by
  induction hr with
  | refl => exact .refl _
  | step _ hm ih => exact .step ih (h _ _ hm)

theorem Below.sub {F F' : Nat → List V} (h : ∀ b x, V.ptr x ∈ F b → V.ptr x ∈ F' b) {a b} (hr : Below F a b) : Below F' a b := by
  obtain ⟨d, h1, h2⟩ := hr; exact ⟨d, h1.sub h, h _ _ h2⟩

theorem Heap.set_self {H : Heap} {a c} (h : H a = some c) : H.set a (some c) = H := by
  funext b; by_cases e : b = a
  · subst e; simp [h]
  · exact Heap.set_ne _ _ e

/-- What is known of an object stays so, when what it says of others does. -/
theorem ObjOk.ghost {H F F' rest α p q t o o'} (ok : ObjOk H F rest α p t o)
    (hi : o'.immediate = o.immediate) (hp : o'.persistent = o.persistent) (ho : o'.outer = o.outer)
    (ht : o'.tag = o.tag) (hs : o'.slots = o.slots) (hal : Alive q t → Alive p t)
    (hlen : p.objs.length ≤ q.objs.length) (hout : ∀ a, Prot H F rest a → Prot H F' rest a)
    (lend : ∀ l, l ∈ o'.lenders → l < q.objs.length ∧
      (Alive q l → ∀ a, α t = .ptr a → Kept H F' rest α l a))
    (opened : o'.opened = true → 0 < o'.own ∧
      ∀ a, α t = .ptr a → ∃ c, H a = some c ∧ c.count = 1 ∧ F' a = Lent o'.masked c.fields)
    (hk : o'.asked = o.asked ∧ o'.boxed = o.boxed := by exact ⟨rfl, rfl⟩)
    (hn : o'.once = true → (o.once = true ∨ o.opened = true) ∧ o.own ≤ o'.own := by
      first | exact fun h => ⟨.inl h, Nat.le_refl _⟩ | exact fun h => (by cases h)) :
    ObjOk H F' rest α q t o' where
  imm := by rw [hi, ht]; exact ok.imm
  pers := by rw [hp]; exact ok.pers
  outer := by rw [ho]; exact fun h a ha => hout a (ok.outer h a ha)
  lend := lend
  opened := opened
  tag := by rw [hi, ht]; exact fun h => ok.tag (hal h)
  slot := by
    rw [hs]; intro h i w hw
    obtain ⟨a, c, v, h1, h2, h3, h4, h5⟩ := ok.slot (hal h) i w hw
    exact ⟨a, c, v, h1, h2, h3, h4.mono hlen, h5⟩
  asked := by rw [hk.1]; exact ok.asked
  boxed := by rw [hk.2]; exact fun h => ok.boxed (hal h)
  once := fun h => by
    obtain ⟨h1, h2⟩ := hn h
    rcases h1 with h1 | h1
    · exact ⟨Nat.lt_of_lt_of_le (ok.once h1).1 h2, (ok.once h1).2⟩
    · refine ⟨Nat.lt_of_lt_of_le (ok.opened h1).1 h2, fun a ha => ?_⟩
      obtain ⟨c, hc, h3, _⟩ := (ok.opened h1).2 a ha; exact ⟨c, hc, h3⟩

theorem Lent.set {m : List Nat} {fs : List V} {i : Nat} {v} (h : fs[i]? = some v) :
    Lent (m.filter (· != i)) fs = (Lent m fs).set i v := by
  apply List.ext_getElem?; intro j
  rw [List.getElem?_set, Lent.length, Lent.get, Lent.get]
  have hl : i < fs.length := by
    rcases Nat.lt_or_ge i fs.length with h1 | h1
    · exact h1
    · rw [List.getElem?_eq_none h1] at h; cases h
  by_cases e : i = j
  · subst e; rw [List.getElem?_eq_getElem hl] at h; simp [hl]; exact Option.some.inj h
  · have : j ≠ i := fun e' => e e'.symm
    simp [e, this]

theorem Lent.cnt_filter {m : List Nat} {fs : List V} {i : Nat} {v} (h : fs[i]? = some v) (b) :
    cnt b (Lent (m.filter (· != i)) fs) ≤ cnt b (Lent m fs) + (if v = .ptr b then 1 else 0) := by
  rw [Lent.set h]
  have hl : i < (Lent m fs).length := by
    rw [Lent.length]
    rcases Nat.lt_or_ge i fs.length with h1 | h1
    · exact h1
    · rw [List.getElem?_eq_none h1] at h; cases h
  have := cnt_set (a := b) (w := v) (List.getElem?_eq_getElem hl)
  omega

theorem Lent.sub {m m' : List Nat} {fs : List V} (h : ∀ i, i ∈ m' → i ∈ m) {x} (hx : V.ptr x ∈ Lent m fs) :
    V.ptr x ∈ Lent m' fs := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
  rw [Lent.get] at hi
  by_cases e : i ∈ m
  · simp only [e, ite_true] at hi
    cases hf : fs[i]? with
    | none => rw [hf] at hi; cases hi
    | some v => rw [hf] at hi; cases hi
  · simp only [e, ite_false] at hi
    have e' : i ∉ m' := fun h' => e (h i h')
    exact List.mem_iff_getElem?.2 ⟨i, by rw [Lent.get]; simp [e', hi]⟩

theorem Lent.mem_of {m : List Nat} {fs : List V} {i : Nat} {v} (h : fs[i]? = some v) (hm : i ∉ m) : v ∈ Lent m fs :=
  List.mem_iff_getElem?.2 ⟨i, by rw [Lent.get]; simp [hm, h]⟩

/-- What the function may do to its own bookkeeping, given that it holds the one reference to `s`: change
what is counted of `s`. -/
theorem Sat.at_one' {P : Prog} {H : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {gv gv' : List V}
    {α : Nat → V} {e : Env} {p q : St} (h : Sat P H F top W gv α e p) {s a c} {F2 : List V}
    (hs : s < p.objs.length) (ha : α s = .ptr a) (hc : H a = some c) (h1 : c.count = 1) (ho : 0 < (p.get s).own)
    (hm : Masked F2 c.fields) (hlen : q.objs.length = p.objs.length) (henv : q.env = p.env)
    (hle : ∀ b, (∃ d, H b = some d ∧ d.count = 0) ∨
      cnt b F2 + held q α b + cnt b gv' ≤ cnt b (F a) + held p α b + cnt b gv)
    (hgv : ∀ b, W.priv b → V.ptr b ∉ gv')
    (hsub : ∀ b, W.priv b → cnt b F2 ≤ cnt b (F a)) (hun : ∀ t, (q.get t).untouched = (p.get t).untouched)
    (hq : F2 ≠ c.fields → (q.get s).opened = true)
    (hop : ∀ t, t ≠ s → (p.get t).opened = true → (q.get t).opened = true)
    (hoq : ∀ t, (q.get t).opened = true → 0 < (q.get t).own)
    (hobj : ∀ t, t < p.objs.length → ObjOk H (upd F a F2) W.rest α q t (q.get t)) :
    Sat P H (upd F a F2) top W gv' α e q ∧ Adv W H F H (upd F a F2) := by
  have one := h.one hs ha hc h1 ho
  have hf : ∀ b d, H b = some d → upd F a F2 b ≠ d.fields →
      W.priv b ∧ (∀ s, s < q.objs.length → α s ≠ .ptr b) ∨ ∃ t, (q.get t).opened = true ∧ α t = .ptr b := by
    intro b d hb hne
    by_cases e : b = a
    · subst e; rw [hc] at hb; cases hb
      exact .inr ⟨s, hq (by simpa using hne), ha⟩
    · rw [upd_ne _ _ e] at hne
      rcases h.full b d hb hne with h2 | ⟨t, h2, h3⟩
      · exact .inl (by rw [hlen]; exact h2)
      · refine .inr ⟨t, hop t (fun e' => e ?_) h2, h3⟩
        subst e'; rw [ha] at h3; cases h3; rfl
  have hheld : ∀ b t, (q.get t).opened = true → α t = .ptr b → 0 < held q α b := by
    intro b t h2 h3
    have hl : t < q.objs.length := by
      rcases Nat.lt_or_ge t q.objs.length with h1 | h1
      · exact h1
      · rw [q.get_ge h1] at h2; simp at h2
    have := held_ge hl h3; have := hoq t h2; omega
  have hinv : HInv H (upd F a F2) top fun b => W.rest b + held q α b + cnt b gv' := by
    have := h.inv.change (held' := fun b => W.rest b + held q α b + cnt b gv') (c' := c) hc (by omega) rfl hm
      (fun b => (hle b).imp_right fun h2 => by omega)
      (fun hne => by have := hheld a s (hq hne) ha; omega)
      (fun b d hb hd hne => by
        rcases hf b d hd (by rw [upd_ne _ _ hb]; exact hne) with h2 | ⟨t, h2, h3⟩
        · have := (h.priv b h2.1).2.1; omega
        · have := hheld b t h2 h3; omega)
    rwa [Heap.set_self hc] at this
  refine ⟨⟨hinv, hf, ?_, ?_, h.const, ?_⟩, ?_, fun _ _ => rfl⟩
  · rw [henv, hlen]; exact h.env
  · rw [hlen]; exact hobj
  · intro b hb
    obtain ⟨h2, h3, h4, h5, h6⟩ := h.priv b hb
    refine ⟨?_, h3, h4, hgv b hb, by rw [hlen]; intro t ht e; rw [hun t]; exact h6 t ht e⟩
    have h7 := refs_upd (F := F) F2 (h.inv.lt hc) b
    have := hsub b hb; omega
  · intro b hp d hd
    have e : b ≠ a := fun e => by
      subst e; exact not_prot h.inv h.rest_le hc (by omega) one.2.1 one.2.2.1 hp
    exact ⟨upd_ne _ _ e, d, hd, rfl, rfl, Iff.rfl, rfl⟩

theorem Sat.at_one {P : Prog} {H : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {gv : List V}
    {α : Nat → V} {e : Env} {p q : St} (h : Sat P H F top W gv α e p) {s a c} {F2 : List V}
    (hs : s < p.objs.length) (ha : α s = .ptr a) (hc : H a = some c) (h1 : c.count = 1) (ho : 0 < (p.get s).own)
    (hm : Masked F2 c.fields) (hlen : q.objs.length = p.objs.length) (henv : q.env = p.env)
    (hle : ∀ b, (∃ d, H b = some d ∧ d.count = 0) ∨ cnt b F2 + held q α b ≤ cnt b (F a) + held p α b)
    (hsub : ∀ b, W.priv b → cnt b F2 ≤ cnt b (F a)) (hun : ∀ t, (q.get t).untouched = (p.get t).untouched)
    (hq : F2 ≠ c.fields → (q.get s).opened = true)
    (hop : ∀ t, t ≠ s → (p.get t).opened = true → (q.get t).opened = true)
    (hoq : ∀ t, (q.get t).opened = true → 0 < (q.get t).own)
    (hobj : ∀ t, t < p.objs.length → ObjOk H (upd F a F2) W.rest α q t (q.get t)) :
    Sat P H (upd F a F2) top W gv α e q ∧ Adv W H F H (upd F a F2) :=
  h.at_one' hs ha hc h1 ho hm hlen henv (fun b => (hle b).imp_right fun h => by omega)
    (fun b hb => (h.priv b hb).2.2.2.1) hsub hun hq hop hoq hobj

theorem Sat.trans' {P W H F H1 F1 H2 F2 top gv α e p} (h : Sat P H F top W gv α e p)
    (a1 : Adv W H F H1 F1) (a2 : Adv W H1 F1 H2 F2) : Adv W H F H2 F2 := Adv.trans h a1 a2

/-- What a step of the bookkeeping leaves as it was: the variables, and which other objects are opened. -/
structure Same (p q : St) : Prop where
  env : q.env = p.env
  len : q.objs.length = p.objs.length
  opened : ∀ t, (q.get t).opened = true → (p.get t).opened = true
  untouched : ∀ t, (q.get t).untouched = (p.get t).untouched

theorem Same.refl (p) : Same p p := ⟨rfl, rfl, fun _ h => h, fun _ => rfl⟩
theorem Same.trans {p q r} (a : Same p q) (b : Same q r) : Same p r :=
  ⟨b.env.trans a.env, b.len.trans a.len, fun t h => a.opened t (b.opened t h),
    fun t => (b.untouched t).trans (a.untouched t)⟩

theorem giveBack_ok {P : Prog} {H : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {gv : List V}
    {α : Nat → V} {e : Env} {p q : St} {s i} (h : Sat P H F top W gv α e p) (hg : giveBack p s i = .ok q) :
    ∃ F', Sat P H F' top W gv α e q ∧ Adv W H F H F' ∧ Same p q ∧ (q.get s).opened = true ∧
      ∀ t, t ≠ s → (q.get t).opened = (p.get t).opened := by
  unfold giveBack at hg
  simp only at hg
  split at hg
  · cases hg
  · rename_i hop
    have hop : (p.get s).opened = true := by simpa using hop
    have hs := h.opened_lt hop
    have okS := h.objs s hs
    have aliveS : Alive p s := .base (by have := h.opened_own hop; simp [Obj.base, this])
    -- it has a known field, so it is an object
    obtain ⟨a, ha⟩ : ∃ a, α s = .ptr a := by
      split at hg
      · rename_i hsl; obtain ⟨a, _, _, ha, _⟩ := okS.slot aliveS i _ hsl; exact ⟨a, ha⟩
      · rename_i hsl; obtain ⟨a, _, _, ha, _⟩ := okS.slot aliveS i _ hsl; exact ⟨a, ha⟩
      · cases hg
    obtain ⟨c, hc, h1, hF, hown, one⟩ := h.opened_one hop ha
    -- the object `s` with one field less lent; `q`: the state, in which it is so
    have key : ∀ (q : St) (v : V), c.fields[i]? = some v → q.env = p.env → q.objs.length = p.objs.length →
        q.get s = { p.get s with masked := (p.get s).masked.filter (· != i) } →
        (∀ t, t ≠ s → (q.get t).opened = (p.get t).opened ∧ (q.get t).immediate = (p.get t).immediate ∧
          (q.get t).persistent = (p.get t).persistent ∧ (q.get t).outer = (p.get t).outer ∧
          (q.get t).tag = (p.get t).tag ∧ (q.get t).slots = (p.get t).slots ∧
          ((p.get t).opened = true → (q.get t).own = (p.get t).own ∧ (q.get t).masked = (p.get t).masked) ∧ (Alive q t → Alive p t) ∧
          ∀ l, l ∈ (q.get t).lenders → l ∈ (p.get t).lenders ∨ (l = s ∧ α t = v)) →
        (∀ t, (q.get t).untouched = (p.get t).untouched) → (∀ t, (q.get t).asked = (p.get t).asked ∧ (q.get t).boxed = (p.get t).boxed) →
        (∀ t, (q.get t).once = true → (p.get t).once = true ∧ (p.get t).own ≤ (q.get t).own) →
        (∀ b, (∃ d, H b = some d ∧ d.count = 0) ∨
          held q α b + (if v = .ptr b then 1 else 0) ≤ held p α b) →
        (∀ b, W.priv b → v ≠ .ptr b) →
        ∃ F', Sat P H F' top W gv α e q ∧ Adv W H F H F' ∧ Same p q ∧ (q.get s).opened = true ∧
          ∀ t, t ≠ s → (q.get t).opened = (p.get t).opened := by
      intro q v hv henv hlen hqs hqt hun hask honce hheld hvt
      have hsub : ∀ b x, V.ptr x ∈ F b →
          V.ptr x ∈ upd F a (Lent ((p.get s).masked.filter (· != i)) c.fields) b := by
        intro b x hx
        by_cases e : b = a
        · subst e; rw [hF] at hx; simp only [upd_same]
          exact Lent.sub (fun j hj => (List.mem_filter.1 hj).1) hx
        · rwa [upd_ne _ _ e]
      have hout : ∀ b, Prot H F W.rest b →
          Prot H (upd F a (Lent ((p.get s).masked.filter (· != i)) c.fields)) W.rest b := by
        rintro b ⟨r, h2, h3⟩; exact ⟨r, h2, h3.sub hsub⟩
      have hal : ∀ t, Alive q t → Alive p t := by
        intro t ht
        by_cases e : t = s
        · subst e; exact aliveS
        · exact (hqt t e).2.2.2.2.2.2.2.1 ht
      have hopq : (q.get s).opened = true := by rw [hqs]; exact hop
      have res := h.at_one (q := q) (F2 := Lent ((p.get s).masked.filter (· != i)) c.fields) hs ha hc h1
        (by omega) (Lent.masked _ _) hlen henv
        (fun b => by
          rcases hheld b with h2 | h2
          · exact .inl h2
          · refine .inr ?_
            have := Lent.cnt_filter (m := (p.get s).masked) hv b
            rw [hF]; omega)
        (fun b hb => by
          have := Lent.cnt_filter (m := (p.get s).masked) hv b
          rw [hF]; simp [hvt b hb] at this; exact this) hun
        (fun _ => hopq)
        (fun t e ht => by rw [(hqt t e).1]; exact ht)
        (fun t ht => by
          by_cases e : t = s
          · subst e; rw [hqs]; show 0 < (p.get t).own; omega
          · have := hqt t e
            rw [this.1] at ht; rw [(this.2.2.2.2.2.2.1 ht).1]
            have := (h.objs t (h.opened_lt ht)).opened ht; exact this.1)
        (fun t ht => by
          by_cases e : t = s
          · subst e; rw [hqs]
            refine okS.ghost rfl rfl rfl rfl rfl (hal t) (by omega) hout ?_ ?_
            · intro l hl
              obtain ⟨h2, h3⟩ := okS.lend l hl
              refine ⟨by omega, fun h4 b hb => ?_⟩
              exact (h3 (hal l h4) b hb).imp (fun ⟨d, hd, hr⟩ => ⟨d, hd, hr.sub hsub⟩) (hout b)
            · intro _
              exact ⟨by show 0 < (p.get t).own; omega, fun b hb => by rw [ha] at hb; cases hb; exact ⟨c, hc, h1, by simp⟩⟩
          · have hq := hqt t e
            refine (h.objs t ht).ghost hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1 (hal t) (by omega) hout
              ?_ ?_ (hask t) (fun h2 => ⟨.inl (honce t h2).1, (honce t h2).2⟩)
            · intro l hl
              rcases hq.2.2.2.2.2.2.2.2 l hl with h2 | ⟨h2, h3⟩
              · obtain ⟨h4, h5⟩ := (h.objs t ht).lend l h2
                refine ⟨by omega, fun h6 b hb => ?_⟩
                exact (h5 (hal l h6) b hb).imp (fun ⟨d, hd, hr⟩ => ⟨d, hd, hr.sub hsub⟩) (hout b)
              · subst h2
                refine ⟨by omega, fun _ b hb => .inl ⟨a, ha, .field ?_⟩⟩
                simp only [upd_same]
                refine Lent.mem_of (by rw [hv, ← h3, hb]) ?_
                intro hm; have := (List.mem_filter.1 hm).2; simp at this
            · intro h2
              rw [hq.1] at h2
              obtain ⟨h3, h4⟩ := (h.objs t ht).opened h2
              refine ⟨by rw [(hq.2.2.2.2.2.2.1 h2).1]; exact h3, fun b hb => ?_⟩
              obtain ⟨d, hd, h4, h5⟩ := h4 b hb
              have hba : b ≠ a := fun e' => by
                subst e'
                have := held_ge2 hs ht (Ne.symm e) ha hb; omega
              exact ⟨d, hd, h4, by rw [upd_ne _ _ hba, h5, (hq.2.2.2.2.2.2.1 h2).2]⟩)
      exact ⟨_, res.1, res.2, ⟨henv, hlen, fun t ht => by
        by_cases e : t = s
        · subst e; exact hop
        · rwa [(hqt t e).1] at ht, hun⟩, hopq, fun t e => (hqt t e).1⟩
    -- the three cases of the field
    split at hg
    · rename_i r hsl
      obtain ⟨a', c', v, ha', hc', hv, hr, _⟩ := okS.slot aliveS i _ hsl
      rw [ha] at ha'; cases ha'; rw [hc] at hc'; cases hc'
      obtain ⟨hrl, hvr⟩ := hr
      have hself : ∀ (o : Obj) t, t ≠ s → (p.setObj s o).get t = p.get t := fun o t e => p.get_setObj_ne e
      split at hg
      · cases hg
      · rename_i hrs
        split at hg
        · -- a scalar, or a persistent object
          rename_i hip
          cases hg
          refine key _ v hv rfl (by simp) (by rw [p.get_setObj_same hs]) ?_ (p.untouched_setObj rfl) (p.asked_setObj ⟨rfl, rfl⟩)
            (p.once_setObj fun h2 => ⟨h2, Nat.le_refl _⟩) ?_
            (fun b hb hb' => ?_)
          · intro t e
            rw [hself _ t e]
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, ?_, fun l hl => .inl hl⟩
            refine Alive.mono (p := p) ?_ ?_
            · intro t' h2
              by_cases e' : t' = s
              · subst e'; exact aliveS
              · rw [hself _ t' e'] at h2; exact .base h2
            · intro t' l h2 _ h3
              by_cases e' : t' = s
              · subst e'; exact aliveS
              · rw [hself _ t' e'] at h2; exact .lent h2 h3
          · intro b
            have h2 := held_setObj (p := p) (α := α) (o := { p.get s with
              masked := (p.get s).masked.filter (· != i) }) (a := b) hs
            by_cases e : v = .ptr b
            · left
              simp only [Bool.or_eq_true] at hip
              rcases hip with hip | hip
              · obtain ⟨n, hn, _⟩ := (h.objs r hrl).imm hip; rw [← hvr, e] at hn; cases hn
              · exact (h.objs r hrl).pers hip b (by rw [← hvr, e])
            · right; simp only [e, ite_false]; split at h2 <;> simp_all <;> omega
          · obtain ⟨_, _, ⟨d, hd, h0⟩, _⟩ := h.priv b hb
            simp only [Bool.or_eq_true] at hip
            rcases hip with hip | hip
            · obtain ⟨n, hn, _⟩ := (h.objs r hrl).imm hip; rw [← hvr, hb'] at hn; cases hn
            · obtain ⟨d', hd', h1'⟩ := (h.objs r hrl).pers hip b (by rw [← hvr, hb'])
              rw [hd] at hd'; cases hd'; exact h0 h1'
        · split at hg
          · cases hg
          · -- a counted object: the reference goes back into the field
            rename_i hip hno
            cases hg
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hno hip
            obtain ⟨⟨hno, hno0⟩, hnu⟩ := hno
            have hno := And.intro (And.intro hno hno0) hnu
            have hget : ∀ t, t ≠ s → t ≠ r → ∀ o o', ((p.setObj r o).setObj s o').get t = p.get t := by
              intro t e e' o o'; rw [St.get_setObj_ne _ e, St.get_setObj_ne _ e']
            have hgr : ∀ o o', ((p.setObj r o).setObj s o').get r = o := by
              intro o o'; rw [St.get_setObj_ne _ (fun e => hrs e), p.get_setObj_same hrl]
            have hgs : ∀ o o', ((p.setObj r o).setObj s o').get s = o' := by
              intro o o'; rw [St.get_setObj_same _ (by simpa using hs)]
            have aliveR : Alive p r := .base (by simp [Obj.base]; omega)
            refine key _ v hv rfl (by simp) (hgs _ _) ?_ (fun t => ?_) (fun t => ?_) (fun t h2 => ?_) ?_ (fun b hb hb' => by
              have := (h.priv b hb).2.2.2.2 r hrl (by rw [← hvr, hb']); rw [hno.2] at this; cases this)
            · intro t e
              have hal : Alive ((p.setObj r { p.get r with own := (p.get r).own - 1, lenders := s :: (p.get r).lenders, once := false
                    }).setObj s { p.get s with masked := (p.get s).masked.filter (· != i) }) t → Alive p t := by
                refine Alive.mono (p := p) ?_ ?_
                · intro t' h2
                  by_cases e1 : t' = s
                  · subst e1; exact aliveS
                  · by_cases e2 : t' = r
                    · subst e2; exact aliveR
                    · rw [hget t' e1 e2] at h2; exact .base h2
                · intro t' l h2 _ h3
                  by_cases e1 : t' = s
                  · subst e1; exact aliveS
                  · by_cases e2 : t' = r
                    · subst e2; exact aliveR
                    · rw [hget t' e1 e2] at h2; exact .lent h2 h3
              by_cases e2 : t = r
              · subst e2
                refine ⟨by rw [hgr], by rw [hgr], by rw [hgr], by rw [hgr], by rw [hgr], by rw [hgr], ?_, hal, ?_⟩
                · intro h2; rw [hno.1.1] at h2; cases h2
                · intro l hl; rw [hgr] at hl
                  rcases List.mem_cons.1 hl with h2 | h2
                  · exact .inr ⟨h2, hvr.symm⟩
                  · exact .inl h2
              · refine ⟨by rw [hget t e e2], by rw [hget t e e2], by rw [hget t e e2], by rw [hget t e e2],
                  by rw [hget t e e2], by rw [hget t e e2], fun _ => by rw [hget t e e2]; exact ⟨rfl, rfl⟩, hal, ?_⟩
                intro l hl; rw [hget t e e2] at hl; exact .inl hl
            · exact (St.untouched_setObj _ (by rw [p.get_setObj_ne (fun e => hrs e.symm)]) t).trans (p.untouched_setObj (by rfl) t)
            · have h2 := St.asked_setObj (p.setObj r { p.get r with own := (p.get r).own - 1, lenders := s :: (p.get r).lenders, once := false })
                (s := s) (o := { p.get s with masked := (p.get s).masked.filter (· != i) })
                (by rw [p.get_setObj_ne (fun e => hrs e.symm)]; exact ⟨rfl, rfl⟩) t
              have h3 := p.asked_setObj (s := r) (o := { p.get r with own := (p.get r).own - 1, lenders := s :: (p.get r).lenders, once := false }) ⟨rfl, rfl⟩ t
              exact ⟨h2.1.trans h3.1, h2.2.trans h3.2⟩
            · by_cases e2 : t = r
              · subst e2; rw [hgr] at h2; cases h2
              · by_cases e1 : t = s
                · subst e1; rw [hgs] at h2 ⊢; exact ⟨h2, Nat.le_refl _⟩
                · rw [hget t e1 e2] at h2 ⊢; exact ⟨h2, Nat.le_refl _⟩
            · intro b
              right
              have h2 := held_setObj (p := p) (α := α) (s := r) (o := { p.get r with
                own := (p.get r).own - 1, lenders := s :: (p.get r).lenders, once := false }) (a := b) hrl
              have h3 := held_setObj (p := p.setObj r { p.get r with
                own := (p.get r).own - 1, lenders := s :: (p.get r).lenders, once := false }) (α := α) (s := s)
                (o := { p.get s with masked := (p.get s).masked.filter (· != i) }) (a := b) (by simpa using hs)
              rw [p.get_setObj_ne (fun e => hrs e.symm)] at h3
              rw [hvr]
              have h4 : (if α s = .ptr b then ({ p.get s with masked := (p.get s).masked.filter (· != i) } : Obj).own
                  else 0) = if α s = .ptr b then (p.get s).own else 0 := rfl
              rw [h4] at h3
              split at h2 <;> simp_all <;> omega
    · -- a number
      rename_i k hsl
      obtain ⟨a', c', v, ha', hc', hv, hr, _⟩ := okS.slot aliveS i _ hsl
      rw [ha] at ha'; cases ha'; rw [hc] at hc'; cases hc'
      have hnp : ∀ b, v ≠ .ptr b := by
        intro b e; subst e
        cases k <;> simp [VRel, isPtr] at hr
      cases hg
      refine key _ v hv rfl (by simp) (by rw [p.get_setObj_same hs]) ?_ (p.untouched_setObj rfl) (p.asked_setObj ⟨rfl, rfl⟩)
            (p.once_setObj fun h2 => ⟨h2, Nat.le_refl _⟩) ?_
        (fun b _ hb => absurd hb (hnp b))
      · intro t e
        rw [p.get_setObj_ne e]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, ?_, fun l hl => .inl hl⟩
        refine Alive.mono (p := p) ?_ ?_
        · intro t' h2
          by_cases e' : t' = s
          · subst e'; exact aliveS
          · rw [p.get_setObj_ne e'] at h2; exact .base h2
        · intro t' l h2 _ h3
          by_cases e' : t' = s
          · subst e'; exact aliveS
          · rw [p.get_setObj_ne e'] at h2; exact .lent h2 h3
      · intro b
        have h2 := held_setObj (p := p) (α := α) (o := { p.get s with
          masked := (p.get s).masked.filter (· != i) }) (a := b) hs
        right; simp only [hnp b, ite_false]; split at h2 <;> simp_all <;> omega
    · cases hg

theorem bind_ok {β γ} {x : R β} {f : β → R γ} {q} (h : (x >>= f) = .ok q) : ∃ y, x = .ok y ∧ f y = .ok q := by
  cases x with
  | error e => cases h
  | ok y => exact ⟨y, rfl, h⟩

section
variable {P : Prog} {H : Heap} {W : Outside} {top : Nat} {α : Nat → V} {e : Env}

theorem St.setObj_get (p : St) (s) : p.setObj s (p.get s) = p := by
  simp only [St.setObj, St.get, List.getD]
  have : p.objs.set s ((p.objs[s]?).getD {}) = p.objs := by
    apply List.ext_getElem?; intro i
    rw [List.getElem?_set]
    by_cases h : s = i
    · subst h
      by_cases h2 : s < p.objs.length
      · simp [h2]
      · simp [h2]
    · simp [h]
  rw [this]

theorem held_setObj_own {p : St} {α s o} (ho : o.own = (p.get s).own) (b) : held (p.setObj s o) α b = held p α b := by
  rcases Nat.lt_or_ge s p.objs.length with h | h
  · have := held_setObj (p := p) (α := α) (o := o) (a := b) h
    rw [ho] at this; omega
  · refine held_eq (by simp) (fun t ht => ?_) b
    rw [p.get_setObj_ne (by omega)]

/-- An opened object none of whose fields is lent is an ordinary one, held once. -/
theorem unopen_ok {F gv} {p : St} {s} (h : Sat P H F top W gv α e p) (hop : (p.get s).opened = true) (hm : (p.get s).masked = []) :
    Sat P H F top W gv α e (p.setObj s { p.get s with opened := false, once := true }) ∧
      Same p (p.setObj s { p.get s with opened := false, once := true }) := by
  have hg : ∀ t, ((p.setObj s { p.get s with opened := false, once := true }).get t).opened = true →
      (p.get t).opened = true ∧ t ≠ s := by
    intro t ht
    rw [St.get_setObj] at ht
    split at ht
    · simp at ht
    · rename_i h2
      refine ⟨ht, fun e => h2 ⟨e, ?_⟩⟩
      subst e; exact h.opened_lt ht
  have hal : ∀ t, Alive (p.setObj s { p.get s with opened := false, once := true }) t → Alive p t := by
    intro t; refine Alive.mono (p := p) ?_ ?_
    · intro t' h2; rw [St.get_setObj] at h2; split at h2
      · rename_i h3; rw [h3.1]; exact .base (by simpa [Obj.base] using h2)
      · exact .base h2
    · intro t' l h2 _ h3; rw [St.get_setObj] at h2; split at h2
      · rename_i h4; rw [h4.1]; exact .lent h2 h3
      · exact .lent h2 h3
  refine ⟨⟨h.inv.congr fun b => by rw [held_setObj_own (by rfl)], ?_, ?_, ?_, h.const, ?_⟩, rfl, by simp,
    fun t ht => (hg t ht).1, p.untouched_setObj rfl⟩
  · intro b d hb hne
    rcases h.full b d hb hne with h2 | ⟨t, h2, h3⟩
    · exact .inl (by simpa using h2)
    · by_cases e : t = s
      · subst e
        obtain ⟨c, h6, _, h7⟩ := ((h.objs t (h.opened_lt h2)).opened h2).2 b h3
        rw [hb] at h6; cases h6
        rw [hm, Lent.nil] at h7; exact absurd h7 hne
      · exact .inr ⟨t, by rw [p.get_setObj_ne e]; exact h2, h3⟩
  · simpa using h.env
  · intro t ht
    simp only [St.len_setObj] at ht
    have ok := h.objs t ht
    have hl : ∀ l, l ∈ (p.get t).lenders → l < (p.setObj s { p.get s with opened := false, once := true }).objs.length ∧
        (Alive (p.setObj s { p.get s with opened := false, once := true }) l → ∀ a, α t = .ptr a → Kept H F W.rest α l a) := fun l hl => by
      obtain ⟨h2, h3⟩ := ok.lend l hl; exact ⟨by simpa using h2, fun h4 => h3 (hal l h4)⟩
    by_cases e : t = s
    · subst e; rw [p.get_setObj_same ht]
      exact ok.ghost rfl rfl rfl rfl rfl (hal t) (by simp) (fun _ h => h) hl (fun h => by simp at h) ⟨rfl, rfl⟩ fun _ => ⟨.inr hop, Nat.le_refl _⟩
    · rw [p.get_setObj_ne e]
      exact ok.ghost rfl rfl rfl rfl rfl (hal t) (by simp) (fun _ h => h) hl ok.opened
  · intro b hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.priv b hb
    exact ⟨h1, h2, h3, h4, fun t ht e => (p.untouched_setObj (by rfl) t).trans (h5 t (by simpa using ht) e)⟩

theorem close_ok (n) :
    (∀ {F gv} {p q : St} {s}, Sat P H F top W gv α e p → close n p s = .ok q →
      ∃ F', Sat P H F' top W gv α e q ∧ Adv W H F H F' ∧ Same p q ∧ (q.get s).opened = false) ∧
    (∀ {F gv is} {p q : St} {s}, Sat P H F top W gv α e p → closeFields n is p s = .ok q →
      ∃ F', Sat P H F' top W gv α e q ∧ Adv W H F H F' ∧ Same p q ∧ ((p.get s).opened = true → (q.get s).opened = true)) ∧
    (∀ {F gv w} {p q : St}, Sat P H F top W gv α e p → closeV' n p w = .ok q →
      ∃ F', Sat P H F' top W gv α e q ∧ Adv W H F H F' ∧ Same p q) := by
  induction n with
  | zero => exact ⟨fun _ h => by simp [close] at h, fun _ h => by simp [closeFields] at h,
      fun _ h => by simp [closeV'] at h⟩
  | succ n ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro F gv p q s h hq
      unfold close at hq
      split at hq
      · rename_i hop
        simp only [bind, Except.bind] at hq
        split at hq
        · cases hq
        · rename_i p1 h1
          obtain ⟨F1, s1, a1, m1, hop1⟩ := ih.2.1 h h1
          split at hq
          · rename_i hm
            cases hq
            obtain ⟨s2, m2⟩ := unopen_ok (s := s) s1 (hop1 hop) hm
            refine ⟨F1, s2, a1, m1.trans m2, ?_⟩
            rw [St.get_setObj]; split
            · rfl
            · rename_i h2
              have : p1.objs.length ≤ s := by
                rcases Nat.lt_or_ge s p1.objs.length with h3 | h3
                · exact absurd ⟨rfl, h3⟩ h2
                · exact h3
              rw [p1.get_ge this]
          · cases hq
      · rename_i ho
        cases hq
        exact ⟨F, h, .refl .., .refl _, by simpa using ho⟩
    · intro F gv is p q s h hq
      cases is with
      | nil => simp only [closeFields] at hq; cases hq; exact ⟨F, h, .refl .., .refl _, id⟩
      | cons i is =>
        simp only [closeFields] at hq
        obtain ⟨p1, h1, hq⟩ := bind_ok hq
        obtain ⟨p2, h2, hq⟩ := bind_ok hq
        obtain ⟨F1, s1, a1, m1⟩ := ih.2.2 h h1
        obtain ⟨F2, s2, a2, m2, hop2, _⟩ := giveBack_ok s1 h2
        obtain ⟨F3, s3, a3, m3, hop3⟩ := ih.2.1 s2 hq
        exact ⟨F3, s3, h.trans' a1 (s1.trans' a2 a3), m1.trans (m2.trans m3), fun _ => hop3 hop2⟩
    · intro F gv w p q h hq
      match w, hq with
      | some (.ref r), hq =>
        simp only [closeV'] at hq
        obtain ⟨F1, s1, a1, m1, _⟩ := ih.1 h hq; exact ⟨F1, s1, a1, m1⟩
      | none, hq | some (.imm _), hq | some (.flag _), hq | some .gone, hq =>
        simp only [closeV'] at hq; cases hq; exact ⟨F, h, .refl .., .refl _⟩

/-! ## Forgetting -/

theorem get_map (p : St) (f : Obj → Obj) (hf : f {} = {}) (s) :
    ({ p with objs := p.objs.map f } : St).get s = f (p.get s) := by
  simp only [St.get, List.getD, List.getElem?_map]
  cases p.objs[s]? <;> simp [hf]

theorem tidy_get (p : St) (s) :
    (tidy p).get s = { p.get s with lenders := (p.get s).lenders.filter fun l => !(p.get l).opened } := by
  unfold tidy; exact get_map p _ rfl s

@[simp] theorem tidy_len (p : St) : (tidy p).objs.length = p.objs.length := by simp [tidy]
@[simp] theorem tidy_env (p : St) : (tidy p).env = p.env := rfl

/-- After `tidy`, no opened object is said to keep another alive. -/
def NoDeps (p : St) : Prop := ∀ s, (p.get s).opened = true → ∀ t, s ∉ (p.get t).lenders

theorem tidy_nodeps (p : St) : NoDeps (tidy p) := by
  intro s hs t hm
  rw [tidy_get] at hs hm
  have := (List.mem_filter.1 hm).2
  simp at this; simp at hs; rw [hs] at this; cases this

theorem tidy_ok {F gv} {p : St} (h : Sat P H F top W gv α e p) :
    Sat P H F top W gv α e (tidy p) ∧ Same p (tidy p) := by
  have hal : ∀ t, Alive (tidy p) t → Alive p t := by
    intro t; refine Alive.mono (p := p) ?_ ?_
    · intro t' h2; rw [tidy_get] at h2; exact .base h2
    · intro t' l h2 _ h3; rw [tidy_get] at h2; exact .lent (List.mem_filter.1 h2).1 h3
  refine ⟨⟨h.inv.congr fun b => ?_, ?_, by simpa using h.env, ?_, h.const, ?_⟩, rfl, by simp, ?_, fun t => by rw [tidy_get]⟩
  · rw [held_eq (p := p) (by simp) fun s _ => by rw [tidy_get]]
  · intro b d hb hne
    exact (h.full b d hb hne).imp (fun h1 => by simpa using h1)
      fun ⟨t, h2, h3⟩ => ⟨t, by rw [tidy_get]; exact h2, h3⟩
  · intro t ht
    simp only [tidy_len] at ht
    have ok := h.objs t ht
    rw [tidy_get]
    refine ok.ghost rfl rfl rfl rfl rfl (hal t) (by simp) (fun _ h => h) ?_ ok.opened
    intro l hl
    obtain ⟨h2, h3⟩ := ok.lend l (List.mem_filter.1 hl).1
    exact ⟨by simpa using h2, fun h4 => h3 (hal l h4)⟩
  · intro b hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.priv b hb
    exact ⟨h1, h2, h3, h4, fun t ht e => by rw [tidy_get]; exact h5 t (by simpa using ht) e⟩
  · intro t ht; rw [tidy_get] at ht; exact ht

/-- `q` is `p`, but for some objects that aren't known to be held once any more. -/
structure Shared (p q : St) : Prop where
  env : q.env = p.env
  len : q.objs.length = p.objs.length
  get : ∀ t, q.get t = { p.get t with once := (q.get t).once }
  once : ∀ t, (q.get t).once = true → (p.get t).once = true

theorem Shared.refl (p) : Shared p p := ⟨rfl, rfl, fun _ => rfl, fun _ h => h⟩
theorem Shared.trans {p q r} (a : Shared p q) (b : Shared q r) : Shared p r :=
  ⟨b.env.trans a.env, b.len.trans a.len, fun t => by rw [b.get t, a.get t], fun t h => a.once t (b.once t h)⟩

theorem Shared.same {p q} (h : Shared p q) : Same p q :=
  ⟨h.env, h.len, fun t h1 => by rw [h.get t] at h1; exact h1, fun t => by rw [h.get t]⟩

theorem Shared.nodeps {p q} (h : Shared p q) (hd : NoDeps p) : NoDeps q := by
  intro s hs t hm; rw [h.get] at hs hm; exact hd s hs t hm

theorem Shared.alive {p q} (h : Shared p q) {t} : Alive q t ↔ Alive p t := by
  constructor <;> intro h1
  · refine Alive.mono (p := p) (fun s h2 => ?_) (fun s l h2 _ h3 => ?_) h1
    · rw [h.get s] at h2; exact .base h2
    · rw [h.get s] at h2; exact .lent h2 h3
  · refine Alive.mono (p := q) (fun s h2 => .base ?_) (fun s l h2 _ h3 => .lent ?_ h3) h1
    · rw [h.get s]; exact h2
    · rw [h.get s]; exact h2

theorem Shared.ok {F gv} {p q : St} (hs : Shared p q) (h : Sat P H F top W gv α e p) : Sat P H F top W gv α e q := by
  have g := hs.get
  have hlen := hs.len
  refine ⟨h.inv.congr fun b => by rw [held_eq hs.len fun s _ => by rw [g s]], fun b d hb hne => ?_, by rw [hs.env, hs.len]; exact h.env,
    fun t ht => ?_, h.const, fun b hb => ?_⟩
  · exact (h.full b d hb hne).imp (fun h1 => by rw [hs.len]; exact h1) fun ⟨t, h2, h3⟩ => ⟨t, by rw [g t]; exact h2, h3⟩
  · rw [hs.len] at ht
    refine (h.objs t ht).ghost (by rw [g t]) (by rw [g t]) (by rw [g t]) (by rw [g t]) (by rw [g t]) hs.alive.1 (by omega) (fun _ h => h) ?_ ?_
      (by rw [g t]; exact ⟨rfl, rfl⟩) fun h1 => ⟨.inl (hs.once t h1), by rw [g t]; exact Nat.le_refl _⟩
    · intro l hl; rw [g t] at hl
      obtain ⟨h2, h3⟩ := (h.objs t ht).lend l hl
      exact ⟨by omega, fun h4 => h3 (hs.alive.1 h4)⟩
    · rw [g t]; exact (h.objs t ht).opened
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.priv b hb
    exact ⟨h1, h2, h3, h4, fun t ht e => by rw [g t]; exact h5 t (by omega) e⟩

theorem shareV_ok (p : St) (w : Val) : Shared p (shareV p w) ∧ ∀ s, w = .ref s → ((shareV p w).get s).once = false := by
  cases w with
  | ref s =>
    simp only [shareV]
    refine ⟨⟨rfl, by simp, fun t => ?_, fun t ht => ?_⟩, fun t e => ?_⟩
    · rw [St.get_setObj]; split
      · rename_i h; rw [h.1]
      · rfl
    · rw [St.get_setObj] at ht; split at ht
      · cases ht
      · exact ht
    · cases e
      rcases Nat.lt_or_ge s p.objs.length with h | h
      · rw [p.get_setObj_same h]
      · rw [St.get_ge _ (by simpa using h)]
  | _ => exact ⟨.refl p, fun s e => by cases e⟩

theorem shareAll_ok (p : St) (ws : List Val) : Shared p (shareAll p ws) ∧ ∀ s, .ref s ∈ ws → ((shareAll p ws).get s).once = false := by
  induction ws generalizing p with
  | nil => exact ⟨.refl p, fun s h => by cases h⟩
  | cons w ws ih =>
    obtain ⟨h1, h2⟩ := shareV_ok p w
    obtain ⟨h3, h4⟩ := ih (shareV p w)
    refine ⟨h1.trans h3, fun s hs => ?_⟩
    rcases List.mem_cons.1 hs with e | hs
    · cases h5 : ((shareAll p (w :: ws)).get s).once with
      | false => rfl
      | true => have := h3.once s h5; rw [h2 s e.symm] at this; cases this
    · exact h4 s hs

theorem lookup_map {l : List (Nat × Val)} {f : Val → Val} {x} :
    lookup x (l.map fun k => (k.1, f k.2)) = (lookup x l).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨y, w⟩ := a
    simp only [List.map_cons, lookup]
    by_cases h : x = y <;> simp [h, ih]

theorem VRel.noFlag {H α n w v} (h : VRel H α n w v) : VRel H α n w.noFlag v := by
  unfold Val.noFlag; split
  · obtain ⟨_, h2 | ⟨h2, _⟩⟩ := h <;> subst h2 <;> rfl
  · exact h

theorem noFlag_ne (w : Val) (t) : w.noFlag ≠ .flag t := by
  unfold Val.noFlag; split
  · simp
  · rename_i h; exact fun e => h t e

/-- No variable holds an answer of `isShared`. -/
def NoFlags (p : St) : Prop := ∀ x t, lookup x p.env ≠ some (.flag t)

/-- The variables may be said to hold less. -/
theorem Sat.env_le {F gv} {p : St} {env' : List (Nat × Val)} {e'} (h : Sat P H F top W gv α e p)
    (he : ∀ x w, lookup x env' = some w → VRel H α p.objs.length w (e' x)) :
    Sat P H F top W gv α e' { p with env := env' } := by
  have hal : ∀ t, Alive ({ p with env := env' } : St) t → Alive p t := by
    intro t h
    exact Alive.mono (p := p) (q := { p with env := env' }) (fun s h => .base (show (p.get s).base = true from h))
      (fun s l h _ h2 => .lent (show l ∈ (p.get s).lenders from h) h2) h
  refine ⟨h.inv, h.full, he, ?_, h.const, h.priv⟩
  intro t ht
  have ok := h.objs t ht
  exact ok.ghost rfl rfl rfl rfl rfl (hal t) (Nat.le_refl _) (fun _ h => h)
    (fun l hl => ⟨(ok.lend l hl).1, fun h4 => (ok.lend l hl).2 (hal l h4)⟩) ok.opened

theorem noFlags_ok {F gv} {p : St} (h : Sat P H F top W gv α e p) :
    Sat P H F top W gv α e (noFlags p) ∧ NoFlags (noFlags p) ∧ (noFlags p).objs = p.objs := by
  refine ⟨h.env_le fun x w hw => ?_, ?_, rfl⟩
  · rw [lookup_map] at hw
    cases h2 : lookup x p.env with
    | none => rw [h2] at hw; cases hw
    | some w' => rw [h2] at hw; cases hw; exact (h.env x w' h2).noFlag
  · intro x t hx
    unfold noFlags at hx
    simp only [lookup_map] at hx
    cases h2 : lookup x p.env with
    | none => rw [h2] at hx; cases hx
    | some w' => rw [h2] at hx; exact noFlag_ne w' t (Option.some.inj hx)

/-! ## Giving a value away -/

theorem HInv.addPers {F} {held held' : Nat → Nat} (h : HInv H F top held) (hle : ∀ a, held a ≤ held' a)
    (hp : ∀ a, (∃ c, H a = some c ∧ c.count = 0) ∨ held' a = held a) : HInv H F top held' :=
  { h with
    full := fun a c hc hne => ⟨Nat.lt_of_lt_of_le (h.full a c hc hne).1 (hle a), (h.full a c hc hne).2⟩
    acc := fun a h1 => by
      rcases hp a with ⟨c, hc, h0⟩ | h2
      · exact ⟨c, hc, .inl h0⟩
      · rw [h2] at h1 ⊢; exact h.acc a h1 }

/-- A number, or a persistent object, given away changes nothing. -/
theorem Sat.give {F gv} {p : St} (h : Sat P H F top W gv α e p) {v : V}
    (hv : ∀ a, v = .ptr a → ∃ c, H a = some c ∧ c.count = 0) : Sat P H F top W (v :: gv) α e p := by
  refine ⟨h.inv.addPers (fun a => by simp only [cnt]; omega) fun a => ?_, h.full, h.env, h.objs, h.const, ?_⟩
  · by_cases e : v = .ptr a
    · exact .inl (hv a e)
    · right; simp [cnt, e]
  · intro b hb
    obtain ⟨h2, h3, h4, h5, h6⟩ := h.priv b hb
    refine ⟨h2, h3, h4, ?_, h6⟩
    intro hm
    rcases List.mem_cons.1 hm with e | hm
    · obtain ⟨c, hc, h0⟩ := hv b e.symm
      obtain ⟨d, hd, h1⟩ := h4; rw [hc] at hd; cases hd; exact h1 h0
    · exact h5 hm

theorem consume_ok {F gv} {p q : St} {w v} (h : Sat P H F top W gv α e p) (hv : VRel H α p.objs.length w v)
    (hq : consume p w = .ok q) :
    ∃ F', Sat P H F' top W (v :: gv) α e q ∧ Adv W H F H F' ∧ Same p q := by
  cases w with
  | imm k =>
    cases hq
    exact ⟨F, h.give fun a e => by subst e; cases k <;> simp [VRel, isPtr] at hv, .refl .., .refl _⟩
  | flag s =>
    cases hq
    exact ⟨F, h.give fun a e => by subst e; simp [VRel] at hv, .refl .., .refl _⟩
  | gone => cases hq
  | ref s =>
    obtain ⟨hs, hv⟩ := hv
    simp only [consume] at hq
    obtain ⟨p1, h1, hq⟩ := bind_ok hq
    obtain ⟨F1, s1, a1, m1, ho⟩ := (close_ok (fuel p)).1 h h1
    have hs1 : s < p1.objs.length := by rw [m1.len]; exact hs
    have ok := s1.objs s hs1
    split at hq
    · rename_i hip
      cases hq
      refine ⟨F1, s1.give fun a e => ?_, a1, m1⟩
      simp only [Bool.or_eq_true] at hip
      rcases hip with hip | hip
      · obtain ⟨n, hn, _⟩ := ok.imm hip; rw [← hv, e] at hn; cases hn
      · exact ok.pers hip a (by rw [← hv, e])
    · split at hq
      · cases hq
      · rename_i hip hn0
        cases hq
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hn0
        obtain ⟨hn0, hnu⟩ := hn0
        have hget : ∀ t, t ≠ s → ∀ o, (p1.setObj s o).get t = p1.get t := fun t e o => p1.get_setObj_ne e
        have hgs : ∀ o, (p1.setObj s o).get s = o := fun o => p1.get_setObj_same hs1
        have hal : ∀ t, Alive (p1.setObj s { p1.get s with own := (p1.get s).own - 1, once := false }) t → Alive p1 t := by
          intro t; refine Alive.mono (p := p1) ?_ ?_
          · intro t' h2
            by_cases e : t' = s
            · subst e; exact .base (by simp [Obj.base]; omega)
            · rw [hget t' e] at h2; exact .base h2
          · intro t' l h2 _ h3
            by_cases e : t' = s
            · subst e; rw [hgs] at h2; exact .lent h2 h3
            · rw [hget t' e] at h2; exact .lent h2 h3
        have hheld : ∀ b, held (p1.setObj s { p1.get s with own := (p1.get s).own - 1, once := false }) α b +
            (if v = .ptr b then 1 else 0) = held p1 α b := by
          intro b
          have := held_setObj (p := p1) (α := α) (o := { p1.get s with own := (p1.get s).own - 1, once := false }) (a := b) hs1
          rw [hv]
          by_cases e : α s = .ptr b
          · simp only [e, ite_true] at this ⊢; omega
          · simp only [e, ite_false] at this ⊢; omega
        refine ⟨F1, ⟨s1.inv.congr fun b => ?_, ?_, by simpa using s1.env,
          ?_, s1.const, ?_⟩, a1, m1.trans ⟨rfl, by simp, ?_, p1.untouched_setObj rfl⟩⟩
        · rw [← hheld b]; simp only [cnt]; omega
        · intro b d hb hne
          refine (s1.full b d hb hne).imp (fun h1 => by simpa using h1) fun ⟨t, h2, h3⟩ => ⟨t, ?_, h3⟩
          have e : t ≠ s := fun e => by subst e; rw [ho] at h2; cases h2
          rw [hget t e]; exact h2
        · intro t ht
          simp only [St.len_setObj] at ht
          have ok := s1.objs t ht
          have hl : ∀ l, l ∈ (p1.get t).lenders →
              l < (p1.setObj s { p1.get s with own := (p1.get s).own - 1, once := false }).objs.length ∧
              (Alive (p1.setObj s { p1.get s with own := (p1.get s).own - 1, once := false }) l → ∀ a, α t = .ptr a →
                Kept H F1 W.rest α l a) := fun l hl => by
            obtain ⟨h2, h3⟩ := ok.lend l hl; exact ⟨by simpa using h2, fun h4 => h3 (hal l h4)⟩
          by_cases e : t = s
          · subst e; rw [hgs]
            exact ok.ghost rfl rfl rfl rfl rfl (hal t) (by simp) (fun _ h => h) hl
              (fun h => by simp [ho] at h)
          · rw [hget t e]
            exact ok.ghost rfl rfl rfl rfl rfl (hal t) (by simp) (fun _ h => h) hl ok.opened
        · intro b hb
          obtain ⟨h2, h3, h4, h5, h6⟩ := s1.priv b hb
          refine ⟨h2, h3, h4, ?_, fun t ht e => (p1.untouched_setObj (by rfl) t).trans (h6 t (by simpa using ht) e)⟩
          intro hm
          rcases List.mem_cons.1 hm with e | hm
          · have := h6 s hs1 (by rw [← hv, e]); rw [hnu] at this; cases this
          · exact h5 hm
        · intro t ht
          by_cases e : t = s
          · subst e; rw [hgs] at ht; simp [ho] at ht
          · rwa [hget t e] at ht

/-! ## A tagged scalar that no `case` has told apart from an object -/

/-- No field of a tagged scalar is known. -/
theorem scalar_slots (h : Sat P H F top W gv α e p) {s n} (hal : Alive p s) (hn : α s = .imm n) : (p.get s).slots = [] := by
  cases hsl : (p.get s).slots with
  | nil => rfl
  | cons k sl =>
    obtain ⟨i, w⟩ := k
    obtain ⟨a, _, _, ha, _⟩ := (h.objs s hal.lt).slot hal i w (by rw [hsl]; simp [lookup])
    rw [hn] at ha; cases ha

/-- What is certain to be an object is one. -/
theorem isObject_ok (h : Sat P H F top W gv α e p) {s} (hal : Alive p s) (ho : isObject (p.get s) = true) : ∃ a, α s = .ptr a := by
  cases hn : α s with
  | ptr a => exact ⟨a, rfl⟩
  | imm n =>
    simp only [isObject, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, scalar_slots h hal hn, List.isEmpty_nil,
      Bool.true_eq_false, or_false] at ho
    rcases ho.2 with (ho2 | ho2) | ho2
    · obtain ⟨a, ha⟩ := (h.objs s hal.lt).asked ho2
      rw [hn] at ha; cases ha
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ho2
      obtain ⟨a, _, ha, _⟩ := (h.objs s hal.lt).boxed hal k hk
      rw [hn] at ha; cases ha
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ho2
      obtain ⟨a, _, ha, _⟩ := (h.objs s hal.lt).tag hal ho.1 t ht
      rw [hn] at ha; cases ha

/-- What is said of a tagged scalar may be exchanged for anything that says no more than that it is one. -/
theorem scalar_set (h : Sat P H F top W gv α e p) {s n o'} (hal : Alive p s) (hn : α s = .imm n)
    (hl : ∀ l, l ∈ o'.lenders → l ∈ (p.get s).lenders) (himm : o'.immediate = true → ∀ t, o'.tag = some t → (n, 0) = t)
    (htag : o'.immediate = false → o'.tag = none) (hslot : o'.slots = []) (hop : o'.opened = true → 0 < o'.own)
    (hask : o'.asked = true → (p.get s).asked = true) (hbox : ∀ k, o'.boxed = some k → (p.get s).boxed = some k := by exact fun _ h => h)
    (hone : o'.once = true → 0 < o'.own := by exact fun h => (by cases h)) :
    Sat P H F top W gv α e (p.setObj s o') := by
  have hs := hal.lt
  have hal' : ∀ t, Alive (p.setObj s o') t → Alive p t := by
    intro t; refine Alive.mono (p := p) ?_ ?_
    · intro t h1; rw [St.get_setObj] at h1; split at h1
      · rename_i h2; rw [h2.1]; exact hal
      · exact .base h1
    · intro t l h1 _ h3; rw [St.get_setObj] at h1; split at h1
      · rename_i h2; rw [h2.1]; exact hal
      · exact .lent h1 h3
  have no : ∀ {b} {q : Prop}, α s = .ptr b → q := fun ha => by rw [hn] at ha; cases ha
  have ne : ∀ {t b}, α t = .ptr b → t ≠ s := fun ht e => by subst e; exact no ht
  have hheld : ∀ b, held (p.setObj s o') α b = held p α b := by
    intro b
    have := held_setObj (p := p) (α := α) (o := o') (a := b) hs
    rw [hn] at this; simpa using this
  refine ⟨h.inv.congr fun b => by rw [hheld b], fun b d hb hne => ?_, by simpa using h.env, fun t ht => ?_, h.const,
    fun b hb => ?_⟩
  · refine (h.full b d hb hne).imp (fun h1 => by simpa using h1) fun ⟨t, h1, h2⟩ => ⟨t, ?_, h2⟩
    rw [p.get_setObj_ne (ne h2)]; exact h1
  · simp only [St.len_setObj] at ht
    have ok := h.objs t ht
    have hl' : ∀ l, l ∈ (p.get t).lenders → l < (p.setObj s o').objs.length ∧
        (Alive (p.setObj s o') l → ∀ a, α t = .ptr a → Kept H F W.rest α l a) :=
      fun l h1 => ⟨by simpa using (ok.lend l h1).1, fun h2 => (ok.lend l h1).2 (hal' l h2)⟩
    by_cases e : t = s
    · subst e; rw [p.get_setObj_same hs]
      exact ⟨fun h1 => ⟨n, hn, himm h1⟩, fun _ _ ha => no ha, fun _ _ ha => no ha, fun l h1 => hl' l (hl l h1),
        fun h1 => ⟨hop h1, fun _ ha => no ha⟩, fun _ h1 k hk => (by rw [htag h1] at hk; cases hk),
        fun _ i w hw => (by rw [hslot] at hw; cases hw), fun h1 => ok.asked (hask h1), fun _ k h2 => ok.boxed hal k (hbox k h2),
        fun h1 => ⟨hone h1, fun _ ha => no ha⟩⟩
    · rw [p.get_setObj_ne e]
      exact ok.ghost rfl rfl rfl rfl rfl (hal' t) (by simp) (fun _ h => h) hl' ok.opened
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.priv b hb
    exact ⟨h1, h2, h3, h4, fun t ht e => by rw [p.get_setObj_ne (ne e)]; exact h5 t (by simpa using ht) e⟩

end

end Own
