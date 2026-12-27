import Own.Call

/-! # Evaluating an expression -/

namespace Own

section
variable {P : Prog} {H H' : Heap} {F F' : Nat → List V} {W : Outside} {top top' : Nat} {gv gv' : List V}
  {α : Nat → V} {e : Env} {p q : St}

theorem ObjOk.own (o : Obj) (h1 : o.immediate = false) (h2 : o.persistent = false) (h3 : o.outer = false)
    (h4 : o.lenders = []) (h5 : o.opened = false) (h6 : o.tag = none) (h7 : o.slots = []) (h8 : o.asked = false)
    (h9 : o.boxed = none := by rfl) (h10 : o.once = false := by rfl) {rest s} : ObjOk H F rest α p s o :=
  ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6], by simp [h7, lookup], by simp [h8], by simp [h9],
    by simp [h10]⟩

/-- An object private to the callers with fields lent has no name here. -/
theorem Sat.nameless (h : Sat P H F top W gv α e p) {a c} (hp : W.priv a) (hc : H a = some c) (hne : F a ≠ c.fields) :
    ∀ s, s < p.objs.length → α s ≠ .ptr a := by
  rcases h.full a c hc hne with ⟨_, h1⟩ | ⟨t, h1, h2⟩
  · exact h1
  · obtain ⟨_, _, _, _, _, _, h4, _⟩ := h.opened_one h1 h2
    have := (h.priv a hp).2.1; omega

/-- What a call returned, or a field gave: the function holds it. -/
theorem take_ok (h : Sat P H F top W (v :: gv) α e p) :
    Sat P H F top W gv (upd α p.objs.length v) e (p.push { own := 1 }) := by
  refine (push_ok (gv' := gv) h (v := v) (h.inv.congr fun a => ?_) (fun _ _ h => h) (fun _ _ => rfl)
    (fun a c h1 h2 => by rw [h1] at h2; cases h2) (fun a ha => ?_) (fun a c hp _ _ e => ?_)
    (.own _ rfl rfl rfl rfl rfl rfl rfl rfl)).1
  · simp only [cnt]; omega
  · obtain ⟨h1, _, _, h4, _⟩ := h.priv a ha
    simp only [List.mem_cons, not_or] at h4
    exact ⟨h4.2, fun e => absurd e.symm h4.1, h1⟩
  · exact (h.priv a hp).2.2.2.1 (by rw [e]; exact List.mem_cons_self ..)

theorem drop_gv (h : Sat P H F top W (v :: gv) α e p) (hv : isPtr v = false) : Sat P H F top W gv α e p :=
  h.gv_congr fun a => by cases v <;> simp_all [cnt, isPtr]

/-- The objects known in `p` are still the ones they were in `q`. -/
def Grows (α : Nat → V) (p : St) (α' : Nat → V) (q : St) : Prop :=
  p.objs.length ≤ q.objs.length ∧ ∀ s, s < p.objs.length → α' s = α s

theorem Grows.refl (α p) : Grows α p α p := ⟨Nat.le_refl _, fun _ _ => rfl⟩
theorem Grows.trans {α p α1 p1 α2 p2} (a : Grows α p α1 p1) (b : Grows α1 p1 α2 p2) : Grows α p α2 p2 :=
  ⟨Nat.le_trans a.1 b.1, fun s hs => (b.2 s (Nat.lt_of_lt_of_le hs a.1)).trans (a.2 s hs)⟩
theorem Grows.len {α p q} (h : q.objs.length = p.objs.length) : Grows α p α q := ⟨Nat.le_of_eq h.symm, fun _ _ => rfl⟩
theorem Grows.push' {α} {p q : St} {v o n} (hn : n = p.objs.length) (h : q.objs.length = p.objs.length) :
    Grows α p (upd α n v) (q.push o) := ⟨by simp [h], fun s hs => upd_ne _ _ (by omega)⟩
theorem Grows.push {α} {p q : St} {v o} (h : q.objs.length = p.objs.length) : Grows α p (upd α q.objs.length v) (q.push o) :=
  .push' h h

/-- What a call leaves, bound. -/
theorem result_ok {obj} (h : Sat P H F top W [v] α e p) (hv : isPtr v = true → obj = true) :
    ∃ α', Sat P H F top W [] α' e (result p obj { own := 1 }).1 ∧
      VRel H α' (result p obj { own := 1 }).1.objs.length (result p obj { own := 1 }).2 v ∧
      Grows α p α' (result p obj { own := 1 }).1 := by
  unfold result; split
  · exact ⟨_, take_ok h, by simp [VRel], .push rfl⟩
  · rename_i ho
    have : isPtr v = false := by cases h1 : isPtr v <;> simp_all
    exact ⟨α, drop_gv h this, this, .refl ..⟩

/-- No field of a persistent object is lent. -/
theorem Sat.pers_full (h : Sat P H F top W gv α e p) {a c} (hc : H a = some c) (h0 : c.count = 0) :
    F a = c.fields := by
  by_cases e : F a = c.fields
  · exact e
  · have := (h.inv.full a c hc e).2; omega

/-- One more value is named, which the function does not hold. -/
theorem push_zero (h : Sat P H F top W gv α e p) {v o} (ho : o.own = 0)
    (hv : ∀ a, W.priv a → v = .ptr a → o.untouched = true)
    (hl : ∀ a c, W.priv a → H a = some c → F a ≠ c.fields → v ≠ .ptr a)
    (hobj : ObjOk H F W.rest (upd α p.objs.length v) (p.push o) p.objs.length o) :
    Sat P H F top W gv (upd α p.objs.length v) e (p.push o) := by
  refine (push_ok (gv' := gv) h (v := v) (h.inv.congr fun a => by simp [ho]) (fun _ _ h => h) (fun _ _ => rfl)
    (fun a c h1 h2 => by rw [h1] at h2; cases h2) (fun a ha => ?_) hl hobj).1
  obtain ⟨h1, _, _, h4, _⟩ := h.priv a ha
  exact ⟨h4, hv a ha, h1⟩

/-- A persistent object is given with a reference to release, which nothing counts. -/
theorem push_const (h : Sat P H F top W [] α e p) {v} (hv : ∀ a, v = .ptr a → ∃ c, H a = some c ∧ c.count = 0) :
    Sat P H F top W [] (upd α p.objs.length v) e (p.push { own := 1 }) := by
  refine (push_ok (gv' := []) h (v := v) (o := { own := 1 }) ?_ (fun _ _ h => h) (fun _ _ => rfl)
    (fun a c h1 h2 => by rw [h1] at h2; cases h2) (fun a ha => ?_) (fun a c _ hc hne e => ?_)
    (.own _ rfl rfl rfl rfl rfl rfl rfl rfl)).1
  · refine ⟨h.inv.bound, h.inv.dead, h.inv.mask, fun a c ha hf => ?_, fun a ha => ?_, h.inv.pers⟩
    · have := h.inv.full a c ha hf; exact ⟨by simp only; omega, this.2⟩
    · by_cases e : v = .ptr a
      · obtain ⟨c, hc, h0⟩ := hv a e; exact ⟨c, hc, .inl h0⟩
      · simp only [e, ite_false, Nat.add_zero] at ha ⊢; exact h.inv.acc a ha
  · obtain ⟨h1, _, ⟨c, hc, h0⟩, h4, _⟩ := h.priv a ha
    exact ⟨h4, fun e => (by obtain ⟨d, hd, h5⟩ := hv a e; rw [hc] at hd; cases hd; exact absurd h5 h0), h1⟩
  · obtain ⟨d, hd, h0⟩ := hv a e; rw [hc] at hd; cases hd; exact hne (h.pers_full hc h0)

/-- A new object. -/
theorem alloc_ok (h : Sat P H F top W gv α e p) {a vs Fa o} {t : Kind} (ha : H a = none) (hm : Masked Fa vs)
    (hcnt : ∀ b, cnt b gv' + cnt b Fa ≤ cnt b gv) (ho : o.own = 1) (hF : Fa ≠ vs → o.opened = true)
    (hobj : ObjOk (H.set a (some ⟨1, t, vs, nums⟩)) (upd F a Fa) W.rest (upd α p.objs.length (.ptr a)) (p.push o)
      p.objs.length o) :
    Sat P (H.set a (some ⟨1, t, vs, nums⟩)) (upd F a Fa) (max top (a + 1)) W gv' (upd α p.objs.length (.ptr a)) e
      (p.push o) ∧ Adv W H F (H.set a (some ⟨1, t, vs, nums⟩)) (upd F a Fa) := by
  have hne : ∀ b c, H b = some c → b ≠ a := fun b c hb e => by subst e; rw [ha] at hb; cases hb
  have hz : W.rest a + held p α a = 0 := by
    rcases Nat.eq_zero_or_pos (W.rest a + held p α a) with e | e
    · exact e
    · obtain ⟨c, hc, _⟩ := h.inv.acc a (by omega); rw [ha] at hc; cases hc
  refine push_ok h (v := .ptr a) ?_ (fun b c hb => by rw [Heap.set_ne _ _ (hne b c hb)]; exact hb)
    (fun b hb => upd_ne _ _ fun e => hb (by subst e; exact ha)) ?_ ?_
    (fun b c _ hc _ e => hne b c hc (by cases e; rfl)) hobj
  · refine (h.inv.alloc (held' := fun b => W.rest b + held p α b + cnt b gv') (Fa := Fa) ha hm (fun b => ?_)
      fun b d hb hf => ?_).congr fun b => ?_
    · have := hcnt b; omega
    · rcases h.full b d hb hf with h1 | ⟨s, h1, h2⟩
      · have := (h.priv b h1.1).2.1; omega
      · have := held_ge (h.opened_lt h1) h2
        have := ((h.objs s (h.opened_lt h1)).opened h1).1; omega
    · simp only [ho, V.ptr.injEq, eq_comm (a := a)]; omega
  · intro b c hb hn hf
    by_cases e : b = a
    · subst e; simp at hb; subst hb; exact ⟨hF (by simpa using hf), rfl⟩
    · rw [Heap.set_ne _ _ e, hn] at hb; cases hb
  · intro b hb
    obtain ⟨h1, _, ⟨c, hc, _⟩, h4, _⟩ := h.priv b hb
    have h5 : cnt b gv = 0 := by
      rcases Nat.eq_zero_or_pos (cnt b gv) with e | e
      · exact e
      · exact absurd (cnt_pos.1 e) h4
    have := hcnt b
    refine ⟨fun hm => by have := cnt_pos.2 hm; omega, fun e => absurd (by cases e; rfl) (hne b c hc), ?_⟩
    rw [h.inv.refs_alloc ha]; omega

theorem St.setObj_push (p : St) {s} (o o') (hs : s < p.objs.length) :
    (p.setObj s o').push o = (p.push o).setObj s o' := by
  simp only [St.push, St.setObj]
  rw [List.set_append_left _ _ hs]

theorem St.setObj_setObj (p : St) (s o o') : (p.setObj s o).setObj s o' = p.setObj s o' := by
  simp [St.setObj, List.set_set]

/-- More is known of an object's fields. -/
theorem know_ok (h : Sat P H F top W gv α e p) {s sl} (hs : s < p.objs.length)
    (hsl : Alive p s → ∀ i w, lookup i sl = some w → ∃ a c v, α s = .ptr a ∧ H a = some c ∧ c.fields[i]? = some v ∧
      VRel H α p.objs.length w v ∧ ∀ t, w ≠ .flag t) :
    Sat P H F top W gv α e (p.setObj s { p.get s with slots := sl }) := by
  have hal : ∀ t, Alive (p.setObj s { p.get s with slots := sl }) t → Alive p t := fun t =>
    alive_setObj (o := { p.get s with slots := sl }) (fun h1 => .base (by simpa [Obj.base] using h1))
      (fun l h1 h2 => .lent h1 h2)
  refine ⟨h.inv.congr fun b => by rw [held_setObj_own (by rfl)], ?_, by simpa using h.env, ?_, h.const,
    fun b hb => ?_⟩
  rotate_right
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.priv b hb
    exact ⟨h1, h2, h3, h4, fun t ht e => (p.untouched_setObj (by rfl) t).trans (h5 t (by simpa using ht) e)⟩
  · intro b d hb hne
    refine (h.full b d hb hne).imp (fun h1 => by simpa using h1) fun ⟨t, h1, h2⟩ => ⟨t, ?_, h2⟩
    rw [St.get_setObj]; split
    · rename_i h3; rw [← h3.1]; exact h1
    · exact h1
  · intro t ht
    simp only [St.len_setObj] at ht
    have ok := h.objs t ht
    have hl : ∀ l, l ∈ (p.get t).lenders → l < (p.setObj s { p.get s with slots := sl }).objs.length ∧
        (Alive (p.setObj s { p.get s with slots := sl }) l → ∀ a, α t = .ptr a → Kept H F W.rest α l a) := fun l hl => by
      obtain ⟨h2, h3⟩ := ok.lend l hl; exact ⟨by simpa using h2, fun h4 => h3 (hal l h4)⟩
    by_cases e : t = s
    · subst e; rw [p.get_setObj_same hs]
      exact ⟨ok.imm, ok.pers, ok.outer, hl, ok.opened, fun h1 => ok.tag (hal t h1),
        fun h1 i w hw => by simpa using hsl (hal t h1) i w hw, ok.asked, fun h1 => ok.boxed (hal t h1), ok.once⟩
    · rw [p.get_setObj_ne e]
      exact ok.ghost rfl rfl rfl rfl rfl (hal t) (by simp) (fun _ h => h) hl ok.opened

/-- What is said of the object `s` besides: that it's an object, or a number's cell. -/
theorem said_ok (h : Sat P H F top W gv α e p) {s o'} (hs : s < p.objs.length)
    (h1 : o' = { p.get s with asked := o'.asked, boxed := o'.boxed })
    (h2 : o'.asked = true → ∃ a, α s = .ptr a)
    (h3 : Alive p s → ∀ k, o'.boxed = some k → ∃ a c, α s = .ptr a ∧ H a = some c ∧ c.tag = (0, k) ∧ c.fields = []) :
    Sat P H F top W gv α e (p.setObj s o') := by
  generalize o'.asked = b1 at h1 h2
  generalize o'.boxed = b2 at h1 h3
  subst h1
  have hal : ∀ t, Alive (p.setObj s { p.get s with asked := b1, boxed := b2 }) t → Alive p t := fun t =>
    alive_setObj (o := { p.get s with asked := b1, boxed := b2 }) (fun h1 => .base (by simpa [Obj.base] using h1))
      (fun l h1 h2 => .lent h1 h2)
  refine ⟨h.inv.congr fun b => by rw [held_setObj_own (by rfl)], ?_, by simpa using h.env, ?_, h.const,
    fun b hb => ?_⟩
  rotate_right
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.priv b hb
    exact ⟨h1, h2, h3, h4, fun t ht e => (p.untouched_setObj (by rfl) t).trans (h5 t (by simpa using ht) e)⟩
  · intro b d hb hne
    refine (h.full b d hb hne).imp (fun h1 => by simpa using h1) fun ⟨t, h1, h2⟩ => ⟨t, ?_, h2⟩
    rw [St.get_setObj]; split
    · rename_i h3; rw [← h3.1]; exact h1
    · exact h1
  · intro t ht
    simp only [St.len_setObj] at ht
    have ok := h.objs t ht
    have hl : ∀ l, l ∈ (p.get t).lenders → l < (p.setObj s { p.get s with asked := b1, boxed := b2 }).objs.length ∧
        (Alive (p.setObj s { p.get s with asked := b1, boxed := b2 }) l → ∀ a, α t = .ptr a → Kept H F W.rest α l a) := fun l hl => by
      obtain ⟨h2, h3⟩ := ok.lend l hl; exact ⟨by simpa using h2, fun h4 => h3 (hal l h4)⟩
    by_cases e : t = s
    · subst e; rw [p.get_setObj_same hs]
      exact ⟨ok.imm, ok.pers, ok.outer, hl, ok.opened, fun h1 => ok.tag (hal t h1),
        fun h1 i w hw => by simpa using ok.slot (hal t h1) i w hw, h2, fun h1 => h3 (hal t h1), ok.once⟩
    · rw [p.get_setObj_ne e]
      exact ok.ghost rfl rfl rfl rfl rfl (hal t) (by simp) (fun _ h => h) hl ok.opened

/-- What has been asked whether it is shared is an object. -/
theorem asked_ok (h : Sat P H F top W gv α e p) {s a} (hs : s < p.objs.length) (ha : α s = .ptr a) :
    Sat P H F top W gv α e (p.setObj s { p.get s with asked := true }) :=
  said_ok h hs rfl (fun _ => ⟨a, ha⟩) fun hal => (h.objs s hs).boxed hal

/-- What a number was read from is its cell. -/
theorem boxed_ok (h : Sat P H F top W gv α e p) {s a c k} (hs : s < p.objs.length) (ha : α s = .ptr a) (hc : H a = some c)
    (ht : c.tag = (0, k) ∧ c.fields = []) : Sat P H F top W gv α e (p.setObj s { p.get s with boxed := some k }) :=
  said_ok h hs rfl (h.objs s hs).asked fun _ _ hk => by cases hk; exact ⟨a, c, ha, hc, ht⟩

/-- A field of an opened object is lent: its reference is taken from the object. -/
theorem lend_ok (h : Sat P H F top W gv α e p) (hd : NoDeps p) {s a c i v} (hop : (p.get s).opened = true)
    (ha : α s = .ptr a) (hc : H a = some c) (hv : c.fields[i]? = some v) (hi : i ∉ (p.get s).masked) :
    ∃ F', Sat P H F' top W (v :: gv) α e (p.setObj s { p.get s with masked := i :: (p.get s).masked }) ∧
      Adv W H F H F' := by
  have hs := h.opened_lt hop
  obtain ⟨d, hd', hn, hF, hown, hz, hr, hheld, hg⟩ := h.opened_one hop ha
  rw [hc] at hd'; cases hd'
  have aliveS : Alive p s := .base (by simp [Obj.base, hown])
  obtain ⟨_, o2, o3, _, o5⟩ := others_ok h hd (o' := { p.get s with masked := i :: (p.get s).masked })
    (X := Lent (i :: (p.get s).masked) c.fields) (x := some c) hop ha (fun _ => aliveS) (fun l hl => hl)
  rw [Heap.set_self hc] at o2 o3
  have okS := h.objs s hs
  have hcons := Lent.cons hi hv
  have res := h.at_one' (gv' := v :: gv) (q := p.setObj s { p.get s with masked := i :: (p.get s).masked })
    (F2 := Lent (i :: (p.get s).masked) c.fields) hs ha hc hn (by omega) (Lent.masked _ _) (by simp) (by simp)
    (fun b => .inr (by
      rw [held_setObj_own (by rfl), hF]; have := hcons b; simp only [cnt]; omega))
    (fun b hb hm => by
      obtain ⟨h1, _, _, h4, _⟩ := h.priv b hb
      rcases List.mem_cons.1 hm with e | hm
      · have := hcons b; simp only [e.symm, ↓reduceIte] at this
        have : 0 < cnt b (F a) := by rw [hF]; omega
        have := refs_pos (h.inv.lt hc) (cnt_pos.1 this); omega
      · exact h4 hm)
    (fun b _ => by rw [hF]; have := hcons b; omega) (p.untouched_setObj (by rfl))
    (fun _ => by rw [p.get_setObj_same hs]; exact hop)
    (fun t e ht => by rw [p.get_setObj_ne e]; exact ht)
    (fun t ht => by
      by_cases e : t = s
      · subst e; rw [p.get_setObj_same hs]; show 0 < (p.get t).own; omega
      · rw [p.get_setObj_ne e] at ht ⊢; exact ((h.objs t (h.opened_lt ht)).opened ht).1)
    (fun t ht => by
      by_cases e : t = s
      · subst e
        rw [p.get_setObj_same hs]
        refine ⟨okS.imm, okS.pers, fun h7 b hb => (o3 b (okS.outer h7 b hb)).2, fun l hl => ?_,
          fun _ => ⟨by show 0 < (p.get t).own; omega, fun b hb => by rw [ha] at hb; cases hb; exact ⟨c, hc, hn, by simp⟩⟩,
          fun h7 => okS.tag (o5 t h7),
          fun h7 j w hw => by simpa using okS.slot (o5 t h7) j w hw, okS.asked, fun h7 => okS.boxed (o5 t h7), okS.once⟩
        obtain ⟨h7, h9⟩ := okS.lend l hl
        refine ⟨by simpa using h7, fun h8 b hb => ?_⟩
        rw [ha] at hb; cases hb
        rcases h9 (o5 l h8) a ha with ⟨d, hd', hr'⟩ | hp
        · exact absurd hr' (h.below_none hz)
        · exact .inr (o3 a hp).2
      · rw [p.get_setObj_ne e]; exact o2 t e ht)
  exact ⟨_, res.1, res.2⟩

theorem slotsOf_ok {n ws vs} (h : VRels H α n ws vs) (k : Nat) {i w} (hw : lookup i (slotsOf k ws) = some w) :
    k ≤ i ∧ ∃ v, vs[i - k]? = some v ∧ VRel H α n w v ∧ ∀ t, w ≠ .flag t := by
  induction h generalizing k with
  | nil => simp [slotsOf, lookup] at hw
  | @cons w' v ws vs h1 _ ih =>
    simp only [slotsOf, lookup] at hw
    split at hw
    · rename_i e; cases hw; subst e
      exact ⟨Nat.le_refl _, v, by simp, h1.noFlag, noFlag_ne w'⟩
    · rename_i e
      obtain ⟨h2, x, h3, h4⟩ := ih (k + 1) hw
      refine ⟨by omega, x, ?_, h4⟩
      rw [show i - k = (i - (k + 1)) + 1 by omega, List.getElem?_cons_succ]; exact h3

theorem Lent.range (vs : List V) (b) : cnt b (Lent (List.range vs.length) vs) = 0 := by
  rcases Nat.eq_zero_or_pos (cnt b (Lent (List.range vs.length) vs)) with e | e
  · exact e
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (cnt_pos.1 e)
    rw [Lent.get] at hi
    have : i < vs.length := by
      rcases Nat.lt_or_ge i vs.length with h1 | h1
      · exact h1
      · rw [List.getElem?_eq_none h1] at hi; split at hi <;> cases hi
    simp [this] at hi

theorem VRel.refnf {n w v} (h : VRel H α n w v) (hw : ∀ t, w ≠ .flag t) (H') : VRel H' α n w v := by
  cases w with
  | flag t => exact absurd rfl (hw t)
  | imm k => cases k <;> exact h
  | ref t => exact h
  | gone => trivial

/-- What stands for an element an array has not: `v`, which is there whatever this function does. -/
theorem default_ok (h : Sat P H F top W gv α e p) {s o v} (hs : s < p.objs.length)
    (hv : ∀ a, v = .ptr a → Prot H F W.rest a ∧ ¬ W.priv a)
    (ho : (∀ a, v = .ptr a → ∃ c, H a = some c ∧ c.count = 0) ∧ o = { persistent := true } ∨ o = { outer := true } ∨
      o = { lenders := [s] }) :
    Sat P H F top W gv (upd α p.objs.length v) e (p.push o) := by
  have hvp : ∀ b, W.priv b → v ≠ .ptr b := fun b hb e => (hv b e).2 hb
  refine push_zero h (v := v) (o := o) (by rcases ho with ⟨_, h1⟩ | h1 | h1 <;> simp [h1])
    (fun b hb e => absurd e (hvp b hb)) (fun b _ hb _ _ => hvp b hb) ?_
  rcases ho with ⟨h2, h1⟩ | h1 | h1 <;> subst h1
  · exact ⟨by simp, fun _ b hb => by simp at hb; exact h2 b hb, by simp, by simp, by simp, by simp, by simp [lookup], by simp, by simp, by simp⟩
  · exact ⟨by simp, by simp, fun _ b hb => by simp at hb; exact (hv b hb).1, by simp, by simp, by simp, by simp [lookup], by simp, by simp, by simp⟩
  · refine ⟨by simp, by simp, by simp, fun l hl => ?_, by simp, by simp, by simp [lookup], by simp, by simp, by simp⟩
    simp at hl; subst hl
    exact ⟨by simp; omega, fun _ b hb => .inr (by simp at hb; exact (hv b hb).1)⟩

/-- A field of a persistent object, of a borrowed one or of one that is there. -/
theorem elem_ok (h : Sat P H F top W gv α e p) (hd : NoDeps p) {s o a c v} (hs : Alive p s)
    (ha : α s = .ptr a) (hc : H a = some c) (hmem : v ∈ c.fields)
    (ho : (p.get s).persistent = true ∧ (o = { persistent := true } ∨ o = { outer := true }) ∨
      (p.get s).opened = false ∧ (p.get s).outer = true ∧ o = { outer := true } ∨
      (p.get s).opened = false ∧ o = { lenders := [s] }) :
    Sat P H F top W gv (upd α p.objs.length v) e (p.push o) := by
  have hsl := hs.lt
  -- its references are counted
  have full : (p.get s).opened = false → F a = c.fields := by
    intro hno
    by_cases e : F a = c.fields
    · exact e
    · rcases h.full a c hc e with ⟨_, h2⟩ | ⟨t, h2, h3⟩
      · exact absurd ha (h2 s hsl)
      · have e' : s ≠ t := fun e => by subst e; rw [hno] at h2; cases h2
        exact absurd rfl (h.far hd h2 h3 hs e' ha).1
  have hvp : ∀ b, W.priv b → v ≠ .ptr b := by
    intro b hb e; subst e
    obtain ⟨h1, _, ⟨d, hd', h0⟩, _⟩ := h.priv b hb
    rcases ho with ⟨h2, _⟩ | h2 | h2
    · obtain ⟨x, hx, h3⟩ := (h.objs s hsl).pers h2 a ha
      rw [hc] at hx; cases hx
      obtain ⟨y, hy, h4⟩ := h.inv.pers a c hc h3 b hmem
      rw [hd'] at hy; cases hy; exact h0 h4
    all_goals
      have := refs_pos (F := F) (h.inv.lt hc) (a := b) (by rw [full h2.1]; exact hmem); omega
  have hown : o.own = 0 := by rcases ho with ⟨_, h1 | h1⟩ | h1 | h1 <;> simp [h1]
  refine push_zero h (v := v) (o := o) hown (fun b hb e => absurd e (hvp b hb)) (fun b _ hb _ _ => hvp b hb) ?_
  ·
    rcases ho with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · have never : ∀ b, v = .ptr b → ∃ d, H b = some d ∧ d.count = 0 := fun b hb => by
        subst hb
        obtain ⟨x, hx, h3⟩ := (h.objs s hsl).pers h1 a ha
        rw [hc] at hx; cases hx
        exact h.inv.pers a c hc h3 b hmem
      rcases h2 with h2 | h2 <;> subst h2
      · exact ⟨by simp, fun _ b hb => never b (by simpa using hb), by simp, by simp, by simp, by simp, by simp [lookup], by simp, by simp, by simp⟩
      · exact ⟨by simp, by simp, fun _ b hb => ⟨b, .inr (never b (by simpa using hb)), .refl b⟩, by simp, by simp, by simp,
          by simp [lookup], by simp, by simp, by simp⟩
    · subst h3
      refine ⟨by simp, by simp, fun _ b hb => ?_, by simp, by simp, by simp, by simp [lookup], by simp, by simp, by simp⟩
      simp at hb; subst hb
      exact ((h.objs s hsl).outer h2 a ha).reach (.step (.refl a) (by rw [full h1]; exact hmem))
    · subst h2
      refine ⟨by simp, by simp, by simp, fun l hl => ?_, by simp, by simp, by simp [lookup], by simp, by simp, by simp⟩
      simp at hl; subst hl
      refine ⟨by simp; omega, fun _ b hb => ?_⟩
      simp at hb; subst hb
      exact .inl ⟨a, by rw [upd_ne _ _ (by omega)]; exact ha, .field (by rw [full h1]; exact hmem)⟩

/-- The same, the field being remembered. -/
theorem field_ok (h : Sat P H F top W gv α e p) (hd : NoDeps p) {s i o a c v} (hs : Alive p s)
    (ha : α s = .ptr a) (hc : H a = some c) (hv : c.fields[i]? = some v)
    (ho : (p.get s).persistent = true ∧ o = { persistent := true } ∨
      (p.get s).opened = false ∧ (p.get s).outer = true ∧ o = { outer := true } ∨
      (p.get s).opened = false ∧ o = { lenders := [s] }) :
    Sat P H F top W gv (upd α p.objs.length v) e
      ((p.setObj s { p.get s with slots := (i, .ref p.objs.length) :: (p.get s).slots }).push o) := by
  have hsl := hs.lt
  have s1 := elem_ok h hd hs ha hc (List.mem_iff_getElem?.2 ⟨i, hv⟩) (ho.imp_left fun h => ⟨h.1, .inl h.2⟩)
  rw [St.setObj_push _ _ _ hsl]
  have hg : (p.push o).get s = p.get s := by rw [St.get_push]; simp [Nat.ne_of_lt hsl]
  have := know_ok s1 (s := s) (sl := (i, .ref p.objs.length) :: (p.get s).slots) (by simp; omega) (by
    intro _ j w hw
    simp only [lookup] at hw
    split at hw
    · rename_i e; cases hw; subst e
      exact ⟨a, c, v, by rw [upd_ne _ _ (by omega)]; exact ha, hc, hv, ⟨by simp, by simp⟩, by simp⟩
    · obtain ⟨a', c', v', h1, h2, h3, h4, h5⟩ := (h.objs s hsl).slot hs j w hw
      exact ⟨a', c', v', by rw [upd_ne _ _ (by omega)]; exact h1, h2, h3, by simpa using h4.push fun _ _ h => h, h5⟩)
  rwa [hg] at this

end

end Own
