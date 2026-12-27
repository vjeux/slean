import Own.Body

/-! # What a state of the checker says of a run -/

namespace Own

/-! ## States -/

section
variable (p : St)

theorem St.get_ge {s} (h : p.objs.length ≤ s) : p.get s = {} := by
  simp [St.get, List.getD, List.getElem?_eq_none h]

theorem St.get_setObj {s t o} : (p.setObj s o).get t = if t = s ∧ s < p.objs.length then o else p.get t := by
  simp only [St.get, St.setObj, List.getD, List.getElem?_set]
  by_cases h : s = t
  · subst h
    by_cases h2 : s < p.objs.length
    · simp [h2]
    · simp [h2]
  · have : ¬ t = s := fun e => h e.symm
    simp [h, this]

@[simp] theorem St.len_setObj {s o} : (p.setObj s o).objs.length = p.objs.length := by simp [St.setObj]
@[simp] theorem St.env_setObj {s o} : (p.setObj s o).env = p.env := rfl
@[simp] theorem St.len_push {o} : (p.push o).objs.length = p.objs.length + 1 := by simp [St.push]
@[simp] theorem St.env_push {o} : (p.push o).env = p.env := rfl
@[simp] theorem St.objs_bind {x w} : (p.bind x w).objs = p.objs := rfl
@[simp] theorem St.get_bind {x w s} : (p.bind x w).get s = p.get s := rfl

theorem St.get_push {o t} : (p.push o).get t = if t = p.objs.length then o else p.get t := by
  simp only [St.get, St.push, List.getD]
  rcases Nat.lt_trichotomy t p.objs.length with h | h | h
  · rw [List.getElem?_append_left h]; simp [Nat.ne_of_lt h]
  · subst h; simp
  · rw [List.getElem?_append_right (by omega)]
    have h1 : ¬ t = p.objs.length := by omega
    have h2 : (t - p.objs.length) ≠ 0 := by omega
    simp [h1, List.getElem?_eq_none (Nat.le_of_lt h), h2]

theorem St.get_setObj_same {s o} (h : s < p.objs.length) : (p.setObj s o).get s = o := by
  simp [St.get_setObj, h]
theorem St.get_setObj_ne {s t o} (h : t ≠ s) : (p.setObj s o).get t = p.get t := by
  simp [St.get_setObj, h]

/-- A change that keeps the promise about `s` keeps every promise. -/
theorem St.untouched_setObj (p : St) {s} {o : Obj} (h : o.untouched = (p.get s).untouched) (t) :
    ((p.setObj s o).get t).untouched = (p.get t).untouched := by
  rw [St.get_setObj]; split
  · rename_i h1; rw [h1.1]; exact h
  · rfl

/-- What isn't said to be held once anew was before, and is held as often. -/
theorem St.once_setObj (p : St) {s} {o : Obj} (h : o.once = true → (p.get s).once = true ∧ (p.get s).own ≤ o.own) (t)
    (ht : ((p.setObj s o).get t).once = true) : (p.get t).once = true ∧ (p.get t).own ≤ ((p.setObj s o).get t).own := by
  rw [St.get_setObj] at ht ⊢; split at ht
  · rename_i h1; simp only [h1, and_self, ↓reduceIte]; exact h ht
  · rename_i h1; simp only [h1, ↓reduceIte]; exact ⟨ht, Nat.le_refl _⟩

/-- Nothing makes one forget that something is an object, or a number's cell. -/
theorem St.asked_setObj (p : St) {s} {o : Obj} (h : o.asked = (p.get s).asked ∧ o.boxed = (p.get s).boxed) (t) :
    ((p.setObj s o).get t).asked = (p.get t).asked ∧ ((p.setObj s o).get t).boxed = (p.get t).boxed := by
  rw [St.get_setObj]; split
  · rename_i h1; rw [h1.1]; exact h
  · exact ⟨rfl, rfl⟩
end

/-! ## What is there -/

inductive Alive (p : St) : Nat → Prop where
  | base {s} : (p.get s).base = true → Alive p s
  | lent {s l} : l ∈ (p.get s).lenders → Alive p l → Alive p s

theorem aliveF_sound {p : St} {n s} (h : aliveF p n s = true) : Alive p s := by
  induction n generalizing s with
  | zero => simp [aliveF] at h
  | succ n ih =>
    simp only [aliveF, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨l, hl, h⟩
    · exact .base h
    · exact .lent hl (ih h)

theorem alive_sound {p : St} {s} (h : alive p s = true) : Alive p s := aliveF_sound h

theorem Alive.lt {p : St} {s} (h : Alive p s) : s < p.objs.length := by
  rcases Nat.lt_or_ge s p.objs.length with h1 | h1
  · exact h1
  · cases h with
    | base h => rw [p.get_ge h1] at h; simp [Obj.base] at h
    | lent h _ => rw [p.get_ge h1] at h; simp at h

/-- A state in which less is said to be there. -/
theorem Alive.mono {p q : St} (hb : ∀ s, (q.get s).base = true → Alive p s)
    (hl : ∀ s l, l ∈ (q.get s).lenders → Alive q l → Alive p l → Alive p s) {s} (h : Alive q s) : Alive p s := by
  induction h with
  | base h => exact hb _ h
  | lent h1 h2 ih => exact hl _ _ h1 h2 ih

/-! ## Values -/

/-- That `v` is what `w` says; `α`: the value of each object the checker names, `n`: how many. -/
def VRel (H : Heap) (α : Nat → V) (n : Nat) : Val → V → Prop
  | .imm none, v => isPtr v = false
  | .imm (some k), v => v = .imm k
  | .ref s, v => s < n ∧ v = α s
  | .flag s, v => s < n ∧ (v = .imm 1 ∨ v = .imm 0 ∧ ∃ a c, α s = .ptr a ∧ H a = some c ∧ c.count = 1)
  | .gone, _ => True

/-- The fields of an object some of which are lent. -/
def Lent (m : List Nat) (fs : List V) : List V := fs.mapIdx fun i v => if i ∈ m then .imm 0 else v

theorem Lent.get (m fs) (i : Nat) :
    (Lent m fs)[i]? = if i ∈ m then (fs[i]?).map (fun _ => V.imm 0) else fs[i]? := by
  simp only [Lent, List.getElem?_mapIdx]
  by_cases h : i ∈ m <;> simp [h]

theorem Lent.length (m fs) : (Lent m fs).length = fs.length := by simp [Lent]

theorem Lent.masked (m fs) : Masked (Lent m fs) fs := by
  refine ⟨Lent.length m fs, fun i => ?_⟩
  rw [Lent.get]
  by_cases h : i ∈ m
  · simp only [h, ite_true]
    cases fs[i]? with
    | none => left; rfl
    | some v => right; rfl
  · simp [h]

theorem Lent.nil (fs) : Lent [] fs = fs := by
  apply List.ext_getElem?; intro i; rw [Lent.get]; simp

/-- The references the function holds to `a`. -/
def held (p : St) (α : Nat → V) (a : Nat) : Nat :=
  sumTo p.objs.length fun s => if α s = .ptr a then (p.get s).own else 0

/-- While the object `l` is there, so is `a`: it is below `l`, or it is there whatever this function does. -/
def Kept (H : Heap) (F : Nat → List V) (rest : Nat → Nat) (α : Nat → V) (l a : Nat) : Prop :=
  (∃ b, α l = .ptr b ∧ Below F b a) ∨ Prot H F rest a

/-- What the checker knows of object `s`, `o` in state `p`, is so. -/
structure ObjOk (H : Heap) (F : Nat → List V) (rest : Nat → Nat) (α : Nat → V) (p : St) (s : Nat) (o : Obj) :
    Prop where
  imm : o.immediate = true → ∃ n, α s = .imm n ∧ ∀ t, o.tag = some t → (n, 0) = t
  pers : o.persistent = true → ∀ a, α s = .ptr a → ∃ c, H a = some c ∧ c.count = 0
  outer : o.outer = true → ∀ a, α s = .ptr a → Prot H F rest a
  lend : ∀ l, l ∈ o.lenders → l < p.objs.length ∧ (Alive p l → ∀ a, α s = .ptr a → Kept H F rest α l a)
  /-- If it is an object at all: it may be a tagged scalar that no `case` has told apart from one. -/
  opened : o.opened = true → 0 < o.own ∧
    ∀ a, α s = .ptr a → ∃ c, H a = some c ∧ c.count = 1 ∧ F a = Lent o.masked c.fields
  tag : Alive p s → o.immediate = false → ∀ t, o.tag = some t → ∃ a c, α s = .ptr a ∧ H a = some c ∧ c.tag = t
  slot : Alive p s → ∀ i w, lookup i o.slots = some w →
    ∃ a c v, α s = .ptr a ∧ H a = some c ∧ c.fields[i]? = some v ∧ VRel H α p.objs.length w v ∧
      ∀ t, w ≠ .flag t
  asked : o.asked = true → ∃ a, α s = .ptr a
  boxed : Alive p s → ∀ k, o.boxed = some k → ∃ a c, α s = .ptr a ∧ H a = some c ∧ c.tag = (0, k) ∧ c.fields = []
  once : o.once = true → 0 < o.own ∧ ∀ a, α s = .ptr a → ∃ c, H a = some c ∧ c.count = 1

/-- What is outside a function's run: `rest`, the references everything else holds, and `priv`, objects
that nothing in the heap refers to. The function does not know of them, but for those it was given and has
promised to leave untouched. -/
structure Outside where
  rest : Nat → Nat
  priv : Nat → Prop

/-- The constants' objects are there: the persistent ones, and those that the interpreter holds, none of which is private to a
caller. -/
structure Consts (P : Prog) (H : Heap) (W : Outside) : Prop where
  pers : ∀ f a, P.const f = .ptr a → ∃ c, H a = some c ∧ c.count = 0
  held : ∀ f a, P.interp f = .ptr a → 0 < W.rest a ∧ ¬ W.priv a

theorem Consts.more {P H W} (h : Consts P H W) (L : Nat → Nat) : Consts P H ⟨fun a => W.rest a + L a, W.priv⟩ :=
  ⟨h.pers, fun f a hf => ⟨Nat.lt_of_lt_of_le (h.held f a hf).1 (Nat.le_add_right _ _), (h.held f a hf).2⟩⟩

/-- A run is as state `p` says. `gv`: values taken from the function, their references still counted. -/
structure Sat (P : Prog) (H : Heap) (F : Nat → List V) (top : Nat) (W : Outside) (gv : List V)
    (α : Nat → V) (e : Env) (p : St) : Prop where
  inv : HInv H F top fun a => W.rest a + held p α a + cnt a gv
  /-- An object with lent fields is an opened one of this function, or one it does not know of. -/
  full : ∀ a c, H a = some c → F a ≠ c.fields → W.priv a ∧ (∀ s, s < p.objs.length → α s ≠ .ptr a) ∨
    ∃ s, (p.get s).opened = true ∧ α s = .ptr a
  env : ∀ x w, lookup x p.env = some w → VRel H α p.objs.length w (e x)
  objs : ∀ s, s < p.objs.length → ObjOk H F W.rest α p s (p.get s)
  const : Consts P H W
  priv : ∀ a, W.priv a → refs F top a = 0 ∧ 0 < W.rest a ∧ (∃ c, H a = some c ∧ c.count ≠ 0) ∧
    V.ptr a ∉ gv ∧ ∀ s, s < p.objs.length → α s = .ptr a → (p.get s).untouched = true

/-- What a stretch of a run leaves as it was. -/
structure Adv (W : Outside) (H : Heap) (F : Nat → List V) (H' : Heap) (F' : Nat → List V) : Prop where
  keep : Keep W.rest H F H' F'
  priv : ∀ a, W.priv a → H' a = H a

theorem Adv.refl (W H F) : Adv W H F H F := ⟨Keep.refl _ _ _, fun _ _ => rfl⟩

/-! ## Sums of what is held -/

theorem held_setObj {p : St} {α s o a} (hs : s < p.objs.length) :
    held (p.setObj s o) α a + (if α s = .ptr a then (p.get s).own else 0) =
      held p α a + (if α s = .ptr a then o.own else 0) := by
  have := sumTo_upd (n := p.objs.length) (i := s)
    (f := fun t => if α t = .ptr a then (p.get t).own else 0)
    (g := fun t => if α t = .ptr a then ((p.setObj s o).get t).own else 0) hs
    fun t ht => by simp [p.get_setObj_ne ht]
  simpa [held, p.get_setObj_same hs] using this

theorem held_ge {p : St} {α s a} (hs : s < p.objs.length) (ha : α s = .ptr a) : (p.get s).own ≤ held p α a := by
  have := le_sumTo (f := fun t => if α t = .ptr a then (p.get t).own else 0) hs
  simpa [held, ha] using this

theorem held_ge2 {p : St} {α s t a} (hs : s < p.objs.length) (ht : t < p.objs.length) (hst : s ≠ t)
    (ha : α s = .ptr a) (ha' : α t = .ptr a) : (p.get s).own + (p.get t).own ≤ held p α a := by
  have h1 := held_setObj (p := p) (α := α) (s := s) (o := {}) (a := a) hs
  have h2 := held_ge (p := p.setObj s {}) (α := α) (s := t) (a := a) (by simpa using ht) ha'
  rw [p.get_setObj_ne (Ne.symm hst)] at h2
  simp [ha] at h1; omega

theorem held_push {p : St} {α v o a} :
    held (p.push o) (upd α p.objs.length v) a = held p α a + (if v = .ptr a then o.own else 0) := by
  simp only [held, St.len_push, sumTo]
  congr 1
  · exact sumTo_congr fun t ht => by simp [upd_ne α v (Nat.ne_of_lt ht), St.get_push, Nat.ne_of_lt ht]
  · simp [St.get_push]

theorem held_le {p q : St} {α a} (hl : q.objs.length = p.objs.length)
    (h : ∀ s, s < p.objs.length → α s = .ptr a → (q.get s).own ≤ (p.get s).own) : held q α a ≤ held p α a := by
  simp only [held, hl]
  refine sumTo_le fun s hs => ?_
  by_cases e : α s = .ptr a
  · simpa [e] using h s hs e
  · simp [e]

theorem held_eq {p q : St} {α} (hl : q.objs.length = p.objs.length)
    (h : ∀ s, s < p.objs.length → (q.get s).own = (p.get s).own) (a) : held q α a = held p α a := by
  simp only [held, hl]
  exact sumTo_congr fun s hs => by rw [h s hs]

/-! ## What follows -/

/-- What the checker says is there is kept alive by what the function or something else holds. -/
theorem prot_of {H F rest α} {p : St} (ok : ∀ s, s < p.objs.length → ObjOk H F rest α p s (p.get s)) {s}
    (hs : Alive p s) : ∀ a, α s = .ptr a → Prot H F (fun a => rest a + held p α a) a := by
  induction hs with
  | @base s hb =>
    intro a ha
    have hs := (Alive.base hb).lt
    have ok := ok s hs
    simp only [Obj.base, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with ((hb | hb) | hb) | hb
    · exact ⟨a, .inl (by have := held_ge hs ha; show 0 < rest a + held p α a; omega), .refl a⟩
    · exact ⟨a, .inr (ok.pers hb a ha), .refl a⟩
    · exact (ok.outer hb a ha).mono fun b => Nat.le_add_right _ _
    · obtain ⟨n, hn, _⟩ := ok.imm hb; rw [hn] at ha; cases ha
  | @lent s l hl hal ih =>
    intro a ha
    have hs := (Alive.lent hl hal).lt
    rcases ((ok s hs).lend l hl).2 hal a ha with ⟨b, hb, hr⟩ | hp
    · exact (ih b hb).reach hr.reach
    · exact hp.mono fun b => Nat.le_add_right _ _

namespace Sat
variable {P : Prog} {H : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {gv : List V} {α : Nat → V}
  {e : Env} {p : St}

theorem prot (h : Sat P H F top W gv α e p) {s} (hs : Alive p s) :
    ∀ a, α s = .ptr a → Prot H F (fun a => W.rest a + held p α a) a := prot_of h.objs hs

theorem rest_le (_ : Sat P H F top W gv α e p) (a) : W.rest a ≤ W.rest a + held p α a + cnt a gv := by omega

theorem live (h : Sat P H F top W gv α e p) {s} (hs : Alive p s) {a} (ha : α s = .ptr a) :
    ∃ c, H a = some c :=
  ((h.prot hs a ha).mono (rest' := fun a => W.rest a + held p α a + cnt a gv) fun _ => by omega).live h.inv

theorem opened_lt (_ : Sat P H F top W gv α e p) {s} (hs : (p.get s).opened = true) : s < p.objs.length := by
  rcases Nat.lt_or_ge s p.objs.length with h1 | h1
  · exact h1
  · rw [p.get_ge h1] at hs; simp at hs

/-- An object with one reference, the function's, has nothing else. -/
theorem one (h : Sat P H F top W gv α e p) {s a c} (hs : s < p.objs.length) (ha : α s = .ptr a)
    (hc : H a = some c) (h1 : c.count = 1) (ho : 0 < (p.get s).own) :
    (p.get s).own = 1 ∧ refs F top a = 0 ∧ W.rest a = 0 ∧ held p α a = 1 ∧ cnt a gv = 0 := by
  have h2 := held_ge hs ha
  obtain ⟨d, hd, h3⟩ := h.inv.acc a (by omega)
  rw [hc] at hd; cases hd; omega

/-- An opened object is held once, by the function. -/
theorem opened_one (h : Sat P H F top W gv α e p) {s} (hs : (p.get s).opened = true) {a} (ha : α s = .ptr a) :
    ∃ c, H a = some c ∧ c.count = 1 ∧ F a = Lent (p.get s).masked c.fields ∧
      (p.get s).own = 1 ∧ refs F top a = 0 ∧ W.rest a = 0 ∧ held p α a = 1 ∧ cnt a gv = 0 := by
  obtain ⟨h1, h2⟩ := (h.objs s (h.opened_lt hs)).opened hs
  obtain ⟨c, hc, hn, hF⟩ := h2 a ha
  exact ⟨c, hc, hn, hF, h.one (h.opened_lt hs) ha hc hn h1⟩

theorem opened_own (h : Sat P H F top W gv α e p) {s} (hs : (p.get s).opened = true) : 0 < (p.get s).own :=
  ((h.objs s (h.opened_lt hs)).opened hs).1

theorem reach_zero (h : Sat P H F top W gv α e p) {a b} (hz : refs F top a = 0) (hr : Reach F b a) : b = a := by
  cases hr with
  | refl => rfl
  | @step d _ _ hm =>
    exfalso
    have hd' : d < top := by
      rcases Nat.lt_or_ge d top with h1 | h1
      · exact h1
      · rw [h.inv.dead d (h.inv.bound d h1)] at hm; cases hm
    have := refs_pos hd' hm; omega

/-- Nothing is below itself where nothing refers to it. -/
theorem below_none (h : Sat P H F top W gv α e p) {a b} (hz : refs F top a = 0) : ¬ Below F b a := by
  rintro ⟨d, _, hm⟩
  have hd : d < top := by
    rcases Nat.lt_or_ge d top with h1 | h1
    · exact h1
    · rw [h.inv.dead d (h.inv.bound d h1)] at hm; cases hm
  have := refs_pos hd hm; omega

/-- Nothing else the checker says is there reaches an object with one reference, held by `s`. -/
theorem alone (h : Sat P H F top W gv α e p) {s a c} (hs : s < p.objs.length) (ha : α s = .ptr a)
    (hc : H a = some c) (h1 : c.count = 1) (ho : 0 < (p.get s).own)
    {t} (ht : Alive p t) {b} (hb : α t = .ptr b) (hr : Reach F b a) : t = s := by
  have h2 := h.one hs ha hc h1 ho
  have hba := h.reach_zero h2.2.1 hr
  subst hba
  cases ht with
  | @base t hb' =>
    have htl := (Alive.base hb').lt
    have ok := h.objs t htl
    by_cases e : t = s
    · exact e
    · exfalso
      simp only [Obj.base, Bool.or_eq_true, decide_eq_true_eq] at hb'
      rcases hb' with ((hb' | hb') | hb') | hb'
      · have := held_ge2 hs htl (Ne.symm e) ha hb; omega
      · obtain ⟨d, hd, h0⟩ := ok.pers hb' b hb; rw [hc] at hd; cases hd; omega
      · exact not_prot h.inv (rest := W.rest) h.rest_le hc (by omega) h2.2.1 h2.2.2.1 (ok.outer hb' b hb)
      · obtain ⟨n, hn, _⟩ := ok.imm hb'; rw [hn] at hb; cases hb
  | @lent _ l hl hal =>
    have htl := (Alive.lent hl hal).lt
    rcases ((h.objs t htl).lend l hl).2 hal b hb with ⟨d, _, hr'⟩ | hp
    · exact absurd hr' (h.below_none h2.2.1)
    · exact absurd hp (not_prot h.inv (rest := W.rest) h.rest_le hc (by omega) h2.2.1 h2.2.2.1)

/-- An object known to be held once is held once, by the function. -/
theorem once_one (h : Sat P H F top W gv α e p) {s} (hs : (p.get s).once = true) {a} (ha : α s = .ptr a) :
    ∃ c, H a = some c ∧ c.count = 1 ∧ (p.get s).own = 1 ∧ refs F top a = 0 ∧ W.rest a = 0 ∧ held p α a = 1 ∧ cnt a gv = 0 := by
  have hl : s < p.objs.length := by
    rcases Nat.lt_or_ge s p.objs.length with h1 | h1
    · exact h1
    · rw [p.get_ge h1] at hs; simp at hs
  obtain ⟨h1, h2⟩ := (h.objs s hl).once hs
  obtain ⟨c, hc, hn⟩ := h2 a ha
  exact ⟨c, hc, hn, h.one hl ha hc hn h1⟩

end Sat

theorem Adv.trans {P W H F H1 F1 H2 F2 top gv α e p} (h : Sat P H F top W gv α e p)
    (a1 : Adv W H F H1 F1) (a2 : Adv W H1 F1 H2 F2) : Adv W H F H2 F2 :=
  ⟨a1.keep.trans a2.keep h.inv h.rest_le, fun a ha => (a2.priv a ha).trans (a1.priv a ha)⟩

end Own
