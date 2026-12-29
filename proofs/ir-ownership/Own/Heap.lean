/-! # The heap: objects with counts, and what it means that the counts are right -/

namespace Own

/-! ## Sums over the numbers below a bound -/

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr {n f g} (h : ∀ i, i < n → f i = g i) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem sumTo_le {n f g} (h : ∀ i, i < n → f i ≤ g i) : sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [sumTo]; have := ih fun i hi => h i (by omega); have := h n (by omega); omega

theorem sumTo_upd {n f g i} (hi : i < n) (h : ∀ j, j ≠ i → g j = f j) :
    sumTo n g + f i = sumTo n f + g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases hin : i = n
    · subst hin
      rw [sumTo_congr (f := g) (g := f) fun j hj => h j (by omega)]; omega
    · have := ih (by omega); have := h n (by omega); omega

theorem sumTo_ext {n m f} (h : ∀ i, n ≤ i → f i = 0) (hm : n ≤ m) : sumTo m f = sumTo n f := by
  induction m with
  | zero => have : n = 0 := by omega
            subst this; rfl
  | succ m ih =>
    by_cases hnm : n = m + 1
    · subst hnm; rfl
    · simp only [sumTo]; rw [ih (by omega), h m (by omega)]; rfl

theorem le_sumTo {n f i} (hi : i < n) : f i ≤ sumTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases hin : i = n
    · subst hin; omega
    · have := ih (by omega); omega

theorem sumTo_pos {n f} (h : 0 < sumTo n f) : ∃ i, i < n ∧ 0 < f i := by
  induction n with
  | zero => simp [sumTo] at h
  | succ n ih =>
    simp only [sumTo] at h
    by_cases hn : 0 < f n
    · exact ⟨n, by omega, hn⟩
    · obtain ⟨i, hi, hf⟩ := ih (by omega)
      exact ⟨i, by omega, hf⟩

/-! ## Values, objects, heaps -/

/-- A value: a number (a scalar, or a tagged one), or the address of an object. -/
inductive V where
  | imm (n : Nat)
  | ptr (a : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What a cell was made as: the constructor's index, and the size of the cell. -/
abbrev Kind := Nat × Nat

/-- A number's place in a cell, never 0: behind `n` words, `o` bytes on, and its type, one of `usize`, `u8`, `u16`, `u32`, `u64`,
`float` and `float32` in this order. -/
def place (n o ty : Nat) : Nat := ((n * 2 ^ 16 + o) * 8 + ty) + 1

/-- The first byte of place `k`, and how many it has. -/
def bytesAt (k : Nat) : Nat × Nat :=
  let at' := (k - 1) / 8
  (8 * (at' / 2 ^ 16) + at' % 2 ^ 16, [8, 1, 2, 4, 8, 8, 4].getD ((k - 1) % 8) 8)

/-- Whether two places have a byte in common. -/
def meets (k l : Nat) : Bool :=
  (bytesAt k).1 < (bytesAt l).1 + (bytesAt l).2 && (bytesAt l).1 < (bytesAt k).1 + (bytesAt k).2

/-- What the places of a cell hold, `ns` before, once `n` is written at place `k`: any number at another place that has a byte
in common with it. -/
def Wrote (ns : Nat → Nat) (k n : Nat) (w : Nat → Nat) : Prop := w k = n ∧ ∀ l, l ≠ k → meets k l = false → w l = ns l

theorem wrote_upd {ns : Nat → Nat} {k n : Nat} : Wrote ns k n (fun l => if l = k then n else ns l) :=
  ⟨by simp, fun l h _ => by simp [h]⟩

/-- An object: its count (0: persistent, never counted), its kind, the values it holds, and what else it holds, as
numbers: those of its number fields, by place; a string's characters; which function a closure is of. -/
structure Cell where
  count : Nat
  tag : Kind
  fields : List V
  nums : Nat → Nat

abbrev Heap := Nat → Option Cell

def Heap.set (H : Heap) (a : Nat) (c : Option Cell) : Heap := fun b => if b = a then c else H b

@[simp] theorem Heap.set_same (H : Heap) (a c) : H.set a c a = c := by simp [Heap.set]
theorem Heap.set_ne (H : Heap) {a b : Nat} (c) (h : b ≠ a) : H.set a c b = H b := by simp [Heap.set, h]

/-- How many times `a` is among some values. -/
def cnt (a : Nat) : List V → Nat
  | [] => 0
  | v :: vs => (if v = .ptr a then 1 else 0) + cnt a vs

@[simp] theorem cnt_nil (a) : cnt a [] = 0 := rfl

theorem cnt_append (a vs ws) : cnt a (vs ++ ws) = cnt a vs + cnt a ws := by
  induction vs with
  | nil => simp [cnt]
  | cons v vs ih => simp only [List.cons_append, cnt, ih]; omega

theorem cnt_pos {a vs} : 0 < cnt a vs ↔ V.ptr a ∈ vs := by
  induction vs with
  | nil => simp [cnt]
  | cons v vs ih =>
    simp only [cnt, List.mem_cons]
    by_cases h : v = .ptr a
    · simp [h]; omega
    · have : V.ptr a ≠ v := fun e => h e.symm
      simp [h, this, ih]

theorem cnt_set {a vs i} {v w : V} (h : vs[i]? = some v) :
    cnt a (vs.set i w) + (if v = .ptr a then 1 else 0) = cnt a vs + (if w = .ptr a then 1 else 0) := by
  induction vs generalizing i with
  | nil => simp at h
  | cons u us ih =>
    cases i with
    | zero => simp at h; subst h; simp only [List.set_cons_zero, cnt]; omega
    | succ i => simp at h; have := ih h; simp only [List.set_cons_succ, cnt]; omega

/-- The references objects hold, `F b` being what is counted of object `b`'s fields. -/
def refs (F : Nat → List V) (top a : Nat) : Nat := sumTo top fun b => cnt a (F b)

/-- `vs`, but for some places that hold 0: what is counted of an object some of whose fields are lent
to the function that holds it. -/
def Masked (F vs : List V) : Prop :=
  F.length = vs.length ∧ ∀ i : Nat, F[i]? = vs[i]? ∨ F[i]? = some (V.imm 0)

theorem Masked.refl (vs) : Masked vs vs := ⟨rfl, fun _ => .inl rfl⟩

theorem Masked.mem {F vs a} (h : Masked F vs) (m : V.ptr a ∈ F) : V.ptr a ∈ vs := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
  rcases h.2 i with e | e
  · exact List.mem_iff_getElem?.2 ⟨i, by rw [← e, hi]⟩
  · rw [hi] at e; cases e

/-- The heap's counts are right: `held` is how many references each object has from outside the heap. -/
structure HInv (H : Heap) (F : Nat → List V) (top : Nat) (held : Nat → Nat) : Prop where
  bound : ∀ a, top ≤ a → H a = none
  dead : ∀ a, H a = none → F a = []
  mask : ∀ a c, H a = some c → Masked (F a) c.fields
  /-- An object with lent fields has a holder. -/
  full : ∀ a c, H a = some c → F a ≠ c.fields → 0 < held a ∧ c.count ≠ 0
  /-- An object something refers to is there, and is counted at least as often. -/
  acc : ∀ a, 0 < refs F top a + held a →
    ∃ c, H a = some c ∧ (c.count = 0 ∨ refs F top a + held a ≤ c.count)
  /-- A persistent object holds persistent ones. -/
  pers : ∀ a c, H a = some c → c.count = 0 → ∀ b, V.ptr b ∈ c.fields → ∃ d, H b = some d ∧ d.count = 0

theorem refs_pos {F top a b} (hb : b < top) (h : V.ptr a ∈ F b) : 0 < refs F top a :=
  Nat.lt_of_lt_of_le (cnt_pos.2 h) (le_sumTo (f := fun b => cnt a (F b)) hb)

theorem HInv.lt {H F top held a} (h : HInv H F top held) {c} (ha : H a = some c) : a < top := by
  rcases Nat.lt_or_ge a top with h1 | h1
  · exact h1
  · rw [h.bound a h1] at ha; cases ha

theorem HInv.field {H F top held b a} (h : HInv H F top held) (hf : V.ptr a ∈ F b) :
    ∃ c, H a = some c := by
  have hb : b < top := by
    rcases Nat.lt_or_ge b top with h1 | h1
    · exact h1
    · rw [h.dead b (h.bound b h1)] at hf; cases hf
  obtain ⟨c, hc, _⟩ := h.acc a (by have := refs_pos hb hf; omega)
  exact ⟨c, hc⟩

/-- The counts stay right for fewer holders of whole objects. -/
theorem HInv.mono {H F top held held'} (h : HInv H F top held) (hle : ∀ a, held' a ≤ held a)
    (hf : ∀ a c, H a = some c → F a ≠ c.fields → 0 < held' a) : HInv H F top held' :=
  { h with
    full := fun a c hc hne => ⟨hf a c hc hne, (h.full a c hc hne).2⟩
    acc := fun a hp => by
      obtain ⟨c, hc, h1⟩ := h.acc a (by have := hle a; omega)
      exact ⟨c, hc, h1.imp_right fun h2 => by have := hle a; omega⟩ }

theorem HInv.congr {H F top held held'} (h : HInv H F top held) (he : ∀ a, held' a = held a) :
    HInv H F top held' := by
  have : held' = held := funext he
  exact this ▸ h

/-! ## What is reachable, and what a run must leave alone -/

inductive Reach (F : Nat → List V) : Nat → Nat → Prop where
  | refl (a) : Reach F a a
  | step {a b c} : Reach F a b → V.ptr c ∈ F b → Reach F a c

theorem Reach.trans {F a b c} (h1 : Reach F a b) (h2 : Reach F b c) : Reach F a c := by
  induction h2 with
  | refl => exact h1
  | step _ hm ih => exact .step ih hm

/-- `a` is a field of something that one gets to from `b`: never `b` itself, if nothing refers to that. -/
def Below (F : Nat → List V) (b a : Nat) : Prop := ∃ d, Reach F b d ∧ V.ptr a ∈ F d

theorem Below.reach {F b a} (h : Below F b a) : Reach F b a := by obtain ⟨d, h1, h2⟩ := h; exact .step h1 h2
theorem Below.after {F b c a} (h : Reach F b c) (h' : Below F c a) : Below F b a := by
  obtain ⟨d, h1, h2⟩ := h'; exact ⟨d, h.trans h1, h2⟩
theorem Below.field {F b a} (h : V.ptr a ∈ F b) : Below F b a := ⟨b, .refl b, h⟩

/-- An object kept alive by what `rest` holds, or by a persistent one. -/
def Prot (H : Heap) (F : Nat → List V) (rest : Nat → Nat) (a : Nat) : Prop :=
  ∃ r, (0 < rest r ∨ ∃ c, H r = some c ∧ c.count = 0) ∧ Reach F r a

theorem Prot.mono {H F rest rest' a} (h : Prot H F rest a) (hle : ∀ a, rest a ≤ rest' a) :
    Prot H F rest' a := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, h1.imp_left fun h => Nat.lt_of_lt_of_le h (hle r), h2⟩

theorem Prot.reach {H F rest a b} (h : Prot H F rest a) (hr : Reach F a b) : Prot H F rest b := by
  obtain ⟨r, h1, h2⟩ := h; exact ⟨r, h1, h2.trans hr⟩

theorem Prot.live {H F top held a} (hi : HInv H F top held) (h : Prot H F held a) :
    ∃ c, H a = some c := by
  obtain ⟨r, h1, h2⟩ := h
  cases h2 with
  | refl =>
    rcases h1 with h1 | ⟨c, hc, _⟩
    · obtain ⟨c, hc, _⟩ := hi.acc a (by omega); exact ⟨c, hc⟩
    · exact ⟨c, hc⟩
  | step _ hm => exact hi.field hm

/-- What a run leaves as it was: every object kept alive by what `rest` holds. -/
def Keep (rest : Nat → Nat) (H : Heap) (F : Nat → List V) (H' : Heap) (F' : Nat → List V) : Prop :=
  ∀ a, Prot H F rest a → ∀ c, H a = some c →
    F' a = F a ∧ ∃ c', H' a = some c' ∧ c'.tag = c.tag ∧ c'.fields = c.fields ∧ (c'.count = 0 ↔ c.count = 0) ∧ c'.nums = c.nums

theorem Keep.refl (rest H F) : Keep rest H F H F := fun _ _ c hc => ⟨rfl, c, hc, rfl, rfl, Iff.rfl, rfl⟩

theorem Keep.reach {rest H F H' F' top held r a} (k : Keep rest H F H' F') (hi : HInv H F top held)
    (hle : ∀ a, rest a ≤ held a) (hp : Prot H F rest r) (hr : Reach F r a) : Reach F' r a := by
  induction hr with
  | refl => exact .refl _
  | step h1 hm ih =>
    obtain ⟨c, hc⟩ := Prot.live hi ((hp.reach h1).mono hle)
    exact .step ih (by rw [(k _ (hp.reach h1) c hc).1]; exact hm)

theorem Keep.prot {rest H F H' F' top held a} (k : Keep rest H F H' F') (hi : HInv H F top held)
    (hle : ∀ a, rest a ≤ held a) (hp : Prot H F rest a) : Prot H' F' rest a := by
  obtain ⟨r, h1, h2⟩ := hp
  refine ⟨r, h1.imp_right ?_, k.reach hi hle ⟨r, h1, .refl r⟩ h2⟩
  rintro ⟨c, hc, h0⟩
  obtain ⟨_, c', hc', _, _, h0', _⟩ := k r ⟨r, .inr ⟨c, hc, h0⟩, .refl r⟩ c hc
  exact ⟨c', hc', h0'.2 h0⟩

theorem Keep.trans {rest H F H1 F1 H2 F2 top held} (k1 : Keep rest H F H1 F1) (k2 : Keep rest H1 F1 H2 F2)
    (hi : HInv H F top held) (hle : ∀ a, rest a ≤ held a) : Keep rest H F H2 F2 := by
  intro a hp c hc
  obtain ⟨e1, c1, hc1, t1, f1, z1, n1⟩ := k1 a hp c hc
  obtain ⟨e2, c2, hc2, t2, f2, z2, n2⟩ := k2 a (k1.prot hi hle hp) c1 hc1
  exact ⟨e2.trans e1, c2, hc2, t2.trans t1, f2.trans f1, z2.trans z1, n2.trans n1⟩

theorem Keep.mono {rest rest' H F H' F'} (k : Keep rest' H F H' F') (hle : ∀ a, rest a ≤ rest' a) :
    Keep rest H F H' F' := fun a hp c hc => k a (hp.mono hle) c hc

/-! ## The heap's operations keep the counts right -/

def upd {α} (f : Nat → α) (a : Nat) (v : α) : Nat → α := fun b => if b = a then v else f b

@[simp] theorem upd_same {α} (f : Nat → α) (a v) : upd f a v a = v := by simp [upd]
theorem upd_ne {α} (f : Nat → α) {a b : Nat} (v) (h : b ≠ a) : upd f a v b = f b := by simp [upd, h]

theorem refs_upd {F top a} (v) (ha : a < top) (b) :
    refs (upd F a v) top b + cnt b (F a) = refs F top b + cnt b v := by
  have := sumTo_upd (f := fun c => cnt b (F c)) (g := fun c => cnt b (upd F a v c)) ha
    fun j hj => by simp [upd_ne _ _ hj]
  simpa [refs] using this

theorem refs_top {H F top held} (h : HInv H F top held) {m} (hm : top ≤ m) (b) :
    refs F m b = refs F top b :=
  sumTo_ext (fun i hi => by simp [h.dead i (h.bound i hi)]) hm

/-- An object's content and what is counted of it change, not its count. -/
theorem HInv.change {H F top} {held held' : Nat → Nat} {a c c' F2} (h : HInv H F top held) (ha : H a = some c)
    (h0 : c.count ≠ 0) (hcount : c'.count = c.count) (hm : Masked F2 c'.fields)
    (hle : ∀ b, (∃ d, H b = some d ∧ d.count = 0) ∨ cnt b F2 + held' b ≤ cnt b (F a) + held b)
    (hfa : F2 ≠ c'.fields → 0 < held' a)
    (hf : ∀ b d, b ≠ a → H b = some d → F b ≠ d.fields → 0 < held' b) :
    HInv (H.set a (some c')) (upd F a F2) top held' := by
  have hlt := h.lt ha
  constructor
  · intro b hb; rw [Heap.set_ne _ _ (by omega)]; exact h.bound b hb
  · intro b hb
    by_cases e : b = a
    · subst e; simp at hb
    · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e]; exact h.dead b hb
  · intro b d hb
    by_cases e : b = a
    · subst e; simp at hb; subst hb; simpa using hm
    · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e]; exact h.mask b d hb
  · intro b d hb hne
    by_cases e : b = a
    · subst e; simp at hb hne; subst hb; exact ⟨hfa hne, by omega⟩
    · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e] at hne
      exact ⟨hf b d e hb hne, (h.full b d hb hne).2⟩
  · intro b hb
    have h1 := refs_upd (F := F) F2 hlt b
    rcases hle b with ⟨d, hd, h0'⟩ | h2
    · have e : b ≠ a := fun e => by subst e; rw [ha] at hd; cases hd; exact h0 h0'
      exact ⟨d, by rw [Heap.set_ne _ _ e]; exact hd, .inl h0'⟩
    obtain ⟨d, hd, h3⟩ := h.acc b (by omega)
    by_cases e : b = a
    · subst e; rw [ha] at hd; cases hd
      exact ⟨c', by simp, .inr (by rcases h3 with h3 | h3 <;> omega)⟩
    · exact ⟨d, by rw [Heap.set_ne _ _ e]; exact hd, h3.imp_right fun h3 => by omega⟩
  · intro b d hb h1 x hx
    by_cases e : b = a
    · subst e; simp at hb; subst hb; omega
    · rw [Heap.set_ne _ _ e] at hb
      obtain ⟨g, hg, hg0⟩ := h.pers b d hb h1 x hx
      refine ⟨g, ?_, hg0⟩
      rw [Heap.set_ne _ _ ?_]; exact hg
      intro e; subst e; rw [ha] at hg; cases hg; exact h0 hg0

/-- Only an object's count changes. -/
theorem HInv.recount {H F top} {held held' : Nat → Nat} {a c n} (h : HInv H F top held) (ha : H a = some c)
    (h0 : c.count ≠ 0) (hn : n ≠ 0) (hle : refs F top a + held' a ≤ n)
    (hfa : F a ≠ c.fields → 0 < held' a) (ho : ∀ b, b ≠ a → held' b = held b) :
    HInv (H.set a (some { c with count := n })) F top held' := by
  constructor
  · intro b hb; rw [Heap.set_ne _ _ (by have := h.lt ha; omega)]; exact h.bound b hb
  · intro b hb
    by_cases e : b = a
    · subst e; simp at hb
    · rw [Heap.set_ne _ _ e] at hb; exact h.dead b hb
  · intro b d hb
    by_cases e : b = a
    · subst e; simp at hb; subst hb; exact h.mask b c ha
    · rw [Heap.set_ne _ _ e] at hb; exact h.mask b d hb
  · intro b d hb hne
    by_cases e : b = a
    · subst e; simp at hb; subst hb; exact ⟨hfa hne, hn⟩
    · rw [Heap.set_ne _ _ e] at hb; rw [ho b e]; exact h.full b d hb hne
  · intro b hb
    by_cases e : b = a
    · subst e; exact ⟨{ c with count := n }, by simp, .inr hle⟩
    · rw [ho b e] at hb ⊢; rw [Heap.set_ne _ _ e]; exact h.acc b hb
  · intro b d hb h1 x hx
    by_cases e : b = a
    · subst e; simp at hb; subst hb; exact absurd h1 hn
    · rw [Heap.set_ne _ _ e] at hb
      obtain ⟨g, hg, hg0⟩ := h.pers b d hb h1 x hx
      refine ⟨g, ?_, hg0⟩
      rw [Heap.set_ne _ _ ?_]; exact hg
      intro e; subst e; rw [ha] at hg; cases hg; exact h0 hg0

/-- A new object, whose counted fields come out of what was held. -/
theorem HInv.refs_alloc {H F top} {held : Nat → Nat} {a} (h : HInv H F top held) (ha : H a = none) (Fa b) :
    refs (upd F a Fa) (max top (a + 1)) b = refs F top b + cnt b Fa := by
  have h1 := refs_upd (F := F) (top := max top (a + 1)) (a := a) Fa (by omega) b
  rw [h.dead a ha, refs_top h (m := max top (a + 1)) (by omega)] at h1; simpa using h1

theorem HInv.alloc {H F top} {held held' : Nat → Nat} {a vs Fa} {t : Kind} (h : HInv H F top held) (ha : H a = none)
    (hm : Masked Fa vs) (hle : ∀ b, held' b + cnt b Fa ≤ held b)
    (hf : ∀ b d, H b = some d → F b ≠ d.fields → 0 < held' b) :
    HInv (H.set a (some ⟨1, t, vs, nums⟩)) (upd F a Fa) (max top (a + 1))
      (fun b => held' b + if b = a then 1 else 0) := by
  have hz : refs F top a + held a = 0 := by
    rcases Nat.eq_zero_or_pos (refs F top a + held a) with e | e
    · exact e
    · obtain ⟨c, hc, _⟩ := h.acc a e; rw [ha] at hc; cases hc
  have hr : ∀ b, refs (upd F a Fa) (max top (a + 1)) b = refs F top b + cnt b Fa := by
    intro b
    have h1 := refs_upd (F := F) (top := max top (a + 1)) (a := a) Fa (by omega) b
    rw [h.dead a ha, refs_top h (m := max top (a + 1)) (by omega)] at h1; simpa using h1
  constructor
  · intro b hb; rw [Heap.set_ne _ _ (by omega)]; exact h.bound b (by omega)
  · intro b hb
    by_cases e : b = a
    · subst e; simp at hb
    · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e]; exact h.dead b hb
  · intro b d hb
    by_cases e : b = a
    · subst e; simp at hb; subst hb; simpa using hm
    · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e]; exact h.mask b d hb
  · intro b d hb hne
    by_cases e : b = a
    · subst e; simp at hb; subst hb; simp
    · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e] at hne
      exact ⟨by have := hf b d hb hne; omega, (h.full b d hb hne).2⟩
  · intro b hb
    simp only [hr] at hb ⊢
    by_cases e : b = a
    · subst e; exact ⟨⟨1, t, vs, nums⟩, by simp, .inr (by have := hle b; simp; omega)⟩
    · simp only [e, ite_false] at hb ⊢
      obtain ⟨d, hd, h3⟩ := h.acc b (by have := hle b; omega)
      exact ⟨d, by rw [Heap.set_ne _ _ e]; exact hd, h3.imp_right fun h3 => by have := hle b; omega⟩
  · intro b d hb h1 x hx
    by_cases e : b = a
    · subst e; simp at hb; subst hb; simp at h1
    · rw [Heap.set_ne _ _ e] at hb
      obtain ⟨g, hg, hg0⟩ := h.pers b d hb h1 x hx
      refine ⟨g, ?_, hg0⟩
      rw [Heap.set_ne _ _ ?_]; exact hg
      intro e; subst e; rw [ha] at hg; cases hg

/-- An object nothing refers to any more goes; what is counted of it is held instead. -/
theorem HInv.free {H F top} {held held' : Nat → Nat} {a c} (h : HInv H F top held) (ha : H a = some c)
    (h0 : c.count ≠ 0) (hz : refs F top a = 0) (hz' : held' a = 0)
    (hle : ∀ b, b ≠ a → held' b ≤ held b + cnt b (F a))
    (hf : ∀ b d, b ≠ a → H b = some d → F b ≠ d.fields → 0 < held' b) :
    HInv (H.set a none) (upd F a []) top held' := by
  have hlt := h.lt ha
  have hr : ∀ b, refs (upd F a []) top b + cnt b (F a) = refs F top b := fun b => by
    simpa using refs_upd (F := F) [] hlt b
  constructor
  · intro b hb; rw [Heap.set_ne _ _ (by omega)]; exact h.bound b hb
  · intro b hb
    by_cases e : b = a
    · subst e; simp
    · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e]; exact h.dead b hb
  · intro b d hb
    by_cases e : b = a
    · subst e; simp at hb
    · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e]; exact h.mask b d hb
  · intro b d hb hne
    by_cases e : b = a
    · subst e; simp at hb
    · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e] at hne
      exact ⟨hf b d e hb hne, (h.full b d hb hne).2⟩
  · intro b hb
    have h1 := hr b
    by_cases e : b = a
    · subst e; omega
    · have h2 := hle b e
      obtain ⟨d, hd, h3⟩ := h.acc b (by omega)
      exact ⟨d, by rw [Heap.set_ne _ _ e]; exact hd, h3.imp_right fun h3 => by omega⟩
  · intro b d hb h1 x hx
    by_cases e : b = a
    · subst e; simp at hb
    · rw [Heap.set_ne _ _ e] at hb
      obtain ⟨g, hg, hg0⟩ := h.pers b d hb h1 x hx
      refine ⟨g, ?_, hg0⟩
      rw [Heap.set_ne _ _ ?_]; exact hg
      intro e; subst e; rw [ha] at hg; cases hg; exact h0 hg0

/-! ## Releasing references -/

/-- Releases one reference of each value, in order (`lean_dec`): an object whose count reaches 0 goes,
and what it held is released. `none`: an object that is not there was released. -/
inductive Drop : Heap → List V → Option Heap → Prop where
  | nil (H) : Drop H [] (some H)
  | imm {H n vs r} : Drop H vs r → Drop H (.imm n :: vs) r
  | dead {H a vs} : H a = none → Drop H (.ptr a :: vs) none
  | pers {H a vs c r} : H a = some c → c.count = 0 → Drop H vs r → Drop H (.ptr a :: vs) r
  | dec {H a vs c k r} : H a = some c → c.count = k + 2 →
      Drop (H.set a (some { c with count := k + 1 })) vs r → Drop H (.ptr a :: vs) r
  | free {H a vs c r} : H a = some c → c.count = 1 →
      Drop (H.set a none) (c.fields ++ vs) r → Drop H (.ptr a :: vs) r

/-- What only `rest` keeps alive is not `a`, an object with one reference that `rest` does not hold. -/
theorem not_prot {H F top rest held a c} (h : HInv H F top held) (hle : ∀ b, rest b ≤ held b)
    (ha : H a = some c) (h0 : c.count ≠ 0) (hz : refs F top a = 0) (hr : rest a = 0) : ¬ Prot H F rest a := by
  rintro ⟨r, h1, h2⟩
  cases h2 with
  | refl =>
    rcases h1 with h1 | ⟨d, hd, h1⟩
    · omega
    · rw [ha] at hd; cases hd; exact h0 h1
  | @step b _ h2 hm =>
    obtain ⟨d, hd⟩ := Prot.live h (Prot.mono ⟨r, h1, h2⟩ hle)
    have := refs_pos (h.lt hd) hm; omega

theorem ptr_ne {a b : Nat} (h : b ≠ a) : V.ptr a ≠ V.ptr b := fun e => h (by cases e; rfl)

theorem Drop.ok {H vs r} (d : Drop H vs r) : ∀ {F top rest}, HInv H F top (fun a => rest a + cnt a vs) →
    (∀ a c, H a = some c → F a ≠ c.fields → 0 < rest a) →
    ∃ H' F', r = some H' ∧ HInv H' F' top rest ∧ Keep rest H F H' F' ∧
      ∀ a, refs F top a = 0 → V.ptr a ∉ vs → H' a = H a ∧ refs F' top a = 0 := by
  induction d with
  | nil H => intro F top rest h _; exact ⟨H, F, rfl, h, Keep.refl _ _ _, fun a h0 _ => ⟨rfl, h0⟩⟩
  | imm _ ih =>
    intro F top rest h hm
    obtain ⟨H', F', e, h1, h2, h3⟩ := ih (h.congr fun a => by simp [cnt]) hm
    exact ⟨H', F', e, h1, h2, fun a h0 hn => h3 a h0 fun m => hn (List.mem_cons_of_mem _ m)⟩
  | @dead H a vs ha =>
    intro F top rest h _
    obtain ⟨c, hc, _⟩ := h.acc a (by simp [cnt]; omega)
    rw [ha] at hc; cases hc
  | @pers H a vs c r ha h0 _ ih =>
    intro F top rest h hm
    obtain ⟨H', F', e, h1, h2, h3⟩ := ih (h.mono (held' := fun b => rest b + cnt b vs)
      (fun b => by simp [cnt]) fun b d hb hne => by have := hm b d hb hne; omega) hm
    exact ⟨H', F', e, h1, h2, fun a h0 hn => h3 a h0 fun m => hn (List.mem_cons_of_mem _ m)⟩
  | @dec H a vs c k r ha hk _ ih =>
    intro F top rest h hm
    have hle : refs F top a + (rest a + cnt a vs) ≤ k + 1 := by
      obtain ⟨d, hd, h4⟩ := h.acc a (by simp [cnt]; omega)
      rw [ha] at hd; cases hd; simp [cnt] at h4; omega
    have hi := h.recount (held' := fun b => rest b + cnt b vs) (n := k + 1) ha (by omega) (by omega) hle
      (fun hne => by have := hm a c ha hne; omega) fun b hb => by simp [cnt, ptr_ne hb]
    obtain ⟨H', F', e, h1, h2, h3⟩ := ih hi fun b d hb hne => by
      by_cases e : b = a
      · subst e; simp at hb; subst hb; exact hm b c ha hne
      · rw [Heap.set_ne _ _ e] at hb; exact hm b d hb hne
    refine ⟨H', F', e, h1, ?_, ?_⟩
    · refine Keep.trans ?_ h2 h (fun b => by omega)
      intro b _ d hb
      refine ⟨rfl, ?_⟩
      by_cases e : b = a
      · subst e; rw [ha] at hb; cases hb; exact ⟨{ c with count := k + 1 }, by simp, rfl, rfl, by simp; omega, rfl⟩
      · exact ⟨d, by rw [Heap.set_ne _ _ e]; exact hb, rfl, rfl, Iff.rfl, rfl⟩
    · intro b h0 hn
      obtain ⟨h4, h5⟩ := h3 b h0 fun m => hn (List.mem_cons_of_mem _ m)
      have e : b ≠ a := fun e => hn (by subst e; exact List.mem_cons_self ..)
      exact ⟨by rw [h4, Heap.set_ne _ _ e], h5⟩
  | @free H a vs c r ha hk _ ih =>
    intro F top rest h hm
    have hz : refs F top a = 0 ∧ rest a = 0 ∧ cnt a vs = 0 := by
      obtain ⟨d, hd, h4⟩ := h.acc a (by simp [cnt]; omega)
      rw [ha] at hd; cases hd; simp [cnt] at h4; omega
    have hF : F a = c.fields := by
      by_cases e : F a = c.fields
      · exact e
      · have := hm a c ha e; omega
    have hself : cnt a c.fields = 0 := by
      rcases Nat.eq_zero_or_pos (cnt a c.fields) with e | e
      · exact e
      · have := refs_pos (F := F) (h.lt ha) (by rw [hF]; exact cnt_pos.1 e); omega
    have hm' : ∀ b d, (H.set a none) b = some d → upd F a [] b ≠ d.fields → 0 < rest b := by
      intro b d hb hne
      by_cases e : b = a
      · subst e; simp at hb
      · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e] at hne; exact hm b d hb hne
    have hi : HInv (H.set a none) (upd F a []) top (fun b => rest b + cnt b (c.fields ++ vs)) := by
      refine h.free ha (by omega) hz.1 (by simp only [cnt_append]; omega) ?_ ?_
      · intro b hb; simp only [cnt_append, cnt, ptr_ne hb, ite_false, hF]; omega
      · intro b d hb h4 h5; have := hm b d h4 h5; omega
    obtain ⟨H', F', e, h1, h2, h3⟩ := ih hi hm'
    refine ⟨H', F', e, h1, ?_, ?_⟩
    · refine Keep.trans ?_ h2 h (fun b => by omega)
      intro b hp d hb
      have e : b ≠ a := fun e => by
        subst e; exact not_prot h (fun b => by omega) ha (by omega) hz.1 hz.2.1 hp
      exact ⟨upd_ne _ _ e, d, by rw [Heap.set_ne _ _ e]; exact hb, rfl, rfl, Iff.rfl, rfl⟩
    · intro b h0 hn
      have e : b ≠ a := fun e => hn (by subst e; exact List.mem_cons_self ..)
      have h5 : refs (upd F a []) top b = 0 := by
        have := refs_upd (F := F) [] (h.lt ha) b; simp at this; omega
      have h6 : V.ptr b ∉ c.fields := fun m => by
        have := refs_pos (F := F) (h.lt ha) (by rw [hF]; exact m); omega
      obtain ⟨h7, h8⟩ := h3 b h5 fun m => by
        rcases List.mem_append.1 m with m | m
        · exact h6 m
        · exact hn (List.mem_cons_of_mem _ m)
      exact ⟨by rw [h7, Heap.set_ne _ _ e], h8⟩

end Own
