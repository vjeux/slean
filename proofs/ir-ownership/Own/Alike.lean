import Own.Sound

/-! # The same values, whoever else holds them -/

namespace Own

/-! ## Values in two heaps -/

/-- Values that stand for one another; `B` says so of addresses. -/
def VB (B : Nat → Nat → Prop) : V → V → Prop
  | .imm n, .imm m => n = m
  | .ptr a, .ptr b => B a b
  | _, _ => False

/-- The same of an object's fields, one by one. -/
def VsB (B : Nat → Nat → Prop) (vs ws : List V) : Prop :=
  vs.length = ws.length ∧ ∀ (i : Nat) (v w : V), vs[i]? = some v → ws[i]? = some w → VB B v w

/-- Two heaps hold the same below each pair of `B`, as far as `F1` and `F2` say what the objects hold. `has`: which numbers an
object of a kind has; at any other place is what was in memory. -/
def Bis (has : Kind → Nat → Prop) (H1 : Heap) (F1 : Nat → List V) (H2 : Heap) (F2 : Nat → List V) (B : Nat → Nat → Prop) : Prop :=
  ∀ a b, B a b → ∃ c d, H1 a = some c ∧ H2 b = some d ∧ c.tag = d.tag ∧ (∀ k, has c.tag k → c.nums k = d.nums k) ∧ VsB B (F1 a) (F2 b)

/-- What is in an object's fields. -/
def fieldsOf (H : Heap) (a : Nat) : List V := match H a with | some c => c.fields | none => []

theorem fieldsOf_some {H : Heap} {a c} (h : H a = some c) : fieldsOf H a = c.fields := by simp [fieldsOf, h]

/-- `v` in `H1` is the value that `w` is in `H2`. -/
def SameVal (has : Kind → Nat → Prop) (H1 : Heap) (v : V) (H2 : Heap) (w : V) : Prop :=
  ∃ B, Bis has H1 (fieldsOf H1) H2 (fieldsOf H2) B ∧ VB B v w

theorem VB.id {B : Nat → Nat → Prop} {v : V} (h : ∀ b, v = .ptr b → B b b) : VB B v v := by
  cases v with
  | imm n => rfl
  | ptr a => exact h a rfl

theorem VB.mono {B B' : Nat → Nat → Prop} {v w : V} (h : VB B v w) (hB : ∀ a b, v = .ptr a → w = .ptr b → B a b → B' a b) : VB B' v w := by
  cases v <;> cases w <;> simp_all [VB]

theorem VB.trans {B1 B2 : Nat → Nat → Prop} {u v w : V} (h1 : VB B1 u v) (h2 : VB B2 v w) : VB (fun a c => ∃ b, B1 a b ∧ B2 b c) u w := by
  cases u with
  | imm n => cases v <;> cases w <;> simp_all [VB]
  | ptr a => cases v with
    | imm m => simp [VB] at h1
    | ptr b => cases w with
      | imm m => simp [VB] at h2
      | ptr c => exact ⟨b, h1, h2⟩

theorem VsB.trans {B1 B2 : Nat → Nat → Prop} {us vs ws : List V} (h1 : VsB B1 us vs) (h2 : VsB B2 vs ws) :
    VsB (fun a c => ∃ b, B1 a b ∧ B2 b c) us ws := by
  refine ⟨h1.1.trans h2.1, fun i u w hu hw => ?_⟩
  have hi : i < us.length := by
    rcases Nat.lt_or_ge i us.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hu; cases hu
  have hv : vs[i]? = some (vs[i]'(by rw [← h1.1]; exact hi)) := List.getElem?_eq_getElem _
  exact (h1.2 i u _ hu hv).trans (h2.2 i _ w hv hw)

theorem SameVal.trans {has H1 u H2 v H3 w} (h1 : SameVal has H1 u H2 v) (h2 : SameVal has H2 v H3 w) : SameVal has H1 u H3 w := by
  obtain ⟨B1, b1, v1⟩ := h1
  obtain ⟨B2, b2, v2⟩ := h2
  refine ⟨_, ?_, v1.trans v2⟩
  rintro a c ⟨b, h3, h4⟩
  obtain ⟨c1, c2, h5, h6, h7, h8, h9⟩ := b1 a b h3
  obtain ⟨c2', c3, h6', h10, h11, h12, h13⟩ := b2 b c h4
  rw [h6] at h6'; cases h6'
  exact ⟨c1, c3, h5, h10, h7.trans h11, fun k hk => (h8 k hk).trans (h12 k (h7 ▸ hk)), h9.trans h13⟩

end Own
