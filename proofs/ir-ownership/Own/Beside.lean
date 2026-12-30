import Own.Alike
import Own.More

/-! # A state with more objects beside it, and one with a copy in a field -/

namespace Own

/-- Persistent objects that refer to nobody but one another. -/
def Static (E : Heap) : Prop := ∀ a c, E a = some c → c.count = 0 ∧ ∀ b, V.ptr b ∈ c.fields → ∃ d, E b = some d

/-- What the objects of both hold. -/
def andF (H E : Heap) (F : Nat → List V) : Nat → List V := fun a => match H a with | some _ => F a | none => fieldsOf E a

section
variable {P : Prog} {H E : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {gv : List V} {α : Nat → V} {e : Env} {p : St}

theorem andF_some {a c} (h : H a = some c) : andF H E F a = F a := by simp [andF, h]
theorem andF_none {a} (h : H a = none) : andF H E F a = fieldsOf E a := by simp [andF, h]

theorem HInv.there {held a b} (h : HInv H F top held) (hm : V.ptr b ∈ F a) : ∃ c, H a = some c := by
  cases hc : H a with
  | none => rw [h.dead a hc] at hm; cases hm
  | some c => exact ⟨c, rfl⟩

theorem reach_more {held} (h : HInv H F top held) {r a} (hr : Reach F r a) : Reach (andF H E F) r a := by
  induction hr with
  | refl => exact .refl _
  | step _ hm ih => obtain ⟨c, hc⟩ := h.there hm; exact .step ih (by rw [andF_some hc]; exact hm)

theorem prot_more {held rest a} (h : HInv H F top held) (hp : Prot H F rest a) : Prot (H.and E) (andF H E F) rest a := by
  obtain ⟨r, h1, h2⟩ := hp
  exact ⟨r, h1.imp_right fun ⟨c, hc, h0⟩ => ⟨c, Heap.and_some hc, h0⟩, reach_more h h2⟩

theorem vrel_more {n w v} (h : VRel H α n w v) : VRel (H.and E) α n w v := by
  match w, h with
  | .imm none, h1 => exact h1
  | .imm (some _), h1 => exact h1
  | .ref _, h1 => exact h1
  | .gone, _ => trivial
  | .flag _, ⟨h1, .inl h2⟩ => exact ⟨h1, .inl h2⟩
  | .flag _, ⟨h1, .inr ⟨h2, b, d, h3, h4, h5⟩⟩ => exact ⟨h1, .inr ⟨h2, b, d, h3, Heap.and_some h4, h5⟩⟩

/-- **More objects beside a state.** What the check says of a state is so where there are more persistent objects, too. -/
theorem Sat.more (h : Sat P H F top W gv α e p) (hE : Static E) (hB : Bounded E) (hd : ∀ a c, H a = some c → E a = none) :
    ∃ top', Sat P (H.and E) (andF H E F) top' W gv α e p := by
  obtain ⟨m, hm⟩ := hB
  -- who isn't one of them is referred to as often as before
  have refs' : ∀ a, E a = none → refs (andF H E F) (max top m) a = refs F top a := by
    intro a ha
    rw [← refs_top h.inv (Nat.le_max_left top m)]
    refine sumTo_congr fun b _ => ?_
    cases hb : H b with
    | some c => rw [andF_some hb]
    | none =>
      rw [andF_none hb, h.inv.dead b hb]
      cases hc : E b with
      | none => simp [fieldsOf, hc]
      | some c =>
        rw [fieldsOf_some hc]
        refine Nat.eq_zero_of_not_pos fun h1 => ?_
        obtain ⟨d, hd⟩ := (hE b c hc).2 a (cnt_pos.1 h1)
        rw [ha] at hd; cases hd
  have both : ∀ {a c}, (H.and E) a = some c → H a = some c ∨ (H a = none ∧ E a = some c) := by
    intro a c hc
    cases h1 : H a with
    | some d => rw [Heap.and_some h1] at hc; cases hc; exact .inl rfl
    | none => rw [Heap.and_none h1] at hc; exact .inr ⟨rfl, hc⟩
  refine ⟨max top m, ⟨⟨fun a ha => ?_, fun a ha => ?_, fun a c hc => ?_, fun a c hc hne => ?_, fun a ha => ?_, fun a c hc h0 b hb => ?_⟩,
    fun a c hc hne => ?_, fun x w hx => vrel_more (h.env x w hx), fun s hs => ?_, ⟨fun f a hf => ?_, h.const.held⟩, fun a ha => ?_⟩⟩
  · rw [Heap.and_none (h.inv.bound a (by omega))]; exact hm a (by omega)
  · cases h1 : H a with
    | some d => rw [Heap.and_some h1] at ha; cases ha
    | none => rw [Heap.and_none h1] at ha; rw [andF_none h1]; simp [fieldsOf, ha]
  · rcases both hc with h1 | ⟨h1, h2⟩
    · rw [andF_some h1]; exact h.inv.mask a c h1
    · rw [andF_none h1, fieldsOf_some h2]; exact .refl _
  · rcases both hc with h1 | ⟨h1, h2⟩
    · rw [andF_some h1] at hne; exact h.inv.full a c h1 hne
    · rw [andF_none h1, fieldsOf_some h2] at hne; exact absurd rfl hne
  · cases h1 : E a with
    | none =>
      rw [refs' a h1] at ha ⊢
      obtain ⟨c, h2, h3⟩ := h.inv.acc a ha
      exact ⟨c, Heap.and_some h2, h3⟩
    | some c =>
      have h2 : H a = none := by
        cases h2 : H a with
        | none => rfl
        | some d => have := hd a d h2; rw [h1] at this; cases this
      exact ⟨c, by rw [Heap.and_none h2]; exact h1, .inl (hE a c h1).1⟩
  · rcases both hc with h1 | ⟨h1, h2⟩
    · obtain ⟨d, h3, h4⟩ := h.inv.pers a c h1 h0 b hb; exact ⟨d, Heap.and_some h3, h4⟩
    · obtain ⟨d, h3⟩ := (hE a c h2).2 b hb
      have h4 : H b = none := by
        cases h4 : H b with
        | none => rfl
        | some x => have := hd b x h4; rw [h3] at this; cases this
      exact ⟨d, by rw [Heap.and_none h4]; exact h3, (hE b d h3).1⟩
  · rcases both hc with h1 | ⟨h1, h2⟩
    · rw [andF_some h1] at hne; exact h.full a c h1 hne
    · rw [andF_none h1, fieldsOf_some h2] at hne; exact absurd rfl hne
  · have ok := h.objs s hs
    have kept : ∀ {l a}, Kept H F W.rest α l a → Kept (H.and E) (andF H E F) W.rest α l a := fun hk =>
      hk.imp (fun ⟨b, hb, d, h1, h2⟩ => ⟨b, hb, d, reach_more h.inv h1, by
        obtain ⟨c, hc⟩ := h.inv.there h2; rw [andF_some hc]; exact h2⟩) (prot_more h.inv)
    refine ⟨ok.imm, fun h1 a ha => ?_, fun h1 a ha => prot_more h.inv (ok.outer h1 a ha),
      fun l hl => ⟨(ok.lend l hl).1, fun h1 a ha => kept ((ok.lend l hl).2 h1 a ha)⟩, fun h1 => ⟨(ok.opened h1).1, fun a ha => ?_⟩,
      fun h1 h2 t ht => ?_, fun h1 i w hi => ?_, ok.asked, fun h1 k hk => ?_, fun h1 => ⟨(ok.once h1).1, fun a ha => ?_⟩⟩
    · obtain ⟨c, h2, h3⟩ := ok.pers h1 a ha; exact ⟨c, Heap.and_some h2, h3⟩
    · obtain ⟨c, h2, h3, h4⟩ := (ok.opened h1).2 a ha; exact ⟨c, Heap.and_some h2, h3, by rw [andF_some h2]; exact h4⟩
    · obtain ⟨a, c, h3, h4, h5⟩ := ok.tag h1 h2 t ht; exact ⟨a, c, h3, Heap.and_some h4, h5⟩
    · obtain ⟨a, c, v, h3, h4, h5, h6, h7⟩ := ok.slot h1 i w hi; exact ⟨a, c, v, h3, Heap.and_some h4, h5, vrel_more h6, h7⟩
    · obtain ⟨a, c, h3, h4, h5⟩ := ok.boxed h1 k hk; exact ⟨a, c, h3, Heap.and_some h4, h5⟩
    · obtain ⟨c, h2, h3⟩ := (ok.once h1).2 a ha; exact ⟨c, Heap.and_some h2, h3⟩
  · obtain ⟨c, h1, h2⟩ := h.const.pers f a hf; exact ⟨c, Heap.and_some h1, h2⟩
  · obtain ⟨h1, h2, ⟨c, h3, h4⟩, h5⟩ := h.priv a ha
    exact ⟨by rw [refs' a (hd a c h3)]; exact h1, h2, ⟨c, Heap.and_some h3, h4⟩, h5⟩

/-! ## Another thing in a field -/

/-- The cell with another field `i`. -/
def Cell.put (c : Cell) (i : Nat) (u : V) : Cell := { c with fields := c.fields.set i u }

theorem Cell.put_get {c : Cell} {i k u} (h : k ≠ i) : (c.put i u).fields[k]? = c.fields[k]? := by simp [Cell.put, Ne.symm h]
theorem Cell.put_len {c : Cell} {i u} : (c.put i u).fields.length = c.fields.length := by simp [Cell.put]
theorem Cell.put_same {c : Cell} {i u} (h : i < c.fields.length) : (c.put i u).fields[i]? = some u := by simp [Cell.put, h]

/-- A number, or a persistent object: nobody counts it. -/
def Uncounted (H : Heap) (u : V) : Prop := ∀ b, u = .ptr b → ∃ d, H b = some d ∧ d.count = 0

/-- An object that only the function holds, and none of whose fields it has taken out, holds what is in its fields. -/
theorem Sat.plain (h : Sat P H F top W gv α e p) {s a c} (hs : s < p.objs.length) (ha : α s = .ptr a) (hc : H a = some c) (h1 : c.count = 1)
    (h2 : 0 < (p.get s).own) (ho : (p.get s).opened = false) : F a = c.fields := by
  by_cases e : F a = c.fields
  · exact e
  · rcases h.full a c hc e with ⟨_, h3⟩ | ⟨t, h3, h4⟩
    · exact absurd ha (h3 s hs)
    · have hal : Alive p t := .base (by simp [Obj.base, h.opened_own h3])
      have := h.alone hs ha hc h1 h2 hal h4 (.refl a)
      subst this; rw [ho] at h3; cases h3

/-- **A copy in a field.** What the check says of a state is so with anything uncounted in a field that holds a number, of an object that only the function
holds, where the check knows nothing of that field. -/
theorem Sat.fill (h : Sat P H F top W gv α e p) {s a c i n u} (hs : s < p.objs.length) (ha : α s = .ptr a) (hc : H a = some c) (h1 : c.count = 1)
    (h2 : 0 < (p.get s).own) (ho : (p.get s).opened = false) (hi : c.fields[i]? = some (.imm n)) (hk : lookup i (p.get s).slots = none)
    (hu : Uncounted H u) : Sat P (H.set a (some (c.put i u))) (upd F a (c.put i u).fields) top W gv α e p := by
  have hF := h.plain hs ha hc h1 h2 ho
  have only : ∀ {t}, Alive p t → α t = .ptr a → t = s := fun ht hb => h.alone hs ha hc h1 h2 ht hb (.refl a)
  have hsub : ∀ {x}, V.ptr x ∈ c.fields → V.ptr x ∈ (c.put i u).fields := fun {x} hm => by
    obtain ⟨k, hx⟩ := List.mem_iff_getElem?.1 hm
    refine List.mem_iff_getElem?.2 ⟨k, ?_⟩
    rw [Cell.put_get fun e => by subst e; rw [hi] at hx; cases hx]; exact hx
  have hcnt : ∀ b, u ≠ .ptr b → cnt b (c.put i u).fields = cnt b c.fields := fun b hb => by
    have := cnt_set (a := b) (w := u) hi; simp [hb] at this; exact this
  -- a cell after it: as it was, but for that field
  have fwd : ∀ {b d}, H b = some d → ∃ d', (H.set a (some (c.put i u))) b = some d' ∧ d'.count = d.count ∧ d'.tag = d.tag ∧
      (b ≠ a → d' = d ∧ upd F a (c.put i u).fields b = F b) := by
    intro b d hb
    by_cases e : b = a
    · subst e; rw [hc] at hb; cases hb; exact ⟨_, Heap.set_same .., rfl, rfl, fun h => absurd rfl h⟩
    · exact ⟨d, by rw [Heap.set_ne _ _ e]; exact hb, rfl, rfl, fun _ => ⟨rfl, upd_ne _ _ e⟩⟩
  have reach : ∀ {r b}, Reach F r b → Reach (upd F a (c.put i u).fields) r b := by
    intro r b hr
    induction hr with
    | refl => exact .refl _
    | @step b x _ hm ih =>
      refine .step ih ?_
      by_cases e : b = a
      · subst e; rw [upd_same]; exact hsub (hF ▸ hm)
      · rw [upd_ne _ _ e]; exact hm
  have prot : ∀ {b}, Prot H F W.rest b → Prot (H.set a (some (c.put i u))) (upd F a (c.put i u).fields) W.rest b := fun ⟨r, h3, h4⟩ =>
    ⟨r, h3.imp_right fun ⟨d, h5, h6⟩ => by obtain ⟨d', h7, h8, _⟩ := fwd h5; exact ⟨d', h7, h8.trans h6⟩, reach h4⟩
  have rel : ∀ {n w v}, VRel H α n w v → VRel (H.set a (some (c.put i u))) α n w v := by
    intro n w v h3
    match w, h3 with
    | .imm none, h3 => exact h3
    | .imm (some _), h3 => exact h3
    | .ref _, h3 => exact h3
    | .gone, _ => trivial
    | .flag _, ⟨h3, .inl h4⟩ => exact ⟨h3, .inl h4⟩
    | .flag _, ⟨h3, .inr ⟨h4, b, d, h5, h6, h7⟩⟩ => obtain ⟨d', h8, h9, _⟩ := fwd h6; exact ⟨h3, .inr ⟨h4, b, d', h5, h8, h9.trans h7⟩⟩
  have hlt := h.inv.lt hc
  refine ⟨h.inv.change hc (by omega) rfl (.refl _) (fun b => ?_) (fun hne => absurd rfl hne) (fun b d _ hb hne => (h.inv.full b d hb hne).1),
    fun b d hb hne => ?_, fun x w hx => rel (h.env x w hx), fun t ht => ?_, ⟨fun f b hf => ?_, h.const.held⟩, fun b hb => ?_⟩
  · by_cases e : u = .ptr b
    · exact .inl (hu b e)
    · right; rw [hcnt b e, hF]; exact Nat.le_refl _
  · by_cases e : b = a
    · subst e; simp only [Heap.set_same, Option.some.injEq] at hb; subst hb; simp at hne
    · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e] at hne; exact h.full b d hb hne
  · have ok := h.objs t ht
    refine ⟨ok.imm, fun h3 b hb => ?_, fun h3 b hb => prot (ok.outer h3 b hb), fun l hl => ⟨(ok.lend l hl).1, fun h3 b hb => ?_⟩,
      fun h3 => ⟨(ok.opened h3).1, fun b hb => ?_⟩, fun h3 h4 k hk' => ?_, fun h3 k w hw => ?_, ok.asked, fun h3 k hk' => ?_,
      fun h3 => ⟨(ok.once h3).1, fun b hb => ?_⟩⟩
    · obtain ⟨d, h4, h5⟩ := ok.pers h3 b hb; obtain ⟨d', h6, h7, _⟩ := fwd h4; exact ⟨d', h6, h7.trans h5⟩
    · refine ((ok.lend l hl).2 h3 b hb).imp (fun ⟨x, h4, d, h5, h6⟩ => ⟨x, h4, d, reach h5, ?_⟩) prot
      by_cases e : d = a
      · subst e; rw [upd_same]; exact hsub (hF ▸ h6)
      · rw [upd_ne _ _ e]; exact h6
    · have e : b ≠ a := fun e => by
        subst e; have := only (.base (by simp [Obj.base, (ok.opened h3).1])) hb; subst this; rw [ho] at h3; cases h3
      obtain ⟨d, h4, h5, h6⟩ := (ok.opened h3).2 b hb
      exact ⟨d, by rw [Heap.set_ne _ _ e]; exact h4, h5, by rw [upd_ne _ _ e]; exact h6⟩
    · obtain ⟨b, d, h5, h6, h7⟩ := ok.tag h3 h4 k hk'; obtain ⟨d', h8, _, h9, _⟩ := fwd h6; exact ⟨b, d', h5, h8, h9.trans h7⟩
    · obtain ⟨b, d, v, h4, h5, h6, h7, h8⟩ := ok.slot h3 k w hw
      by_cases e : b = a
      · subst e; have := only h3 h4; subst this
        rw [hc] at h5; cases h5
        exact ⟨b, _, v, h4, Heap.set_same .., by rw [Cell.put_get fun e => by subst e; rw [hk] at hw; cases hw]; exact h6, rel h7, h8⟩
      · exact ⟨b, d, v, h4, by rw [Heap.set_ne _ _ e]; exact h5, h6, rel h7, h8⟩
    · obtain ⟨b, d, h4, h5, h6, h7⟩ := ok.boxed h3 k hk'
      have e : b ≠ a := fun e => by subst e; rw [hc] at h5; cases h5; rw [h7] at hi; cases hi
      exact ⟨b, d, h4, by rw [Heap.set_ne _ _ e]; exact h5, h6, h7⟩
    · obtain ⟨d, h4, h5⟩ := (ok.once h3).2 b hb; obtain ⟨d', h6, h7, _⟩ := fwd h4; exact ⟨d', h6, h7.trans h5⟩
  · obtain ⟨d, h3, h4⟩ := h.const.pers f b hf; obtain ⟨d', h5, h6, _⟩ := fwd h3; exact ⟨d', h5, h6.trans h4⟩
  · obtain ⟨h3, h4, ⟨d, h5, h6⟩, h7⟩ := h.priv b hb
    obtain ⟨d', h8, h9, _⟩ := fwd h5
    refine ⟨?_, h4, ⟨d', h8, by rw [h9]; exact h6⟩, h7⟩
    have hne : u ≠ .ptr b := fun e => by obtain ⟨x, h10, h11⟩ := hu b e; rw [h5] at h10; cases h10; exact h6 h11
    have := refs_upd (F := F) (c.put i u).fields hlt b
    rw [hcnt b hne, hF] at this; omega

/-! ## The copy -/

theorem HInv.refs_of_mem {held} (h : HInv H F top held) {b a} (hm : V.ptr a ∈ F b) : 0 < refs F top a := by
  rcases Nat.lt_or_ge b top with h1 | h1
  · exact refs_pos h1 hm
  · rw [h.dead b (h.bound b h1)] at hm; cases hm

/-- An object that another one refers to holds what is in its fields: it's none of those of which the function has taken something out. -/
theorem Sat.plain_field (h : Sat P H F top W gv α e p) {b a c} (hm : V.ptr a ∈ F b) (hc : H a = some c) : F a = c.fields := by
  have hr := h.inv.refs_of_mem hm
  by_cases e : F a = c.fields
  · exact e
  · rcases h.full a c hc e with ⟨h1, _⟩ | ⟨t, h1, h2⟩
    · have := (h.priv a h1).1; omega
    · obtain ⟨_, _, _, _, _, h3, _⟩ := h.opened_one h1 h2; omega

/-- What one gets to from an object that another one refers to is there, and nothing is taken out of it. -/
theorem Sat.from_field (h : Sat P H F top W gv α e p) {b a z} (hm : V.ptr a ∈ F b) (hz : From H [.ptr a] z) : ∃ c, H z = some c ∧ F z = c.fields := by
  induction hz with
  | root h1 =>
    cases List.mem_singleton.1 h1
    obtain ⟨c, hc⟩ := h.inv.field hm; exact ⟨c, hc, h.plain_field hm hc⟩
  | step _ hb hm' ih =>
    obtain ⟨c, hc, h2⟩ := ih
    rw [hb] at hc; cases hc
    rw [← h2] at hm'
    obtain ⟨d, hd⟩ := h.inv.field hm'; exact ⟨d, hd, h.plain_field hm' hd⟩

def shift (B : Nat) : V → V
  | .imm n => .imm n
  | .ptr a => .ptr (a + B)

open Classical in
/-- What one gets to from `b`, once more from `B` on, and never counted. -/
noncomputable def copy (H : Heap) (b B : Nat) : Heap := fun a =>
  if B ≤ a ∧ From H [.ptr b] (a - B) then (H (a - B)).map fun c => ⟨0, c.tag, c.fields.map (shift B), c.nums⟩ else none

theorem copy_at {b B a c} (h : From H [.ptr b] a) (hc : H a = some c) : copy H b B (a + B) = some ⟨0, c.tag, c.fields.map (shift B), c.nums⟩ := by
  have h1 : a + B - B = a := by omega
  simp only [copy]; rw [ite_eq_left ⟨Nat.le_add_left .., by rw [h1]; exact h⟩, h1, hc]; rfl

theorem copy_some {b B a d} (h : copy H b B a = some d) : ∃ z c, a = z + B ∧ From H [.ptr b] z ∧ H z = some c ∧ d = ⟨0, c.tag, c.fields.map (shift B), c.nums⟩ := by
  simp only [copy] at h
  split at h
  · rename_i h1
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨c, h2, h3⟩ := h
    exact ⟨a - B, c, by omega, h1.2, h2, h3.symm⟩
  · cases h

theorem shift_mem {B x} {vs : List V} (h : V.ptr x ∈ vs.map (shift B)) : ∃ z, x = z + B ∧ V.ptr z ∈ vs := by
  obtain ⟨v, h1, h2⟩ := List.mem_map.1 h
  cases v with
  | imm n => cases h2
  | ptr z => cases h2; exact ⟨z, rfl, h1⟩

theorem copy_static {b B} (h : ∀ z, From H [.ptr b] z → ∃ c, H z = some c) : Static (copy H b B) := by
  intro a d hd
  obtain ⟨z, c, rfl, h1, h2, rfl⟩ := copy_some hd
  refine ⟨rfl, fun x hx => ?_⟩
  obtain ⟨y, rfl, h3⟩ := shift_mem hx
  have h4 := From.step h1 h2 h3
  obtain ⟨c', h5⟩ := h y h4
  exact ⟨_, copy_at h4 h5⟩

theorem copy_above {b B} : Above B (copy H b B) := fun a ha => by
  simp only [copy]; rw [ite_eq_right]; intro h; omega

theorem copy_bounded {b B} (h : Bounded H) : Bounded (copy H b B) := by
  obtain ⟨top, h⟩ := h
  refine ⟨top + B, fun a ha => ?_⟩
  cases h1 : copy H b B a with
  | none => rfl
  | some d => obtain ⟨z, c, rfl, _, h2, _⟩ := copy_some h1; rw [h z (by omega)] at h2; cases h2

/-- The copy is the same value. -/
theorem copy_same {b B} (h : ∀ z, From H [.ptr b] z → ∃ c, H z = some c) (hB : ∀ a, B ≤ a → H a = none) :
    SameVal (fun _ _ => True) H (.ptr b) (H.and (copy H b B)) (.ptr (b + B)) := by
  refine ⟨fun x y => From H [.ptr b] x ∧ y = x + B, ?_, ⟨.root (List.mem_singleton.2 rfl), rfl⟩⟩
  rintro x _ ⟨h1, rfl⟩
  obtain ⟨c, hc⟩ := h x h1
  have h2 : (H.and (copy H b B)) (x + B) = some ⟨0, c.tag, c.fields.map (shift B), c.nums⟩ := by
    rw [Heap.and_none (hB _ (Nat.le_add_left ..))]; exact copy_at h1 hc
  refine ⟨c, _, hc, h2, rfl, fun _ _ => rfl, ?_⟩
  rw [fieldsOf_some hc, fieldsOf_some h2]
  refine ⟨by simp, fun i v w hv hw => ?_⟩
  simp only [List.getElem?_map, hv, Option.map_some, Option.some.injEq] at hw
  subst hw
  cases v with
  | imm n => rfl
  | ptr z => exact ⟨.step h1 hc (List.mem_iff_getElem?.2 ⟨i, hv⟩), rfl⟩

end

end Own
