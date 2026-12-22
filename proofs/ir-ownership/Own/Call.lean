import Own.Move

/-! # Calls: what a function is given, and what it must leave -/

namespace Own

/-- The arguments a signature takes over, and those it borrows. -/
def ownedV : List Param → List V → List V
  | p :: ps, v :: vs => if p.obj && !p.borrow then v :: ownedV ps vs else ownedV ps vs
  | _, _ => []
def borrowedV : List Param → List V → List V
  | p :: ps, v :: vs => if p.obj && p.borrow then v :: borrowedV ps vs else borrowedV ps vs
  | _, _ => []

/-- What a function with parameters `ps` may count on when it's given `vs`. -/
structure Pre (P : Prog) (H : Heap) (F : Nat → List V) (top : Nat) (W : Outside) (ps : List Param) (vs : List V) :
    Prop where
  inv : HInv H F top fun a => W.rest a + cnt a (ownedV ps vs)
  full : ∀ a c, H a = some c → F a ≠ c.fields → W.priv a
  borrowed : ∀ a, V.ptr a ∈ borrowedV ps vs → Prot H F W.rest a
  const : ∀ f a, P.const f = .ptr a → ∃ c, H a = some c ∧ c.count = 0
  priv : ∀ a, W.priv a → refs F top a = 0 ∧ 0 < W.rest a ∧ (∃ c, H a = some c ∧ c.count ≠ 0) ∧ V.ptr a ∉ ownedV ps vs ∧
    V.ptr a ∉ borrowedV ps vs

/-- What it must leave, returning `v`: a heap in which the references counted are those everything else
holds, that to `v`, and perhaps some that nobody has any more; and everything else's objects as they were. -/
def Post (H : Heap) (F : Nat → List V) (W : Outside) (H' : Heap) (v : V) : Prop :=
  ∃ F' top', ∃ L : Nat → Nat, HInv H' F' top' (fun a => W.rest a + L a + cnt a [v]) ∧
    (∀ a c, H' a = some c → F' a ≠ c.fields → W.priv a) ∧ Adv W H F H' F' ∧
    ∀ a, W.priv a → refs F' top' a = 0 ∧ v ≠ .ptr a

section
variable {P : Prog} {H H' : Heap} {F F' : Nat → List V} {W : Outside} {top top' : Nat} {gv gv' : List V}
  {α : Nat → V} {e : Env} {p q : St}

/-! ## Arguments -/

theorem arg_ok (h : Sat P H F top W gv α e p) {a w} (hw : p.arg a = .ok w) : VRel H α p.objs.length w (e.arg a) := by
  cases a with
  | erased => simp only [St.arg] at hw; cases hw; rfl
  | var x =>
    simp only [St.arg, St.var] at hw
    split at hw
    · cases hw
    · rename_i w' _ hx; cases hw; exact h.env x _ hx
    · cases hw

inductive VRels (H : Heap) (α : Nat → V) (n : Nat) : List Val → List V → Prop where
  | nil : VRels H α n [] []
  | cons {w v ws vs} : VRel H α n w v → VRels H α n ws vs → VRels H α n (w :: ws) (v :: vs)

theorem args_ok (h : Sat P H F top W gv α e p) {ys ws} (hw : args p ys = .ok ws) :
    VRels H α p.objs.length ws (ys.map e.arg) := by
  induction ys generalizing ws with
  | nil => simp only [args] at hw; cases hw; exact .nil
  | cons a ys ih =>
    simp only [args] at hw
    obtain ⟨w, h1, hw⟩ := bind_ok hw
    obtain ⟨ws', h2, hw⟩ := bind_ok hw
    cases hw
    exact .cons (arg_ok h h1) (ih h2)

theorem VRels.length {n ws vs} (h : VRels H α n ws vs) : ws.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem VRels.owned {n ws vs} (h : VRels H α n ws vs) (ps) : VRels H α n (ownedArgs ps ws) (ownedV ps vs) := by
  induction h generalizing ps with
  | nil => cases ps <;> exact .nil
  | cons h1 _ ih =>
    cases ps with
    | nil => exact .nil
    | cons q ps =>
      simp only [ownedArgs, ownedV]; split
      · exact .cons h1 (ih ps)
      · exact ih ps

theorem VRels.borrowed {n ws vs} (h : VRels H α n ws vs) (ps) :
    VRels H α n (borrowedArgs ps ws) (borrowedV ps vs) := by
  induction h generalizing ps with
  | nil => cases ps <;> exact .nil
  | cons h1 _ ih =>
    cases ps with
    | nil => exact .nil
    | cons q ps =>
      simp only [borrowedArgs, borrowedV]; split
      · exact .cons h1 (ih ps)
      · exact ih ps

theorem VRels.mem {n ws vs} (h : VRels H α n ws vs) {v} (hv : v ∈ vs) : ∃ w, w ∈ ws ∧ VRel H α n w v := by
  induction h with
  | nil => cases hv
  | cons h1 _ ih =>
    rcases List.mem_cons.1 hv with e | hv
    · subst e; exact ⟨_, List.mem_cons_self .., h1⟩
    · obtain ⟨w, h2, h3⟩ := ih hv; exact ⟨w, List.mem_cons_of_mem _ h2, h3⟩

theorem Sat.gv_congr (h : Sat P H F top W gv α e p) (he : ∀ a, cnt a gv' = cnt a gv) :
    Sat P H F top W gv' α e p := by
  refine { h with inv := h.inv.congr fun a => by rw [he a], priv := fun a ha => ?_ }
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.priv a ha
  exact ⟨h1, h2, h3, fun hm => h4 (cnt_pos.1 (by rw [← he a]; exact cnt_pos.2 hm)), h5⟩

theorem consumeAll_ok {ws vs} (hv : VRels H α p.objs.length ws vs) (h : Sat P H F top W gv α e p)
    (hq : consumeAll p ws = .ok q) :
    ∃ F', Sat P H F' top W (vs ++ gv) α e q ∧ Adv W H F H F' ∧ Same p q := by
  induction ws generalizing p F gv vs with
  | nil => cases hv; simp only [consumeAll] at hq; cases hq; exact ⟨F, h, .refl .., .refl _⟩
  | cons w ws ih =>
    cases hv with
    | @cons _ v _ vs h1 h2 =>
      simp only [consumeAll] at hq
      obtain ⟨p1, h3, hq⟩ := bind_ok hq
      obtain ⟨F1, s1, a1, m1⟩ := consume_ok h h1 h3
      obtain ⟨F2, s2, a2, m2⟩ := ih (by rw [m1.len]; exact h2) s1 hq
      exact ⟨F2, s2.gv_congr fun a => by simp only [List.cons_append, cnt, cnt_append]; omega,
        h.trans' a1 a2, m1.trans m2⟩

theorem closeAll_ok {ws} (h : Sat P H F top W gv α e p) (hq : closeAll p ws = .ok q) :
    ∃ F', Sat P H F' top W gv α e q ∧ Adv W H F H F' ∧ Same p q ∧ ∀ s, Val.ref s ∈ ws → (q.get s).opened = false := by
  induction ws generalizing p F with
  | nil => simp only [closeAll] at hq; cases hq; exact ⟨F, h, .refl .., .refl _, fun s hs => by cases hs⟩
  | cons w ws ih =>
    simp only [closeAll] at hq
    obtain ⟨p1, h1, hq⟩ := bind_ok hq
    have : ∃ F', Sat P H F' top W gv α e p1 ∧ Adv W H F H F' ∧ Same p p1 ∧ ∀ s, w = .ref s → (p1.get s).opened = false := by
      unfold closeV at h1; split at h1
      · obtain ⟨F1, s1, a1, m1, o1⟩ := (close_ok (fuel p)).1 h h1
        exact ⟨F1, s1, a1, m1, fun s e => by cases e; exact o1⟩
      · rename_i hn; cases h1; exact ⟨F, h, .refl .., .refl _, fun s e => absurd e (hn s)⟩
    obtain ⟨F1, s1, a1, m1, o1⟩ := this
    obtain ⟨F2, s2, a2, m2, o2⟩ := ih s1 hq
    refine ⟨F2, s2, h.trans' a1 a2, m1.trans m2, fun s hs => ?_⟩
    rcases List.mem_cons.1 hs with e | hs
    · have := o1 s e.symm
      cases h3 : (q.get s).opened with
      | false => rfl
      | true => rw [m2.opened s h3] at this; cases this
    · exact o2 s hs

/-! ## The call -/

/-- What is outside a function called in state `q`: what is outside this one, and what this one holds. An
object it opened is one the callee can't know of. -/
def inner (W : Outside) (α : Nat → V) (q : St) : Outside :=
  ⟨fun a => W.rest a + held q α a, fun a => W.priv a ∨ ∃ t, (q.get t).opened = true ∧ α t = .ptr a⟩

theorem Sat.pre (h : Sat P H F top W (ownedV ps vs) α e q) (hd : NoDeps q)
    (hb : ∀ a, V.ptr a ∈ borrowedV ps vs → ∃ s, Alive q s ∧ α s = .ptr a ∧ (q.get s).opened = false) :
    Pre P H F top (inner W α q) ps vs := by
  refine ⟨h.inv, h.full, fun a ha => ?_, h.const, fun a ha => ?_⟩
  · obtain ⟨s, h1, h2, _⟩ := hb a ha; exact h.prot h1 a h2
  · rcases ha with ha | ⟨t, ht, ha⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h.priv a ha
      refine ⟨h1, by simp only [inner]; omega, h3, h4, fun hm => ?_⟩
      obtain ⟨s, h6, h7, _⟩ := hb a hm
      exact h5 s h6.lt h7
    · obtain ⟨b, c, hb', hc, h1, _, hown, hz, _, hh, hg⟩ := h.opened_one ht
      rw [ha] at hb'; cases hb'
      refine ⟨hz, by simp only [inner]; omega, ⟨c, hc, by omega⟩, fun hm => ?_, fun hm => ?_⟩
      · have := cnt_pos.2 hm; omega
      · obtain ⟨s, h6, h7, h8⟩ := hb a hm
        have hst : s ≠ t := fun e => by subst e; rw [ht] at h8; cases h8
        exact (h.far hd ht ha h6 hst h7).1 rfl

theorem argsOk_mem {ps : List Param} {vs : List V} (hl : ps.length = vs.length) (ha : argsOk ps vs = true) {a}
    (hm : V.ptr a ∈ vs) : V.ptr a ∈ ownedV ps vs ∨ V.ptr a ∈ borrowedV ps vs := by
  induction ps generalizing vs with
  | nil => cases vs with
    | nil => cases hm
    | cons _ _ => cases hl
  | cons p ps ih =>
    cases vs with
    | nil => cases hm
    | cons v vs =>
      simp only [argsOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha
      have hl : ps.length = vs.length := by simpa using hl
      rcases List.mem_cons.1 hm with e | hm
      · subst e
        have ho : p.obj = true := by
          rcases ha.1 with h1 | h1
          · cases h1
          · exact h1
        cases hb : p.borrow with
        | true => right; simp [borrowedV, ho, hb]
        | false => left; simp [ownedV, ho, hb]
      · rcases ih hl ha.2 hm with h1 | h1
        · left; simp only [ownedV]; split
          · exact List.mem_cons_of_mem _ h1
          · exact h1
        · right; simp only [borrowedV]; split
          · exact List.mem_cons_of_mem _ h1
          · exact h1

/-- Everything a function gets to from its arguments is there. -/
theorem Pre.closed {ps vs} (h : Pre P H F top W ps vs) (hl : ps.length = vs.length) (ha : argsOk ps vs = true) {a}
    (hf : From H vs a) : ∃ c, H a = some c := by
  have key : ¬ W.priv a ∧ Prot H F (fun a => W.rest a + cnt a (ownedV ps vs)) a := by
    induction hf with
    | @root a hm =>
      rcases argsOk_mem hl ha hm with h1 | h1
      · exact ⟨fun h2 => (h.priv a h2).2.2.2.1 h1,
          a, .inl (by have := cnt_pos.2 h1; show 0 < W.rest a + _; omega), .refl a⟩
      · exact ⟨fun h2 => (h.priv a h2).2.2.2.2 h1, (h.borrowed a h1).mono fun _ => Nat.le_add_right _ _⟩
    | @step b a c _ hb hm ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 : F b = c.fields := by
        by_cases e : F b = c.fields
        · exact e
        · exact absurd (h.full b c hb e) h1
      have hm : V.ptr a ∈ F b := by rw [h3]; exact hm
      refine ⟨fun h4 => ?_, h2.reach (.step (.refl b) hm)⟩
      have := refs_pos (h.inv.lt hb) hm; have := (h.priv a h4).1; omega
  exact key.2.live h.inv

/-- After the call, the function has what it had, and `v`. -/
theorem after_ok (h : Sat P H F top W gv α e q) (hflag : NoFlags q) (hd : NoDeps q) {v}
    (hp : Post H F (inner W α q) H' v) :
    ∃ F' top', ∃ L : Nat → Nat, Sat P H' F' top' ⟨fun a => W.rest a + L a, W.priv⟩ [v] α e q ∧ Adv W H F H' F' := by
  obtain ⟨F', top', L, h1, h2, h3, h4⟩ := hp
  refine ⟨F', top', L, ?_, h3.keep.mono fun a => by simp only [inner]; omega, fun a ha => h3.priv a (.inl ha)⟩
  refine move_ok h hflag rfl rfl (fun t => ⟨rfl, fun h => .base (by simp [Obj.base, h])⟩)
    (h1.congr fun a => by simp only [inner]; omega) h3.keep (fun t ht => ?_) h2 (fun a ha => ?_)
  · obtain ⟨a, c, ha, _, _, _, hown, _⟩ := h.opened_one ht
    exact ⟨by omega, fun b hb => h3.priv b (.inr ⟨t, ht, hb⟩)⟩
  · refine ⟨(h4 a (.inl ha)).1, h3.priv a (.inl ha), ?_⟩
    simpa using fun e => (h4 a (.inl ha)).2 e.symm

/-- A larger outside does no harm. -/
theorem Adv.outside {W : Outside} {L : Nat → Nat} {H F H' F'} (h : Adv ⟨fun a => W.rest a + L a, W.priv⟩ H F H' F') :
    Adv W H F H' F' := ⟨h.keep.mono fun a => by show W.rest a ≤ W.rest a + L a; omega, h.priv⟩

theorem aliveV_sound {w s} (h : aliveV p w = true) (e : w = .ref s) : Alive p s := by
  subst e; exact alive_sound h

theorem tidy_same (p : St) : Same p (tidy p) := ⟨rfl, by simp, fun t h => by rw [tidy_get] at h; exact h⟩

theorem NoFlags.same (h : NoFlags p) (hs : Same p q) : NoFlags q := fun x t => by rw [hs.env]; exact h x t

/-- A call the checker says yes to gives the callee what it may count on. -/
theorem call_ok {σ : Sig} {ys} (h : Sat P H F top W [] α e p) (hq : call p σ ys = .ok q) :
    σ.params.length = ys.length ∧ ∃ F', Sat P H F' top W (ownedV σ.params (ys.map e.arg)) α e q ∧ Adv W H F H F' ∧
      NoFlags q ∧ NoDeps q ∧ q.objs.length = p.objs.length ∧
      Pre P H F' top (inner W α q) σ.params (ys.map e.arg) := by
  simp only [call] at hq
  obtain ⟨ws, h1, hq⟩ := bind_ok hq
  have hws := args_ok h h1
  split at hq
  · cases hq
  · rename_i hl
    have hl : σ.params.length = ys.length := by simpa using hl
    refine ⟨hl, ?_⟩
    obtain ⟨p1, h2, hq⟩ := bind_ok hq
    obtain ⟨p2, h3, hq⟩ := bind_ok hq
    split at hq
    · rename_i hal
      cases hq
      obtain ⟨s0, f0, o0⟩ := noFlags_ok h
      obtain ⟨F1, s1, a1, m1, c1⟩ := closeAll_ok s0 h2
      have l1 : p1.objs.length = p.objs.length := by rw [m1.len, o0]
      obtain ⟨F2, s2, a2, m2⟩ := consumeAll_ok (by rw [l1]; exact hws.owned σ.params) s1 h3
      obtain ⟨s3, m3⟩ := tidy_ok s2
      have s3 : Sat P H F2 top W (ownedV σ.params (ys.map e.arg)) α e (tidy p2) := s3.gv_congr fun a => by simp
      refine ⟨F2, s3, h.trans' a1 a2, (f0.same m1).same (m2.trans m3), tidy_nodeps _, by rw [m3.len, m2.len, l1], ?_⟩
      refine s3.pre (tidy_nodeps _) fun a ha => ?_
      obtain ⟨w, hw, hr⟩ := (hws.borrowed σ.params).mem ha
      have hal := List.all_eq_true.1 hal w hw
      cases w with
      | imm k => cases k <;> simp [VRel, isPtr] at hr
      | flag s => simp [VRel] at hr
      | gone => simp [aliveV] at hal
      | ref s =>
        refine ⟨s, aliveV_sound hal rfl, hr.2.symm, ?_⟩
        have := c1 s hw
        cases h4 : ((tidy p2).get s).opened with
        | false => rfl
        | true => rw [(m2.trans m3).opened s h4] at this; cases this
    · cases hq

end

end Own
