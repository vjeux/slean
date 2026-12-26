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


/-- Of those it borrows, the ones it does not promise to leave untouched. -/
def looseV : List Param → List V → List V
  | p :: ps, v :: vs => if p.obj && p.borrow && !p.untouched then v :: looseV ps vs else looseV ps vs
  | _, _ => []

theorem looseV_sub : ∀ {ps vs} {v : V}, v ∈ looseV ps vs → v ∈ borrowedV ps vs
  | [], _, _, h => by simp [looseV] at h
  | _ :: _, [], _, h => by simp [looseV] at h
  | p :: ps, w :: vs, v, h => by
    simp only [looseV, borrowedV] at h ⊢
    cases h1 : (p.obj && p.borrow) with
    | false => simp only [h1, Bool.false_and, Bool.false_eq_true, ite_false] at h ⊢; exact looseV_sub h
    | true =>
      simp only [h1, Bool.true_and, ite_true] at h ⊢
      split at h
      · rcases List.mem_cons.1 h with e | h
        · subst e; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (looseV_sub h)
      · exact List.mem_cons_of_mem _ (looseV_sub h)

theorem looseV_all : ∀ {ps : List Param} {vs}, ps.all (fun p => !p.untouched) = true → looseV ps vs = borrowedV ps vs
  | [], _, _ => by simp [looseV, borrowedV]
  | _ :: _, [], _ => by simp [looseV, borrowedV]
  | p :: ps, v :: vs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [looseV, borrowedV, h.1, Bool.and_true, looseV_all h.2]

theorem untouchedArgs_none : ∀ {ps : List Param} {ws}, ps.all (fun p => !p.untouched) = true → untouchedArgs ps ws = []
  | [], _, _ => by simp [untouchedArgs]
  | _ :: _, [], _ => by simp [untouchedArgs]
  | p :: ps, w :: ws, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have := untouchedArgs_none (ws := ws) (by simpa using h.2)
    simp [untouchedArgs, h.1, this]

theorem heldStill_none {p q : St} {σ : Sig} {ws} (h : σ.params.all (fun p => !p.untouched) = true) :
    heldStill p q σ ws = [] := by simp [heldStill, untouchedArgs_none h, once]

/-- What a function with parameters `ps` may count on when it's given `vs`. -/
structure Pre (P : Prog) (H : Heap) (F : Nat → List V) (top : Nat) (W : Outside) (ps : List Param) (vs : List V) :
    Prop where
  inv : HInv H F top fun a => W.rest a + cnt a (ownedV ps vs)
  full : ∀ a c, H a = some c → F a ≠ c.fields → W.priv a ∧ V.ptr a ∉ borrowedV ps vs
  borrowed : ∀ a, V.ptr a ∈ borrowedV ps vs → Prot H F W.rest a
  const : Consts P H W
  /-- An object private to its callers may be given it only to be left untouched. -/
  priv : ∀ a, W.priv a → refs F top a = 0 ∧ 0 < W.rest a ∧ (∃ c, H a = some c ∧ c.count ≠ 0) ∧ V.ptr a ∉ ownedV ps vs ∧
    V.ptr a ∉ looseV ps vs
  /-- What it takes held once has a count of 1, where it is an object. -/
  held : ∀ a, V.ptr a ∈ heldV ps vs → ∃ c, H a = some c ∧ c.count = 1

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

theorem VRels.loose {n ws vs} (h : VRels H α n ws vs) (ps) : VRels H α n (looseArgs ps ws) (looseV ps vs) := by
  induction h generalizing ps with
  | nil => cases ps <;> exact .nil
  | cons h1 _ ih =>
    cases ps with
    | nil => exact .nil
    | cons q ps =>
      simp only [looseArgs, looseV]; split
      · exact .cons h1 (ih ps)
      · exact ih ps

theorem VRels.held {n ws vs} (h : VRels H α n ws vs) (ps) : VRels H α n (heldArgs ps ws) (heldV ps vs) := by
  induction h generalizing ps with
  | nil => cases ps <;> exact .nil
  | cons h1 _ ih =>
    cases ps with
    | nil => exact .nil
    | cons q ps =>
      simp only [heldArgs, heldV]; split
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
object it opened is one the callee does not know of, `ks`, objects this one holds once, are given it to be
left untouched, and what is still known to be held once isn't given it otherwise. -/
def inner (W : Outside) (α : Nat → V) (q : St) (ks : List Nat) : Outside :=
  ⟨fun a => W.rest a + held q α a, fun a => W.priv a ∨ ∃ t, ((q.get t).opened = true ∨ t ∈ ks ∨ (q.get t).once = true) ∧ α t = .ptr a⟩

/-- Nothing that is there without what keeps `s` is `s`, held once. -/
theorem Sat.without (h : Sat P H F top W gv α e p) {s a c} (hs : s < p.objs.length) (ha : α s = .ptr a)
    (hc : H a = some c) (h1 : c.count = 1) (ho : 0 < (p.get s).own) {t}
    (ht : Alive (p.setObj s { p.get s with own := 0, lenders := [] }) t) :
    t ≠ s ∧ ∀ b, α t = .ptr b → ¬ Reach F b a := by
  have h2 := h.one hs ha hc h1 ho
  have hget := fun t (e : t ≠ s) => p.get_setObj_ne (o := { p.get s with own := 0, lenders := [] }) e
  induction ht with
  | @base t hb =>
    have e : t ≠ s := fun e => by
      subst e; rw [p.get_setObj_same hs] at hb
      simp only [Obj.base, Nat.lt_irrefl, decide_false, Bool.false_or, Bool.or_eq_true] at hb
      have ok := h.objs t hs
      rcases hb with (hb | hb) | hb
      · obtain ⟨d, hd, h0⟩ := ok.pers hb a ha; rw [hc] at hd; cases hd; omega
      · exact not_prot h.inv (rest := W.rest) h.rest_le hc (by omega) h2.2.1 h2.2.2.1 (ok.outer hb a ha)
      · obtain ⟨n, hn, _⟩ := ok.imm hb; rw [hn] at ha; cases ha
    rw [hget t e] at hb
    refine ⟨e, fun b hb' hr => ?_⟩
    have htl := (Alive.base hb).lt
    have ok := h.objs t htl
    have hba := h.reach_zero h2.2.1 hr
    subst hba
    simp only [Obj.base, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with ((hb | hb) | hb) | hb
    · have := held_ge2 hs htl (Ne.symm e) ha hb'; omega
    · obtain ⟨d, hd, h0⟩ := ok.pers hb b hb'; rw [hc] at hd; cases hd; omega
    · exact not_prot h.inv (rest := W.rest) h.rest_le hc (by omega) h2.2.1 h2.2.2.1 (ok.outer hb b hb')
    · obtain ⟨n, hn, _⟩ := ok.imm hb; rw [hn] at hb'; cases hb'
  | @lent t l hl hal ih =>
    have e : t ≠ s := fun e => by subst e; rw [p.get_setObj_same hs] at hl; simp at hl
    rw [hget t e] at hl
    refine ⟨e, fun b hb hr => ?_⟩
    have htl : t < p.objs.length := by
      rcases Nat.lt_or_ge t p.objs.length with h3 | h3
      · exact h3
      · rw [p.get_ge h3] at hl; cases hl
    have hal' : Alive p l := by
      refine Alive.mono (p := p) ?_ ?_ hal
      · intro t' h3
        by_cases e' : t' = s
        · subst e'; exact .base (by simp [Obj.base, ho])
        · rw [hget t' e'] at h3; exact .base h3
      · intro t' l' h3 _ h4
        by_cases e' : t' = s
        · subst e'; exact .base (by simp [Obj.base, ho])
        · rw [hget t' e'] at h3; exact .lent h3 h4
    rcases ((h.objs t htl).lend l hl).2 hal' b hb with ⟨d, hd, hr'⟩ | hp
    · exact ih.2 d hd (hr'.reach.trans hr)
    · exact not_prot h.inv (rest := W.rest) h.rest_le hc (by omega) h2.2.1 h2.2.2.1 (hp.reach hr)

/-- What is asked of the objects `ks` a call is given to be left untouched: the function holds each once, if it is an object at
all, and no argument of another kind is it. -/
def Lends (H : Heap) (α : Nat → V) (q : St) (ks : List Nat) (loose : List V) : Prop :=
  ∀ s, s ∈ ks → s < q.objs.length ∧ 0 < (q.get s).own ∧ (q.get s).opened = false ∧
    ∀ a, α s = .ptr a → V.ptr a ∉ loose ∧ ∃ c, H a = some c ∧ c.count = 1

theorem Sat.pre (h : Sat P H F top W (ownedV ps vs) α e q) (hd : NoDeps q) {ks}
    (hb : ∀ a, V.ptr a ∈ borrowedV ps vs → ∃ s, Alive q s ∧ α s = .ptr a ∧ (q.get s).opened = false)
    (hu : ∀ a, V.ptr a ∈ looseV ps vs → ∃ s, Alive q s ∧ α s = .ptr a ∧ (q.get s).untouched = false ∧ (q.get s).once = false)
    (hk : Lends H α q ks (looseV ps vs))
    (hh : ∀ a, V.ptr a ∈ heldV ps vs → ∃ c, H a = some c ∧ c.count = 1) :
    Pre P H F top (inner W α q ks) ps vs := by
  have far : ∀ {t a}, (q.get t).opened = true → α t = .ptr a → V.ptr a ∉ borrowedV ps vs := by
    intro t a ht ha hm
    obtain ⟨s, h6, h7, h8⟩ := hb a hm
    have hst : s ≠ t := fun e => by subst e; rw [ht] at h8; cases h8
    exact (h.far hd ht ha h6 hst h7).1 rfl
  have const : Consts P H (inner W α q ks) := by
    refine ⟨h.const.pers, fun f a hf => ?_⟩
    obtain ⟨h1, h2⟩ := h.const.held f a hf
    refine ⟨by simp only [inner]; omega, fun hp => ?_⟩
    rcases hp with hp | ⟨t, ht | ht | ht, ha⟩
    · exact h2 hp
    · obtain ⟨_, _, _, _, _, _, hz, _⟩ := h.opened_one ht ha; omega
    · obtain ⟨h3, h4, _, h5⟩ := hk t ht
      obtain ⟨_, c, h6, h7⟩ := h5 a ha
      obtain ⟨_, _, hz, _⟩ := h.one h3 ha h6 h7 h4
      omega
    · obtain ⟨_, _, _, _, _, hz, _⟩ := h.once_one ht ha; omega
  refine ⟨h.inv, fun a c hc hne => ?_, fun a ha => ?_, const, fun a ha => ?_, hh⟩
  · rcases h.full a c hc hne with ⟨h1, h2⟩ | ⟨t, h1, h2⟩
    · refine ⟨.inl h1, fun hm => ?_⟩
      obtain ⟨s, h6, h7, _⟩ := hb a hm; exact h2 s h6.lt h7
    · exact ⟨.inr ⟨t, .inl h1, h2⟩, far h1 h2⟩
  · obtain ⟨s, h1, h2, _⟩ := hb a ha; exact h.prot h1 a h2
  · rcases ha with ha | ⟨t, ht | ht | ht, ha⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h.priv a ha
      refine ⟨h1, by simp only [inner]; omega, h3, h4, fun hm => ?_⟩
      obtain ⟨s, h6, h7, h8, _⟩ := hu a hm
      have := h5 s h6.lt h7; rw [h8] at this; cases this
    · obtain ⟨c, hc, h1, _, hown, hz, _, hh, hg⟩ := h.opened_one ht ha
      refine ⟨hz, by simp only [inner]; omega, ⟨c, hc, by omega⟩, fun hm => ?_, fun hm => far ht ha (looseV_sub hm)⟩
      have := cnt_pos.2 hm; omega
    · obtain ⟨h1, h2, _, h4⟩ := hk t ht
      obtain ⟨h7, c, h5, h6⟩ := h4 a ha
      obtain ⟨_, hz, _, hh, hg⟩ := h.one h1 ha h5 h6 h2
      refine ⟨hz, by simp only [inner]; omega, ⟨c, h5, by omega⟩, fun hm => ?_, h7⟩
      have := cnt_pos.2 hm; omega
    · obtain ⟨c, h5, h6, _, hz, _, hh, hg⟩ := h.once_one ht ha
      refine ⟨hz, by simp only [inner]; omega, ⟨c, h5, by omega⟩, fun hm => ?_, fun hm => ?_⟩
      · have := cnt_pos.2 hm; omega
      · obtain ⟨s, h7, h8, _, h9⟩ := hu a hm
        exact h.once_far ht ha h7 (fun e => by subst e; rw [ht] at h9; cases h9) h8 rfl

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
  have key : (∀ c, H a = some c → F a ≠ c.fields → False) ∧
      Prot H F (fun a => W.rest a + cnt a (ownedV ps vs)) a := by
    induction hf with
    | @root a hm =>
      rcases argsOk_mem hl ha hm with h1 | h1
      · refine ⟨fun d hd hne => (h.priv a (h.full a d hd hne).1).2.2.2.1 h1,
          a, .inl (by have := cnt_pos.2 h1; show 0 < W.rest a + _; omega), .refl a⟩
      · exact ⟨fun d hd hne => (h.full a d hd hne).2 h1, (h.borrowed a h1).mono fun _ => Nat.le_add_right _ _⟩
    | @step b a c _ hb hm ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 : F b = c.fields := by
        by_cases e : F b = c.fields
        · exact e
        · exact (h1 c hb e).elim
      have hm : V.ptr a ∈ F b := by rw [h3]; exact hm
      refine ⟨fun d hd hne => ?_, h2.reach (.step (.refl b) hm)⟩
      have := refs_pos (h.inv.lt hb) hm; have := (h.priv a (h.full a d hd hne).1).1; omega
  exact key.2.live h.inv

/-- After the call, the function has what it had, and `v`. -/
theorem after_ok (h : Sat P H F top W gv α e q) (hflag : NoFlags q) (_ : NoDeps q) {v ks}
    (hk : ∀ t, t ∈ ks → t < q.objs.length ∧ 0 < (q.get t).own) (hp : Post H F (inner W α q ks) H' v) :
    ∃ F' top', ∃ L : Nat → Nat, Sat P H' F' top' ⟨fun a => W.rest a + L a, W.priv⟩ [v] α e q ∧ Adv W H F H' F' ∧
      ∀ t a, t ∈ ks → α t = .ptr a → H' a = H a := by
  obtain ⟨F', top', L, h1, h2, h3, h4⟩ := hp
  refine ⟨F', top', L, ?_, ⟨h3.keep.mono fun a => by simp only [inner]; omega, fun a ha => h3.priv a (.inl ha)⟩,
    fun t a ht ha => h3.priv a (.inr ⟨t, .inr (.inl ht), ha⟩)⟩
  refine move_ok h hflag rfl rfl (fun t => ⟨rfl, fun h => .base (by simp [Obj.base, h])⟩)
    (h1.congr fun a => by simp only [inner]; omega) h3.keep (fun t ht => ?_)
    (fun t ht => ⟨ht, Nat.le_refl _, fun b hb => by
      obtain ⟨c, hc, h5, _⟩ := h.once_one ht hb
      exact ⟨c, by rw [h3.priv b (.inr ⟨t, .inr (.inr ht), hb⟩)]; exact hc, h5⟩⟩)
    (full_of_keep h (fun _ => rfl) h3.keep fun a c hc hne => ?_) (fun a ha => ?_)
  · exact ⟨h.opened_own ht, fun b hb => h3.priv b (.inr ⟨t, .inl ht, hb⟩)⟩
  · rcases h2 a c hc hne with h5 | ⟨t, h5 | h5 | h5, h6⟩
    · have := (h.priv a h5).2.1; omega
    · have := held_ge (h.opened_lt h5) h6; have := ((h.objs t (h.opened_lt h5)).opened h5).1; omega
    · have := held_ge (hk t h5).1 h6; have := (hk t h5).2; omega
    · obtain ⟨_, _, _, _, _, _, _, _⟩ := h.once_one h5 h6; omega
  · refine ⟨(h4 a (.inl ha)).1, h3.priv a (.inl ha), ?_⟩
    simpa using fun e => (h4 a (.inl ha)).2 e.symm

/-- A larger outside does no harm. -/
theorem Adv.outside {W : Outside} {L : Nat → Nat} {H F H' F'} (h : Adv ⟨fun a => W.rest a + L a, W.priv⟩ H F H' F') :
    Adv W H F H' F' := ⟨h.keep.mono fun a => by show W.rest a ≤ W.rest a + L a; omega, h.priv⟩

theorem aliveV_sound {w s} (h : aliveV p w = true) (e : w = .ref s) : Alive p s := by
  subst e; exact alive_sound h

theorem tidy_same (p : St) : Same p (tidy p) :=
  ⟨rfl, by simp, fun t h => by rw [tidy_get] at h; exact h, fun t => by rw [tidy_get]⟩

theorem NoFlags.same (h : NoFlags p) (hs : Same p q) : NoFlags q := fun x t => by rw [hs.env]; exact h x t

theorem once_nodup (l : List Nat) : (once l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    simp only [once]; split
    · exact ih
    · rename_i h; exact List.nodup_cons.2 ⟨by simpa using h, ih⟩

theorem looseArgs_sub : ∀ {ps vs} {v : Val}, v ∈ looseArgs ps vs → v ∈ borrowedArgs ps vs
  | [], _, _, h => by simp [looseArgs] at h
  | _ :: _, [], _, h => by simp [looseArgs] at h
  | p :: ps, w :: vs, v, h => by
    simp only [looseArgs, borrowedArgs] at h ⊢
    cases h1 : (p.obj && p.borrow) with
    | false => simp only [h1, Bool.false_and, Bool.false_eq_true, ite_false] at h ⊢; exact looseArgs_sub h
    | true =>
      simp only [h1, Bool.true_and, ite_true] at h ⊢
      split at h
      · rcases List.mem_cons.1 h with e | h
        · subst e; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (looseArgs_sub h)
      · exact List.mem_cons_of_mem _ (looseArgs_sub h)

theorem call_args {σ : Sig} {ys} (h : call p σ ys = .ok q) : ∃ ws, args p ys = .ok ws := by
  simp only [call] at h; obtain ⟨ws, h, _⟩ := bind_ok h; exact ⟨ws, h⟩

/-- What may go where something held once is asked for has a count of 1, if it is an object. -/
theorem heldOnce_ok (h : Sat P H F top W gv α e p) {w v} (hr : VRel H α p.objs.length w v) (ho : heldOnce p w = true) {a}
    (hv : v = .ptr a) : ∃ c, H a = some c ∧ c.count = 1 := by
  subst hv
  cases w with
  | ref s =>
    simp only [heldOnce, Bool.or_eq_true] at ho
    rcases ho with (ho | ho) | ho
    · obtain ⟨c, hc, h3, _⟩ := h.opened_one ho hr.2.symm; exact ⟨c, hc, h3⟩
    · obtain ⟨c, hc, h3, _⟩ := h.once_one ho hr.2.symm; exact ⟨c, hc, h3⟩
    · obtain ⟨n, hn, _⟩ := (h.objs s hr.1).imm ho; rw [← hr.2] at hn; cases hn
  | imm k => cases k <;> simp [VRel, isPtr] at hr
  | flag _ | gone => simp [heldOnce] at ho

/-- A call the checker says yes to gives the callee what it may count on. -/
theorem call_ok {σ : Sig} {ys ws} (h : Sat P H F top W [] α e p) (hq : call p σ ys = .ok q) (h1 : args p ys = .ok ws) :
    σ.params.length = ys.length ∧ ∃ F', Sat P H F' top W (ownedV σ.params (ys.map e.arg)) α e q ∧ Adv W H F H F' ∧
      NoFlags q ∧ NoDeps q ∧ q.objs.length = p.objs.length ∧
      Pre P H F' top (inner W α q (heldStill p q σ ws)) σ.params (ys.map e.arg) ∧
      Lends H α q (heldStill p q σ ws) (looseV σ.params (ys.map e.arg)) ∧ (heldStill p q σ ws).Nodup := by
  simp only [call] at hq
  obtain ⟨ws', h1', hq⟩ := bind_ok hq
  rw [h1] at h1'; cases h1'
  have hws := args_ok h h1
  split at hq
  · cases hq
  split at hq
  · cases hq
  split at hq
  · cases hq
  · rename_i hl hpro hheld
    -- what is given held once has a count of 1, here as at the call
    have hh : ∀ a, V.ptr a ∈ heldV σ.params (ys.map e.arg) → ∃ c, H a = some c ∧ c.count = 1 := by
      intro a hv
      obtain ⟨w, hw, hr⟩ := (hws.held σ.params).mem hv
      have : (heldArgs σ.params ws).all (heldOnce p) = true := by simpa using hheld
      exact heldOnce_ok h hr (List.all_eq_true.1 this w hw) rfl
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
      obtain ⟨sh, so⟩ := shareAll_ok (tidy p2) (looseArgs σ.params ws)
      replace s3 := sh.ok s3
      replace m3 := m3.trans sh.same
      have d3 := sh.nodeps (tidy_nodeps p2)
      clear sh
      generalize shareAll (tidy p2) (looseArgs σ.params ws) = p3 at *
      have s3 : Sat P H F2 top W (ownedV σ.params (ys.map e.arg)) α e p3 := s3.gv_congr fun a => by simp
      have l3 : p3.objs.length = p.objs.length := by rw [m3.len, m2.len, l1]
      have un : ∀ t, (p3.get t).untouched = (p.get t).untouched := fun t =>
        ((m2.trans m3).untouched t).trans ((m1.untouched t).trans (by simp only [St.get, o0]))
      have hk : Lends H α p3 (heldStill p p3 σ ws) (looseV σ.params (ys.map e.arg)) := by
        intro s hs
        simp only [heldStill, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          List.all_eq_true] at hs
        obtain ⟨_, ⟨⟨h4, h5⟩, h6⟩, h7⟩ := hs
        have hsl : s < p3.objs.length := by rw [l3]; exact h.opened_lt h4
        refine ⟨hsl, h6, h5, fun a ha => ?_⟩
        obtain ⟨c, hc, hn, _⟩ := h.opened_one h4 ha
        refine ⟨fun hm => ?_, c, hc, hn⟩
        obtain ⟨w, hw, hr⟩ := (hws.loose σ.params).mem hm
        have h8 := h7 w hw
        cases w with
        | imm k => cases k <;> simp [VRel, isPtr] at hr
        | flag s => simp [VRel] at hr
        | gone => simp only [List.all_eq_true] at hal; have := hal _ (looseArgs_sub hw); simp [aliveV] at this
        | ref t => exact (s3.without hsl ha hc hn h6 (alive_sound h8)).2 a hr.2.symm (.refl a)
      refine ⟨F2, s3, h.trans' a1 a2, (f0.same m1).same (m2.trans m3), d3, l3, ?_, hk,
        (once_nodup _).filter _⟩
      refine s3.pre d3 (fun a ha => ?_) (fun a ha => ?_) hk hh
      rotate_left
      · obtain ⟨w, hw, hr⟩ := (hws.loose σ.params).mem ha
        have hp : promised p w = false := by
          have : ¬ (looseArgs σ.params ws).any (promised p) = true := by simpa using hpro
          cases h4 : promised p w with
          | false => rfl
          | true => exact absurd (List.any_eq_true.2 ⟨w, hw, h4⟩) this
        cases w with
        | imm k => cases k <;> simp [VRel, isPtr] at hr
        | flag s => simp [VRel] at hr
        | gone => have := List.all_eq_true.1 hal _ (looseArgs_sub hw); simp [aliveV] at this
        | ref s =>
          refine ⟨s, aliveV_sound (List.all_eq_true.1 hal _ (looseArgs_sub hw)) rfl, hr.2.symm, ?_, so s hw⟩
          rw [un]
          simp only [promised, Bool.and_eq_false_iff, Bool.not_eq_false'] at hp
          rcases hp with hp | hp
          · exact hp
          · obtain ⟨n, hn, _⟩ := (h.objs s hr.1).imm hp; rw [← hr.2] at hn; cases hn
      obtain ⟨w, hw, hr⟩ := (hws.borrowed σ.params).mem ha
      have hal := List.all_eq_true.1 hal w hw
      cases w with
      | imm k => cases k <;> simp [VRel, isPtr] at hr
      | flag s => simp [VRel] at hr
      | gone => simp [aliveV] at hal
      | ref s =>
        refine ⟨s, aliveV_sound hal rfl, hr.2.symm, ?_⟩
        have := c1 s hw
        cases h4 : (p3.get s).opened with
        | false => rfl
        | true => rw [(m2.trans m3).opened s h4] at this; cases this
    · cases hq

end

end Own
