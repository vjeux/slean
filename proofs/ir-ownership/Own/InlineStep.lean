import Own.InlineRel

/-! # Calls replaced by the callee's code: what the check says of one step -/

namespace Own
open Tie Inl

/-! ## What the walk says -/

section
variable {c : Inl} {n : Nat} {pl : Option Place} {m m' : Ties} {is js : List Instr} {t u : Term} {i j : Instr}

def isJ : Instr → Bool | .jdecl .. => true | _ => false

/-- The old code isn't at a join point's declaration, nor at a call that was replaced (which the walk asks for only where the new
code is at no declaration). -/
def Apart (c : Inl) (pl : Option Place) (is js : List Instr) : Prop :=
  ∀ i is', is = i :: is' → isJ i = false ∧ ((∃ j js', js = j :: js' ∧ isJ j = true) ∨ placeOf c pl i = none)

theorem walk_oldJ {k ps b} : c.walk (n + 1) pl m (.jdecl k ps b :: is) t js u = c.walk n pl m is t js u := by rw [walk]

theorem walk_newJ {k ps b} (h : Apart c pl is (.jdecl k ps b :: js)) :
    c.walk (n + 1) pl m is t (.jdecl k ps b :: js) u = c.walk n pl m is t js u := by
  cases is with
  | nil => rw [walk]; intro _ _ _ _ h; cases h
  | cons i is =>
    have h1 := (h i is rfl).1
    cases i <;> simp [isJ] at h1 <;> (rw [walk]; intro _ _ _ _ h; cases h)

theorem walk_cons (h : Apart c pl is (j :: js)) (hj : isJ j = false) (hw : c.walk (n + 1) pl m is t (j :: js) u = true) :
    ∃ i is' m', is = i :: is' ∧ tiedI pl m i j = some m' ∧ c.walk n pl m' is' t js u = true := by
  cases is with
  | nil => cases j <;> simp [isJ] at hj <;> simp [walk] at hw
  | cons i is =>
    obtain ⟨h1, h2⟩ := h i is rfl
    have hpl : placeOf c pl i = none := by
      rcases h2 with ⟨j', js', e, h3⟩ | h2
      · cases e; rw [hj] at h3; cases h3
      · exact h2
    have key : ∃ m', tiedI pl m i j = some m' ∧ c.walk n pl m' is t js u = true := by
      cases i <;> simp [isJ] at h1 <;> cases j <;> simp [isJ] at hj <;> rw [walk] at hw <;>
        first
        | (intros; rename_i h; cases h; done)
        | (rw [hpl] at hw; simp only at hw; split at hw
           · rename_i m' h3; exact ⟨m', h3, hw⟩
           · cases hw)
    obtain ⟨m', h3, h4⟩ := key
    exact ⟨i, is, m', rfl, h3, h4⟩

theorem walk_nil (h : Apart c pl is []) (hw : c.walk (n + 1) pl m is t [] u = true) : is = [] := by
  cases is with
  | nil => rfl
  | cons i is =>
    obtain ⟨h1, h2⟩ := h i is rfl
    have hpl : placeOf c pl i = none := by
      rcases h2 with ⟨j', js', e, h3⟩ | h2
      · cases e
      · exact h2
    cases i <;> simp [isJ] at h1 <;> rw [walk] at hw <;> first | (intros; rename_i h; cases h; done) | (rw [hpl] at hw; cases hw)

theorem tied_let {v o ex'} (h : tiedI pl m i (.vdecl v o ex') = some m') :
    ∃ x ex, i = .vdecl x o ex ∧ tiedE m ex ex' = true ∧ fresh pl v = true ∧ m' = bind m x v (!o) := by
  cases i <;> simp only [tiedI, reduceCtorEq] at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨h1, h2⟩, h3⟩ := h1
    subst h1; cases h
    exact ⟨_, _, rfl, h2, h3, rfl⟩
  · cases h

theorem tied_call {ex f zs} (h : tiedE m ex (.call f zs) = true) : ∃ ys, ex = .call f ys ∧ areArgs m ys zs = true := by
  cases ex <;> simp only [tiedE, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h; subst h1; exact ⟨_, rfl, h2⟩

theorem tied_ap {ex y zs} (h : tiedE m ex (.ap y zs) = true) : ∃ x ys, ex = .ap x ys ∧ isVar m x y = true ∧ areArgs m ys zs = true := by
  cases ex <;> simp only [tiedE, Bool.false_eq_true, Bool.and_eq_true] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem tied_set {v k z} (h : tiedI pl m i (.set v k z) = some m') :
    ∃ x y, i = .set x k y ∧ isVar m x v = true ∧ isArg m y z = true ∧ m' = m := by
  cases i <;> simp only [tiedI, reduceCtorEq] at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨h1, h2⟩, h3⟩ := h1; subst h1; cases h; exact ⟨_, _, rfl, h2, h3, rfl⟩
  · cases h

theorem tied_setTag {v k} (h : tiedI pl m i (.setTag v k) = some m') : ∃ x, i = .setTag x k ∧ isVar m x v = true ∧ m' = m := by
  cases i <;> simp only [tiedI, reduceCtorEq] at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨h1, h2⟩ := h1; subst h1; cases h; exact ⟨_, rfl, h2, rfl⟩
  · cases h

theorem tied_sset {v k z} (h : tiedI pl m i (.sset v k z) = some m') :
    ∃ x y, i = .sset x k y ∧ isVar m x v = true ∧ isVar m y z = true ∧ m' = m := by
  cases i <;> simp only [tiedI, reduceCtorEq] at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨h1, h2⟩, h3⟩ := h1; subst h1; cases h; exact ⟨_, _, rfl, h2, h3, rfl⟩
  · cases h

theorem tied_inc {v k} (h : tiedI pl m i (.inc v k) = some m') : ∃ x, i = .inc x k ∧ isVar m x v = true ∧ m' = m := by
  cases i <;> simp only [tiedI, reduceCtorEq] at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨h1, h2⟩ := h1; subst h1; cases h; exact ⟨_, rfl, h2, rfl⟩
  · cases h

theorem tied_dec {v k} (h : tiedI pl m i (.dec v k) = some m') : ∃ x, i = .dec x k ∧ isVar m x v = true ∧ m' = m := by
  cases i <;> simp only [tiedI, reduceCtorEq] at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨h1, h2⟩ := h1; subst h1; cases h; exact ⟨_, rfl, h2, rfl⟩
  · cases h

theorem tied_del {v} (h : tiedI pl m i (.del v) = some m') : ∃ x, i = .del x ∧ isVar m x v = true ∧ m' = m := by
  cases i <;> simp only [tiedI, reduceCtorEq] at h
  split at h
  · rename_i h1; cases h; exact ⟨_, rfl, h1, rfl⟩
  · cases h

end

/-! ## What the first check says of the old code's step -/

/-- After a step the old code is at `is; t`, in a state that the first check knows, and what it leaves from there it leaves from
where it was. -/
def Onward (P : Prog) (g : Fn) (H : Heap) (F : Nat → List V) (W : Outside) (H1 : Heap) (e1 : Env) (is : List Instr) (t : Term) : Prop :=
  ∃ F1 W1, Chk P g H1 F1 W1 e1 is t ∧ ∀ H' v, Post H1 F1 W1 H' v → Post H F W H' v

section
variable {P : Prog} {c : Inl} {g : Fn} {H H1 : Heap} {F F1 : Nat → List V} {W W1 : Outside} {e e' e1' e0 : Env}
  {is is0 : List Instr} {t t0 : Term} {pl : Option Place}

theorem Behind.goes (h : Behind P c H F W e' e0 is0 t0 pl) (hp : ∀ H' v, Post H1 F1 W1 H' v → Post H F W H' v)
    (ht : ∀ p, pl = some p → Tied p.m e0 e' → Tied p.m e0 e1') : Behind P c H1 F1 W1 e1' e0 is0 t0 pl := by
  cases pl with
  | none => trivial
  | some p =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, ht p rfl h2, h3, fun H' v hq hh hv => h4 H' v (hp H' v hq) hh hv⟩

theorem Chk.jdecl {j ps b} (h : Chk P g H F W e (.jdecl j ps b :: is) t) : Chk P g H F W e is t := by
  obtain ⟨cert, top, α, p, hg, hs, hq⟩ := h
  obtain ⟨q, h1, hq⟩ := chk_step hq
  simp only [step] at h1; cases h1
  exact ⟨cert, top, α, p, hg, hs, hq⟩

theorem Chk.bind {x o ex H1 v} (h : Chk P g H F W e (.vdecl x o ex :: is) t) (hx : Eval P H e ex (.ok H1 v))
    (ho : isPtr v = true → o = true) : Onward P g H F W H1 (upd e x v) is t := by
  obtain ⟨cert, top, α, p, hg, hs, hq⟩ := h
  obtain ⟨q, h1, hq⟩ := chk_step hq
  obtain ⟨q1, w, h2, e1⟩ := chk_let h1
  subst e1
  obtain ⟨F1, top1, α1, L, s1, a1, hw, _⟩ := (eval_ok (tidy_ok hs).1 (tidy_nodeps p) (fun f σ hσ => hg.callees f σ (findSig_mem hσ)) h2 hx).2 _ _ rfl ho
  exact ⟨F1, _, ⟨cert, top1, α1, _, hg, bind_env s1 hw, hq⟩, fun _ _ hp => hp.step hs a1⟩

theorem Chk.call {x o f ys} (h : Chk P g H F W e (.vdecl x o (.call f ys) :: is) t) :
    ∃ F1 top1 W1, (P.sig f).params.length = (ys.map e.arg).length ∧ Pre P H F1 top1 W1 (P.sig f).params (ys.map e.arg) ∧
      ∀ H1 v, Post H F1 W1 H1 v ∧ HeldRet (P.sig f).held H1 v → (isPtr v = true → o = true) →
        Onward P g H F W H1 (upd e x v) is t := by
  obtain ⟨cert, top, α, p, hg, hs, hq⟩ := h
  obtain ⟨q, h1, hq⟩ := chk_step hq
  obtain ⟨F1, W1, hl, hpre, hk⟩ := chk_call (fun f σ hσ => hg.callees f σ (findSig_mem hσ)) hs h1
  refine ⟨F1, top, W1, hl, hpre, fun H1 v hp hv => ?_⟩
  obtain ⟨F2, top2, L, α', s2, a2, _⟩ := hk H1 v hp hv
  exact ⟨F2, _, ⟨cert, top2, α', q, hg, s2, hq⟩, fun _ _ hp => hp.step hs a2⟩

theorem Chk.ap {x o y ys H1 v} (hW : WorldOk P) (h : Chk P g H F W e (.vdecl x o (.ap y ys) :: is) t)
    (hx : P.apply H ((Arg.var y :: ys).map e.arg) H1 v) (ho : isPtr v = true → o = true) : Onward P g H F W H1 (upd e x v) is t := by
  obtain ⟨cert, top, α, p, hg, hs, hq⟩ := h
  obtain ⟨q, h1, hq⟩ := chk_step hq
  obtain ⟨F1, W1, hpre, hk⟩ := chk_apply hs h1
  obtain ⟨F2, top2, L, α', s2, a2, _⟩ := hk H1 v (hW.apply hx hpre) ho
  exact ⟨F2, _, ⟨cert, top2, α', q, hg, s2, hq⟩, fun _ _ hp => hp.step hs a2⟩

/-- A step that changes one state into another, nothing taken over from outside. -/
theorem goes0 {cert top top1 α α1 p q e1} (hg : FnOk P g cert) (hs : Sat P H F top W [] α e p) (s1 : Sat P H1 F1 top1 W [] α1 e1 q)
    (a1 : Adv W H F H1 F1) (hq : chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ q is t = .ok ()) : Onward P g H F W H1 e1 is t :=
  ⟨F1, W, ⟨cert, top1, α1, q, hg, s1, hq⟩, fun _ _ hp => hp.step0 hs a1⟩

end
end Own
