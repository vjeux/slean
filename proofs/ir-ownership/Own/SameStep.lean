import Own.SameLet

/-! # Calls and stores of both -/

namespace Own

/-- `f`, compiled elsewhere, sees only what it can get to from what it is given, and leaves everything else as it is. -/
structure Local (w : World) (f : String) : Prop where
  extern : ∀ {H vs H1 v H2}, w.extern f H vs H1 v → (∀ a, From H vs a → H2 a = H a) → (∀ a, H a = none ↔ H2 a = none) →
    ∃ H3, w.extern f H2 vs H3 v ∧ (∀ a, H a ≠ none → ¬ From H vs a → H3 a = H2 a ∧ H1 a = H a) ∧
      ∀ a, H a = none ∨ From H vs a → H3 a = H1 a

/-- `f`, compiled elsewhere, looks at no count and takes none back: where more is counted it does the same, and what was there is there
after it. (`held`: so nothing is given it to be held once.) -/
structure Unseeing (w : World) (f : String) : Prop where
  held : ∀ vs, heldV (w.sig f).params vs = []
  same : ∀ {H vs H1 v} {d : Nat → Nat}, w.extern f H vs H1 v → (∀ a, H a = none → d a = 0) → w.extern f (raise d H) vs (raise d H1) v
  /-- One that takes numbers alone and gives one does the same whatever is in the heap, and leaves that as it is. -/
  numbers : ∀ {H vs H1 v}, (∀ p, p ∈ (w.sig f).params → p.obj = false) → (w.sig f).ret = false → w.extern f H vs H1 v →
    argsOk (w.sig f).params vs = true → (w.sig f).params.length = vs.length → isPtr v = false ∧ H1 = H ∧ ∀ H2, w.extern f H2 vs H2 v
  keeps : ∀ {H vs H1 v a}, w.extern f H vs H1 v → H a ≠ none → H1 a ≠ none

theorem Unseeing.heldIn {w : World} {f} (h : Unseeing w f) (H vs) : HeldIn H (heldV (w.sig f).params vs) := by
  rw [h.held]; intro a hm; cases hm

section
variable {P Q : Prog} {H Hv H' : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e e' : Env} {s : Two}

/-- What a callee gets to is nothing a store waits for. -/
theorem From.hidden {vs} {ps : List Param} (hp : Pre P Hv F top W ps vs) (hno : looseV ps vs = borrowedV ps vs)
    (hl : ps.length = vs.length) (ha : argsOk ps vs = true)
    {wait} (hw : Waits α wait Hv H') (hpr : ∀ r i a, (r, i) ∈ wait → α r = .ptr a → W.priv a) {a} (h : From H' vs a) :
    ¬ W.priv a ∧ From Hv vs a ∧ H' a = Hv a := by
  have fin : ∀ {a}, ¬ W.priv a → H' a = Hv a := fun {a} hn => hw.same fun r i hm hra => hn (hpr r i a hm hra)
  induction h with
  | root h =>
    have hn : ¬ W.priv _ := fun h1 => by
      obtain ⟨_, _, _, h2, h3⟩ := hp.priv _ h1
      rcases argsOk_mem hl ha h with h4 | h4
      · exact h2 h4
      · exact h3 (by rw [hno]; exact h4)
    exact ⟨hn, .root h, fin hn⟩
  | @step b a c _ hc hm ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [h3] at hc
    have hF : F b = c.fields := Classical.byContradiction fun h4 => h1 (hp.full b c hc h4).1
    have hb : b < top := by
      rcases Nat.lt_or_ge b top with h | h
      · exact h
      · rw [hp.inv.bound b h] at hc; cases hc
    have hn : ¬ W.priv a := fun h4 => by
      have := refs_pos (F := F) (a := a) hb (by rw [hF]; exact hm)
      have := (hp.priv a h4).1; omega
    exact ⟨hn, .step h2 hc hm, fin hn⟩

theorem nameNumber_get {p : St} {x w r} (hr : r < p.objs.length) : (nameNumber (p.bind x w) x).get r = p.get r := by
  unfold nameNumber nameIt; split
  · split
    · simp [St.get_push, Nat.ne_of_lt hr]
    · simp
  · simp

/-- **A call of any function by both,** where both heaps are one: it is given the same, and may count on what its signature says. -/
theorem sameCallAny (hr : RelX P s H H' e e') (hsh : sameHeap s = true) {c : Both} (hsig : ∀ f σ, findSig f c.sigs = some σ → P.sig f = σ)
    {x o f ys u o' f' zs s2} (h : sameStep c s (.vdecl x o (.call f ys)) (.vdecl u o' (.call f' zs)) = .ok s2) :
    o = o' ∧ f = f' ∧ H' = H ∧ zs.map e'.arg = ys.map e.arg ∧ ∃ F1 top W1, (P.sig f).params.length = (ys.map e.arg).length ∧
      Pre P H F1 top W1 (P.sig f).params (ys.map e.arg) ∧
      ∀ H1 v, Post H F1 W1 H1 v ∧ HeldRet (P.sig f).held H1 v → (isPtr v = true → o = true) → RelX P s2 H1 H1 (upd e x v) (upd e' u v) := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  obtain ⟨q, w, s1, h1, h2, h3, h4, h5, h6⟩ := sameStep_let h
  simp only [sameExpr, Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨k1, k2, k3, k4⟩ := sameHeap_ok hr hsh
  obtain ⟨F1, W1, hl, hpre, hk⟩ := chk_call hsig hr.sat h3
  rw [k2, ← k1] at hpre hk
  refine ⟨h2, h1.1.1, k1.symm, argsAre_ok hr.sat hr.names h1.1.2, F1, top, W1, hl, hpre, fun H1 v hp ho => ?_⟩
  obtain ⟨F2, top2, L, α', t2, _, hg⟩ := hk H1 v hp ho
  have := let_next hr t2 hg h5 h4 h6 (H1' := H1) .refl (by rw [k3]; intro _ _ _ h; cases h)
  rw [k3, raise_nil] at this; exact this

/-- A closure applied by both, where both heaps are one. -/
theorem sameApply (hr : RelX P s H H' e e') {c : Both} {x o y ys u o' y' zs s2}
    (h : sameStep c s (.vdecl x o (.ap y ys)) (.vdecl u o' (.ap y' zs)) = .ok s2) :
    o = o' ∧ H' = H ∧ (Arg.var y' :: zs).map e'.arg = (Arg.var y :: ys).map e.arg ∧ ∃ F1 top W1,
      Pre P H F1 top W1 (given ((Arg.var y :: ys).map e.arg)) ((Arg.var y :: ys).map e.arg) ∧
      ∀ H1 v, Post H F1 W1 H1 v → (isPtr v = true → o = true) → RelX P s2 H1 H1 (upd e x v) (upd e' u v) := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  obtain ⟨q, w, s1, h1, h2, h3, h4, h5, h6⟩ := sameStep_let h
  simp only [sameExpr, Bool.and_eq_true] at h1
  obtain ⟨k1, k2, k3, k4⟩ := sameHeap_ok hr h1.2
  obtain ⟨F1, W1, hpre, hk⟩ := chk_apply hr.sat h3
  rw [k2, ← k1] at hpre hk
  refine ⟨h2, k1.symm, ?_, F1, top, W1, hpre, fun H1 v hp ho => ?_⟩
  · rw [List.map_cons, List.map_cons, argsAre_ok hr.sat hr.names h1.1.2]
    congr 1; exact isIt_ok hr.sat hr.names h1.1.1
  obtain ⟨F2, top2, L, α', t2, _, hg⟩ := hk H1 v hp ho
  have := let_next hr t2 hg h5 h4 h6 (H1' := H1) .refl (by rw [k3]; intro _ _ _ h; cases h)
  rw [k3, raise_nil] at this; exact this

/-- A call by both of a function that looks at no count, while counts are due. -/
theorem blindCall (hw : SameWorld P Q) (hW : WorldOk P) {c : Both}
    (hsig : ∀ f σ, findSig f c.sigs = some σ → P.sig f = σ)
    (hr : RelX P s H H' e e') {x o f ys u o' f' zs s2 m r'} (hwait : s.wait = [])
    (hf : P.fns f = none) (hf' : Q.fns f = none) (hb : Unseeing P.toWorld f)
    (h : sameStep c s (.vdecl x o (.call f ys)) (.vdecl u o' (.call f' zs)) = .ok s2)
    (hrun : Run Q m (.call f' H' (zs.map e'.arg)) r') :
    o = o' ∧ m = 0 ∧ r' ≠ .bad ∧ (r' = .confused → Run P 0 (.call f H (ys.map e.arg)) .confused) ∧
    ∀ H1' v, r' = .ok H1' v → ∃ H1, Run P 0 (.call f H (ys.map e.arg)) (.ok H1 v) ∧
      ((isPtr v = true → o = true) → RelX P s2 H1 H1' (upd e x v) (upd e' u v)) := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  obtain ⟨q, w, s1, h1, h2, h3, h4, h5, h6⟩ := sameStep_let h
  simp only [sameExpr, Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨h7, h8⟩, _⟩ := h1
  subst h7
  rw [argsAre_ok hr.sat hr.names h8] at hrun
  have hH' : H' = Hv := by have := hr.waits; rw [hwait] at this; exact this.nil
  subst hH'
  have hr2 := settled_ok hr
  have hz : ∀ a, H' a = none → dueAt α s.settled.due a = 0 := fun a ha => dueAt_zero fun r n hm hra => by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact h0
    · exact absurd ha ((hr2.dueOk r n hm).2 (by omega) a hra)
  obtain ⟨F1, W1, hl, hpre, hk⟩ := chk_call hsig hr.sat h3
  have hsame : Q.sig f = P.sig f := by rw [hw]
  cases hrun with
  | stop => exact ⟨h2, rfl, by simp, by simp, by simp⟩
  | fn hg => rw [hf'] at hg; cases hg
  | dangling ha hl' hfr hn =>
    rw [hsame] at ha
    obtain ⟨d, hd⟩ := hpre.closed hl ha hfr
    rw [hn] at hd; cases hd
  | misgiven ha => rw [hsame] at ha; exact ⟨h2, rfl, by simp, fun _ => .misgiven ha, by simp⟩
  | miscounted hl' => rw [hsame] at hl'; exact absurd hl hl'
  | unheld _ _ _ hh => rw [hsame] at hh; exact absurd hpre.held hh
  | @extern _ _ _ H1' v _ ha hl' _ hx =>
    rw [hsame] at ha
    have hx : P.extern f H' (ys.map e.arg) H1' v := by rw [← show Q.extern = P.extern by rw [hw]]; exact hx
    refine ⟨h2, rfl, by simp, by simp, fun H2' v' he => ?_⟩
    cases he
    refine ⟨raise (dueAt α s.settled.due) H1', .extern hf ha hl (hb.heldIn _ _) (by rw [hr2.due]; exact hb.same hx hz), fun ho => ?_⟩
    obtain ⟨F2, top2, L, α', t2, _, hg⟩ := hk H1' v (hW.extern hf hl hx hpre) ho
    exact let_next hr t2 hg h5 h4 h6 .refl fun r n a hm h0 ha => hb.keeps hx ((hr2.dueOk r n hm).2 h0 a ha)

/-- A call by both of a function that sees only what it is given, while stores wait. -/
theorem sameCall (hw : SameWorld P Q) (hW : WorldOk P) {c : Both} (hsig : ∀ f σ, findSig f c.sigs = some σ → P.sig f = σ)
    (hr : RelX P s H H' e e') {x o f ys u o' f' zs s2 m r'}
    (hf : P.fns f = none) (hf' : Q.fns f = none) (hlocal : Local P.toWorld f)
    (hun : ((findSig f c.sigs).all fun σ => σ.params.all fun p => !p.untouched) = true) (h10 : s.noDue = true)
    (h : sameStep c s (.vdecl x o (.call f ys)) (.vdecl u o' (.call f' zs)) = .ok s2)
    (hrun : Run Q m (.call f' H' (zs.map e'.arg)) r') :
    o = o' ∧ m = 0 ∧ r' ≠ .bad ∧ (r' = .confused → Run P 0 (.call f H (ys.map e.arg)) .confused) ∧
    ∀ H1' v, r' = .ok H1' v → ∃ H1, Run P 0 (.call f H (ys.map e.arg)) (.ok H1 v) ∧
      ((isPtr v = true → o = true) → RelX P s2 H1 H1' (upd e x v) (upd e' u v)) := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  obtain ⟨q, w, s1, h1, h2, h3, h4, h5, h6⟩ := sameStep_let h
  simp only [sameExpr, Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨h7, h8⟩, _⟩ := h1
  subst h7
  have hvs := argsAre_ok hr.sat hr.names h8
  rw [hvs] at hrun
  obtain ⟨hHv, _⟩ := noDue_ok hr h10
  have hdue : s.settled.due = [] := by unfold Two.settled; rw [ite_eq_left h10]
  subst hHv
  -- the old code's call, as the first check sees it
  simp only [step] at h3
  obtain ⟨⟨q1, w1⟩, h11, h3⟩ := bind_ok h3
  cases h3
  simp only [expr] at h11
  split at h11
  · cases h11
  · rename_i σ hσ
    have hun : σ.params.all (fun p => !p.untouched) = true := by rw [hσ] at hun; simpa using hun
    have hσ := hsig f σ hσ
    subst hσ
    obtain ⟨p1, h12, h11⟩ := bind_ok h11
    obtain ⟨ws, h13, h11⟩ := bind_ok h11
    rw [heldStill_none hun] at h11
    simp only [reopen, List.foldl_nil] at h11
    split at h11
    · cases h11
    obtain ⟨rfl, rfl⟩ : q1 = (result p1 o { own := 1, once := (P.sig f).held }).1 ∧
        w1 = (result p1 o { own := 1, once := (P.sig f).held }).2 := by
      rw [Except.ok.inj h11]; exact ⟨rfl, rfl⟩
    obtain ⟨hl, F1, t1, _, f1, d1, hlen, hpre, _⟩ := call_ok (tidy_ok hr.sat).1 h12 h13
    rw [heldStill_none hun] at hpre
    have hno := looseV_all (vs := ys.map e.arg) hun
    have hlen : p1.objs.length = s.p.objs.length := by rw [hlen]; simp
    have hl : (P.sig f).params.length = (ys.map e.arg).length := by simpa using hl
    -- stores wait for objects the callee can't know of
    have hpr : ∀ r i a, (r, i) ∈ s.wait → α r = .ptr a → (inner W α p1 []).priv a := by
      intro r i a hm ha
      obtain ⟨_, ho⟩ := after_ok' h5
      have hop := ho r i (by simpa using hm)
      have hrl := hr.sat.opened_lt (hr.opened r i hm)
      simp only [tidy_get] at hop
      refine .inr ⟨r, .inl ?_, ha⟩
      unfold result at hop
      split at hop
      · rw [nameNumber_get (by simp; omega), St.get_push, ite_eq_right (by omega)] at hop; exact hop
      · rw [nameNumber_get (by show r < p1.objs.length; omega)] at hop; exact hop
    have hsame : P.sig f = Q.sig f := by rw [hw]
    cases hrun with
    | stop => exact ⟨h2, rfl, by simp, by simp, by simp⟩
    | fn hg => rw [hf'] at hg; cases hg
    | dangling ha hl' hfr hn =>
      exfalso
      rw [← hsame] at ha
      obtain ⟨_, k2, k3⟩ := hfr.hidden hpre hno hl ha hr.waits hpr
      obtain ⟨d, hd⟩ := hpre.closed hl ha k2
      rw [← k3, hn] at hd; cases hd
    | misgiven ha =>
      rw [← hsame] at ha
      exact ⟨h2, rfl, by simp, fun _ => .misgiven ha, by simp⟩
    | miscounted hl' => rw [← hsame] at hl'; exact absurd hl hl'
    | unheld _ ha hl' hh =>
      rw [← hsame] at ha hh
      refine absurd (fun a hm => ?_) hh
      obtain ⟨c, hc, h1⟩ := hpre.held a hm
      exact ⟨c, by rw [((From.root (heldV_mem hm)).hidden hpre hno hl ha hr.waits hpr).2.2]; exact hc, h1⟩
    | @extern _ _ _ H1' v _ ha hl' _ hx =>
      rw [← hsame] at ha
      have hx : P.extern f H' (ys.map e.arg) H1' v := by
        have : Q.extern = P.extern := by rw [hw]
        rw [← this]; exact hx
      obtain ⟨Hv1, k1, k2, k3⟩ := hlocal.extern (H2 := H) hx (fun a hfr => (hfr.hidden hpre hno hl ha hr.waits hpr).2.2.symm)
        fun a => hr.waits.dead.symm
      refine ⟨h2, rfl, by simp, by simp, fun H2' v' he => ?_⟩
      cases he
      refine ⟨Hv1, .extern hf ha hl hpre.held k1, fun ho => ?_⟩
      obtain ⟨F2, top2, L, t2, _⟩ := after_ok t1 f1 d1 (fun _ h => by cases h) (hW.extern hf hl k1 hpre).1
      obtain ⟨α', t3, hw1, hg⟩ := result_held_ok t2 ho (hW.extern hf hl k1 hpre).2
      have hg : Grows α s.p α' ((result p1 o { own := 1, once := (P.sig f).held }).1.bind x
          (result p1 o { own := 1, once := (P.sig f).held }).2) :=
        ⟨by have := hg.1; simp only [St.objs_bind]; omega, fun r hr => hg.2 r (by omega)⟩
      have := let_next hr (bind_env t3 hw1) hg h5 h4 h6 (H1' := H1') ?_ (by rw [hdue]; intro _ _ _ h; cases h)
      · rw [hdue] at this
        rw [show raise (dueAt α []) Hv1 = Hv1 from raise_zero fun _ _ _ _ => rfl] at this; exact this
      · intro a
        by_cases hfr : H' a = none ∨ From H' (ys.map e.arg) a
        · rw [k3 a hfr]; exact Waits.refl a
        · obtain ⟨k4, k5⟩ := k2 a (fun h => hfr (.inl h)) fun h => hfr (.inr h)
          rw [k4, k5]; exact hr.waits a

end
end Own
