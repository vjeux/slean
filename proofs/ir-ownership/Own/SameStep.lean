import Own.SameLet

/-! # Calls and stores of both -/

namespace Own

/-- Code compiled elsewhere sees only what it can get to from what it is given, and leaves everything else
as it is. -/
structure Local (w : World) : Prop where
  extern : ∀ {f H vs H1 v H2}, w.extern f H vs H1 v → (∀ a, From H vs a → H2 a = H a) → (∀ a, H a = none ↔ H2 a = none) →
    ∃ H3, w.extern f H2 vs H3 v ∧ (∀ a, H a ≠ none → ¬ From H vs a → H3 a = H2 a ∧ H1 a = H a) ∧
      ∀ a, H a = none ∨ From H vs a → H3 a = H1 a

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
  unfold nameNumber; split
  · simp [St.get_push, Nat.ne_of_lt hr]
  · simp

/-- A call of a C function by both. -/
theorem sameCall (hw : SameWorld P Q) (hlocal : Local P.toWorld) (hW : WorldOk P) {c : Both}
    (hcs : ∀ f, f ∈ c.cs → P.fns f = none ∧ Q.fns f = none) (hsig : ∀ f σ, findSig f c.sigs = some σ → P.sig f = σ)
    (hext : ∀ f, f ∈ c.cs → (P.sig f).held = false)
    (hr : RelX P s H H' e e') {x o f ys u o' f' zs s2 m r'}
    (h : sameStep c s (.vdecl x o (.call f ys)) (.vdecl u o' (.call f' zs)) = .ok s2)
    (hrun : Run Q m (.call f' H' (zs.map e'.arg)) r') :
    o = o' ∧ m = 0 ∧ r' ≠ .bad ∧ (r' = .confused → Run P 0 (.call f H (ys.map e.arg)) .confused) ∧
    ∀ H1' v, r' = .ok H1' v → ∃ H1, Run P 0 (.call f H (ys.map e.arg)) (.ok H1 v) ∧
      ((isPtr v = true → o = true) → RelX P s2 H1 H1' (upd e x v) (upd e' u v)) := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  obtain ⟨q, w, s1, h1, h2, h3, h4, h5, h6⟩ := sameStep_let h
  simp only [sameExpr, Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨⟨⟨h7, h8⟩, h9⟩, h10⟩, hun⟩ := h1
  subst h7
  have hvs := argsAre_ok hr.sat hr.names h8
  rw [hvs] at hrun
  obtain ⟨hf, hf'⟩ := hcs f (by simpa using h9)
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
    -- (a C function promises no result held once)
    simp only [reopen, List.foldl_nil, hext f (by simpa using h9), Bool.false_eq_true, ite_false] at h11
    split at h11
    · cases h11
    obtain ⟨rfl, rfl⟩ : q1 = (result p1 o { own := 1 }).1 ∧ w1 = (result p1 o { own := 1 }).2 := by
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
    | @extern _ _ _ H1' v _ ha hl' hx =>
      rw [← hsame] at ha
      have hx : P.extern f H' (ys.map e.arg) H1' v := by
        have : Q.extern = P.extern := by rw [hw]
        rw [← this]; exact hx
      obtain ⟨Hv1, k1, k2, k3⟩ := hlocal.extern (H2 := H) hx (fun a hfr => (hfr.hidden hpre hno hl ha hr.waits hpr).2.2.symm)
        fun a => hr.waits.dead.symm
      refine ⟨h2, rfl, by simp, by simp, fun H2' v' he => ?_⟩
      cases he
      refine ⟨Hv1, .extern hf ha hl k1, fun ho => ?_⟩
      obtain ⟨F2, top2, L, t2, _⟩ := after_ok t1 f1 d1 (fun _ h => by cases h) (hW.extern hf hl k1 hpre)
      obtain ⟨α', t3, hw1, hg⟩ := result_ok t2 ho
      have hg : Grows α s.p α' ((result p1 o { own := 1 }).1.bind x (result p1 o { own := 1 }).2) :=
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
