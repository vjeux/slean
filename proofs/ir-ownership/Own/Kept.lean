import Own.TakeOk

/-! # Which calls are places

What's taken for granted of a call that's given an object which the function holds on to (`CodePlaces.kept`, spec 048 DEC-5) isn't so of every call. Two programs that show it are
kernel-perf's. `first xs xs`, where `first xs ys := (ys[0]!, xs.set! 0 5)`, would read what it has just written if nobody else held the array (`kept_alone`). And in
`let r := xs[0]!; let ys := xs.set! 0 w; (ys, r.length + xs.size)` the list `r`, which nobody but the array holds, is gone behind the call (`kept_there`). So it's only said where the check
pairs the call with one of new code that stands in a state from which the first check says yes to it. -/

namespace Own
variable {P Q : Prog} {K : Nat}

/-- What the check has paired at such a place: two calls that are given the same. -/
theorem pair_call {T ρ} {σ σ1 : Aside} {i' i : Instr} {x is t H e' e} (hp : pair T ρ σ i' (.inc x 1 :: i :: is) = some (σ1, is)) (hc : cleanI T.flags none (i :: is) t = true)
    (hn : Near (σ.off ++ T.flags) none H e' e) (hnm : NewNames T ρ e' e) :
    (∃ z o f ys ys0, i' = .vdecl z o (.call f ys) ∧ i = .vdecl z o (.call f ys0) ∧ ys0.map e.arg = ys.map e'.arg) ∧ Pair T ρ σ i' i ∧ (∀ k, k ∈ σ.early → k.x = x) ∧
      σ1 = { early := [], kept := x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone } := by
  rcases pair_cases hp with ⟨_, _, i0, h3, _⟩ | ⟨l, ls, c, _, h4, h5, h6, _, _, h9, h10⟩
  · have := congrArg List.length (List.cons.inj h3).2
    simp at this
  · obtain ⟨e1, e2⟩ := List.cons.inj h4
    obtain ⟨rfl, _⟩ := List.cons.inj e2
    injection e1 with e3; subst e3
    simp only [cleanI, Bool.and_eq_true] at hc
    exact ⟨wants_call h5 h6 (clean_off h5 hc.1) hn hnm, h5, h9, h10⟩

/-- **What a call at such a place takes, held once, isn't lent to it, too.** -/
theorem kept_alone {g x i is t H e} (h : (TakenAt P Q K).kept g x i is t H e) : ∃ z o f ys, i = .vdecl z o (.call f ys) ∧
    ∀ a c, V.ptr a ∈ ownedV (Q.sig f).params (ys.map e.arg) → H a = some c → c.count = 1 → V.ptr a ∉ borrowedV (Q.sig f).params (ys.map e.arg) := by
  obtain ⟨_, g', cert, T, Z, ρ, σ, σ1, i', is', t', e', F, top, W, α, p, q, _, _, k, ⟨hp, _, hc⟩, ⟨hn, hnm, _⟩, hs, h1, _⟩ := h
  obtain ⟨⟨z, o, f, ys', ys, rfl, rfl, he⟩, _⟩ := pair_call hp hc hn hnm
  obtain ⟨F1, W1, _, hpre, _⟩ := chk_call (fun f σ hσ => k.ok.callees f σ (findSig_mem (f := f) (σ := σ) hσ)) hs h1
  rw [← he] at hpre
  refine ⟨z, o, f, ys, rfl, fun a c hm hc h1 hb => ?_⟩
  have h2 := cnt_pos.2 hm
  obtain ⟨c', h3, h4⟩ := hpre.inv.acc a (by omega)
  rw [hc] at h3; cases h3
  obtain ⟨r, h5, h6⟩ := hpre.borrowed a hb
  cases h6 with
  | refl =>
    rcases h5 with h5 | ⟨d, h5, h7⟩
    · omega
    · rw [hc] at h5; cases h5; omega
  | step h6 h7 => have := hpre.inv.refs_of_mem h7; omega

/-- So the call of `both xs := first xs xs` isn't one, where nobody else holds the array. -/
theorem first_twice {g x z o f is t H e a c y1 y2 h1 h2 u1 u2} (hf : (Q.sig f).params = [{ x := y1, borrow := false, obj := true, held := h1, untouched := u1 },
    { x := y2, borrow := true, obj := true, held := h2, untouched := u2 }]) (ha : e x = .ptr a) (hc : H a = some c) (h1 : c.count = 1) :
    ¬(TakenAt P Q K).kept g x (.vdecl z o (.call f [.var x, .var x])) is t H e := fun h => by
  obtain ⟨_, _, _, _, h4, h5⟩ := kept_alone h
  cases h4
  exact h5 a c (by simp [hf, ownedV, Env.arg, ha]) hc h1 (by simp [hf, borrowedV, Env.arg, ha])

/-- **What the old code gives to the next call behind such a place is there,** and all that one gets to from it. `H1` and `v`: what the call at the place leaves and returns, given its object
as the new code gives it. (Of `x` itself nothing is said here: it holds the copy.) -/
theorem kept_there (hQ : ProgOk Q) {g x i z o f ys is t H e} (h : (TakenAt P Q K).kept g x i (.vdecl z o (.call f ys) :: is) t H e) (hx : Arg.var x ∉ ys) :
    ∃ r o1 f1 zs, i = .vdecl r o1 (.call f1 zs) ∧ ∀ {m H1 v}, Run Q m (.call f1 H (zs.map e.arg)) (.ok H1 v) → (isPtr v = true → o1 = true) →
      argsOk (Q.sig f).params (ys.map (Env.arg (upd e r v))) = true → ∀ {a}, From H1 (ys.map (Env.arg (upd e r v))) a → ∃ c, H1 a = some c := by
  obtain ⟨_, g', cert, T, Z, ρ, σ, σ1, i', is', t', e', F, top, W, α, p, q, _, _, k, ⟨hp, ht, hc⟩, ⟨hn, hnm, hσ⟩, hs, h1, h2⟩ := h
  obtain ⟨⟨r, o1, f1, ys', zs, rfl, rfl, he⟩, hP, hall, rfl⟩ := pair_call hp hc hn hnm
  refine ⟨r, o1, f1, zs, rfl, fun {m H1 v} hr ho ha {a} hf => ?_⟩
  rw [he] at hr
  obtain ⟨F1, top1, α1, L, s1, hadv⟩ := goes_ok hQ k.ok hs h1 (.call hr ho)
  have hrb : σ.off.contains r = false := hP.binds r rfl
  simp only [cleanI, Bool.and_eq_true] at hc
  have hsub : ∀ {y}, (Aside.off { early := [], kept := x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone }).contains y = false → σ.off.contains y = false := fun {y} hy =>
    off_not_mem fun h12 => not_mem_off hy (by
      rw [mem_off] at h12 ⊢
      rcases h12 with ⟨k, h13, h14⟩ | h12 | ⟨k, h13, h14⟩ | h12
      · exact .inr (.inr (.inl ⟨k, List.mem_append_left _ h13, h14⟩))
      · exact .inr (.inl (List.mem_cons_of_mem _ h12))
      · exact .inr (.inr (.inl ⟨k, List.mem_append_right _ h13, h14⟩))
      · exact .inr (.inr (.inr h12)))
  -- the variables behind the call
  have hn1 : Near (Aside.off { early := [], kept := x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone } ++ T.flags) (some r) H1 (upd e' r v) (upd e r v) := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · by_cases e3 : y = r
      · subst e3; rw [upd_same, upd_same]
      · rw [upd_ne _ _ e3, upd_ne _ _ e3]; exact hn.rest y (not_off (hsub (of_off hy).1) (of_off hy).2)
    · cases hy; rw [upd_same, upd_same]; exact .inl rfl
  have hnm1 : NewNames T ρ (upd e' r v) (upd e r v) := fun j hj s hs => by
    obtain ⟨h3, h4⟩ := apartFrom_ok hP.names (List.mem_singleton.2 rfl) hj hs
    rw [upd_ne _ _ (Ne.symm h4), upd_ne _ _ (Ne.symm h3)]; exact hnm j hj s hs
  cases hsk : Aside.skip T.arrays { early := [], kept := x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone } (.vdecl z o (.call f ys)) with
  | some σ2 =>
    -- it asks for the length of what's kept from a call before, which nobody counts
    rcases skip_cases hsk with ⟨_, h3, _⟩ | ⟨l, o', h3, h4, _⟩
    · cases h3
    injection h3 with _ _ h3; injection h3 with _ h3; subst h3
    have hlx : Arg.var l.x ∈ l.args := List.mem_append_right _ (List.mem_singleton.2 rfl)
    rcases List.mem_append.1 h4 with h4 | h4
    · exact absurd (hall l h4 ▸ hlx) hx
    have hst : Stays H H1 := by have := hadv.stays (E := fun _ => none); rwa [Heap.and_empty] at this
    have hu := ((hσ.kept _ (hσ.ahead l h4)).1).stays hst
    have hne : l.x ≠ r := fun e3 => not_mem_off hrb (mem_off.2 (.inr (.inl (e3 ▸ hσ.ahead l h4))))
    have pers : ∀ {b}, From H1 (l.args.map (Env.arg (upd e r v))) b → ∃ c, H1 b = some c ∧ c.count = 0 := fun hb => by
      induction hb with
      | root h5 =>
        obtain ⟨y, h6, h7⟩ := List.mem_map.1 h5
        rcases List.mem_append.1 h6 with h6 | h6
        · cases (List.mem_replicate.1 h6).2; cases h7
        · cases List.mem_singleton.1 h6
          exact hu _ (by simpa only [Env.arg, upd_ne _ _ hne] using h7)
      | step _ h6 h7 ih => obtain ⟨c, h8, h9⟩ := ih; rw [h6] at h8; cases h8; exact s1.inv.pers _ _ h6 h9 _ h7
    obtain ⟨c, h5, _⟩ := pers hf; exact ⟨c, h5⟩
  | none =>
    -- the new code makes the same call, and the first check says that all it's given is there
    have hs2 : skips T.arrays { early := [], kept := x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone } (.vdecl z o (.call f ys) :: is) =
        ({ early := [], kept := x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone }, .vdecl z o (.call f ys) :: is) := by
      simp only [skips, hsk]
    simp only [tookB, hs2] at ht
    cases is' with
    | nil => simp [tookI] at ht
    | cons ins is' =>
      have hno : ∀ j ps b, ins = .jdecl j ps b → lookup j T.fields = none ∧ lookup j T.slots = none := fun j ps b e3 => by
        subst e3; unfold tookI at ht
        cases h3 : lookup j T.fields with
        | some s => simp [h3, Aside.closed] at ht
        | none =>
          cases h4 : lookup j T.slots with
          | some s => simp [h3, h4, Aside.closed] at ht
          | none => exact ⟨rfl, rfl⟩
      obtain ⟨_, _, h3⟩ := tookI_cons ht hno
      rcases h3 with ⟨_, _, h3, _⟩ | ⟨_, i0, is0, h3, h4, _⟩ | ⟨_, _, _, h3, _⟩
      · cases h3
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h3
        rcases h4 with h4 | ⟨_, _, _, _, _, h4⟩
        · have hcl := clean_off h4 hc.2.1
          obtain ⟨ys2, rfl, h5⟩ : ∃ ys2, ins = .vdecl z o (.call f ys2) ∧ ys.map (Env.arg (upd e r v)) = ys2.map (Env.arg (upd e' r v)) := by
            rcases eqN_ok h4.eq with h5 | ⟨_, _, _, ys2, _, rfl, h5, h6⟩
            · exact ⟨ys, h5.symm, args_congr (clean_let hcl hn1)⟩
            · cases h5; exact ⟨ys2, rfl, args_names hnm1 h6 (clean_let hcl hn1)⟩
          simp only [chkI] at h2
          obtain ⟨q2, h6, _⟩ := bind_ok h2
          obtain ⟨F2, W2, h7, h8, _⟩ := chk_call (fun f σ hσ => k.ok.callees f σ (findSig_mem (f := f) (σ := σ) hσ)) s1 h6
          rw [← h5] at h7 h8
          exact h8.closed h7 ha hf
        · cases h4
      · cases h3

/-- So a call isn't one behind which the old code gives something to the next call that isn't there any more: an element that was read before, and that nobody but the array held. -/
theorem element_gone (hQ : ProgOk Q) {g x r o1 f1 zs z o f ys is t H e m H1 v y b} (hr : Run Q m (.call f1 H (zs.map e.arg)) (.ok H1 v)) (ho : isPtr v = true → o1 = true)
    (ha : argsOk (Q.sig f).params (ys.map (Env.arg (upd e r v))) = true) (hx : Arg.var x ∉ ys) (hy : Arg.var y ∈ ys) (hyr : y ≠ r) (he : e y = .ptr b) (hb : H1 b = none) :
    ¬(TakenAt P Q K).kept g x (.vdecl r o1 (.call f1 zs)) (.vdecl z o (.call f ys) :: is) t H e := fun h => by
  obtain ⟨_, _, _, _, h3, h4⟩ := kept_there hQ h hx
  cases h3
  obtain ⟨c, h5⟩ := h4 hr ho ha (.root (List.mem_map.2 ⟨_, hy, (upd_ne _ _ hyr).trans he⟩))
  rw [hb] at h5; cases h5

end Own

/-- info: 'Own.kept_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Own.kept_alone
/-- info: 'Own.kept_there' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Own.kept_there
