import Own.LoopOk
import Own.Cells

/-! # Every run of the new code is one of the old -/

namespace Own

section
variable {P Q : Prog} {H H' : Heap} {e e' : Env} {s : Two}
variable {me : String} {gr : Granted} {old new : Fn} {pl : Places}

theorem stopped {g : Fn} {is t k} : Old P k 0 (.code g H e is t) .more := ⟨0, Nat.zero_le _, .stop⟩
/-- A run that ends here. -/
theorem ended {c r k} (h : Run P 0 c r) : Old P k 0 c r := ⟨0, Nat.zero_le _, h⟩

theorem sameExpr_call {c : Both} {ex f zs} (h : sameExpr c s ex (.call f zs) = true) : ∃ ys, ex = .call f ys := by
  cases ex <;> simp only [sameExpr, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  obtain ⟨⟨h1, _⟩, _⟩ := h; subst h1; exact ⟨_, rfl⟩

theorem sameExpr_ap {c : Both} {ex f zs} (h : sameExpr c s ex (.ap f zs) = true) : ∃ y ys, ex = .ap y ys := by
  cases ex <;> simp only [sameExpr, Bool.false_eq_true] at h
  exact ⟨_, _, rfl⟩

/-- What's known of calls in fewer than `N` steps: each is one of `P`'s; and one of a function without code does what that does in `Q`. -/
structure CallsOk (P Q : Prog) (C : CallsDo) (N : Nat) : Prop where
  is : ∀ {k f H vs r F top W}, k < N → (P.sig f).params.length = vs.length → Pre P H F top W (P.sig f).params vs → C k f H vs r → Old P 0 k (.call f H vs) r
  extern : ∀ {k f H vs r}, k < N → Q.fns f = none → C k f H vs r → Run Q k (.call f H vs) r

theorem CallsOk.mono {C : CallsDo} {N M} (h : CallsOk P Q C N) (hM : M ≤ N) : CallsOk P Q C M where
  is hk := h.is (Nat.lt_of_lt_of_le hk hM)
  extern hk := h.extern (Nat.lt_of_lt_of_le hk hM)

/-- The calls of `Q` itself. -/
theorem CallsOk.of {N} (h : ∀ k, k < N → ∀ f, CallOk P Q id f k) : CallsOk P Q (Calls Q) N where
  is hk hl hpre hr := h _ hk _ hl hpre hr
  extern _ _ hr := hr

/-- Both call one function. -/
theorem CallsOk.none {C : CallsDo} {N M f f' H vs r} (h : CallsOk P Q C N) (hM : M < N) (hf : Q.fns f = none) (hs : f' = f) (hr : C M f' H vs r) :
    Run Q M (.call f' H vs) r := h.extern hM (by rw [hs]; exact hf) hr

theorem sameName {c : Both} {x o f ys v o' f' zs s1} (h : sameStep c s (.vdecl x o (.call f ys)) (.vdecl v o' (.call f' zs)) = .ok s1) : f' = f := by
  obtain ⟨_, _, _, h1, _⟩ := sameStep_let h
  simp only [sameExpr, Bool.and_eq_true, beq_iff_eq] at h1
  exact h1.1.1.symm

/-- What a call by both does, from what is known of all calls in fewer steps. -/
theorem same_call (hP : ProgOk P) (hw : SameWorld P Q) (hc : Changed P Q me gr old new pl) {C : CallsDo} {N}
    (hcalls : CallsOk P Q C N) (hr : RelX P s H H' e e') {x o f ys v o' f' zs s1}
    (h : sameStep (bothFor me gr old new pl) s (.vdecl x o (.call f ys)) (.vdecl v o' (.call f' zs)) = .ok s1) :
    o = o' ∧ ∀ {M r1}, M < N → C M f' H' (zs.map e'.arg) r1 → r1 ≠ .bad ∧ ∃ m, M ≤ many * m + 0 ∧
      (∀ r', r1 = r' → (∀ H1 u, r' ≠ .ok H1 u) → Run P m (.call f H (ys.map e.arg)) r') ∧
      ∀ H1' u, r1 = .ok H1' u → ∃ H1, Run P m (.call f H (ys.map e.arg)) (.ok H1 u) ∧
        ((isPtr u = true → o = true) → RelX P s1 H1 H1' (upd e x u) (upd e' v u)) := by
  have hsig := hc.callees hP
  obtain ⟨_, _, _, h1, h2, _⟩ := sameStep_let h
  simp only [sameExpr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h1
  refine ⟨h2, fun {M r1} hM hrun => ?_⟩
  have none : ∀ {m}, m = 0 ∧ r1 ≠ .bad ∧ (r1 = .confused → Run P 0 (.call f H (ys.map e.arg)) .confused) ∧
      (∀ H1' v', r1 = .ok H1' v' → ∃ H1, Run P 0 (.call f H (ys.map e.arg)) (.ok H1 v') ∧
        ((isPtr v' = true → o = true) → RelX P s1 H1 H1' (upd e x v') (upd e' v v'))) → m = M →
      r1 ≠ .bad ∧ ∃ m, M ≤ many * m + 0 ∧
        (∀ r', r1 = r' → (∀ H1 u, r' ≠ .ok H1 u) → Run P m (.call f H (ys.map e.arg)) r') ∧
        ∀ H1' u, r1 = .ok H1' u → ∃ H1, Run P m (.call f H (ys.map e.arg)) (.ok H1 u) ∧
          ((isPtr u = true → o = true) → RelX P s1 H1 H1' (upd e x u) (upd e' v u)) := by
    intro m ⟨k1, k2, k3, k4⟩ e1
    subst e1; subst k1
    refine ⟨k2, 0, Nat.zero_le _, fun r' e1 h3 => ?_, k4⟩
    subst e1
    cases r1 with
    | bad => exact absurd rfl k2
    | confused => exact k3 rfl
    | more => exact .stop
    | ok H1 u => exact absurd rfl (h3 H1 u)
  obtain ⟨⟨h3, _⟩, (h4 | ⟨h4, h5⟩) | ⟨⟨h4, h5⟩, h6⟩⟩ := h1
  · -- (both heaps are one)
    obtain ⟨_, k1, k2, k3, F1, top, W1, k4, k5, k6⟩ := sameCallAny hr h4 hsig h
    subst k1; subst k2
    rw [k3] at hrun
    obtain ⟨m, h5, h6⟩ := hcalls.is hM k4 k5 hrun
    obtain ⟨h7, h8⟩ := safe hP h6 F1 top W1 k4 k5
    exact ⟨h7, m, h5, fun r' e1 _ => by rw [← e1]; exact h6, fun H1' u e1 => by subst e1; exact ⟨H1', h6, k6 H1' u (h8 H1' u rfl)⟩⟩
  · obtain ⟨g1, g2, g3⟩ := hc.unseeing f (by simpa [bothFor] using h4)
    exact none (blindCall hw hP.world hsig hr (by simpa using h5) g1 g2 g3 h (hcalls.none hM g2 (sameName h) hrun)).2 rfl
  · obtain ⟨g1, g2, g3⟩ := hc.alone f (by simpa [bothFor] using h4)
    exact none (sameCall hw hP.world hsig hr g1 g2 g3 h6 h5 h (hcalls.none hM g2 (sameName h) hrun)).2 rfl

/-- One step of both. -/
theorem same_step (hP : ProgOk P) (hw : SameWorld P Q) (hc : Changed P Q me gr old new pl) {C : CallsDo} (hr : RelX P s H H' e e') {i j is js t u s1 r k N}
    (hcalls : CallsOk P Q C (N + 1))
    (h : sameStep (bothFor me gr old new pl) s i j = .ok s1) (hrun : Code Q C new N H' e' (j :: js) u r)
    (ih : ∀ M H1 e1 H1' e1', M ≤ N → RelX P s1 H1 H1' e1 e1' → Code Q C new M H1' e1' js u r → Old P k M (.code old H1 e1 is t) r) :
    Old P k N (.code old H e (i :: is) t) r := by
  replace ih := fun {M} H1 e1 H1' e1' (hM : M ≤ N) => ih M H1 e1 H1' e1' hM
  have via : ∀ {M H1 e1}, Old P k M (.code old H1 e1 is t) r → (∀ m, Run P m (.code old H1 e1 is t) r → Run P m (.code old H e (i :: is) t) r) →
      Old P k M (.code old H e (i :: is) t) r := fun ⟨m, h1, h2⟩ h3 => ⟨m, h1, h3 m h2⟩
  have hbad : ∀ {i j}, sameInstr (bothFor me gr old new pl) s i j = false → sameStep (bothFor me gr old new pl) s i j = .ok s1 → False := by
    intro i j h1 h2; unfold sameStep at h2; rw [h1] at h2; simp at h2; cases h2
  cases i with
  | jdecl => cases j <;> exact (hbad rfl h).elim
  | inc => cases j <;> exact (hbad rfl h).elim
  | vdecl x o ex =>
    cases j with
    | vdecl v o' ex' =>
      obtain ⟨_, _, _, hs, e1, _⟩ := sameStep_let h
      by_cases hcall : ∃ f zs, ex' = .call f zs
      · obtain ⟨f, zs, e2⟩ := hcall
        subst e2
        obtain ⟨ys, e3⟩ := sameExpr_call hs
        subst e3
        obtain ⟨e4, go⟩ := same_call hP hw hc hcalls hr h
        subst e4
        cases hrun with
        | stop => exact stopped
        | bad hx => cases hx
        | confused hx => cases hx
        | bind hx => cases hx
        | mistyped hx => cases hx
        | callBad h1 => exact absurd rfl (go (Nat.lt_succ_self _) h1).1
        | callConfused h1 =>
          obtain ⟨_, m, h2, h3, _⟩ := go (Nat.lt_succ_self _) h1
          exact ⟨m, old_mono (Nat.le_trans h2 (Nat.le_add_right _ k)) (Nat.le_refl _), .callConfused (h3 _ rfl (by simp))⟩
        | callMore h1 =>
          obtain ⟨_, m, h2, h3, _⟩ := go (Nat.lt_succ_self _) h1
          exact ⟨m, old_mono (Nat.le_trans h2 (Nat.le_add_right _ k)) (Nat.le_refl _), .callMore (h3 _ rfl (by simp))⟩
        | call h1 ho h2 =>
          obtain ⟨_, m, h3, _, h4⟩ := go (Nat.lt_succ_of_le (Nat.le_add_right ..)) h1
          obtain ⟨H1, h5, h6⟩ := h4 _ _ rfl
          obtain ⟨m', h7, h8⟩ := ih _ _ _ _ (Nat.le_add_left ..) (h6 ho) h2
          exact ⟨m + m', old_add h3 h7, .call h5 ho h8⟩
        | callMistyped h1 hv =>
          obtain ⟨_, m, h3, _, h4⟩ := go (Nat.lt_succ_self _) h1
          obtain ⟨H1, h5, _⟩ := h4 _ _ rfl
          exact ⟨m, old_mono (Nat.le_trans h3 (Nat.le_add_right _ k)) (Nat.le_refl _), .callMistyped h5 hv⟩
      · have hcall' : ∀ f ys, ex ≠ .call f ys := fun f ys e2 => by
          subst e2
          cases ex' <;> simp only [sameExpr, Bool.false_eq_true] at hs
          exact hcall ⟨_, _, rfl⟩
        have go := fun {r1} (h1 : Eval Q H' e' ex' r1) => sameLet hw hr (hc.callees hP) h hcall' h1
        subst e1
        cases hrun with
        | stop => exact stopped
        | bad hx => exact absurd rfl (go hx).2.1
        | confused hx => exact ended (.confused ((go hx).2.2.1 rfl))
        | bind hx ho h2 =>
          obtain ⟨H1, h4, h5⟩ := (go hx).2.2.2 _ _ rfl
          exact via (ih _ _ _ _ (Nat.le_refl _) (h5 ho) h2) fun m h6 => .bind h4 ho h6
        | mistyped hx hv =>
          obtain ⟨H1, h4, _⟩ := (go hx).2.2.2 _ _ rfl
          exact ended (.mistyped h4 hv)
        | callBad => exact absurd ⟨_, _, rfl⟩ hcall
        | callConfused => exact absurd ⟨_, _, rfl⟩ hcall
        | callMore => exact absurd ⟨_, _, rfl⟩ hcall
        | call => exact absurd ⟨_, _, rfl⟩ hcall
        | callMistyped => exact absurd ⟨_, _, rfl⟩ hcall
        | apply hx ho h2 =>
          obtain ⟨y, ys, rfl⟩ := sameExpr_ap hs
          obtain ⟨_, k2, k3, F1, top, W1, k4, k5⟩ := sameApply hr h
          subst k2
          rw [k3, show Q.apply = P.apply by rw [hw]] at hx
          exact via (ih _ _ _ _ (Nat.le_refl _) (k5 _ _ (hP.world.apply hx k4) ho) h2) fun m h6 => .apply hx ho h6
        | applyDangling hf hn =>
          obtain ⟨y, ys, rfl⟩ := sameExpr_ap hs
          obtain ⟨_, k2, k3, F1, top, W1, k4, _⟩ := sameApply hr h
          subst k2
          rw [k3] at hf
          obtain ⟨d, hd⟩ := k4.closed (by simp [given]) (argsOk_given _) hf
          rw [hn] at hd; cases hd
        | applyMistyped hx hv =>
          obtain ⟨y, ys, rfl⟩ := sameExpr_ap hs
          obtain ⟨_, k2, k3, _⟩ := sameApply hr h
          subst k2
          rw [k3, show Q.apply = P.apply by rw [hw]] at hx
          exact ended (.applyMistyped hx hv)
    | _ => exact (hbad rfl h).elim
  | set x i y =>
    cases j with
    | set v i' z =>
      obtain ⟨e1, hv, h2⟩ := sameSet hr h
      subst e1
      cases hrun with
      | stop => exact stopped
      | set hx hc' _ hi hrun =>
        rw [hv] at hx
        obtain ⟨d, fs, hH, h1, hH', hl, h2⟩ := h2 _ hx
        rw [hH'] at hc'; cases hc'
        exact via (ih _ _ _ _ (Nat.le_refl _) (h2 (by simpa [hl] using hi)) hrun) fun m h6 => .set hx hH h1 (by simpa [hl] using hi) h6
      | setBad hx hc' =>
        rw [hv] at hx
        obtain ⟨_, _, _, h1, hH', _⟩ := h2 _ hx
        exact (hc' _ hH' h1).elim
      | setConfused h3 =>
        exact ended (.setConfused fun a c hx hc' => by
          obtain ⟨d, fs, hH, _, hH', hl, _⟩ := h2 _ hx
          have := h3 a _ (by rw [hv, hx]) hH'
          rw [hH] at hc'; cases hc'; simp only at this; omega)
    | _ => exact (hbad rfl h).elim
  | setTag x k =>
    cases j with
    | setTag v k' =>
      obtain ⟨e1, hv, h2⟩ := sameTag hr h
      subst e1
      cases hrun with
      | stop => exact stopped
      | setTag hx hc' _ hrun =>
        rw [hv] at hx
        obtain ⟨d, fs, hH, h1, hH', h2⟩ := h2 _ hx
        rw [hH'] at hc'; cases hc'
        exact via (ih _ _ _ _ (Nat.le_refl _) h2 hrun) fun m h6 => .setTag hx hH h1 h6
      | setTagBad hx hc' =>
        rw [hv] at hx
        obtain ⟨_, _, _, h1, hH', _⟩ := h2 _ hx
        exact (hc' _ hH' h1).elim
      | setTagImm hx => rw [hv] at hx; exact ended (.setTagImm hx)
    | _ => exact (hbad rfl h).elim
  | sset x k y =>
    cases j with
    | sset v k' z =>
      obtain ⟨e1, hz, hv, h2⟩ := sameNum hr h
      subst e1
      cases hrun with
      | stop => exact stopped
      | sset hx hc' _ hn hw hrun =>
        rw [hv] at hx
        obtain ⟨d, fs, hH, h1, hH', h2⟩ := h2 _ hx
        rw [hH'] at hc'; cases hc'
        rw [hz] at hn
        exact via (ih _ _ _ _ (Nat.le_refl _) (h2 _) hrun) fun m h6 => .sset hx hH h1 hn hw h6
      | ssetBad hx hc' =>
        rw [hv] at hx
        obtain ⟨_, _, _, h1, hH', _⟩ := h2 _ hx
        exact (hc' _ hH' h1).elim
      | ssetConfused hn => rw [hz] at hn; exact ended (.ssetConfused hn)
      | ssetImm hx => rw [hv] at hx; exact ended (.ssetImm hx)
    | _ => exact (hbad rfl h).elim
  | dec x k =>
    cases j with
    | dec v k' =>
      cases hrun with
      | stop => exact stopped
      | dec hd hrun =>
        obtain ⟨H1, H1', e1, hd', h2⟩ := sameDec hr h hd
        cases e1
        exact via (ih _ _ _ _ (Nat.le_refl _) h2 hrun) fun m h6 => .dec hd' h6
      | decBad hd => obtain ⟨H1, H1', e1, _⟩ := sameDec hr h hd; cases e1
    | _ => exact (hbad rfl h).elim
  | del x =>
    cases j with
    | del v =>
      obtain ⟨hv, h1, h2⟩ := sameDel hr h
      cases hrun with
      | stop => exact stopped
      | delImm hv' hrun => rw [hv] at hv'; exact via (ih _ _ _ _ (Nat.le_refl _) (h1 _ hv') hrun) fun m h6 => .delImm hv' h6
      | del hv' hc' _ hrun =>
        rw [hv] at hv'
        obtain ⟨d, fs, hH, h3, hH', h4⟩ := h2 _ hv'
        exact via (ih _ _ _ _ (Nat.le_refl _) h4 hrun) fun m h6 => .del hv' hH h3 h6
      | delBad hv' hc' =>
        rw [hv] at hv'
        obtain ⟨d, fs, hH, h3, hH', _⟩ := h2 _ hv'
        exact (hc' _ hH' h3).elim
    | _ => exact (hbad rfl h).elim

/-- **Every run of the new code is one of the old**, from a state the check tells of: it does the same and leaves the same, in at least
one step for `many` of the new code's, so that a run without an end is one of the old code's too. -/
theorem has (hP : ProgOk P) (hw : SameWorld P Q) (hc : Changed P Q me gr old new pl) {C : CallsDo} (N) (hcalls : CallsOk P Q C N) :
    ∀ K, K < N → OldHas P Q C me gr old new pl K := by
  have hnew : new.sig = old.sig := hc.parts.1.1
  intro K
  induction K using Nat.strongRecOn with
  | ind K ih =>
    intro hK fuel
    have ih : ∀ M, M < K → OldHas P Q C me gr old new pl M := fun M hM => ih M hM (Nat.lt_trans hM hK)
    -- the check has gone on by a step, the new code may have, too
    have key : ∀ n, (∀ m, m < n → ∀ M, M ≤ K → ∀ s is t js u H H' e e' r, both (bothFor me gr old new pl) m s is t js u = .ok () →
        RelX P s H H' e e' → Code Q C new M H' e' js u r → Old P m M (.code old H e is t) r) →
        ∀ M, M ≤ K → ∀ s is t js u H H' e e' r, both (bothFor me gr old new pl) n s is t js u = .ok () →
        RelX P s H H' e e' → Code Q C new M H' e' js u r → Old P n M (.code old H e is t) r := by
      intro fuel ihf M hM s is t js u H H' e e' r h hr hrun
      cases fuel with
      | zero => simp [both] at h
      | succ n =>
      simp only [both] at h
      split at h
      · -- both jump to a pair of blocks
        rename_i hmet
        have hmo := hc.parts.2.2.2.2
        obtain ⟨j, ys, l, zs, en, b, b', e1, e2, e3, e4, k1, k2, k3, k4, k5, k6⟩ := met_ok hr hmet fun j l en hm => by
          obtain ⟨_, _, _, _, h1, _⟩ := meetsOk_mem hmo hm; exact h1
        subst e1; subst e2; subst e3; subst e4
        obtain ⟨b1, b1', k7, k8, _, k9⟩ := meetsOk_mem hmo k1
        rw [k2] at k7; cases k7
        rw [k3] at k8; cases k8
        cases hrun with
        | stop => exact stopped
        | lost hl => exact absurd k5 (hl b' k3)
        | @jmp M' _ _ _ _ _ _ hb' _ hr1 =>
          have k3 : (blocksB new.body).find? (·.j == l) = some b' := k3
          rw [hb'] at k3; cases k3
          obtain ⟨m, h1, h2⟩ := ih _ (Nat.lt_of_succ_le hM) _ _ _ _ _ _ _ _ _ _ _ k9 k6 hr1
          exact Old.more ⟨m + 1, old_enter h1 (Nat.le_refl _), .jmp k2 k4 h2⟩ (Nat.zero_le _)
      split at h
      · -- the old code alone, up to a jump
        rename_i r0 h0
        split at h0
        · obtain ⟨⟨s1, is1, t1⟩, e1, h⟩ := bind_ok h
          subst e1
          obtain ⟨H1, e1, h1, h2⟩ := oldOnly_ok hr (hc.callees hP) (g := old) rfl h0
          exact (h2 _ _ _ (ihf n (Nat.lt_succ_self n) M hM _ _ _ _ _ _ _ _ _ _ h h1 hrun)).more (Nat.le_succ n)
        · cases h0
      split at h
      · -- the new code alone
        rename_i r0 h0
        obtain ⟨⟨s1, js1, u1⟩, e1, h⟩ := bind_ok h
        subst e1
        rcases newOnly_ok hr rfl h0 hrun with ⟨rfl, rfl⟩ | ⟨M1, H1', e1', h1, h2, h3, h4⟩
        · exact stopped
        · obtain ⟨m, h5, h6⟩ := ihf n (Nat.lt_succ_self n) M1 (Nat.le_trans h1 hM) _ _ _ _ _ _ _ _ _ _ h h3 h4
          exact ⟨m, by omega, h6⟩
      · split at h
        · -- the old code alone
          rename_i r0 h0
          obtain ⟨⟨s1, is1, t1⟩, e1, h⟩ := bind_ok h
          subst e1
          obtain ⟨H1, e1, h1, h2⟩ := oldOnly_ok hr (hc.callees hP) (g := old) rfl h0
          exact (h2 _ _ _ (ihf n (Nat.lt_succ_self n) M hM _ _ _ _ _ _ _ _ _ _ h h1 hrun)).more (Nat.le_succ n)
        · split at h
          · -- back to a copy of the loop
            rename_i l ys zs h0
            obtain ⟨x, e1, e2, e3, e4⟩ := loopCall_ok h0
            subst e1; subst e2; subst e3; subst e4
            exact (loop_ok hP hc (fun M' hM' => ih M' (Nat.lt_of_lt_of_le hM' hM)) hr h hrun).more (Nat.zero_le _)
          split at h
          · -- a number written into the cell that the old code gives up
            rename_i r0 h0
            obtain ⟨⟨s1, is1, js1⟩, e1, h⟩ := bind_ok h
            subst e1
            obtain ⟨x, y, o, l, k, v, x', v', a, d, e1, e2, e3, hv, hx, hd, hc1, hdrop, hgo⟩ := rewritten_ok hr h0
            subst e1; subst e2; subst e3
            cases hrun with
            | stop => exact stopped
            | sset h1 h2 _ h3 hw hrun =>
              rw [hx] at h1; cases h1; rw [hd] at h2; cases h2
              rw [hv] at h3
              obtain ⟨H1, h4, h5⟩ := hgo _ _ h3 hw.1
              obtain ⟨m, h6, h7⟩ := ihf n (Nat.lt_succ_self n) M hM _ _ _ _ _ _ _ _ _ _ h h5 hrun
              exact ⟨m, by omega, .dec hdrop (.bind h4 (fun _ => rfl) h7)⟩
            | ssetBad h1 h2 => rw [hx] at h1; cases h1; exact absurd hc1 (h2 d hd)
            | ssetConfused h1 => rw [hv] at h1; exact ended (.dec hdrop (.confused (.boxedPtr h1)))
            | ssetImm h1 => rw [hx] at h1; cases h1
          split at h
          · -- the new code asks whether a number's cell is shared
            rename_i r0 v h0
            obtain ⟨o, x', e1, n', hx, honly, hcase⟩ := asks_ok (Q := Q) hr h0
            obtain ⟨s1, h1, h⟩ := bind_ok h
            obtain ⟨_, h2, h3⟩ := bind_ok h
            rw [e1] at hrun
            have go : ∀ {s2 N}, both (bothFor me gr old new pl) n s2 is t js.tail u = .ok () → N ≤ K →
                RelX P s2 H H' e (upd e' v (.imm n')) → Code Q C new N H' (upd e' v (.imm n')) js.tail u r →
                Old P (n + 1) N (.code old H e is t) r := fun h4 h5 h6 h7 =>
              (ihf n (Nat.lt_succ_self n) _ h5 _ _ _ _ _ _ _ _ _ _ h4 h6 h7).more (Nat.le_succ n)
            cases hrun with
            | stop => exact stopped
            | bad h4 => cases honly _ h4
            | confused h4 => cases honly _ h4
            | bind h4 _ h5 =>
              cases honly _ h4
              rcases hcase with ⟨e2, h6⟩ | ⟨e2, h6⟩
              · subst e2; exact go h2 hM (h6 s1 h1) h5
              · subst e2; exact go h3 hM h6 h5
            | mistyped h4 h5 => cases honly _ h4; cases h5
          split at h
          · -- the release of a number's cell comes a little later
            rename_i is1 t1 h0
            split at h0
            · cases h0
            exact (later_ok hr (hc.callees hP) (fun f hf => ⟨(hc.unseeing f hf).1, (hc.unseeing f hf).2.2⟩) h0 _ _ _
              (ihf n (Nat.lt_succ_self n) M hM _ _ _ _ _ _ _ _ _ _ h hr hrun)).more (Nat.le_succ n)
          split at h
          · -- the new code stores what is there already
            rename_i js1 h0
            split at h0
            · cases h0
            obtain ⟨v, i, z, e1, a, c, hv, hc, h1, hi, h2⟩ := stored_ok hr h0
            subst e1
            cases hrun with
            | stop => exact stopped
            | set hv' hc' _ _ hrun =>
              rw [hv] at hv'; cases hv'; rw [hc] at hc'; cases hc'
              exact (ihf n (Nat.lt_succ_self n) M hM _ _ _ _ _ _ _ _ _ _ h h2 hrun).more (Nat.le_succ n)
            | setBad hv' hc' => rw [hv] at hv'; cases hv'; exact absurd h1 (hc' c hc)
            | setConfused h3 => have := h3 a c hv hc; omega
          split at h
          · -- the old code makes a cell that nobody needs
            rename_i s1 is1 h0
            split at h0
            · cases h0
            obtain ⟨e1, h1, h2⟩ := unneeded_ok (t := t) (g := old) hr (hc.callees hP)
              (fun f hf => ⟨(hc.unseeing f hf).1, (hc.unseeing f hf).2.2⟩) h0
            exact (h2 _ _ _ (ihf n (Nat.lt_succ_self n) M hM _ _ _ _ _ _ _ _ _ _ h h1 hrun)).more (Nat.le_succ n)
          · split at h
            · -- a step of both
              obtain ⟨s1, h1, h⟩ := bind_ok h
              exact (same_step hP hw hc hr (hcalls.mono (by omega)) h1 hrun fun M1 H1 e1 H1' e1' hM1 h2 h3 =>
                ihf n (Nat.lt_succ_self n) M1 (Nat.le_trans hM1 hM) _ _ _ _ _ _ _ _ _ _ h h2 h3).more (Nat.le_succ n)
            · -- ends
              split at h
              · rename_i a a'
                split at h
                · rename_i h1
                  obtain ⟨h1, h2, h3⟩ := h1
                  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
                  obtain ⟨e1, _⟩ := noDue_ok hr h2
                  subst e1
                  have hw := hr.waits; rw [h3] at hw
                  have hw := hw.nil
                  subst hw
                  have ha := argIs_ok hr.sat hr.names h1
                  cases hrun with
                  | stop => exact stopped
                  | ret h4 => rw [ha, hnew] at h4; rw [ha]; exact ended (.ret h4)
                  | retConfused h4 h5 => rw [ha] at h4; rw [hnew] at h5; exact ended (.retConfused h4 h5)
                · cases h
              · rename_i x as v as' _ _ _ _ _ _
                split at h
                · rename_i h1
                  obtain ⟨h1, h2⟩ := h1
                  obtain ⟨w, h3, h⟩ := bind_ok h
                  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
                  have hx := isIt_ok hr.sat hr.names h1
                  have hw := var_ok hr.sat h3
                  have ht : ∀ {k}, tagOf H' (e' v) = some k → tagOf Hv (e x) = some k ∧ tagOf H (e x) = some k := fun {k} h4 => by
                    rw [hx, tagOf_waits hr.waits] at h4
                    exact ⟨h4, by rw [hr.due, tagOf_raise]; exact h4⟩
                  cases hrun with
                  | stop => exact stopped
                  | caseBad h4 h5 =>
                    rw [hx] at h4
                    refine ended (.caseBad h4 ?_)
                    rw [hr.due]; exact raise_none.2 (hr.waits.dead.2 h5)
                  | caseCtor h4 h5 hrun =>
                    obtain ⟨h6, h7⟩ := ht h4
                    obtain ⟨b, h8, m, o, hm, h9, h10⟩ := (bothA_ok _ h h2).2.1 _ _ _ h5
                    obtain ⟨q, F1, e1, s1, _⟩ := enter_ctor hr.sat hw h9 h6
                    obtain ⟨s2, h11, h12⟩ := h10 q e1
                    subst e1
                    obtain ⟨m', h13, h14⟩ := ihf m (Nat.lt_succ_of_lt hm) M hM _ _ _ _ _ _ _ _ _ _ h12 (enter_both hr s1 (enter_len h9) h11) hrun
                    exact ⟨m', by omega, .caseCtor h7 h8 h14⟩
                  | @caseDefault _ _ _ _ _ t' _ _ _ h4 h5 hrun =>
                    obtain ⟨h6, h7⟩ := ht h4
                    obtain ⟨b, h8, m, o, hm, h9, h10⟩ := (bothA_ok _ h h2).2.2 _ h5
                    have hn : t'.1 ∉ named as := fun hn => by
                      obtain ⟨k, r, b, h3⟩ := pick_named hn; rw [h8] at h3; cases h3
                    obtain ⟨q, F1, e1, s1, _⟩ := enter_default hr.sat hw h9 h6 hn
                    obtain ⟨s2, h11, h12⟩ := h10 q e1
                    subst e1
                    obtain ⟨m', h13, h14⟩ := ihf m (Nat.lt_succ_of_lt hm) M hM _ _ _ _ _ _ _ _ _ _ h12 (enter_both hr s1 (enter_len h9) h11) hrun
                    exact ⟨m', by omega, .caseDefault h7 h8 h14⟩
                  | caseNone h4 h5 => exact ended (.caseNone (ht h4).2 ((bothA_ok _ h h2).1 h5))
                  | caseKind h4 h5 h6 =>
                    obtain ⟨b, h8, _⟩ := (bothA_ok _ h h2).2.1 _ _ _ h5
                    exact ended (.caseKind (ht h4).2 h8 h6)
                · cases h
              · cases hrun with
                | stop => exact stopped
                | unreachable => exact ended .unreachable
              · cases h
            · cases h
    intro s is t js u H H' e e' r h hr hrun
    have all : ∀ n M, M ≤ K → ∀ s is t js u H H' e e' r, both (bothFor me gr old new pl) n s is t js u = .ok () →
        RelX P s H H' e e' → Code Q C new M H' e' js u r → Old P n M (.code old H e is t) r := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ihn => exact key n ihn
    exact all fuel K (Nat.le_refl _) _ _ _ _ _ _ _ _ _ _ h hr hrun

end
end Own
