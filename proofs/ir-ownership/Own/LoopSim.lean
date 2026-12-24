import Own.LoopOk

/-! # Every run of the new code is one of the old -/

namespace Own

section
variable {P Q : Prog} {H H' : Heap} {e e' : Env} {s : Two}
variable {me : String} {cs : List String} {old new : Fn} {loops : List (Nat × Two)}

theorem stopped {g : Fn} {is t} : Old P 0 (.code g H e is t) .more := ⟨0, Nat.le_refl _, .stop⟩

/-- A step the new code takes alone. -/
theorem newOnly_ok (hr : RelX P s H H' e e') {is js s1 js1 u r N} {t : Term} (h : newOnly s is js = some (.ok (s1, js1)))
    (hrun : Run Q N (.code new H' e' js u) r) (ih : ∀ H1' e1', RelX P s1 H H1' e e1' → Run Q N (.code new H1' e1' js1 u) r → Old P N (.code old H e is t) r) :
    Old P N (.code old H e is t) r := by
  cases js with
  | nil => simp [newOnly] at h
  | cons j js =>
    cases j with
    | jdecl l ps b =>
      simp only [newOnly] at h; cases h
      cases hrun with
      | stop => exact stopped
      | jdecl hrun => exact ih _ _ hr hrun
    | inc v k =>
      obtain ⟨e1, h1, h2⟩ := newInc hr h
      subst e1
      cases hrun with
      | stop => exact stopped
      | incImm hv hrun => exact ih _ _ (h1 _ hv) hrun
      | incPers hv hc h0 hrun =>
        obtain ⟨c, hc', h3, _⟩ := h2 _ hv
        rw [hc] at hc'; cases hc'; exact ih _ _ (h3 h0) hrun
      | inc hv hc h0 hrun =>
        obtain ⟨c, hc', _, h3⟩ := h2 _ hv
        rw [hc] at hc'; cases hc'; exact ih _ _ (h3 h0) hrun
      | incBad hv hc =>
        obtain ⟨c, hc', _⟩ := h2 _ hv
        rw [hc] at hc'; cases hc'
    | set v i z =>
      obtain ⟨e1, a, c, hv, hc, h1, hi, h2⟩ := newSet hr h
      subst e1
      cases hrun with
      | stop => exact stopped
      | set hv' hc' _ _ hrun => rw [hv] at hv'; cases hv'; rw [hc] at hc'; cases hc'; exact ih _ _ h2 hrun
      | setBad hv' hc' => rw [hv] at hv'; cases hv'; exact absurd h1 (hc' c hc)
      | setConfused h3 => have := h3 a c hv hc; omega
    | vdecl v o ex =>
      obtain ⟨k, e1⟩ := newLet h
      subst e1
      obtain ⟨e1, h1⟩ := newNum hr h
      subst e1
      cases hrun with
      | stop => exact stopped
      | bad hx => cases hx
      | confused hx => cases hx
      | bind hx _ hrun => cases hx; exact ih _ _ h1 hrun
      | mistyped hx hv => cases hx; simp [isPtr] at hv
    | setTag => simp [newOnly] at h
    | sset => simp [newOnly] at h
    | dec => simp [newOnly] at h
    | del => simp [newOnly] at h

theorem sameExpr_call {c : Both} {ex f zs} (h : sameExpr c s ex (.call f zs) = true) : ∃ ys, ex = .call f ys := by
  cases ex <;> simp only [sameExpr, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  obtain ⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩ := h; subst h1; exact ⟨_, rfl⟩

/-- One step of both. -/
theorem same_step (hc : Changed P Q me cs old new loops) (hr : RelX P s H H' e e') {i j is js t u s1 r N}
    (h : sameStep (bothFor me cs old new loops) s i j = .ok s1) (hrun : Run Q N (.code new H' e' (j :: js) u) r)
    (ih : ∀ H1 e1 H1' e1', RelX P s1 H1 H1' e1 e1' → Run Q N (.code new H1' e1' js u) r → Old P N (.code old H1 e1 is t) r) :
    Old P N (.code old H e (i :: is) t) r := by
  have via : ∀ {H1 e1}, Old P N (.code old H1 e1 is t) r → (∀ m, Run P m (.code old H1 e1 is t) r → Run P m (.code old H e (i :: is) t) r) →
      Old P N (.code old H e (i :: is) t) r := fun ⟨m, h1, h2⟩ h3 => ⟨m, h1, h3 m h2⟩
  have hbad : ∀ {i j}, sameInstr (bothFor me cs old new loops) s i j = false → sameStep (bothFor me cs old new loops) s i j = .ok s1 → False := by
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
        have go := fun {M r1} (h1 : Run Q M (.call f H' (zs.map e'.arg)) r1) =>
          sameCall hc.world hc.«local» hc.world_ok (c := bothFor me cs old new loops) hc.outside (fun f σ hf => hc.callees f σ (findSig_mem hf)) hc.outsideHeld hr h h1
        subst e1
        cases hrun with
        | stop => exact stopped
        | bad hx => cases hx
        | confused hx => cases hx
        | bind hx => cases hx
        | mistyped hx => cases hx
        | callBad h1 => exact absurd rfl (go h1).2.2.1
        | callConfused h1 =>
          obtain ⟨_, e2, _, h2, _⟩ := go h1
          subst e2; exact ⟨0, Nat.le_refl _, .callConfused (h2 rfl)⟩
        | callMore h1 =>
          obtain ⟨_, e2, _⟩ := go h1
          subst e2; exact stopped
        | call h1 ho h2 =>
          obtain ⟨_, e2, _, _, h3⟩ := go h1
          subst e2
          obtain ⟨H1, h4, h5⟩ := h3 _ _ rfl
          rw [Nat.zero_add] at ih via ⊢
          exact via (ih _ _ _ _ (h5 ho) h2) fun m h6 => by
            have := Run.call (is := is) h4 ho h6; rw [Nat.zero_add] at this; exact this
        | callMistyped h1 hv =>
          obtain ⟨_, e2, _, _, h3⟩ := go h1
          subst e2
          obtain ⟨H1, h4, _⟩ := h3 _ _ rfl
          exact ⟨0, Nat.le_refl _, .callMistyped h4 hv⟩
      · have hcall' : ∀ f ys, ex ≠ .call f ys := fun f ys e2 => by
          subst e2
          cases ex' <;> simp only [sameExpr, Bool.false_eq_true] at hs
          exact hcall ⟨_, _, rfl⟩
        have go := fun {r1} (h1 : Eval Q H' e' ex' r1) => sameLet hc.world hr (fun f σ hf => hc.callees f σ (findSig_mem hf)) h hcall' h1
        subst e1
        cases hrun with
        | stop => exact stopped
        | bad hx => exact absurd rfl (go hx).2.1
        | confused hx => exact ⟨0, Nat.le_refl _, .confused ((go hx).2.2.1 rfl)⟩
        | bind hx ho h2 =>
          obtain ⟨H1, h4, h5⟩ := (go hx).2.2.2 _ _ rfl
          exact via (ih _ _ _ _ (h5 ho) h2) fun m h6 => .bind h4 ho h6
        | mistyped hx hv =>
          obtain ⟨H1, h4, _⟩ := (go hx).2.2.2 _ _ rfl
          exact ⟨0, Nat.le_refl _, .mistyped h4 hv⟩
        | callBad => exact absurd ⟨_, _, rfl⟩ hcall
        | callConfused => exact absurd ⟨_, _, rfl⟩ hcall
        | callMore => exact absurd ⟨_, _, rfl⟩ hcall
        | call => exact absurd ⟨_, _, rfl⟩ hcall
        | callMistyped => exact absurd ⟨_, _, rfl⟩ hcall
        | apply => cases ex <;> simp [sameExpr] at hs
        | applyDangling => cases ex <;> simp [sameExpr] at hs
        | applyMistyped => cases ex <;> simp [sameExpr] at hs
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
        exact via (ih _ _ _ _ (h2 (by simpa [hl] using hi)) hrun) fun m h6 => .set hx hH h1 (by simpa [hl] using hi) h6
      | setBad hx hc' =>
        rw [hv] at hx
        obtain ⟨_, _, _, h1, hH', _⟩ := h2 _ hx
        exact (hc' _ hH' h1).elim
      | setConfused h3 =>
        exact ⟨0, Nat.le_refl _, .setConfused fun a c hx hc' => by
          obtain ⟨d, fs, hH, _, hH', hl, _⟩ := h2 _ hx
          have := h3 a _ (by rw [hv, hx]) hH'
          rw [hH] at hc'; cases hc'; simp only at this; omega⟩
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
        exact via (ih _ _ _ _ h2 hrun) fun m h6 => .setTag hx hH h1 h6
      | setTagBad hx hc' =>
        rw [hv] at hx
        obtain ⟨_, _, _, h1, hH', _⟩ := h2 _ hx
        exact (hc' _ hH' h1).elim
      | setTagImm hx => rw [hv] at hx; exact ⟨0, Nat.le_refl _, .setTagImm hx⟩
    | _ => exact (hbad rfl h).elim
  | sset x k y =>
    cases j with
    | sset v k' z =>
      obtain ⟨e1, hz, hv, h2⟩ := sameNum hr h
      subst e1
      cases hrun with
      | stop => exact stopped
      | sset hx hc' _ hn hrun =>
        rw [hv] at hx
        obtain ⟨d, fs, hH, h1, hH', h2⟩ := h2 _ hx
        rw [hH'] at hc'; cases hc'
        rw [hz] at hn
        exact via (ih _ _ _ _ (h2 _ hn) hrun) fun m h6 => .sset hx hH h1 hn h6
      | ssetBad hx hc' =>
        rw [hv] at hx
        obtain ⟨_, _, _, h1, hH', _⟩ := h2 _ hx
        exact (hc' _ hH' h1).elim
      | ssetConfused hn => rw [hz] at hn; exact ⟨0, Nat.le_refl _, .ssetConfused hn⟩
      | ssetImm hx => rw [hv] at hx; exact ⟨0, Nat.le_refl _, .ssetImm hx⟩
    | _ => exact (hbad rfl h).elim
  | dec x k =>
    cases j with
    | dec v k' =>
      cases hrun with
      | stop => exact stopped
      | dec hd hrun =>
        obtain ⟨H1, H1', e1, hd', h2⟩ := sameDec hr h hd
        cases e1
        exact via (ih _ _ _ _ h2 hrun) fun m h6 => .dec hd' h6
      | decBad hd => obtain ⟨H1, H1', e1, _⟩ := sameDec hr h hd; cases e1
    | _ => exact (hbad rfl h).elim
  | del x =>
    cases j with
    | del v =>
      obtain ⟨hv, h1, h2⟩ := sameDel hr h
      cases hrun with
      | stop => exact stopped
      | delImm hv' hrun => rw [hv] at hv'; exact via (ih _ _ _ _ (h1 _ hv') hrun) fun m h6 => .delImm hv' h6
      | del hv' hc' _ hrun =>
        rw [hv] at hv'
        obtain ⟨d, fs, hH, h3, hH', h4⟩ := h2 _ hv'
        exact via (ih _ _ _ _ h4 hrun) fun m h6 => .del hv' hH h3 h6
      | delBad hv' hc' =>
        rw [hv] at hv'
        obtain ⟨d, fs, hH, h3, hH', _⟩ := h2 _ hv'
        exact (hc' _ hH' h3).elim
    | _ => exact (hbad rfl h).elim

/-- **Every run of the new code is one of the old**, from a state the check tells of: it does the same and leaves the
same, and enters at least as many functions and join points, so that a run without an end is one of the old code's too. -/
theorem has (hc : Changed P Q me cs old new loops) (N) : OldHas P Q me cs old new loops N := by
  have hnew : new.sig = old.sig := by
    have hck := hc.checked
    simp only [sameLoops] at hck
    split at hck
    · cases hck
    · rename_i h1; exact (Classical.not_not.1 h1).1
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ihf =>
      intro s is t js u H H' e e' r h hr hrun
      cases fuel with
      | zero => simp [both] at h
      | succ n =>
      simp only [both] at h
      split at h
      · -- the new code alone
        rename_i r0 h0
        obtain ⟨⟨s1, js1⟩, e1, h⟩ := bind_ok h
        subst e1
        exact newOnly_ok hr h0 hrun fun H1' e1' h1 h2 => ihf n (Nat.lt_succ_self n) _ _ _ _ _ _ _ _ _ _ h h1 h2
      · split at h
        · -- the old code alone
          rename_i r0 h0
          obtain ⟨⟨s1, is1, t1⟩, e1, h⟩ := bind_ok h
          subst e1
          obtain ⟨H1, e1, h1, h2⟩ := oldOnly_ok hr (fun f σ hf => hc.callees f σ (findSig_mem hf)) (g := old) rfl h0
          exact h2 _ _ (ihf n (Nat.lt_succ_self n) _ _ _ _ _ _ _ _ _ _ h h1 hrun)
        · split at h
          · -- the old code calls itself last
            rename_i ys h0
            obtain ⟨x, o, x', e1, e2, e3⟩ := selfCall_ok h0
            obtain ⟨e3, e4⟩ := e3 rfl
            subst e1; subst e2; subst e3; subst e4
            exact last_ok hc ih hr h hrun
          · cases h
          · split at h
            · -- a step of both
              obtain ⟨s1, h1, h⟩ := bind_ok h
              exact same_step hc hr h1 hrun fun H1 e1 H1' e1' h2 h3 => ihf n (Nat.lt_succ_self n) _ _ _ _ _ _ _ _ _ _ h h2 h3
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
                  | ret h4 => rw [ha, hnew] at h4; rw [ha]; exact ⟨0, Nat.le_refl _, .ret h4⟩
                  | retConfused h4 h5 => rw [ha] at h4; rw [hnew] at h5; exact ⟨0, Nat.le_refl _, .retConfused h4 h5⟩
                · cases h
              · rename_i x as v as' _ _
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
                    refine ⟨0, Nat.le_refl _, .caseBad h4 ?_⟩
                    rw [hr.due]; exact raise_none.2 (hr.waits.dead.2 h5)
                  | caseCtor h4 h5 hrun =>
                    obtain ⟨h6, h7⟩ := ht h4
                    obtain ⟨b, h8, m, o, hm, h9, h10⟩ := (bothA_ok _ h h2).2.1 _ _ _ h5
                    obtain ⟨q, F1, e1, s1, _⟩ := enter_ctor hr.sat hw h9 h6
                    obtain ⟨s2, h11, h12⟩ := h10 q e1
                    subst e1
                    obtain ⟨m', h13, h14⟩ := ihf m (Nat.lt_succ_of_lt hm) _ _ _ _ _ _ _ _ _ _ h12 (enter_both hr s1 (enter_len h9) h11) hrun
                    exact ⟨m', h13, .caseCtor h7 h8 h14⟩
                  | @caseDefault _ _ _ _ _ _ t' _ _ _ h4 h5 hrun =>
                    obtain ⟨h6, h7⟩ := ht h4
                    obtain ⟨b, h8, m, o, hm, h9, h10⟩ := (bothA_ok _ h h2).2.2 _ h5
                    have hn : t'.1 ∉ named as := fun hn => by
                      obtain ⟨k, r, b, h3⟩ := pick_named hn; rw [h8] at h3; cases h3
                    obtain ⟨q, F1, e1, s1, _⟩ := enter_default hr.sat hw h9 h6 hn
                    obtain ⟨s2, h11, h12⟩ := h10 q e1
                    subst e1
                    obtain ⟨m', h13, h14⟩ := ihf m (Nat.lt_succ_of_lt hm) _ _ _ _ _ _ _ _ _ _ h12 (enter_both hr s1 (enter_len h9) h11) hrun
                    exact ⟨m', h13, .caseDefault h7 h8 h14⟩
                  | caseNone h4 h5 => exact ⟨0, Nat.le_refl _, .caseNone (ht h4).2 ((bothA_ok _ h h2).1 h5)⟩
                  | caseKind h4 h5 h6 =>
                    obtain ⟨b, h8, _⟩ := (bothA_ok _ h h2).2.1 _ _ _ h5
                    exact ⟨0, Nat.le_refl _, .caseKind (ht h4).2 h8 h6⟩
                · cases h
              · cases hrun with
                | stop => exact stopped
                | unreachable => exact ⟨0, Nat.le_refl _, .unreachable⟩
              · cases h
            · cases h

end
end Own
