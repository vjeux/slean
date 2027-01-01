import KernelDecide.MakerSteps
/-! # Each of the maker's steps goes to an equal term -/
namespace Rules
variable {O : Type} {E : World O} {T : Theory E}

/-- The body is under as many `fun`s where other terms are put in for the variables outside. -/
theorem Under.inst {n : Nat} {e b : Tm} (h : Under n e b) (ρ : Nat → Tm) : ∀ d, Under n (e.inst ρ d) (b.inst ρ (d + n)) := by
  induction h with
  | none => intro d; exact .none
  | data _ ih => intro d; exact .data (ih d)
  | lam _ ih => intro d; have := ih (d + 1); rw [Nat.add_right_comm] at this; exact .lam this

theorem Under.zero {e b : Tm} (h : Under 0 e b) (cl : e.Closed) (k : T.ok e) : T.Same e b := by
  generalize hn : 0 = n at h
  induction h with
  | none => exact .refl _
  | data _ ih =>
    have q : T.Same _ _ := .step k .data cl cl
    exact .trans q (ih cl (q.good k) hn)
  | lam => cases hn

/-- A definition that's a field of its last argument, with all its arguments. (Its binders' types are nobody's.) -/
theorem projection_apps {t i : Nat} : ∀ {k : Nat} {v : Tm}, Under k v (.proj t i (.bvar 0)) → ∀ {as : List Tm} {x : Tm}, as.length = k → 0 < k → as[k - 1]? = some x →
    v.Closed → (∀ a ∈ as, a.Closed) → T.ok (v.apps as) → T.Same (v.apps as) (.proj t i x) := by
  intro k
  induction k with
  | zero => intro v _ as x _ h; exact absurd h (Nat.lt_irrefl _)
  | succ k ih =>
    intro v h
    generalize hn : k + 1 = n at h
    generalize hb : Tm.proj t i (.bvar 0) = b at h
    induction h with
    | none => cases hn
    | data _ ih' =>
      intro as x l p e cv hs k'
      have q := Theory.Same.head k' (.step (Theory.ok_apps k').1 .data cv cv)
      exact .trans q (ih' hn hb l p e cv hs (q.good k'))
    | @lam n t' e b h _ =>
      intro as x l p g cv hs k'
      cases hn; subst hb
      cases as with
      | nil => cases l
      | cons a as =>
        have ha := hs a (List.mem_cons_self ..)
        have cb : (e.inst (Tm.cons a .bvar) 0).Closed := Tm.inst1_closed ha cv.2
        have q := Theory.Same.head (as := as) k' (.step (Theory.ok_apps (f := .app _ a) (as := as) k').1 (.beta ha) ⟨cv, ha⟩ cb)
        have k2 := q.good k'
        refine .trans q ?_
        have h' := h.inst (Tm.cons a .bvar) 0
        cases k with
        | zero =>
          cases as with
          | cons => simp at l
          | nil =>
            simp at g; subst g
            have := h'.zero (T := T) cb k2
            simpa [Tm.inst, Tm.cons, Tm.apps] using this
        | succ k =>
          have : ((Tm.proj t i (.bvar 0)).inst (Tm.cons a .bvar) (0 + (k + 1))) = .proj t i (.bvar 0) := by simp [Tm.inst]
          rw [this] at h'
          exact ih h' (by simpa using l) (Nat.succ_pos _) (by simpa using g) cb (fun b m => hs b (List.mem_cons_of_mem _ m)) k2

theorem args_in {n : Nat} : ∀ {ctx : List Frame}, (∀ f ∈ ctx, f.in_ n) → ∀ s ∈ (argsOf ctx).1, s < n
  | [], _, s, m => by simp [argsOf] at m
  | .proj .. :: _, _, s, m => by simp [argsOf] at m
  | .arg a :: ctx, h, s, m => by
    simp only [argsOf, List.mem_cons] at m
    rcases m with rfl | m
    · exact h _ (List.mem_cons_self ..)
    · exact args_in (fun f m => h f (List.mem_cons_of_mem _ m)) s m

theorem drop_in {n : Nat} {ctx : List Frame} (h : ∀ f ∈ ctx, f.in_ n) (k : Nat) : ∀ f ∈ ctx.drop k, f.in_ n := fun f m => h f (List.mem_of_mem_drop m)

theorem frames_in {n : Nat} {ctx : List Frame} {ss : List Nat} (h : ∀ s ∈ ss, s < n) (h' : ∀ f ∈ ctx, f.in_ n) : ∀ f ∈ ss.map Frame.arg ++ ctx, f.in_ n := by
  intro f m
  rcases List.mem_append.1 m with m | m
  · obtain ⟨s, ms, rfl⟩ := List.mem_map.1 m; exact h s ms
  · exact h' f m

/-- A recursor on a constructor is closed, and so is what comes of it. -/
theorem rule_closed {c ls d ls' : Nat} {as ps fs : List Tm} (ha : ∀ a ∈ as, a.Closed) (hp : ∀ a ∈ ps, a.Closed) (hf : ∀ a ∈ fs, a.Closed) :
    (Tm.app ((Tm.const c ls).apps as) ((Tm.const d ls').apps (ps ++ fs))).Closed :=
  ⟨Tm.apps_closed (f := .const c ls) trivial ha, Tm.apps_closed (f := .const d ls') trivial fun a m => by rcases List.mem_append.1 m with m | m; exact hp a m; exact hf a m⟩

theorem side_closed {side : Tm} (cl : side.Closed) {as fs : List Tm} {n : Nat} (ha : ∀ a ∈ as, a.Closed) (hf : ∀ a ∈ fs, a.Closed) : (side.apps (as.take n ++ fs)).Closed :=
  Tm.apps_closed cl fun a m => by rcases List.mem_append.1 m with m | m; exact ha a (List.mem_of_mem_take m); exact hf a m

theorem step_right {named : List Nat} {at_ at' : Look_} {ctx ctx' : List Frame} {S S' : Slots} (h : MStep E named at_ ctx S at' ctx' S') {D : Den} {σ : List CTm}
    (ok : Ok T D named σ S) (th : There S.length at_ ctx) (good : T.ok (D.all named at_ ctx)) :
    ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ There S'.length at' ctx' ∧ T.Same (D.all named at_ ctx) (D'.all named at' ctx') := by
  have same : Alike S.length D D := fun _ _ => rfl
  cases h with
  | data => exact ⟨D, same, ok, Nat.le_refl _, ⟨th.1, th.2⟩, frames_same D good (.step (frames_ok D good) .data (D.look_closed named (.term _ _)) (D.look_closed named (.term _ _)))⟩
  | @app f a env _ _ s _ h =>
    obtain ⟨D', al, ok', l, hs, t⟩ := h.right ok th.1 (T.arg (frames_ok D good))
    have th' := th.more l
    refine ⟨D', al, ok', l, ⟨th'.1, fun g m => ?_⟩, ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact hs
      · exact th'.2 g m
    · have : D.all named (.term (.app f a) env) ctx = D'.all named (.term f env) (.arg s :: ctx) := by
        rw [all_alike al ok.first th]
        simp only [Den.all, Den.look, Tm.inst, List.foldl_cons, Den.frame, t, env_alike al ok.first th.1]
      rw [this]; exact .refl _
  | @beta t b env s _ =>
    refine ⟨D, same, ok, Nat.le_refl _, ⟨fun i m => ?_, fun f m => th.2 f (List.mem_cons_of_mem _ m)⟩, ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact th.2 _ (List.mem_cons_self ..)
      · exact th.1 i m
    · have good : T.ok (List.foldl D.frame (.app (D.look named (.term (.lam t b) env)) (D s).1) _) := good
      refine frames_same D good (.trans (.step (frames_ok D good) (.beta (D s).2) ⟨D.look_closed named (.term (.lam t b) env), (D s).2⟩ (Tm.inst1_closed (D s).2 (Tm.below_inst (D.env_closed named env)))) ?_)
      rw [Tm.inst_inst (D.env_closed named env)]
      simp only [Den.look, D.env_cons]
      exact .refl _
  | @zeta t v b env _ _ s _ h =>
    obtain ⟨D', al, ok', l, hs, tv⟩ := h.right ok th.1 (T.value (frames_ok D good))
    have th' := th.more l
    refine ⟨D', al, ok', l, ⟨fun i m => ?_, th'.2⟩, ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact hs
      · exact th'.1 i m
    · rw [all_alike al ok.first th] at good ⊢
      have cv : (v.inst (D'.env named env) 0).Closed := Tm.below_inst (D'.env_closed named env)
      refine frames_same D' good (.trans (.step (frames_ok D' good) (.zeta cv) (D'.look_closed named (.term (.letE t v b) env)) (Tm.inst1_closed cv (Tm.below_inst (D'.env_closed named env)))) ?_)
      rw [Tm.inst_inst (D'.env_closed named env)]
      simp only [Den.look, D'.env_cons, tv, env_alike al ok.first th.1]
      exact .refl _
  | @var i env _ _ s h =>
    refine ⟨D, same, ok, Nat.le_refl _, ⟨slotOf_lt h ok.first th.1, th.2⟩, ?_⟩
    have : D.look named (.term (.bvar i) env) = (D s).1 := by simp [Den.look, Tm.inst, Den.env, h]
    simp only [Den.all, this]
    exact .refl _
  | proj =>
    refine ⟨D, same, ok, Nat.le_refl _, ⟨th.1, fun f m => ?_⟩, .refl _⟩
    rcases List.mem_cons.1 m with rfl | m
    · trivial
    · exact th.2 f m
  | @field s t i ctx _ c its _ x np nf h ctor nq get =>
    obtain ⟨D', al, ok', l, hi, u, ⟨ls, ps, s', np', nf', ct, lp, rfl, cp, _⟩, eq⟩ := h.right ok
    rw [ctor] at ct; cases ct
    have th' := th.more l
    refine ⟨D', al, ok', l, ⟨hi x (List.mem_of_getElem? get), fun f m => th'.2 f (List.mem_cons_of_mem _ m)⟩, ?_⟩
    rw [all_alike al ok.first th] at good ⊢
    have good : T.ok (List.foldl D'.frame (.proj t i (D' s).1) _) := good
    have ca : ((Tm.const c ls).apps (ps ++ its.map fun i => (D' i).1)).Closed := Tm.apps_closed (f := .const c ls) trivial fun a m => by
      rcases List.mem_append.1 m with m | m
      · exact cp a m
      · exact slots_closed D' its a m
    have q := Theory.Same.proj (frames_ok D' good) eq
    refine frames_same D' good (.trans q (.step (q.good (frames_ok D' good)) (.field ctor nq ?_) ca (D' x).2))
    rw [List.getElem?_append_right (by omega), show np + i - ps.length = i by omega, List.getElem?_map, get]
    rfl
  | @projection c ls v k t i env _ _ last value cl u l more =>
    have hl : k ≤ (argsOf ctx).1.length := by
      have := (List.getElem?_eq_some_iff.1 l).1; omega
    refine ⟨D, same, ok, Nat.le_refl _, ⟨args_in th.2 last (List.mem_of_getElem? l), fun f m => ?_⟩, ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · trivial
      · exact drop_in th.2 k f m
    · rw [all_args D named _ hl] at good ⊢
      have k0 := frames_ok D good
      have q := Theory.Same.head k0 (.step (Theory.ok_apps k0).1 (.delta value) trivial cl)
      refine frames_same D good (.trans q (projection_apps u (by simp; omega) more ?_ cl (slots_closed D _) (q.good k0)))
      rw [List.getElem?_map, List.getElem?_take, ite_eq_left (by omega), l]; rfl
  | @delta c ls v env _ _ value cl =>
    refine ⟨D, same, ok, Nat.le_refl _, ⟨fun i m => by simp at m, th.2⟩, frames_same D good ?_⟩
    rw [look_of_closed D named [] cl]
    exact .step (frames_ok D good) (.delta value) trivial cl
  | look h =>
    obtain ⟨D', al, ok', l, _⟩ := h.right ok
    exact ⟨D', al, ok', l, th.more l, by rw [all_alike al ok.first th]; exact .refl _⟩
  | @taken s t i _ _ x y h f =>
    obtain ⟨a, b, ha, hb, e⟩ := ok.facts _ f
    obtain ⟨a', ha', e'⟩ := ok.knows s _ h
    rw [ha] at ha'; cases ha'
    have al := alike_new D S.length b
    have gb : T.ok b.1 := by
      have k : T.ok (.proj t i (D s).1) := frames_ok D (t := .proj t i (D s).1) good
      exact e.symm.good ((Theory.Same.proj k e'.symm).good k)
    have lp : S.length ≤ (S.push (.var y)).length := by rw [length_push]; exact Nat.le_succ _
    have th' := th.more lp
    refine ⟨D.new S.length b, al, ok.push gb (fun _ h => h.elim) ⟨b, hb, by simp [Den.new]; exact .refl _⟩ (by show σ[y]? = _; rw [hb]; simp [Den.new]), lp,
      ⟨by show S.length < _; rw [length_push]; exact Nat.lt_succ_self _, fun g m => th'.2 g (List.mem_cons_of_mem _ m)⟩, ?_⟩
    rw [all_alike al ok.first th] at good ⊢
    have good : T.ok (List.foldl (D.new S.length b).frame (.proj t i (D.new S.length b s).1) _) := good
    refine frames_same _ good (.trans (.proj (frames_ok _ good) (b := a.1) ?_) (.symm ?_))
    · rw [← al s th.1]; exact e'.symm
    · simpa [Den.look, Den.new] using e
  | @shared s e env _ _ h =>
    have k : (D s).1 = e.inst (D.env named env) 0 := ok.knows s _ h
    exact ⟨D, same, ok, Nat.le_refl _, ⟨fun i m => ok.there s _ h i (.inl m), th.2⟩, frames_same D good (by show T.Same (D s).1 _; rw [k]; exact .refl _)⟩
  | @rule c ls r env _ _ major d its _ j nf side rec_ nk m h first it l s cl =>
    obtain ⟨D', al, ok', le, hi, u, ⟨ls', ps, s', np', nf', ct, lp, rfl, cp, ns⟩, eq⟩ := h.right ok
    have th' := th.more le
    have hm : r.major + 1 ≤ (argsOf ctx).1.length := (List.getElem?_eq_some_iff.1 m).1
    have fm : r.first ≤ r.major := Nat.le_add_right ..
    have ai := args_in th'.2
    refine ⟨D', al, ok', le, ⟨fun i m => by simp at m, frames_in (fun i m => ?_) (drop_in th'.2 _)⟩, ?_⟩
    · rcases List.mem_append.1 m with m | m
      · exact ai i (List.mem_of_mem_take m)
      · exact hi i m
    · rw [all_alike al ok.first th, all_args D' named _ hm] at good
      rw [all_alike al ok.first th, all_args D' named _ hm, Den.all, frames_args, look_of_closed D' named [] cl]
      refine frames_same D' good ?_
      have k0 := frames_ok D' good
      have tk : (argsOf ctx).1.take (r.major + 1) = (argsOf ctx).1.take r.major ++ [major] := by
        rw [List.take_add_one, m]; rfl
      rw [tk, List.map_append, Tm.apps_append] at k0 ⊢
      have R := Red.rule (E := E) (R := T.eq) (ls' := ls') (as := ((argsOf ctx).1.take r.major).map fun s => (D' s).1) (ps := ps) (fs := its.map fun s => (D' s).1) rec_ nk (by simp; omega) ct (fun _ => lp) ns first it s (by simp [l])
      have q := Theory.Same.app k0 (.refl _) eq
      refine .trans q (.trans (.step (q.good k0) R (rule_closed (slots_closed D' _) cp (slots_closed D' _)) (side_closed cl (slots_closed D' _) (slots_closed D' _))) ?_)
      rw [← List.map_take, List.take_take, Nat.min_eq_left fm, List.map_append]
      exact .refl _

end Rules
