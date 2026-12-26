import Own.SameRest

/-! # A number's cell written again -/

namespace Own

section
variable {P : Prog} {H Hv H' : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e e' : Env} {s : Two}

theorem aBox_ok (hr : Rel P s H Hv H' e e' F top W α) {x r} (h : aBox s x = some r) :
    r < s.p.objs.length ∧ e x = α r ∧ ∃ a c l, α r = .ptr a ∧ Hv a = some c ∧ c.tag = (0, l) ∧ c.fields = [] := by
  unfold aBox at h
  split at h
  · rename_i r' hl
    split at h
    · rename_i h1
      cases h
      simp only [Bool.and_eq_true] at h1
      obtain ⟨h2, h3⟩ := hr.sat.env x _ hl
      obtain ⟨l, h4⟩ := Option.isSome_iff_exists.1 h1.1
      obtain ⟨a, c, h5⟩ := (hr.sat.objs r h2).boxed (alive_sound h1.2) l h4
      exact ⟨h2, h3, a, c, l, h5⟩
    · cases h
  · cases h

/-- Of an object without fields a reference can be given up: nothing else changes. -/
theorem drop_leaf {H : Heap} {a c} (hc : H a = some c) (hf : c.fields = []) : ∃ H1, Drop H [.ptr a] (some H1) := by
  match h : c.count with
  | 0 => exact ⟨_, .pers hc h (.nil _)⟩
  | 1 => exact ⟨_, .free hc h (by rw [hf]; exact .nil _)⟩
  | k + 2 => exact ⟨_, .dec hc h (.nil _)⟩

/-! ## The release comes later -/

theorem argsOk_numbers {ps : List Param} {vs : List V} (hp : ∀ p, p ∈ ps → p.obj = false) (hl : ps.length = vs.length)
    (h : argsOk ps vs = true) : ∀ a, V.ptr a ∉ vs := by
  induction ps generalizing vs with
  | nil => cases vs with | nil => simp | cons v vs => simp at hl
  | cons p ps ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      simp only [argsOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      intro a hm
      rcases List.mem_cons.1 hm with h1 | h1
      · subst h1
        rcases h.1 with h2 | h2
        · cases h2
        · rw [hp p (List.mem_cons_self ..)] at h2; cases h2
      · exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (by simpa using hl) h.2 a h1

theorem From.nothing {H : Heap} {vs : List V} (hn : ∀ a, V.ptr a ∉ vs) {a} (h : From H vs a) : False := by
  induction h with
  | root h => exact hn _ h
  | step _ _ _ ih => exact ih

/-- An instruction that looks at no object does before the release what it does after it. -/
theorem plain_ok (hs : Sat P Hv F top W [] α e s.p) {c : Both} (hsig : ∀ f σ, findSig f c.sigs = some σ → P.sig f = σ)
    (hb : ∀ f, f ∈ c.blind → P.fns f = none ∧ Unseeing P.toWorld f) {g : Fn} {x i is t a c0 m r} (hx : e x = .ptr a) (hc : H a = some c0)
    (hf : c0.fields = []) (hp : plain c s.p x i = true) (hrun : Run P m (.code g H e (i :: .dec x 1 :: is) t) r) :
    Run P m (.code g H e (.dec x 1 :: i :: is) t) r := by
  obtain ⟨H1, hd⟩ := drop_leaf hc hf
  rw [← hx] at hd
  cases i with
  | vdecl z o ex =>
    simp only [plain, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    obtain ⟨hz, hp⟩ := hp
    -- (what comes after it: the release)
    have rest : ∀ {v N}, Run P N (.code g H (upd e z v) (.dec x 1 :: is) t) r →
        (∀ {H2 r1 N1}, Run P N1 (.code g H2 (upd e z v) is t) r1 → Run P N1 (.code g H2 e (.vdecl z o ex :: is) t) r1) →
        Run P N (.code g H e (.dec x 1 :: .vdecl z o ex :: is) t) r := by
      intro v N h1 h2
      have e1 : upd e z v x = e x := upd_ne _ _ fun h => hz h.symm
      cases h1 with
      | stop => exact .stop
      | dec h3 h4 => rw [e1] at h3; exact .dec h3 (h2 h4)
      | decBad h3 => rw [e1] at h3; exact .decBad h3
    -- one that gives a number, whatever is in the heap
    have pure : ∀ {n}, (∀ f ys, ex ≠ .call f ys) → (∀ f ys, ex ≠ .ap f ys) → (∀ H2, Eval P H2 e ex (.ok H2 (.imm n))) →
        (∀ r1, Eval P H e ex r1 → r1 = .ok H (.imm n)) → Run P m (.code g H e (.dec x 1 :: .vdecl z o ex :: is) t) r := by
      intro n h1 h2 h3 h4
      cases hrun with
      | stop => exact .stop
      | bad h5 => cases h4 _ h5
      | confused h5 => cases h4 _ h5
      | bind h5 h6 h7 => cases h4 _ h5; exact rest h7 fun h8 => .bind (h3 _) (by simp [isPtr]) h8
      | mistyped h5 h6 => cases h4 _ h5; cases h6
      | callBad | callConfused | callMore | call | callMistyped => exact absurd rfl (h1 _ _)
      | apply | applyDangling | applyMistyped => exact absurd rfl (h2 _ _)
    split at hp
    · exact pure (by simp) (by simp) (fun _ => .num) fun r1 h => by cases h; rfl
    · obtain ⟨n, hn⟩ := isNumber_ok hs hp
      exact pure (by simp) (by simp) (fun _ => .small hn) fun r1 h => by
        cases h with
        | small h => rw [hn] at h; cases h; rfl
        | smallPtr h => rw [hn] at h; cases h
    · obtain ⟨n, hn⟩ := isNumber_ok hs hp
      exact pure (by simp) (by simp) (fun _ => .scalarImm hn) fun r1 h => by
        cases h with
        | scalar h => rw [hn] at h; cases h
        | scalarImm h => rw [hn] at h; cases h; rfl
        | scalarDead h => rw [hn] at h; cases h
    · rename_i f ys
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hp
      obtain ⟨hp1, hp2⟩ := hp
      obtain ⟨σ, h1, h2⟩ := Option.any_eq_true _ _ |>.1 hp2
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h2
      rw [← hsig f σ h1] at h2
      obtain ⟨hn, hu⟩ := hb f hp1
      cases hrun with
      | stop => exact .stop
      | bad h => cases h
      | confused h => cases h
      | bind h => cases h
      | mistyped h => cases h
      | callBad h =>
        cases h with
        | fn hg => rw [hn] at hg; cases hg
        | dangling ha hl hfr => exact (hfr.nothing (argsOk_numbers h2.1 hl ha)).elim
        | unheld _ _ _ hh => exact absurd (hu.heldIn _ _) hh
      | callConfused h =>
        cases h with
        | fn hg => rw [hn] at hg; cases hg
        | misgiven ha => exact .dec hd (.callConfused (.misgiven ha))
        | miscounted hl => exact .dec hd (.callConfused (.miscounted hl))
      | callMore h =>
        cases h with
        | stop => exact .stop
        | fn hg => rw [hn] at hg; cases hg
      | call h ho h3 =>
        cases h with
        | fn hg => rw [hn] at hg; cases hg
        | extern hf ha hl _ hx' =>
          obtain ⟨h4, h5, h6⟩ := hu.numbers h2.1 h2.2 hx' ha hl
          subst h5
          exact rest (N := 0 + _) (by rw [Nat.zero_add]; exact h3) fun {H2 r1 N1} h7 => by
            have := Run.call (M := 0) (P := P) (.extern (H := H2) hf ha hl (hu.heldIn _ _) (h6 H2)) ho h7
            rw [Nat.zero_add] at this; exact this
      | callMistyped h hv =>
        cases h with
        | fn hg => rw [hn] at hg; cases hg
        | extern hf ha hl _ hx' => rw [(hu.numbers h2.1 h2.2 hx' ha hl).1] at hv; cases hv
    · cases hp
  | _ => simp [plain] at hp

theorem pick_releasing {x k} : ∀ {as : List Alt}, pick k (as.map (releasing x)) = (pick k as).map (releasing x)
  | [] => rfl
  | .ctor k' r b :: as => by
    simp only [List.map_cons, releasing, pick]; split
    · rfl
    · exact pick_releasing
  | .default b :: as => by
    simp only [List.map_cons, releasing, pick, pick_releasing (as := as)]
    cases pick k as <;> rfl

/-- **The old code with the release of a number's cell a little later** does what it did. -/
theorem later_ok (hr : RelX P s H H' e e') {c : Both} (hsig : ∀ f σ, findSig f c.sigs = some σ → P.sig f = σ)
    (hb : ∀ f, f ∈ c.blind → P.fns f = none ∧ Unseeing P.toWorld f) {g : Fn} {is t is1 t1} (h : later c s is t = some (is1, t1)) :
    Leads P g H e is t H e is1 t1 := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  have cell : ∀ {x}, (aBox s x).isSome = true → ∃ a c, e x = .ptr a ∧ H a = some c ∧ c.fields = [] := by
    intro x hx
    obtain ⟨r, h1⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨_, h2, a, c, l, h3, h4, _, h5⟩ := aBox_ok hr h1
    exact ⟨a, { c with count := if c.count = 0 then 0 else c.count + dueAt α s.due a }, h2.trans h3, by rw [hr.due]; exact raise_some h4, h5⟩
  unfold later at h
  split at h
  · split at h
    · rename_i h1
      cases h
      simp only [Bool.and_eq_true] at h1
      obtain ⟨a, c0, h2, h3, h4⟩ := cell h1.1
      exact .of fun m r hrun => ⟨m, Nat.le_refl _, plain_ok hr.sat hsig hb h2 h3 h4 h1.2 hrun⟩
    · cases h
  · rename_i x v as
    split at h
    · rename_i h1
      cases h
      simp only [Bool.and_eq_true] at h1
      obtain ⟨a, c0, h2, h3, h4⟩ := cell h1.1
      obtain ⟨n, hn⟩ := isNumber_ok hr.sat h1.2
      obtain ⟨H1, hd⟩ := drop_leaf h3 h4
      rw [← h2] at hd
      have ht : ∀ H2 : Heap, tagOf H2 (e v) = some ((n, 0), false) := fun H2 => by rw [hn]; rfl
      -- the alternative entered, without the release
      have back : ∀ {N b r}, Run P N (.code g H e (.dec x 1 :: Body.is b) (Body.tm b)) r →
          (∀ {H2 N1}, Run P N1 (.code g H2 e b.is b.tm) r → Run P N1 (.code g H2 e [] (.case v as)) r) →
          Run P N (.code g H e [.dec x 1] (.case v as)) r := by
        intro N b r h5 h6
        cases h5 with
        | stop => exact .stop
        | dec h7 h8 => exact .dec h7 (h6 h8)
        | decBad h7 => exact .decBad h7
      refine .of fun m r hrun => ⟨m, Nat.le_refl _, ?_⟩
      cases hrun with
      | stop => exact .stop
      | caseBad h5 => rw [hn] at h5; cases h5
      | caseCtor h5 h6 h7 =>
        rw [ht H] at h5; cases h5
        rw [pick_releasing] at h6
        obtain ⟨alt, h8, h9⟩ := Option.map_eq_some_iff.1 h6
        cases alt with
        | ctor k r' b => simp only [releasing, Alt.ctor.injEq] at h9; obtain ⟨rfl, rfl, rfl⟩ := h9; exact back h7 fun h10 => .caseCtor (ht _) h8 h10
        | default b => cases h9
      | caseDefault h5 h6 h7 =>
        rw [ht H] at h5; cases h5
        rw [pick_releasing] at h6
        obtain ⟨alt, h8, h9⟩ := Option.map_eq_some_iff.1 h6
        cases alt with
        | ctor k r' b => cases h9
        | default b => simp only [releasing, Alt.default.injEq] at h9; subst h9; exact back h7 fun h10 => .caseDefault (ht _) h8 h10
      | caseNone h5 h6 =>
        rw [ht H] at h5; cases h5
        rw [pick_releasing] at h6
        exact .dec hd (.caseNone (ht _) (Option.map_eq_none_iff.1 h6))
      | caseKind h5 h6 h7 =>
        rw [ht H] at h5; cases h5
        rw [pick_releasing] at h6
        obtain ⟨alt, h8, h9⟩ := Option.map_eq_some_iff.1 h6
        cases alt with
        | ctor k r' b => simp only [releasing, Alt.ctor.injEq] at h9; obtain ⟨rfl, rfl, _⟩ := h9; exact .dec hd (.caseKind (ht _) h8 h7)
        | default b => cases h9
    · cases h
  · cases h

/-! ## The question whether the cell is shared -/

/-- The new code asks whether the cell is shared: where it isn't, it's the function's alone. -/
theorem asks_ok {Q : Prog} (hr : RelX P s H H' e e') {is js r0 v} (h : asks s is js = some (r0, v)) :
    ∃ o x', js = .vdecl v o (.isShared x') :: js.tail ∧ ∃ n, Eval Q H' e' (.isShared x') (.ok H' (.imm n)) ∧
      (∀ r1, Eval Q H' e' (.isShared x') r1 → r1 = .ok H' (.imm n)) ∧
      ((n = 0 ∧ ∀ s1, s.after (openObj s.p r0) = .ok s1 → RelX P (s1.bindNew v (.num 0)) H H' e (upd e' v (.imm 0))) ∨
        (n = 1 ∧ RelX P (s.bindNew v (.num 1)) H H' e (upd e' v (.imm 1)))) := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  unfold asks at h
  split at h
  · rename_i x _ v' o x' js'
    split at h
    · rename_i r hb
      split at h
      · rename_i h1
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
        obtain ⟨⟨h1, h2⟩, h3⟩ := h1
        obtain ⟨hl, hx, a, c, l, ha, hc, _⟩ := aBox_ok hr hb
        have hx' : e' x' = .ptr a := by rw [isIt_ok hr.sat hr.names h1, hx, ha]
        obtain ⟨fs, hc', _⟩ := hr.waits.get hc
        have key : Eval Q H' e' (.isShared x') (.ok H' (.imm (if c.count = 1 then 0 else 1))) :=
          .isShared (c := { c with fields := fs }) hx' hc'
        refine ⟨o, x', rfl, _, key, fun r1 h => ?_, ?_⟩
        · cases h with
          | isShared h4 h5 => rw [hx'] at h4; cases h4; rw [hc'] at h5; cases h5; rfl
          | isSharedDead h4 h5 => rw [hx'] at h4; cases h4; rw [hc'] at h5; cases h5
          | isSharedImm h4 => rw [hx'] at h4; cases h4
        · by_cases h4 : c.count = 1
          · refine .inl ⟨by simp [h4], fun s1 h5 => ?_⟩
            obtain ⟨F1, t1, _, _, hlen, _⟩ := open_ok hr.sat hl ha hc h4 h3 h2
            obtain ⟨e1, ho⟩ := after_ok' h5
            subst e1
            refine bindNew_ok ⟨Hv, F1, top, W, α, Rel.next t1 (hr.names.sub (Nat.le_of_eq hlen.symm) fun _ h => h) ho hr.waits hr.due fun r n hm => ?_⟩
              fun _ => ⟨rfl, fun _ h => by cases h⟩
            obtain ⟨h6, h7⟩ := hr.dueOk r n hm
            exact ⟨by omega, h7⟩
          · exact .inr ⟨by simp [h4], bindNew_ok ⟨Hv, F, top, W, α, hr⟩ fun _ => ⟨rfl, fun _ h => by cases h⟩⟩
      · cases h
    · cases h
  · cases h

/-! ## The number written into the cell -/

/-- **The new code writes the number into the cell that the old one gives up**, which is the function's alone: the old one may take the same
address for the cell that it makes. -/
theorem rewritten_ok (hr : RelX P s H H' e e') {is js s1 is1 js1} (h : rewritten s is js = some (.ok (s1, is1, js1))) :
    ∃ x y o l k v x' v' a d, is = .dec x 1 :: .vdecl y o (.boxed l k v) :: is1 ∧ js = .sset x' k v' :: js1 ∧ o = true ∧
      e' v' = e v ∧ e' x' = .ptr a ∧ H' a = some d ∧ d.count = 1 ∧ Drop H (List.replicate 1 (e x)) (some (H.set a none)) ∧
      ∀ n w, e v = .imm n → w k = n → ∃ H1, Eval P (H.set a none) e (.boxed l k v) (.ok H1 (.ptr a)) ∧
        RelX P s1 H1 (H'.set a (some { d with nums := w })) (upd e y (.ptr a)) e' := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  unfold rewritten at h
  split at h
  · rename_i x y o l k v is0 x' k' v' js0
    split at h
    · rename_i r hl
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨hop, hbx⟩, hap⟩, hx⟩, hk⟩, hv⟩, ho⟩ := hc
        subst hk; subst ho
        simp only [Option.some.injEq] at h
        obtain ⟨s2, h1, h⟩ := bind_ok h
        cases h
        obtain ⟨hrl, hxr⟩ := hr.sat.env x _ hl
        have hal : Alive s.p r := .base (by have := hr.sat.opened_own hop; simp [Obj.base, this])
        obtain ⟨a, c, ha, hc, htag, hfs⟩ := (hr.sat.objs r hrl).boxed hal l hbx
        obtain ⟨d, hd, hc1, _⟩ := hr.sat.opened_one hop ha
        rw [hc] at hd; cases hd
        have hz : dueAt α s.due a = 0 := apart_ok hr hop ha hap
        have hH : H a = some c := by rw [hr.due, raise_some hc, hz, ite_eq_right (by omega)]; rfl
        obtain ⟨fs, hH', hl', _⟩ := hr.waits.get hc
        rw [hfs] at hl'
        have : fs = [] := List.length_eq_zero_iff.1 hl'
        subst this
        have hcell : { c with fields := [] } = c := by rw [← hfs]
        rw [hcell] at hH'
        have hea : e x = .ptr a := hxr.trans ha
        refine ⟨x, y, true, l, k, v, x', v', a, c, rfl, rfl, rfl, isIt_ok hr.sat hr.names hv, ?_, hH', hc1, ?_, fun n w hn hw => ?_⟩
        · rw [isIt_ok hr.sat hr.names hx, hea]
        · show Drop H [e x] _
          rw [hea]; exact .free hH hc1 (by rw [hfs]; exact .nil _)
        · refine ⟨_, .boxed (w := w) hn (Heap.set_same ..) hw, ?_⟩
          have e1 : (H.set a none).set a (some ⟨1, (0, l), [], w⟩) = H.set a (some { c with nums := w }) := by
            funext b
            by_cases e2 : b = a
            · subst e2; rw [Heap.set_same, Heap.set_same, ← hc1, ← htag, ← hfs]
            · rw [Heap.set_ne _ _ e2, Heap.set_ne _ _ e2, Heap.set_ne _ _ e2]
          rw [e1]
          have hnp : ¬ W.priv a := fun hp => by
            obtain ⟨_, _, _, _, _, _, hrs, _⟩ := hr.sat.opened_one hop ha
            have := (hr.sat.priv a hp).2.1; omega
          obtain ⟨t1, _⟩ := nums_ok hr.sat (w := w) hnp hc
          obtain ⟨e2, ho⟩ := after_ok' h1
          subst e2
          have t2 : Sat P (Hv.set a (some { c with nums := w })) F top W [] α (upd e y (.ptr a)) (s.p.bind y (.ref r)) :=
            bind_env t1 ⟨hrl, ha.symm⟩
          have hn' : Names α (upd e y (.ptr a)) e' (s.p.bind y (.ref r)) ((.obj r, x') :: (s.bindOld y).names) := by
            intro k' u hm
            rcases List.mem_cons.1 hm with hm | hm
            · cases hm
              exact ⟨by rw [isIt_ok hr.sat hr.names hx, hxr]; rfl, fun r' h => by cases h; exact hrl⟩
            · exact hr.names.old k' u hm
          refine ⟨_, F, top, W, α, Rel.next t2 hn' ho ?_ ?_ fun r' n' hm => ?_⟩
          · have := hr.waits.cell (d' := { c with nums := w }) (fs := []) hc (by rw [hcell]; exact hH') rfl
            have e2 : (⟨c.count, c.tag, [], w⟩ : Cell) = { c with nums := w } := by rw [← hfs]
            simp only [e2] at this; exact this
          · rw [raise_set (.inl hz), ← hr.due]
          · obtain ⟨h6, h7⟩ := hr.dueOk r' n' hm
            exact ⟨h6, fun h8 b hb => set_live b (h7 h8 b hb)⟩
      · cases h
    · cases h
  · cases h

/-! ## A cell that nobody needs -/

theorem upd_comm {f : Env} {x z : Nat} {v w} (h : x ≠ z) : upd (upd f x v) z w = upd (upd f z w) x v := by
  funext y
  by_cases h1 : y = z
  · subst h1; rw [upd_same, upd_ne _ _ (Ne.symm h), upd_same]
  · by_cases h2 : y = x
    · subst h2; rw [upd_ne _ _ h1, upd_same, upd_same]
    · rw [upd_ne _ _ h1, upd_ne _ _ h2, upd_ne _ _ h2, upd_ne _ _ h1]

theorem arg_upd {e : Env} {x : Nat} {v} {y : Arg} (h : y ≠ .var x) : Env.arg (upd e x v) y = e.arg y := by
  cases y with
  | erased => rfl
  | var y => exact upd_ne _ _ fun h1 => h (by rw [h1])

theorem args_upd {e : Env} {x : Nat} {v} {ys : List Arg} (h : ys.contains (.var x) = false) : ys.map (Env.arg (upd e x v)) = ys.map (Env.arg e) :=
  List.map_congr_left fun y hy => arg_upd fun h1 => by subst h1; simp at h; exact h hy

/-- The making of a cell for a number that is there: it can always be done, and nothing else can come of it. -/
theorem boxing_ok {e : Env} {v n l k} (hv : e v = .imm n) {r1} (h : Eval P H e (.boxed l k v) r1) :
    ∃ a w, H a = none ∧ w k = n ∧ r1 = .ok (H.set a (some ⟨1, (0, l), [], w⟩)) (.ptr a) := by
  cases h with
  | boxed h1 h2 h3 => rw [hv] at h1; cases h1; exact ⟨_, _, h2, h3, rfl⟩
  | boxedPtr h1 => rw [hv] at h1; cases h1

/-- What a run does that begins with the making of a cell. -/
theorem boxing_run {g : Fn} {e : Env} {x v n l k is t m r} (hv : e v = .imm n)
    (h : Run P m (.code g H e (.vdecl x true (.boxed l k v) :: is) t) r) :
    (m = 0 ∧ r = .more) ∨ ∃ a w, H a = none ∧ w k = n ∧ Run P m (.code g (H.set a (some ⟨1, (0, l), [], w⟩)) (upd e x (.ptr a)) is t) r := by
  cases h with
  | stop => exact .inl ⟨rfl, rfl⟩
  | bad h => obtain ⟨_, _, _, _, h⟩ := boxing_ok hv h; cases h
  | confused h => obtain ⟨_, _, _, _, h⟩ := boxing_ok hv h; cases h
  | bind h _ h3 =>
    obtain ⟨a, w, h1, h2, h⟩ := boxing_ok hv h
    cases h; exact .inr ⟨a, w, h1, h2, h3⟩

theorem run_boxing {g : Fn} {e : Env} {x v n l k is t m r a w} (hv : e v = .imm n) (ha : H a = none) (hw : w k = n)
    (h : Run P m (.code g (H.set a (some ⟨1, (0, l), [], w⟩)) (upd e x (.ptr a)) is t) r) :
    Run P m (.code g H e (.vdecl x true (.boxed l k v) :: is) t) r := .bind (.boxed hv ha hw) (fun _ => rfl) h

/-- **The old code with the making of a cell a little later, or without the cell,** does what it did. -/
theorem unneeded_ok (hr : RelX P s H H' e e') {c : Both} (hsig : ∀ f σ, findSig f c.sigs = some σ → P.sig f = σ)
    (hb : ∀ f, f ∈ c.blind → P.fns f = none ∧ Unseeing P.toWorld f) {g : Fn} {is t s1 is1} (h : unneeded c s is = some (s1, is1)) :
    ∃ e1, RelX P s1 H H' e1 e' ∧ Leads P g H e is t H e1 is1 t := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  unfold unneeded at h
  split at h
  · rename_i x o l k v i is0
    split at h
    · cases h
    · rename_i hc
      have hc : (o && x != v && isNumber s.p v) = true := by simpa using hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨ho, hxv⟩, hnum⟩ := hc
      subst ho
      obtain ⟨n, hn⟩ := isNumber_ok hr.sat hnum
      -- there's always room for a cell
      have hfree : H top = none := by rw [hr.due]; exact raise_none.2 (hr.sat.inv.bound top (Nat.le_refl _))
      split at h
      · -- given up
        rename_i y
        split at h
        · rename_i hy
          cases h
          have hy : y = x := by simpa using hy
          subst hy
          refine ⟨upd e y (.ptr top), ⟨Hv, F, top, W, α, bind_env hr.sat (w := .gone) trivial, hr.quiet, ?_, hr.due, hr.dueOk, hr.waits, hr.opened⟩, ?_⟩
          · exact hr.names.old
          · refine .of fun m r hrun => ⟨m, Nat.le_refl _, run_boxing (w := fun _ => n) hn hfree rfl (.dec (H' := H) ?_ hrun)⟩
            show Drop _ [upd e y (.ptr top) y] _
            rw [upd_same]
            have e1 : (H.set top (some ⟨1, (0, l), [], fun _ => n⟩)).set top none = H := by
              funext b
              by_cases e2 : b = top
              · subst e2; rw [Heap.set_same, hfree]
              · rw [Heap.set_ne _ _ e2, Heap.set_ne _ _ e2]
            have := Drop.free (H := H.set top (some ⟨1, (0, l), [], fun _ => n⟩)) (a := top) (vs := []) (Heap.set_same ..) rfl (.nil _)
            rw [e1] at this; exact this
        · cases h
      · rename_i z o' ex
        split at h
        · cases h
        · rename_i hz
          have hz : (z != x && z != v) = true := by simpa using hz
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hz
          obtain ⟨hzx, hzv⟩ := hz
          split at h
          · -- read back
            rename_i hex
            cases h
            have hex : ex = .unbox l k x := by simpa using hex
            subst hex
            obtain ⟨Hv, F, top, W, α, hr⟩ := nameOld_ok ⟨Hv, F, top, W, α, hr⟩ v
            refine ⟨_, old_renamed hr (nameOld_number hnum), .of fun m r hrun => ⟨m, Nat.le_refl _, ?_⟩⟩
            have hv' : upd e z (e v) v = .imm n := by rw [upd_ne _ _ (Ne.symm hzv), hn]
            rcases boxing_run hv' hrun with ⟨rfl, rfl⟩ | ⟨a, w, h1, h2, h3⟩
            · exact .stop
            · refine run_boxing hn h1 h2 (.bind (.unbox (upd_same ..) (Heap.set_same ..) ⟨rfl, rfl⟩) (by simp [isPtr]) ?_)
              rw [upd_comm hzx, hn] at h3
              show Run P m (.code g _ (upd (upd e x (.ptr a)) z (.imm (w k))) is0 t) r
              rw [h2]; exact h3
          · split at h
            · -- a number from numbers
              rename_i hp
              cases h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
              obtain ⟨hp, hnm⟩ := hp
              refine ⟨e, ⟨Hv, F, top, W, α, hr⟩, .of fun m r hrun => ⟨m, Nat.le_refl _, ?_⟩⟩
              -- what comes after it: the making of the cell
              have rest : ∀ {n' N}, Run P N (.code g H (upd e z (.imm n')) (.vdecl x true (.boxed l k v) :: is0) t) r →
                  (∀ {H2 a N1}, Run P N1 (.code g H2 (upd (upd e x (.ptr a)) z (.imm n')) is0 t) r →
                    Run P N1 (.code g H2 (upd e x (.ptr a)) (.vdecl z o' ex :: is0) t) r) →
                  Run P N (.code g H e (.vdecl x true (.boxed l k v) :: .vdecl z o' ex :: is0) t) r := by
                intro n' N h1 h2
                have hv' : upd e z (.imm n') v = .imm n := by rw [upd_ne _ _ (Ne.symm hzv), hn]
                rcases boxing_run hv' h1 with ⟨rfl, rfl⟩ | ⟨a, w, h3, h4, h5⟩
                · exact .stop
                · rw [upd_comm hzx] at h5
                  exact run_boxing hn h3 h4 (h2 h5)
              -- one that gives a number, whatever is in the heap
              have pure : ∀ {n'}, (∀ f ys, ex ≠ .call f ys) → (∀ f ys, ex ≠ .ap f ys) →
                  (∀ H2 a, Eval P H2 (upd e x (.ptr a)) ex (.ok H2 (.imm n'))) → (∀ r1, Eval P H e ex r1 → r1 = .ok H (.imm n')) →
                  Run P m (.code g H e (.vdecl x true (.boxed l k v) :: .vdecl z o' ex :: is0) t) r := by
                intro n' h1 h2 h3 h4
                cases hrun with
                | stop => exact .stop
                | bad h5 => cases h4 _ h5
                | confused h5 => cases h4 _ h5
                | bind h5 h6 h7 => cases h4 _ h5; exact rest h7 fun h8 => .bind (h3 _ _) (by simp [isPtr]) h8
                | mistyped h5 h6 => cases h4 _ h5; cases h6
                | callBad | callConfused | callMore | call | callMistyped => exact absurd rfl (h1 _ _)
                | apply | applyDangling | applyMistyped => exact absurd rfl (h2 _ _)
              simp only [plain, Bool.and_eq_true] at hp
              obtain ⟨_, hp⟩ := hp
              split at hp
              · exact pure (by simp) (by simp) (fun _ _ => .num) fun r1 h => by cases h; rfl
              · rename_i y _
                have hyx : y ≠ x := by simpa [names] using hnm
                obtain ⟨n', hn'⟩ := isNumber_ok hr.sat hp
                exact pure (by simp) (by simp) (fun _ _ => .small (by rw [upd_ne _ _ hyx, hn'])) fun r1 h => by
                  cases h with
                  | small h => rw [hn'] at h; cases h; rfl
                  | smallPtr h => rw [hn'] at h; cases h
              · rename_i y _
                have hyx : y ≠ x := by simpa [names] using hnm
                obtain ⟨n', hn'⟩ := isNumber_ok hr.sat hp
                exact pure (by simp) (by simp) (fun _ _ => .scalarImm (by rw [upd_ne _ _ hyx, hn'])) fun r1 h => by
                  cases h with
                  | scalar h => rw [hn'] at h; cases h
                  | scalarImm h => rw [hn'] at h; cases h; rfl
                  | scalarDead h => rw [hn'] at h; cases h
              · rename_i f ys _
                simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hp
                obtain ⟨hp1, hp2⟩ := hp
                obtain ⟨σ, h1, h2⟩ := Option.any_eq_true _ _ |>.1 hp2
                simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h2
                rw [← hsig f σ h1] at h2
                obtain ⟨hnf, hu⟩ := hb f hp1
                have hargs : ∀ a, ys.map (Env.arg (upd e x (.ptr a))) = ys.map (Env.arg e) := fun a => args_upd (by simpa [names] using hnm)
                cases hrun with
                | stop => exact .stop
                | bad h => cases h
                | confused h => cases h
                | bind h => cases h
                | mistyped h => cases h
                | callBad h =>
                  cases h with
                  | fn hg => rw [hnf] at hg; cases hg
                  | dangling ha hl hfr => exact (hfr.nothing (argsOk_numbers h2.1 hl ha)).elim
                  | unheld _ _ _ hh => exact absurd (hu.heldIn _ _) hh
                | callConfused h =>
                  refine run_boxing (w := fun _ => n) hn hfree rfl ?_
                  cases h with
                  | fn hg => rw [hnf] at hg; cases hg
                  | misgiven ha => exact .callConfused (.misgiven (by rw [hargs]; exact ha))
                  | miscounted hl => exact .callConfused (.miscounted (by rw [hargs]; exact hl))
                | callMore h =>
                  cases h with
                  | stop => exact .stop
                  | fn hg => rw [hnf] at hg; cases hg
                | call h ho h3 =>
                  cases h with
                  | fn hg => rw [hnf] at hg; cases hg
                  | extern hf ha hl hh hx' =>
                    obtain ⟨h4, h5, h6⟩ := hu.numbers h2.1 h2.2 hx' ha hl
                    clear hh
                    subst h5
                    rename_i v'
                    cases v' with
                    | ptr => cases h4
                    | imm n' =>
                    exact rest (N := 0 + _) (by rw [Nat.zero_add]; exact h3) fun {H2 a N1} h7 => by
                      have := Run.call (M := 0) (P := P) (e := upd e x (.ptr a)) (ys := ys) (f := f) (by rw [hargs a]; exact .extern (H := H2) hf ha hl (hu.heldIn _ _) (h6 H2)) ho h7
                      rw [Nat.zero_add] at this; exact this
                | callMistyped h hv =>
                  cases h with
                  | fn hg => rw [hnf] at hg; cases hg
                  | extern hf ha hl _ hx' => rw [(hu.numbers h2.1 h2.2 hx' ha hl).1] at hv; cases hv
              · cases hp
            · cases h
      · cases h
  · cases h

end
end Own
