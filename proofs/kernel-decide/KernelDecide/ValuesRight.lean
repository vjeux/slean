import KernelDecide.Values
/-! # What the maker puts into a variable is what was meant -/
namespace Rules
variable {O : Type} {E : World O} {T : Theory E} {P : Program Nat O} {terms : Nat → CTm} {fns : Nat → Fn} {named : List Nat} {N : Nat}

/-- What an operation gives here is what the kernel's gives. -/
def OpsRight (E : World O) (P : Program Nat O) : Prop := ∀ o a b r, P.op o a b = some r → E.gives o a b = some r

theorem Want.in_more {n m : Nat} (l : n ≤ m) : ∀ {w : Want}, w.in_ n → w.in_ m
  | .var _ _, h => Nat.lt_of_lt_of_le h l
  | .vars _ _, h => fun s ms => Nat.lt_of_lt_of_le (h s ms) l
  | .value .., h => There.more h l
  | .fn .., h => There.more h l
  | .app .., h => There.more h l

theorem word_right {e : Tm} {w : Word} (cl : e.Closed) (h : WordFor E terms e w) (v : Terms CTm) : (theKernel T terms fns).is v w ⟨e, cl⟩ := by
  cases w with
  | hole => trivial
  | ref a => exact h.elim
  | idle k => have h : (terms k).1 = e := h; show T.Same e (terms k).1; rw [h]; exact .refl _
  | num n =>
    show T.Same e (.num n)
    rcases h with h | ⟨rfl, c, z, h⟩
    · subst h; exact .refl _
    · subst h; exact .step (T.zero z) (.zero z) trivial trivial
  | con0 k c =>
    obtain ⟨h, ls, t, he, ct, ns⟩ := h
    refine ⟨show T.Same e (terms k).1 by rw [h]; exact .refl _, ⟨ls, [], t, 0, 0, ct, rfl, ?_, fun p m => by simp at m, ns⟩⟩
    show (terms k).1 = _
    rw [h, he]; rfl

theorem all_append_refl : ∀ (ps : List Tm) {as bs : List Tm}, All T.Same as bs → All T.Same (ps ++ as) (ps ++ bs)
  | [], _, _, h => h
  | p :: ps, _, _, h => .cons (.refl p) (all_append_refl ps h)

theorem all_append_same {as bs cs ds : List Tm} (h : All T.Same as bs) (h' : All T.Same cs ds) : All T.Same (as ++ cs) (bs ++ ds) := h.append h'

/-- Slots stand for good terms, and so do the variables that have them. -/
theorem goods {us : List CTm} {ts : List Tm} (h : All T.Same (us.map (·.1)) ts) (g : ∀ t ∈ ts, T.ok t) : ∀ u ∈ us, T.ok u.1 := by
  intro u m
  obtain ⟨n, _, hn⟩ := List.mem_iff_getElem.1 (List.mem_map_of_mem (f := (·.1)) m)
  obtain ⟨t, ht, e⟩ := h.get (i := n) (by rw [List.getElem?_eq_some_iff]; exact ⟨_, hn⟩)
  exact e.symm.good (g t (List.mem_of_getElem? ht))

theorem slots_good {D : Den} {σ : List CTm} {S : Slots} (ok : Ok T D named σ S) {ss : List Nat} (h : ∀ s ∈ ss, s < S.length) : ∀ t ∈ ss.map fun s => (D s).1, T.ok t := by
  intro t m
  obtain ⟨s, m', rfl⟩ := List.mem_map.1 m
  exact ok.good s (h s m')

/-- What the slots and the facts name is set. -/
def Set_ (n : Nat) (S : Slots) : Prop := (∀ (s x : Nat), S.vals[s]? = some (.var x) → x < n) ∧ (∀ f ∈ S.facts, f.in_ n) ∧ ∀ v ∈ S.terms, ∀ x, v = .var x → x < n

theorem Set_.push {n : Nat} {S : Slots} (h : Set_ n S) {v : Val} (hv : ∀ x, v = .var x → x < n) : Set_ n (S.push v) :=
  ⟨fun s x e => by rcases get_push e with ⟨_, e⟩ | ⟨_, e⟩; exact h.1 s x e; exact hv x e.symm, h.2.1, fun w m x e => by
    rcases List.mem_append.1 m with m | m
    · exact h.2.2 w m x e
    · rw [List.mem_singleton.1 m] at e; exact hv x e⟩

theorem SlotOf.vars {S S' : Slots} {e : Tm} {env : List Nat} {s n : Nat} (h : SlotOf named S e env s S') (f : Set_ n S) : Set_ n S' := by
  cases h with
  | known => exact f
  | new => exact f.push fun x h => by cases h

theorem Fine.set_ {D : Den} {σ : List CTm} {p : Place} (f : Fine T D named σ N p) : Set_ p.n p.S :=
  ⟨f.vars, f.facts, fun v m x e => by obtain ⟨s, _, h⟩ := List.mem_iff_getElem.1 m; exact f.terms s x (by rw [List.getElem?_eq_some_iff]; exact ⟨_, h.trans e⟩)⟩

theorem Set_.fine {D : Den} {σ : List CTm} {pc n : Nat} {S S' : Slots} (_ : Set_ n S) (ok : Ok T D named σ S') (l : σ.length = N) (s : Set_ n S') :
    Fine T D named σ N { pc := pc, n := n, S := S' } := ⟨ok, l, s.1, s.2.1, fun _ x h => s.2.2 _ (List.mem_of_getElem? h) x rfl⟩

/-- A step sets no variable, so the slots' variables are set as before. -/
theorem step_vars {at_ at' : Look_} {ctx ctx' : List Frame} {S S' : Slots} (h : MStep E named at_ ctx S at' ctx' S') {n : Nat} (f : Set_ n S) : Set_ n S' := by
  have one : ∀ {S S' : Slots} {e : Tm} {env : List Nat} {s : Nat}, SlotOf named S e env s S' → Set_ n S → Set_ n S' := by
    intro S S' e env s h f
    exact h.vars f
  have more : ∀ {S S' : Slots} {env : List Nat} {es : List Tm} {ss : List Nat}, SlotsOf named env S es ss S' → Set_ n S → Set_ n S' := by
    intro S S' env es ss h
    induction h with
    | nil => exact fun f => f
    | cons h _ ih => exact fun f => ih (one h f)
  have con : ∀ {S S' : Slots} {s c : Nat} {its : List Nat}, AsCon E named S s c its S' → Set_ n S → Set_ n S' := by
    intro S S' s c its h f
    cases h with
    | known => exact f
    | made => exact f
    | term _ _ _ _ _ fields =>
      have g := more fields f
      exact ⟨fun s x e => by rcases get_set e with ⟨_, e⟩ | e; cases e; exact g.1 s x e, g.2⟩
  cases h with
  | app h => exact one h f
  | zeta h => exact one h f
  | field h => exact con h f
  | look h => exact con h f
  | rule _ _ _ h => exact con h f
  | taken h g => exact f.push fun x h => by cases h; exact (f.2.1 _ g).2
  | _ => exact f

/-- A function with equal arguments: `ts` are the terms that are meant, and what the function is with them is good. -/
theorem fn_same_ {f : Nat} {us : List CTm} {ts : List Tm} (ct : ∀ t ∈ ts, t.Closed) (k : T.ok ((fns f).term_ ts)) (h : All T.Same (us.map (·.1)) ts) :
    T.Same ((theKernel T terms fns).fn f us).1 ((fns f).term_ ts) := (fn_same (fns f) ct (closed_terms us) k (Theory.all_same_symm h)).symm

/-- The type of a constructor is the one that the environment says. -/
def TypesRight (E : World O) (P : Program Nat O) : Prop := ∀ c s np nf, E.ctor c = some (s, np, nf) → P.type c = s

theorem mk_right (ops : OpsRight E P) (types : TypesRight E P) {w : Want} {p q : Place} (h : Mk E P terms fns named N w p q) :
    ∀ {D : Den} {σ : List CTm}, Fine T D named σ N p → w.in_ p.S.length → w.good T D named → ∃ D' σ', Moves T P terms fns named N D σ p D' σ' q ∧ w.done T fns D' named σ' q := by
  induction h with
  | @known s x p h =>
    intro D σ f hw _
    exact ⟨D, σ, .refl f, f.vars s x h, f.ok.knows s _ h⟩
  | @learn s e env x p q h m ih =>
    intro D σ f hw _
    have he : There p.S.length (.term e env) [] := ⟨fun i m => f.ok.there s _ h i (.inl m), fun g m => by simp at m⟩
    have ke : (D s).1 = e.inst (D.env named env) 0 := f.ok.knows s _ h
    obtain ⟨D', σ', mv, l, u, hu, eq⟩ := ih f he (by show T.ok (e.inst (D.env named env) 0); rw [← ke]; exact f.ok.good s hw)
    have k : T.Same u.1 (D' s).1 := by
      rw [← all_alike mv.alike f.ok.first he] at eq
      rw [← mv.alike s hw, ke]
      exact eq
    exact ⟨D', σ', mv.know (fun i m => m.elim) ⟨u, hu, k⟩ (fun y hy => by cases hy; exact l), l, u, hu, k⟩
  | @stays s e env x p q h m ih =>
    intro D σ f hw _
    have he : There p.S.length (.term e env) [] := ⟨fun i m => f.ok.there s _ h i (.inl m), fun g m => by simp at m⟩
    have ke : (D s).1 = e.inst (D.env named env) 0 := f.ok.knows s _ h
    obtain ⟨D', σ', mv, l, u, hu, eq⟩ := ih f he (by show T.ok (e.inst (D.env named env) 0); rw [← ke]; exact f.ok.good s hw)
    refine ⟨D', σ', mv, l, u, hu, ?_⟩
    rw [← all_alike mv.alike f.ok.first he] at eq
    rw [← mv.alike s hw, ke]
    exact eq
  | @made_closed s e env c its x p q h cl m ih =>
    intro D σ f hw _
    have he : There p.S.length (.term e env) [] := ⟨fun i m => f.ok.there s _ h i (.inr (.inl m)), fun g m => by simp at m⟩
    obtain ⟨k1, isC⟩ := f.ok.knows s _ h
    obtain ⟨D', σ', mv, l, u, hu, eq⟩ := ih f he (by show T.ok (e.inst (D.env named env) 0); rw [← k1]; exact f.ok.good s hw)
    have hi : ∀ i ∈ its, i < p.S.length := fun i m => f.ok.there s _ h i (.inl m)
    have k : T.Same u.1 (D' s).1 := by
      rw [← all_alike mv.alike f.ok.first he] at eq
      rw [← mv.alike s hw, k1]; exact eq
    rw [map_alike mv.alike hi, mv.alike s hw] at isC
    have hi' : ∀ i ∈ its, i < q.S.length := fun i m => Nat.lt_of_lt_of_le (hi i m) mv.slots
    exact ⟨D', σ', (mv.fact (f := .con x c its) hi' ⟨u, hu, _, isC, k⟩ l).know (fun i m => m.elim) ⟨u, hu, k⟩ (fun y hy => by cases hy; exact l), l, u, hu, k⟩
  | @made s e env c its xs p q h m at_ins l ih =>
    intro D σ f hw _
    obtain ⟨_, isC⟩ := f.ok.knows s _ h
    have hi : ∀ i ∈ its, i < p.S.length := fun i m => f.ok.there s _ h i (.inl m)
    obtain ⟨D', σ', mv, hv⟩ := ih f hi trivial
    obtain ⟨_, us, args, eqs⟩ := vars_at hv
    rw [map_alike mv.alike hi, mv.alike s hw] at isC
    obtain ⟨ls, ps, s', np, nf, ct, lp, eq, cp, ns⟩ := isC
    -- what the instruction makes: the constructor with what the variables stand for
    let a : CTm := ⟨(Tm.const c ls).apps (ps ++ us.map (·.1)), closed_apps (f := .const c ls) trivial fun t m => by
      rcases List.mem_append.1 m with m | m
      · exact cp t m
      · obtain ⟨u, _, rfl⟩ := List.mem_map.1 m; exact u.2⟩
    have k : T.Same a.1 (D' s).1 := by
      have g := mv.fine.ok.good s (Nat.lt_of_lt_of_le hw mv.slots)
      rw [eq] at g ⊢
      exact (Theory.Same.apps g (.refl _) (all_append_refl ps (Theory.all_same_symm eqs))).symm
    obtain ⟨m1, got⟩ := mv.fine.next (P := P) (terms := terms) (fns := fns) (a := a) at_ins (.con args ⟨ls, ps, s', np, nf, ct, lp, rfl, cp, ns⟩ (.refl _)) l
    have hi' : ∀ i ∈ its, i < q.S.length := fun i m => Nat.lt_of_lt_of_le (hi i m) mv.slots
    have m2 := (mv.trans m1).fact (f := .con q.n c its) hi' ⟨a, got, _, ⟨ls, ps, s', np, nf, ct, lp, eq, cp, ns⟩, k⟩ (Nat.lt_succ_self _)
    exact ⟨D', _, m2.know (s := s) (fun i m => m.elim) ⟨a, got, k⟩ (fun y hy => by cases hy; exact Nat.lt_succ_self _), Nat.lt_succ_self _, a, got, k⟩
  | nil => intro D σ f _ _; exact ⟨D, σ, .refl f, .nil⟩
  | @cons s x ss xs p q r m ms ih1 ih2 =>
    intro D σ f hw _
    obtain ⟨D1, σ1, m1, h1⟩ := ih1 f (hw s (List.mem_cons_self ..)) trivial
    obtain ⟨D2, σ2, m2, h2⟩ := ih2 m1.fine (fun i m => Nat.lt_of_lt_of_le (hw i (List.mem_cons_of_mem _ m)) m1.slots) trivial
    refine ⟨D2, σ2, m1.trans m2, .cons ?_ h2⟩
    rw [← m2.alike s (Nat.lt_of_lt_of_le (hw s (List.mem_cons_self ..)) m1.slots)]
    exact h1.moved m2
  | @step at_ at' ctx ctx' S' x p q h m ih =>
    intro D σ f hw hk
    obtain ⟨D1, a1, ok1, l1, th1, e1⟩ := step_right h f.ok hw hk
    have f1 : Fine T D1 named σ N { p with S := S' } := f.set_.fine ok1 f.len (step_vars h f.set_)
    obtain ⟨D2, σ2, m2, l2, u, hu, eq⟩ := ih f1 th1 (e1.good hk)
    have m0 : Moves T P terms fns named N D σ p D1 σ { p with S := S' } := ⟨a1, f1, l1, Nat.le_refl _, fun _ _ => rfl, .none⟩
    refine ⟨D2, σ2, m0.trans m2, l2, u, hu, .trans eq (.symm ?_)⟩
    rw [← all_alike (m0.trans m2).alike f.ok.first hw]
    rw [← all_alike m2.alike ok1.first th1]
    exact e1
  | @stepFn at_ at' ctx ctx' S' g xs p q h m ih =>
    intro D σ f hw hk
    obtain ⟨D1, a1, ok1, l1, th1, e1⟩ := step_right h f.ok hw hk
    have f1 : Fine T D1 named σ N { p with S := S' } := f.set_.fine ok1 f.len (step_vars h f.set_)
    obtain ⟨D2, σ2, m2, len, ts, args, eq, gs⟩ := ih f1 th1 (e1.good hk)
    have m0 : Moves T P terms fns named N D σ p D1 σ { p with S := S' } := ⟨a1, f1, l1, Nat.le_refl _, fun _ _ => rfl, .none⟩
    refine ⟨D2, σ2, m0.trans m2, len, ts, args, .trans ?_ eq, gs⟩
    rw [← all_alike (m0.trans m2).alike f.ok.first hw, ← all_alike m2.alike ok1.first th1]
    exact e1
  | @stepApp at_ at' ctx ctx' S' y xs p q h m ih =>
    intro D σ f hw hk
    obtain ⟨D1, a1, ok1, l1, th1, e1⟩ := step_right h f.ok hw hk
    have f1 : Fine T D1 named σ N { p with S := S' } := f.set_.fine ok1 f.len (step_vars h f.set_)
    obtain ⟨D2, σ2, m2, g, ts, hg, args, eq⟩ := ih f1 th1 (e1.good hk)
    have m0 : Moves T P terms fns named N D σ p D1 σ { p with S := S' } := ⟨a1, f1, l1, Nat.le_refl _, fun _ _ => rfl, .none⟩
    refine ⟨D2, σ2, m0.trans m2, g, ts, hg, args, .trans ?_ eq⟩
    rw [← all_alike (m0.trans m2).alike f.ok.first hw, ← all_alike m2.alike ok1.first th1]
    exact e1
  | @slot s x p q m ih =>
    intro D σ f hw _
    obtain ⟨D', σ', mv, hv⟩ := ih f hw.1 trivial
    exact ⟨D', σ', mv, hv⟩
  | @word e env w p cl h at_ins l =>
    intro D σ f hw _
    obtain ⟨m1, got⟩ := f.next (terms := terms) (fns := fns) (a := ⟨e, cl⟩) at_ins (.word (word_right cl h)) l
    refine ⟨D, _, m1, Nat.lt_succ_self _, _, got, ?_⟩
    show T.Same e (D.look named (.term e env))
    rw [look_of_closed D named env cl]; exact .refl _
  | @hole at_ ctx p at_ins l =>
    intro D σ f hw _
    let a : CTm := ⟨D.all named at_ ctx, D.frames_closed (D.look_closed named at_)⟩
    obtain ⟨m1, got⟩ := f.next (terms := terms) (fns := fns) (a := a) at_ins (.word fun _ => trivial) l
    exact ⟨D, _, m1, Nat.lt_succ_self _, _, got, .refl _⟩
  | @closed e env k p cl h at_ins l =>
    intro D σ f hw hk
    have ke : T.ok e := by have k : T.ok (D.look named (.term e env)) := hk; rwa [look_of_closed D named env cl] at k
    obtain ⟨m1, got⟩ := f.next (terms := terms) (fns := fns) (a := ⟨e, cl⟩) at_ins (.closed (show T.Same e (terms k).1 by rw [h]; exact .refl _) ke) l
    refine ⟨D, _, m1, Nat.lt_succ_self _, _, got, ?_⟩
    show T.Same e (D.look named (.term e env))
    rw [look_of_closed D named env cl]; exact .refl _
  | @con c ls env t np nf ps fs xs p q ct ns lp lf m at_ins l ih =>
    intro D σ f hw hk
    have hw' := slots_of_args hw.2
    obtain ⟨D', σ', mv, hv⟩ := ih f (fun s m => hw' s (List.mem_append_right _ m)) trivial
    obtain ⟨_, us, args, eqs⟩ := vars_at hv
    have cp : ∀ p ∈ ps.map (fun s => (D' s).1), p.Closed := slots_closed D' ps
    let a : CTm := ⟨(Tm.const c ls).apps (ps.map (fun s => (D' s).1) ++ us.map (·.1)), closed_apps (f := .const c ls) trivial fun t m => by
      rcases List.mem_append.1 m with m | m
      · exact cp t m
      · obtain ⟨u, _, rfl⟩ := List.mem_map.1 m; exact u.2⟩
    obtain ⟨m1, got⟩ := mv.fine.next (P := P) (terms := terms) (fns := fns) (a := a) at_ins (.con args ⟨ls, _, t, np, nf, ct, by simpa using lp, rfl, cp, ns⟩ (.refl _)) l
    refine ⟨D', _, mv.trans m1, Nat.lt_succ_self _, a, got, ?_⟩
    have hk' : T.ok (D'.all named (.term (.const c ls) env) ((ps ++ fs).map .arg)) := by rw [← all_alike mv.alike f.ok.first hw]; exact hk
    rw [const_args D' c ls env, List.map_append] at hk' ⊢
    exact (Theory.Same.apps hk' (.refl _) (all_append_refl _ (Theory.all_same_symm eqs))).symm
  | @few c ls env k fn_ ss xs p q is lt m at_ins l ih =>
    intro D σ f hw hk
    have hs := slots_of_args hw.2
    obtain ⟨D', σ', mv, hv⟩ := ih f hs trivial
    obtain ⟨len, us, args, eqs⟩ := vars_at hv
    have gs := goods eqs (slots_good mv.fine.ok fun s m => Nat.lt_of_lt_of_le (hs s m) mv.slots)
    have hk' : T.ok (D'.all named (.term (.const c ls) env) (ss.map .arg)) := by rw [← all_alike mv.alike f.ok.first hw]; exact hk
    obtain ⟨m1, got⟩ := mv.fine.next (P := P) (terms := terms) (fns := fns) (a := (theKernel T terms fns).fn fn_ us) at_ins
      (.closure (show (fns fn_).least ≤ _ ∧ _ < (fns fn_).params by rw [is]; exact ⟨Nat.zero_le _, by rw [len]; exact lt⟩) args (.refl _) gs) l
    refine ⟨D', _, mv.trans m1, Nat.lt_succ_self _, _, got, ?_⟩
    rw [const_args D' c ls env] at hk' ⊢
    have k := fn_same_ (T := T) (terms := terms) (fns := fns) (f := fn_) (slots_closed D' ss) (by rw [is]; exact hk') eqs
    rw [is] at k
    exact k
  | @all c ls env fn_ ss xs p q is m ih =>
    intro D σ f hw hk
    have hs := slots_of_args hw.2
    obtain ⟨D', σ', mv, hv⟩ := ih f hs trivial
    obtain ⟨len, us, args, eqs⟩ := vars_at hv
    have gs := goods eqs (slots_good mv.fine.ok fun s m => Nat.lt_of_lt_of_le (hs s m) mv.slots)
    have hk' : T.ok (D'.all named (.term (.const c ls) env) (ss.map .arg)) := by rw [← all_alike mv.alike f.ok.first hw]; exact hk
    refine ⟨D', σ', mv, by rw [is]; exact len, us, args, ?_, gs⟩
    rw [const_args D' c ls env] at hk' ⊢
    rw [is]
    exact .apps hk' (.refl _) (Theory.all_same_symm eqs)
  | @op c o env a b y z p q h m at_ins l ih =>
    intro D σ f hw hk
    obtain ⟨D', σ', mv, hv⟩ := ih f (fun s m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact hw.2 (.arg s) (List.mem_cons_self ..)
      · rcases List.mem_cons.1 m with rfl | m
        · exact hw.2 (.arg s) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · simp at m) trivial
    have hk' : T.ok (.app (.app (.const c E.noLevels) (D' a).1) (D' b).1) := by
      have k : T.ok (D'.all named (.term (.const c E.noLevels) env) [.arg a, .arg b]) := by rw [← all_alike mv.alike f.ok.first hw]; exact hk
      exact k
    cases hv with
    | cons ra hv =>
    cases hv with
    | cons rb hv =>
    obtain ⟨_, ta, ha, ea⟩ := ra
    obtain ⟨_, tb, hb, eb⟩ := rb
    let r : CTm := ⟨.app (.app (.const c E.noLevels) ta.1) tb.1, closed_app (closed_app (f := .const c E.noLevels) trivial ta.2) tb.2⟩
    have er : T.Same r.1 (.app (.app (.const c E.noLevels) (D' a).1) (D' b).1) := (Theory.Same.app hk' (.app (T.fn hk') (.refl _) ea.symm) eb.symm).symm
    have kr : T.ok r.1 := er.symm.good hk'
    have red : ∀ {m n : Nat} {t : Tm}, T.Same ta.1 (.num m) → T.Same tb.1 (.num n) → Red E T.eq (.app (.app (.const c E.noLevels) (.num m)) (.num n)) t → t.Closed → T.Same r.1 t :=
      fun x y z cl =>
        have q := Theory.Same.app kr (.app (T.fn kr) (.refl _) x) y
        .trans q (.step (q.good kr) z ⟨⟨trivial, trivial⟩, trivial⟩ cl)
    obtain ⟨m1, got⟩ := mv.fine.next (P := P) (terms := terms) (fns := fns) (a := r) at_ins
      (.op ha hb (fun m n r x y z => red x y (.op h (ops _ _ _ _ z)) trivial) (fun m n r x y z => red x y (.opBit h (ops _ _ _ _ z)) trivial)) l
    exact ⟨D', _, mv.trans m1, Nat.lt_succ_self _, r, got, er⟩
  | @succ c env a y p q h m c1 c2 l ih =>
    intro D σ f hw hk
    obtain ⟨D', σ', mv, l1, ta, ha, ea⟩ := ih f (hw.2 (.arg a) (List.mem_cons_self ..)) trivial
    have hk' : T.ok (.app (.const c E.noLevels) (D' a).1) := by
      have k : T.ok (D'.all named (.term (.const c E.noLevels) env) [.arg a]) := by rw [← all_alike mv.alike f.ok.first hw]; exact hk
      exact k
    let one_ : CTm := ⟨.num 1, trivial⟩
    obtain ⟨m1, got1⟩ := mv.fine.next (P := P) (terms := terms) (fns := fns) (a := one_) c1 (.word fun _ => .refl _) (Nat.lt_of_succ_lt l)
    let r : CTm := ⟨.app (.const c E.noLevels) ta.1, closed_app (f := .const c E.noLevels) trivial ta.2⟩
    have er : T.Same r.1 (.app (.const c E.noLevels) (D' a).1) := (Theory.Same.app hk' (.refl _) ea.symm).symm
    have kr : T.ok r.1 := er.symm.good hk'
    have ha' : (σ'.set q.n one_)[y]? = some ta := (m1.keep y l1).trans ha
    obtain ⟨m2, got2⟩ := m1.fine.next (P := P) (terms := terms) (fns := fns) (a := r) c2
      (.op ha' got1 (fun m n r' x y' z => by
        obtain rfl := Sum.inl.inj (E.add_gives (ops _ _ _ _ z))
        have q := Theory.Same.app kr (.refl _) x
        exact .trans q (.trans (.step (q.good kr) (.succ h) ⟨trivial, trivial⟩ trivial) (.add h y' m)))
        (fun m n r' x y' z => by cases E.add_gives (ops _ _ _ _ z))) l
    exact ⟨D', _, (mv.trans m1).trans m2, Nat.lt_succ_self _, r, got2, er⟩
  | @lam e env inner ss xs lams fn_ p q is hn h m some_ at_ins l ih =>
    intro D σ f hw hk
    have hs := inner_in h f.ok.first hw.1
    obtain ⟨D', σ', mv, hv⟩ := ih f hs trivial
    obtain ⟨len, us, args, eqs⟩ := vars_at hv
    have gs := goods eqs (slots_good mv.fine.ok fun s m => Nat.lt_of_lt_of_le (hs s m) mv.slots)
    have hk' : T.ok (D'.all named (.term e env) []) := by rw [← all_alike mv.alike f.ok.first hw]; exact hk
    obtain ⟨m1, got⟩ := mv.fine.next (P := P) (terms := terms) (fns := fns) (a := (theKernel T terms fns).fn fn_ us) at_ins
      (.closure (show (fns fn_).least ≤ _ ∧ _ < (fns fn_).params by rw [is]; exact ⟨by rw [len, ← h.length]; exact Nat.le_refl _, by rw [len, ← h.length]; exact Nat.lt_add_of_pos_right some_⟩) args
        (.refl _) gs) l
    refine ⟨D', _, mv.trans m1, Nat.lt_succ_self _, _, got, ?_⟩
    have := lift_right D' named env inner hn h lams []
    rw [List.append_nil] at this
    have k := fn_same_ (T := T) (terms := terms) (fns := fns) (f := fn_) (slots_closed D' ss) (by rw [is, this]; exact hk') eqs
    rw [is, this] at k
    exact k
  | @later e env inner ss xs fn_ p q is hn h m at_ins l ih =>
    intro D σ f hw hk
    have hs := inner_in h f.ok.first hw.1
    obtain ⟨D', σ', mv, hv⟩ := ih f hs trivial
    obtain ⟨len, us, args, eqs⟩ := vars_at hv
    have gs := goods eqs (slots_good mv.fine.ok fun s m => Nat.lt_of_lt_of_le (hs s m) mv.slots)
    have hk' : T.ok (D'.all named (.term e env) []) := by rw [← all_alike mv.alike f.ok.first hw]; exact hk
    have := lift_right D' named env inner hn h 0 []
    rw [List.append_nil] at this
    have k := fn_same_ (T := T) (terms := terms) (fns := fns) (f := fn_) (slots_closed D' ss) (by rw [is, this]; exact hk') eqs
    rw [is, this] at k
    obtain ⟨m1, got⟩ := mv.fine.next (P := P) (terms := terms) (fns := fns) (a := (theKernel T terms fns).fn fn_ us) at_ins
      (.later (show _ = (fns fn_).params by rw [is, len, ← h.length]; rfl) args (.refl _) gs (k.symm.good hk')) l
    exact ⟨D', _, mv.trans m1, Nat.lt_succ_self _, _, got, k⟩
  | @lift e env inner ss xs fn_ p q is hn h m ih =>
    intro D σ f hw hk
    have hs := inner_in h f.ok.first hw.1
    obtain ⟨D', σ', mv, hv⟩ := ih f hs trivial
    obtain ⟨len, us, args, eqs⟩ := vars_at hv
    have gs := goods eqs (slots_good mv.fine.ok fun s m => Nat.lt_of_lt_of_le (hs s m) mv.slots)
    have hk' : T.ok (D'.all named (.term e env) []) := by rw [← all_alike mv.alike f.ok.first hw]; exact hk
    refine ⟨D', σ', mv, by rw [is, len, ← h.length]; rfl, us, args, ?_, gs⟩
    have := lift_right D' named env inner hn h 0 []
    rw [List.append_nil] at this
    have k := fn_same_ (T := T) (terms := terms) (fns := fns) (f := fn_) (slots_closed D' ss) (by rw [is, this]; exact hk') eqs
    have k' : T.Same ((fns fn_).term_ (us.map (·.1))) ((fns fn_).term_ _) := k
    rw [is, this] at k'
    rw [is]
    exact .symm k'
  | @call at_ ctx fn xs p q m at_ins l ih =>
    intro D σ f hw hk
    obtain ⟨D', σ', mv, len, us, args, eq, gs⟩ := ih f hw hk
    have hk' : T.ok (D'.all named at_ ctx) := by rw [← all_alike mv.alike f.ok.first hw]; exact hk
    obtain ⟨m1, got⟩ := mv.fine.next (P := P) (terms := terms) (fns := fns) (a := (theKernel T terms fns).fn fn us) at_ins (.call len args (.refl _) gs (eq.good hk')) l
    exact ⟨D', _, mv.trans m1, Nat.lt_succ_self _, _, got, .symm eq⟩
  | @args at_ ctx y ss xs p q r m ms ih1 ih2 =>
    intro D σ f hw hk
    have hk : T.ok (D.all named at_ (ctx ++ ss.map .arg)) := hk
    obtain ⟨w1, w2⟩ := there_append hw
    obtain ⟨D1, σ1, m1, h1⟩ := ih1 f w1 (by rw [all_append] at hk; exact frames_ok D hk)
    obtain ⟨D2, σ2, m2, h2⟩ := ih2 m1.fine (fun i m => Nat.lt_of_lt_of_le (slots_of_args w2 i m) m1.slots) trivial
    obtain ⟨_, us, args, eqs⟩ := vars_at h2
    obtain ⟨_, g, hg, eg⟩ := h1.moved m2
    refine ⟨D2, σ2, m1.trans m2, g, us, hg, args, ?_⟩
    have := frames_args D2 ss [] (D2.all named at_ ctx)
    simp only [List.append_nil, List.foldl_nil] at this
    rw [all_alike (m1.trans m2).alike f.ok.first hw, all_append, this, ← all_alike m2.alike m1.fine.ok.first (w1.more m1.slots)] at hk
    rw [all_append, this, ← all_alike m2.alike m1.fine.ok.first (w1.more m1.slots)]
    exact .apps hk (.symm eg) (Theory.all_same_symm eqs)
  | @apply at_ ctx y xs p q m at_ins l ih =>
    intro D σ f hw hk
    obtain ⟨D', σ', mv, g, us, hg, args, eq⟩ := ih f hw hk
    have hk' : T.ok (D'.all named at_ ctx) := by rw [← all_alike mv.alike f.ok.first hw]; exact hk
    obtain ⟨m1, got⟩ := mv.fine.next (P := P) (terms := terms) (fns := fns) (a := (theKernel T terms fns).apps g us) at_ins
      (.apply hg args (.refl _) (by show T.ok ((theKernel T terms fns).apps g us).1; rw [theKernel_apps]; exact eq.good hk')) l
    refine ⟨D', _, mv.trans m1, Nat.lt_succ_self _, _, got, ?_⟩
    rw [theKernel_apps]; exact .symm eq
  | @proj at_ ctx y s i p q nq m at_ins l ih =>
    intro D σ f hw hk
    have hk : T.ok (D.all named at_ (ctx ++ [.proj s i])) := hk
    obtain ⟨w1, _⟩ := there_append hw
    obtain ⟨D', σ', mv, l1, u, hu, eq⟩ := ih f w1 (by rw [all_append] at hk; exact frames_ok D hk)
    have hk' : T.ok (.proj s i (D'.all named at_ ctx)) := by rw [all_append] at hk; rw [← all_alike mv.alike f.ok.first w1]; exact hk
    let r : CTm := ⟨.proj s i u.1, u.2⟩
    have er : T.Same r.1 (.proj s i (D'.all named at_ ctx)) := (Theory.Same.proj hk' eq.symm).symm
    have kr : T.ok r.1 := er.symm.good hk'
    obtain ⟨m1, got⟩ := mv.fine.next (P := P) (terms := terms) (fns := fns) (a := r) at_ins (.proj hu fun c fs t x ht con e get => by
      obtain ⟨ls, ps, s', np, nf, ct, lp, he, cp, _⟩ := con
      have hs := types c _ _ _ ct
      rw [ht] at hs; subst hs
      have e' : T.Same u.1 ((Tm.const c ls).apps (ps ++ fs.map (·.1))) := by rw [← he]; exact e
      have ca : ((Tm.const c ls).apps (ps ++ fs.map (·.1))).Closed := Tm.apps_closed (f := .const c ls) trivial fun a m => by
        rcases List.mem_append.1 m with m | m
        · exact cp a m
        · obtain ⟨b, _, rfl⟩ := List.mem_map.1 m; exact b.2
      have q := Theory.Same.proj kr e'
      refine .trans q (.step (q.good kr) (.field ct nq ?_) ca x.2)
      rw [List.getElem?_append_right (by omega), show np + i - ps.length = i by omega, List.getElem?_map, get]
      rfl) l
    have hy : (σ'.set q.n r)[y]? = some u := (m1.keep y l1).trans hu
    refine ⟨D', _, (mv.trans m1).fact (f := .field y i s q.n) (fun _ h => h.elim) ⟨u, r, hy, got, .refl _⟩ ⟨Nat.lt_succ_of_lt l1, Nat.lt_succ_self _⟩, Nat.lt_succ_self _, r, got, ?_⟩
    rw [all_append]
    exact er

end Rules
