import KernelKey.Same
/-!
# What stands at a place, and the comparison by it
-/

namespace KernelKey

variable {tb : Tables}

/-! ## Finding the place that's meant -/

/-- A place past what stands for another one. -/
def Tables.Ready (tb : Tables) (s : Side) : At → Prop
  | .value v k => match tb.node v with
    | .app _ _ own _ => k < own.length
    | .fvar _ => k = 0 ∧ s.b.binds v = none
    | _ => k = 0
  | .term e .. | .fixed e _ => ∀ i, tb.shape e ≠ .bvar i
  | .bound _ => True

theorem Binders.rho_eq (b : Binders) (x : V) : Binders.rho b.vars x = (b.binds x).map (·.outside) := rfl

section

variable (wf : tb.WF)
include wf

theorem Tables.WF.placeOK_value (s : Side) (D : Nat) (v : V) : tb.PlaceOK s D (.value v 0) := by
  have h := wf.nodes v
  simp only [Tables.PlaceOK]
  unfold Tables.NodeOK at h
  split
  · next hs =>
    simp only [hs] at h
    exact ⟨Nat.zero_le _, fun _ => List.length_pos_iff.2 h.2.1⟩
  · trivial

/-- The term of the store at a place is that under the closure's own substitution. -/
theorem Tables.WF.read_fixed (e : ExprId) (sub : SubId) : tb.read e (if tb.params e then sub else 0) = tb.read e sub := by
  split
  · rfl
  · next h => exact (wf.read_params sub e (by simpa using h)).symm

theorem Tables.WF.term_fvar {v : V} {i : Nat} (h : tb.node v = .fvar i) : tb.term v = .fvar v := by
  rw [wf.term_eq]; simp only [h]


theorem Tables.WF.resolveTerm_ok {s : Side} {D : Nat} {x y : At} (hx : tb.PlaceOK s D x)
    (h : tb.resolveTerm x s = some y) :
    tb.PlaceOK s D y ∧ tb.here s D y = tb.here s D x ∧ (∀ e i d, y = .term e i d → ∀ k, tb.shape e ≠ .bvar k) := by
  cases x with
  | term e i d =>
    simp only [Tables.resolveTerm] at h
    split at h
    · next hr =>
      cases h
      refine ⟨trivial, ?_, by simp [Tables.fixed]⟩
      simp only [Tables.here, Tables.fixed, Tables.meaning, wf.read_fixed]
      rw [Tm.inst_below _ _ _ ((wf.below_read _ e).mono hr), Tm.close_eq_self]
      exact fun x hx => (wf.names_read _ _ _ hx).elim
    · next hr =>
      split at h
      · next k hk =>
        cases ha : tb.env (s.env i) (k - d) with
        | none => simp [ha] at h
        | some v =>
          simp only [ha, Option.map_some, Option.some.injEq] at h
          subst h
          refine ⟨wf.placeOK_value s D v, ?_, by simp⟩
          have hs := wf.shapes e
          simp only [Tables.ShapeOK, hk] at hs
          simp only [Tables.here, Tables.meaning, wf.val_zero]
          rw [wf.read_eq]
          simp only [hk, Tm.inst, show ¬ k < d by omega, ite_false, Tables.around, ha, Option.map_some, Option.getD_some]
      · next hk =>
        cases h
        exact ⟨hx, rfl, fun e' i' d' he => by cases he; exact hk⟩
  | _ => cases h; exact ⟨hx, rfl, by simp⟩

theorem Tables.WF.without_ok {s : Side} {D : Nat} {v w : V} {k : Nat} (hx : tb.PlaceOK s D (.value v k))
    (h : tb.without v k = some w) : tb.val v k = tb.term w := by
  simp only [Tables.without] at h
  simp only [Tables.PlaceOK] at hx
  split at h
  · next hd before own n hv =>
    split at h
    · next hn =>
      cases h
      subst hn
      have hn := wf.nodes v
      simp only [Tables.NodeOK, hv] at hn
      simp only [hv] at hx
      cases before with
      | none => simp only [Tables.val, hv, Option.getD_none, hn.2.2.2.1, Nat.sub_self, List.take_zero, List.map_nil, Tm.apps,
          List.foldl_nil]
      | some b =>
        have := hx.2 (by simp)
        have := hn.2.2.2.2.1
        omega
    · split at h
      · next hk => cases h; subst hk; exact wf.val_zero v
      · cases h
  · split at h
    · next hk => cases h; subst hk; exact wf.val_zero v
    · cases h

theorem Tables.WF.resolveBound_ok {s : Side} {D : Nat} {x : At} (hx : tb.PlaceOK s D x)
    (ht : ∀ e i d, x = .term e i d → ∀ k, tb.shape e ≠ .bvar k) :
    tb.PlaceOK s D (tb.resolveBound x s D) ∧ tb.here s D (tb.resolveBound x s D) = tb.here s D x ∧
      tb.Ready s (tb.resolveBound x s D) := by
  cases x with
  | bound i => exact ⟨trivial, rfl, trivial⟩
  | term e i d => exact ⟨hx, rfl, ht e i d rfl⟩
  | fixed e sub =>
    simp only [Tables.resolveBound]
    split
    · next k hk =>
      refine ⟨trivial, ?_, trivial⟩
      simp only [Tables.here, Tables.meaning]
      rw [wf.read_eq]; simp only [hk]
    · next hk => exact ⟨trivial, rfl, hk⟩
  | value v k =>
    simp only [Tables.resolveBound]
    split
    · next hw =>
      refine ⟨hx, rfl, ?_⟩
      simp only [Tables.without] at hw
      simp only [Tables.PlaceOK] at hx
      simp only [Tables.Ready]
      have hn := wf.nodes v
      split at hw
      · next hd before own n hv =>
        simp only [hv] at hx ⊢
        simp only [Tables.NodeOK, hv] at hn
        split at hw
        · cases hw
        · next hne =>
          cases before with
          | none => have := hn.2.2.2.1; have := hx.1; omega
          | some b => exact hx.2 (by simp)
      · next hv =>
        split at hx
        · next hv' => exact absurd hv' (hv _ _ _ _)
        · subst hx; simp at hw
    · next w hw =>
      have e := wf.without_ok hx hw
      have hw' : tb.here s D (.value w 0) = tb.here s D (.value v k) := by
        simp only [Tables.here, Tables.meaning, wf.val_zero, e]
      split
      · next i c hf hb =>
        refine ⟨trivial, ?_, trivial⟩
        rw [← hw']
        simp only [Tables.here, Tables.meaning, wf.val_zero, wf.term_fvar hf, Tm.close, Binders.rho_eq, hb, Option.map_some]
      · next hf =>
        refine ⟨wf.placeOK_value s D w, hw', ?_⟩
        simp only [Tables.Ready]
        have hn := wf.nodes w
        split
        · next hv => simp only [Tables.NodeOK, hv] at hn; exact List.length_pos_iff.2 hn.2.1
        · next i hi =>
          refine ⟨trivial, ?_⟩
          cases hb : s.b.binds w with
          | none => rfl
          | some c => exact (hf _ _ hi hb).elim
        · trivial

/-- **`resolve` finds a place of the same term.** -/
theorem Tables.WF.resolve_ok {s : Side} {D : Nat} {x y : At} (hx : tb.PlaceOK s D x) (h : tb.resolve x s D = some y) :
    tb.PlaceOK s D y ∧ tb.here s D y = tb.here s D x ∧ tb.Ready s y := by
  simp only [Tables.resolve, Option.map_eq_some_iff] at h
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := wf.resolveTerm_ok hx hz
  obtain ⟨g1, g2, g3⟩ := wf.resolveBound_ok h1 h3
  exact ⟨g1, g2.trans h2, g3⟩

end

/-! ## What stands there -/

/-- A body's place, under its binder: a value, where the checker bound its variable. -/
def Tables.BodyOK (tb : Tables) (s : Side) (D : Nat) (b : At) (x : Option V) : Prop :=
  tb.PlaceOK (s.under x D) (D + 1) b ∧ ∀ y, x = some y → tb.isOpen y = true ∧ ∃ v, b = .value v 0

abbrev Tables.body (tb : Tables) (s : Side) (D : Nat) (b : At) (x : Option V) : Tm := tb.here (s.under x D) (D + 1) b

/-- Whether `t` is the term that `w` is the head of, at the places of `s` under `D` binders. -/
def Tables.Is (tb : Tables) (s : Side) (D : Nat) (w : View) (t : Tm) : Prop :=
  match w with
  | .leaf (.bound i) => t = .bvar i
  | .leaf (.fvar i) => ∃ v, tb.node v = .fvar i ∧ t = .fvar v
  | .leaf (.leaf l) => t = .leaf l
  | .app f a => tb.PlaceOK s D f ∧ tb.PlaceOK s D a ∧ t = .app (tb.here s D f) (tb.here s D a)
  | .binder k p b x => tb.PlaceOK s D p ∧ tb.BodyOK s D b x ∧ t = .binder k (tb.here s D p) (tb.body s D b x)
  | .letE dep p v b x => tb.PlaceOK s D p ∧ tb.PlaceOK s D v ∧ tb.BodyOK s D b x ∧
      t = .letE dep (tb.here s D p) (tb.here s D v) (tb.body s D b x)
  | .proj p i y => tb.PlaceOK s D y ∧ t = .proj p i (tb.here s D y)
  | .data m y => tb.PlaceOK s D y ∧ t = .data m (tb.here s D y)

section

variable (wf : tb.WF)
include wf

/-- What stands at a place of a closure's term. -/
theorem Tables.WF.viewTerm_term {s : Side} {D : Nat} {e : ExprId} {i d : Nat} {w : View}
    (hx : tb.PlaceOK s D (.term e i d)) (h : tb.viewTerm (.term e i d) e (s.sub i) = some w) :
    tb.Is s D w (tb.here s D (.term e i d)) := by
  obtain ⟨c, hc, hn, hd⟩ := hx
  have ok : ∀ e', tb.PlaceOK s D (.term e' i d) := fun _ => ⟨c, hc, hn, hd⟩
  have ok' : ∀ e', tb.PlaceOK s (D + 1) (.term e' i (d + 1)) := fun _ => ⟨c, hc, hn, by omega⟩
  simp only [Tables.viewTerm, Tables.part, Nat.add_zero] at h
  simp only [Tables.here, Tables.meaning]
  rw [wf.read_eq]
  split at h <;> rename_i he <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [he, Tables.Is, Tables.BodyOK, Tables.body, Side.under, Tm.inst, Tm.close, Tables.here, Tables.meaning, ok, ok',
      and_true, reduceCtorEq, false_implies, implies_true]

theorem Tables.WF.viewTerm_fixed {s : Side} {D : Nat} {e : ExprId} {sub : SubId} {w : View}
    (h : tb.viewTerm (.fixed e sub) e sub = some w) : tb.Is s D w (tb.here s D (.fixed e sub)) := by
  simp only [Tables.viewTerm, Tables.part] at h
  simp only [Tables.here, Tables.meaning]
  rw [wf.read_eq]
  split at h <;> rename_i he <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [he, Tables.Is, Tables.BodyOK, Tables.body, Tables.fixed, Tables.PlaceOK, Tables.here, Tables.meaning,
      wf.read_fixed, and_true, reduceCtorEq, false_implies, implies_true]

omit wf in
theorem Binders.rho_enter (b : Binders) (x : V) (D : Nat) :
    Binders.rho (b.enter x D).vars = fun y => if y = x then some D else Binders.rho b.vars y := by
  funext y
  simp only [Binders.rho, Binders.enter, List.find?_cons]
  by_cases h : y = x
  · simp [h]
  · have : (x == y) = false := by simpa using fun e : x = y => h e.symm
    simp only [this, h, ite_false]

/-- A body in which the checker bound a variable, under its binder. -/
theorem Tables.WF.body_value {s : Side} {D : Nat} (v : V) (x : Option V) :
    (Tm.bind x (tb.term v)).close (Binders.rho s.b.vars) (D + 1) = tb.body s D (.value v 0) x := by
  cases x with
  | none => simp only [Tm.bind, Tables.body, Side.under, Tables.here, Tables.meaning, wf.val_zero]
  | some x =>
    have := Tm.close_only (Binders.rho s.b.vars) x D (tb.term v) 0
    simp only [Nat.add_zero] at this
    simp only [Tm.bind, Tables.body, Side.under, Tables.here, Tables.meaning, wf.val_zero, Binders.rho_enter, this]

omit wf in
/-- Which kind of term it is. -/
def _root_.KernelKey.Tm.tag : Tm → Nat
  | .bvar _ => 0
  | .fvar _ => 1
  | .leaf _ => 2
  | .app .. => 3
  | .binder .. => 4
  | .letE .. => 5
  | .proj .. => 6
  | .data .. => 7
  | .hole => 8

def View.tag : View → Nat
  | .leaf (.bound _) => 0
  | .leaf (.fvar _) => 1
  | .leaf (.leaf _) => 2
  | .app .. => 3
  | .binder .. => 4
  | .letE .. => 5
  | .proj .. => 6
  | .data .. => 7

omit wf in
theorem Tables.Is.tag {s : Side} {D : Nat} {w : View} {t : Tm} (h : tb.Is s D w t) : t.tag = w.tag := by
  cases w with
  | leaf l => cases l with
    | fvar i => obtain ⟨v, _, rfl⟩ := h; rfl
    | _ => simp only [Tables.Is] at h; subst h; rfl
  | app f a => obtain ⟨_, _, rfl⟩ := h; rfl
  | binder k p b x => obtain ⟨_, _, rfl⟩ := h; rfl
  | letE dep p v b x => obtain ⟨_, _, _, rfl⟩ := h; rfl
  | proj p i y => obtain ⟨_, rfl⟩ := h; rfl
  | data m y => obtain ⟨_, rfl⟩ := h; rfl

omit wf in
/-- An application without its last arguments is one without one more, to that one. -/
theorem Tables.val_app {v h : V} {before : Option V} {own : List V} {n k : Nat} {a : V} (hv : tb.node v = .app h before own n)
    (hk : k < own.length) (ha : own[own.length - 1 - k]? = some a) :
    tb.val v k = .app (tb.val v (k + 1)) (tb.term a) := by
  simp only [Tables.val, hv]
  have e : own.length - k = (own.length - (k + 1)) + 1 := by omega
  have ha : own[own.length - (k + 1)]? = some a := by rw [← ha]; congr 1; omega
  rw [e, List.take_add_one, ha]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, Tm.apps, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- **`view` says what stands at a place.** -/
theorem Tables.WF.view_ok {s s' : Side} {D : Nat} {x : At} {w : View} (hx : tb.PlaceOK s D x)
    (hr : tb.Ready s x) (h : tb.view x s D = some (w, s')) : s.After s' ∧ tb.Is s' D w (tb.here s D x) := by
  cases x with
  | bound i =>
    simp only [Tables.view, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.refl s, rfl⟩
  | term e i d =>
    simp only [Tables.view, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨w', hw, rfl, rfl⟩ := h
    exact ⟨.refl s, wf.viewTerm_term hx hw⟩
  | fixed e sub =>
    simp only [Tables.view, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨w', hw, rfl, rfl⟩ := h
    exact ⟨.refl s, wf.viewTerm_fixed hw⟩
  | value v k =>
    have hn := wf.nodes v
    have ok := wf.placeOK_value
    simp only [Tables.view] at h
    simp only [Tables.Ready] at hr
    split at h
    · next hd before own n hv =>
      simp only [hv] at hr
      simp only [Tables.NodeOK, hv] at hn
      simp only [hr, ite_true, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨a, ha, rfl, rfl⟩ := h
      refine ⟨.refl s, ?_⟩
      have e : tb.here s D (.value v k) = .app (tb.here s D (.value v (k + 1))) (tb.here s D (.value a 0)) := by
        simp only [Tables.here, Tables.meaning, tb.val_app hv hr ha, wf.val_zero, Tm.close]
      have more : before = none ∨ k + 1 < own.length → tb.PlaceOK s D (.value v (k + 1)) := fun hm => by
        simp only [Tables.PlaceOK, hv]
        exact ⟨by omega, fun hb => hm.resolve_left hb⟩
      cases before with
      | none => exact ⟨more (.inl rfl), ok s D a, e⟩
      | some b =>
        by_cases hk : k + 1 = own.length
        · simp only [hk, ite_true]
          refine ⟨ok s D b, ok s D a, e.trans ?_⟩
          congr 1
          simp only [Tables.here, Tables.meaning, wf.val_zero]
          simp only [Tables.val, hv, hk, Nat.sub_self, List.take_zero, List.map_nil, Tm.apps, List.foldl_nil, Option.getD_some]
        · simp only [hk, ite_false]
          exact ⟨more (.inr (by omega)), ok s D a, e⟩
    · next l hv =>
      simp only [hv] at hr
      subst hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨.refl s, ?_⟩
      simp only [Tables.Is, Tables.here, Tables.meaning, wf.val_zero]
      rw [wf.term_eq]; simp only [hv, Tm.close]
    · next i hv =>
      simp only [hv] at hr
      obtain ⟨rfl, hb⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨.refl s, v, hv, ?_⟩
      simp only [Tables.here, Tables.meaning, wf.val_zero, wf.term_fvar hv, Tm.close, Binders.rho_eq, hb, Option.map_none]
    · cases h
    · next p i y hv =>
      simp only [hv] at hr
      subst hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨.refl s, ok s D y, ?_⟩
      simp only [Tables.here, Tables.meaning, wf.val_zero]
      rw [wf.term_eq]; simp only [hv, Tm.close]
    · next m y hv =>
      simp only [hv] at hr
      subst hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨.refl s, ok s D y, ?_⟩
      simp only [Tables.here, Tables.meaning, wf.val_zero]
      rw [wf.term_eq]; simp only [hv, Tm.close]
    · next k y dom body hv =>
      simp only [hv] at hr
      subst hr
      simp only [Tables.NodeOK, hv] at hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨.refl s, ok s D dom, ⟨ok _ _ body, fun z hz => ⟨(hn.2.2.2.2 z hz).1, body, rfl⟩⟩, ?_⟩
      rw [← wf.body_value]
      simp only [Tables.here, Tables.meaning, wf.val_zero]
      rw [wf.term_eq]; simp only [hv, Tm.close]
    · next y ty val body hv =>
      simp only [hv] at hr
      subst hr
      simp only [Tables.NodeOK, hv] at hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨.refl s, ok s D ty, ok s D val, ⟨ok _ _ body, fun z hz => by cases hz; exact ⟨hn.2.2.2.2.2.2.1, body, rfl⟩⟩, ?_⟩
      rw [← wf.body_value]
      simp only [Tables.here, Tables.meaning, wf.val_zero]
      rw [wf.term_eq]; simp only [hv, Tm.close]
    · next e env sub hv =>
      simp only [hv] at hr
      subst hr
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨w', hw, rfl, rfl⟩ := h
      -- The closure entered: its term is the value's.
      let c : Entered := ⟨env, sub, s.b.now, D⟩
      let s' : Side := { s with closures := s.closures.push c }
      have hc : s'.closures[s.closures.size]? = some c := by simp [s']
      have after : s.After s' := by
        refine ⟨⟨by simp [s'], fun i hi => ?_, .refl _⟩, rfl, rfl⟩
        simp only [s', Array.getElem?_push]
        rw [ite_eq_right (by omega)]
      have hsub : s'.sub s.closures.size = sub := by simp only [Side.sub, hc, Option.map_some, Option.getD_some, c]
      have henv : s'.env s.closures.size = env := by simp only [Side.env, hc, Option.map_some, Option.getD_some, c]
      refine ⟨after, ?_⟩
      have hv' : tb.here s D (.value v 0) = tb.here s' D (.term e s.closures.size 0) := by
        simp only [Tables.here, Tables.meaning, wf.val_zero, hsub, henv]
        rw [wf.term_eq]; simp only [hv, s']
      rw [hv']
      exact wf.viewTerm_term ⟨c, hc, rfl, rfl⟩ (hsub.symm ▸ hw)

end

/-! ## The comparison -/

section

variable {K : Type}

/-- **What the comparison asks of keys:** the keys of two values, asked for one after the other, are one exactly if their terms are. `Inv`
is what the checker's keeps have to be like, and `Le n` how they grow: by terms less than `n` high alone, so that no comparison adds the
term that it's about. -/
structure Tables.KeyOK (tb : Tables) (key : V → K → Option (V × K)) (Inv : K → Prop) (Le : Nat → K → K → Prop) : Prop where
  refl : ∀ {n ks}, Le n ks ks
  trans : ∀ {n a b c}, Le n a b → Le n b c → Le n a c
  mono : ∀ {n m a b}, n ≤ m → Le n a b → Le m a b
  two : ∀ {ks v k ks₁ w l ks₂}, Inv ks → key v ks = some (k, ks₁) → key w ks₁ = some (l, ks₂) →
    Inv ks₂ ∧ Le (max (tb.term v).height (tb.term w).height + 1) ks ks₂ ∧ (k = l ↔ tb.term v = tb.term w)

/-- A comparison that goes on under `D` binders. -/
structure Tables.Inv (tb : Tables) (KInv : K → Prop) (st : State K) (D : Nat) : Prop where
  a : st.a.b.OK tb D
  b : st.b.b.OK tb D
  equal : ∀ p ∈ st.equal, tb.PairOK st.a st.b p
  keys : KInv st.keys

/-- What a part of the comparison leaves, that was asked whether the terms `t` and `u` are one and said `r`; it added keys of terms less
than `n` high alone. -/
structure Tables.Said (tb : Tables) (KInv : K → Prop) (Le : Nat → K → K → Prop) (n D : Nat) (st st' : State K) (r : Bool) (t u : Tm) :
    Prop where
  inv : tb.Inv KInv st' D
  a : st.a.After st'.a
  b : st.b.After st'.b
  keys : Le n st.keys st'.keys
  iff : r = true ↔ t = u

/-- A comparison of places that says yes exactly where they hold one term. -/
def Tables.CompareOK (tb : Tables) (KInv : K → Prop) (Le : Nat → K → K → Prop) (rec : Compare K) : Prop :=
  ∀ {x y D st r st'}, tb.Inv KInv st D → tb.PlaceOK st.a D x → tb.PlaceOK st.b D y → rec x y D st = some (r, st') →
    tb.Said KInv Le (max (tb.here st.a D x).height (tb.here st.b D y).height + 1) D st st' r (tb.here st.a D x) (tb.here st.b D y)

variable {key : V → K → Option (V × K)} {KInv : K → Prop} {Le : Nat → K → K → Prop} {rec : Compare K} {n : Nat}

/-- The same binder entered on a side that went on and came back. -/
theorem Side.After.under {s s' : Side} (h : s.After s') {D : Nat} {b : At} {x : Option V} (hb : tb.BodyOK s D b x) :
    tb.BodyOK s' D b x ∧ tb.body s' D b x = tb.body s D b x := by
  obtain ⟨hp, hx⟩ := hb
  cases x with
  | none => exact ⟨⟨h.placeOK hp, hx⟩, h.here hp⟩
  | some x =>
    obtain ⟨v, rfl⟩ := (hx x rfl).2
    exact ⟨⟨hp, hx⟩, by simp only [Tables.body, Side.under, Tables.here, Tables.meaning, Binders.rho_enter, h.vars]⟩

theorem Tables.Is.after {s s' : Side} (h : s.After s') {D : Nat} {w : View} {t : Tm} (hw : tb.Is s D w t) : tb.Is s' D w t := by
  cases w with
  | leaf l => cases l <;> exact hw
  | app f a =>
    obtain ⟨hf, ha, rfl⟩ := hw
    exact ⟨h.placeOK hf, h.placeOK ha, by rw [h.here hf, h.here ha]⟩
  | binder k p b x =>
    obtain ⟨hp, hb, rfl⟩ := hw
    exact ⟨h.placeOK hp, (h.under hb).1, by rw [h.here hp, (h.under hb).2]⟩
  | letE dep p v b x =>
    obtain ⟨hp, hv, hb, rfl⟩ := hw
    exact ⟨h.placeOK hp, h.placeOK hv, (h.under hb).1, by rw [h.here hp, h.here hv, (h.under hb).2]⟩
  | proj p i y =>
    obtain ⟨hy, rfl⟩ := hw
    exact ⟨h.placeOK hy, by rw [h.here hy]⟩
  | data m y =>
    obtain ⟨hy, rfl⟩ := hw
    exact ⟨h.placeOK hy, by rw [h.here hy]⟩

theorem andThen_some {r : Option (Bool × State K)} {f : State K → Option (Bool × State K)} {q : Bool} {st' : State K}
    (h : andThen r f = some (q, st')) :
    ∃ p st, r = some (p, st) ∧ (p = true ∧ f st = some (q, st') ∨ p = false ∧ q = false ∧ st' = st) := by
  simp only [andThen, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p, st⟩, hr, h⟩ := h
  refine ⟨p, st, hr, ?_⟩
  cases p with
  | true => exact .inl ⟨rfl, by simpa using h⟩
  | false => simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h; exact .inr ⟨rfl, h.1.symm, h.2.symm⟩

theorem Side.under_ok {s : Side} {D : Nat} (hs : s.b.OK tb D) {b : At} {x : Option V} (hb : tb.BodyOK s D b x) :
    (s.under x D).b.OK tb (D + 1) := by
  cases x with
  | none => exact hs.more
  | some x => exact hs.enter (hb.2 x rfl).1

theorem Side.keeps_under (s : Side) (x : Option V) (D : Nat) : s.Keeps (s.under x D) := by
  cases x with
  | none => exact .refl s
  | some x => exact ⟨Nat.le_refl _, fun _ _ => rfl, Binders.keeps_enter x D⟩

/-- Back from under a binder, a side is where it was. -/
theorem Side.After.back {s s' : Side} {x : Option V} {D : Nat} (h : (s.under x D).After s') : s.After (s'.back x s.b.now) := by
  cases x with
  | none => exact h
  | some x =>
    have hv : s'.b.vars = ⟨x, D, s.b.entered + 1⟩ :: s.b.vars := h.vars
    refine ⟨⟨h.keeps.size, h.keeps.closures, Binders.keeps_same ?_ ?_⟩, ?_, rfl⟩
    · simp only [Side.back, Binders.leave, hv, List.tail_cons]
    · have := h.keeps.b.entered
      simp only [Side.under, Binders.enter] at this
      simp only [Side.back, Binders.leave]
      omega
    · simp only [Side.back, Binders.leave, hv, List.tail_cons]

theorem Side.keeps_back {s : Side} {D : Nat} (hs : s.b.OK tb D) (x : Option V) (outer : Nat) : s.Keeps (s.back x outer) := by
  cases x with
  | none => exact .refl s
  | some x => exact ⟨Nat.le_refl _, fun _ _ => rfl, Binders.keeps_leave hs outer⟩

/-- `same_under`: two bodies are one term under their binders. -/
theorem sameUnder_ok (hrec : tb.CompareOK KInv Le rec) {x y : At} {v w : Option V} {D : Nat} {st st' : State K} {r : Bool}
    (hst : tb.Inv KInv st D) (hx : tb.BodyOK st.a D x v) (hy : tb.BodyOK st.b D y w)
    (h : sameUnder rec x v y w D st = some (r, st')) :
    tb.Said KInv Le (max (tb.body st.a D x v).height (tb.body st.b D y w).height + 1) D st st' r (tb.body st.a D x v)
      (tb.body st.b D y w) := by
  simp only [sameUnder, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨q, st₁⟩, h, rfl, rfl⟩ := h
  have under : tb.Inv KInv { st with a := st.a.under v D, b := st.b.under w D } (D + 1) :=
    ⟨Side.under_ok hst.a hx, Side.under_ok hst.b hy,
      fun p hp => (hst.equal p hp).keeps (st.a.keeps_under v D) (st.b.keeps_under w D), hst.keys⟩
  have := hrec under hx.1 hy.1 h
  have ha := this.a.back
  have hb := this.b.back
  exact {
    inv := ⟨ha.ok hst.a, hb.ok hst.b, fun p hp =>
      (this.inv.equal p hp).keeps (Side.keeps_back this.inv.a v _) (Side.keeps_back this.inv.b w _), this.inv.keys⟩
    a := ha
    b := hb
    keys := this.keys
    iff := this.iff }

variable (hkey : tb.KeyOK key KInv Le)
include hkey

theorem Tables.Inv.said {st : State K} {D : Nat} (h : tb.Inv KInv st D) {r : Bool} {t u : Tm} (e : r = true ↔ t = u) :
    tb.Said KInv Le n D st st r t u := ⟨h, .refl _, .refl _, hkey.refl, e⟩

theorem Tables.Said.mono {st st' : State K} {D m : Nat} {r : Bool} {t u : Tm} (h : tb.Said KInv Le n D st st' r t u) (hm : n ≤ m) :
    tb.Said KInv Le m D st st' r t u := ⟨h.inv, h.a, h.b, hkey.mono hm h.keys, h.iff⟩

theorem Tables.Said.after {st st₁ st₂ : State K} {D : Nat} {r r' : Bool} {t u t' u' : Tm} (h : tb.Said KInv Le n D st st₁ r t u)
    (g : tb.Said KInv Le n D st₁ st₂ r' t' u') : st.a.After st₂.a ∧ st.b.After st₂.b ∧ Le n st.keys st₂.keys :=
  ⟨h.a.trans g.a, h.b.trans g.b, hkey.trans h.keys g.keys⟩

/-- Two parts, the second asked where the first says yes: the whole is one term exactly if both are. -/
theorem andThen_ok {st st' : State K} {D : Nat} {r : Bool} {t u t' u' : Tm} {first : Option (Bool × State K)}
    {second : State K → Option (Bool × State K)}
    (h1 : ∀ {p st₁}, first = some (p, st₁) → tb.Said KInv Le n D st st₁ p t u)
    (h2 : ∀ {q st₁ st₂}, st.a.After st₁.a → st.b.After st₁.b → tb.Inv KInv st₁ D → second st₁ = some (q, st₂) →
      tb.Said KInv Le n D st₁ st₂ q t' u')
    (h : andThen first second = some (r, st')) : tb.Said KInv Le n D st st' r (.app t t') (.app u u') := by
  obtain ⟨p, st₁, hf, h⟩ := andThen_some h
  have s1 := h1 hf
  rcases h with ⟨rfl, hs⟩ | ⟨rfl, rfl, rfl⟩
  · have s2 := h2 s1.a s1.b s1.inv hs
    obtain ⟨ga, gb, gk⟩ := s1.after hkey s2
    refine ⟨s2.inv, ga, gb, gk, ?_⟩
    rw [s2.iff, Tm.app.injEq]
    exact ⟨fun h => ⟨s1.iff.1 rfl, h⟩, fun h => h.2⟩
  · refine ⟨s1.inv, s1.a, s1.b, s1.keys, ?_⟩
    rw [Tm.app.injEq]
    exact ⟨fun h => (by cases h), fun h => s1.iff.2 h.1⟩

omit hkey in
/-- The same answer to a question of other terms that are one exactly where these are. -/
theorem Tables.Said.congr {st st' : State K} {D : Nat} {r : Bool} {t u t' u' : Tm} (h : tb.Said KInv Le n D st st' r t u)
    (e : t = u ↔ t' = u') : tb.Said KInv Le n D st st' r t' u' := ⟨h.inv, h.a, h.b, h.keys, h.iff.trans e⟩

/-- **The `match` of `same_parts`:** what stands at two places is one term exactly if it says so. (It adds keys of lower terms alone.) -/
theorem sameViews_ok (wf : tb.WF) (hrec : tb.CompareOK KInv Le rec) {x y : View} {D : Nat} {st st' : State K} {r : Bool} {t u : Tm}
    (hst : tb.Inv KInv st D) (hx : tb.Is st.a D x t) (hy : tb.Is st.b D y u) (h : sameViews rec x y D st = some (r, st')) :
    tb.Said KInv Le (max t.height u.height) D st st' r t u := by
  -- Two that say no at once.
  have no : some (false, st) = some (r, st') → t ≠ u → tb.Said KInv Le (max t.height u.height) D st st' r t u := fun h hne => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hst.said hkey (by simp [hne])
  have other : x.tag ≠ y.tag → t ≠ u := fun hne e => hne (by rw [← hx.tag, ← hy.tag, e])
  cases x with
  | leaf l =>
    cases y with
    | leaf m =>
      simp only [sameViews, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine hst.said hkey ?_
      rw [decide_eq_true_iff]
      cases l with
      | bound i =>
        cases m with
        | bound j =>
          simp only [Tables.Is] at hx hy
          simp only [hx, hy, ViewLeaf.bound.injEq, Tm.bvar.injEq]
        | _ => simpa using other (by simp [View.tag])
      | fvar i =>
        cases m with
        | fvar j =>
          obtain ⟨v, hv, rfl⟩ := hx
          obtain ⟨w, hw, rfl⟩ := hy
          simp only [ViewLeaf.fvar.injEq, Tm.fvar.injEq]
          have hn := wf.nodes w
          simp only [Tables.NodeOK, hw] at hn
          exact ⟨fun e => hn.2 v (e ▸ hv), fun e => by subst e; rw [hv] at hw; cases hw; rfl⟩
        | _ => simpa using other (by simp [View.tag])
      | leaf l =>
        cases m with
        | leaf m =>
          simp only [Tables.Is] at hx hy
          simp only [hx, hy, ViewLeaf.leaf.injEq, Tm.leaf.injEq]
        | _ => simpa using other (by simp [View.tag])
    | _ => exact no h (other (by cases l <;> simp [View.tag]))
  | app f a =>
    cases y with
    | app g b =>
      obtain ⟨hf, ha, rfl⟩ := hx
      obtain ⟨hg, hb, rfl⟩ := hy
      have both := andThen_ok hkey (t' := tb.here st.a D f) (u' := tb.here st.b D g)
        (n := max (Tm.app (tb.here st.a D f) (tb.here st.a D a)).height (Tm.app (tb.here st.b D g) (tb.here st.b D b)).height)
        (fun h => (hrec hst ha hb h).mono hkey (by simp only [Tm.height]; omega)) (fun ga gb hi h => by
          have := hrec hi (ga.placeOK hf) (gb.placeOK hg) h
          rw [ga.here hf, gb.here hg] at this
          exact this.mono hkey (by simp only [Tm.height]; omega)) h
      exact both.congr (by simp only [Tm.app.injEq, and_comm])
    | leaf l => exact no h (other (by cases l <;> simp [View.tag]))
    | _ => exact no h (other (by simp [View.tag]))
  | binder k p b v =>
    cases y with
    | binder l q c w =>
      obtain ⟨hp, hb, rfl⟩ := hx
      obtain ⟨hq, hc, rfl⟩ := hy
      simp only [sameViews] at h
      split at h
      · next hk =>
        subst hk
        have both := andThen_ok hkey (t' := tb.body st.a D b v) (u' := tb.body st.b D c w)
          (n := max (Tm.binder k (tb.here st.a D p) (tb.body st.a D b v)).height
            (Tm.binder k (tb.here st.b D q) (tb.body st.b D c w)).height)
          (fun h => (hrec hst hp hq h).mono hkey (by simp only [Tm.height]; omega)) (fun ga gb hi h => by
            have := sameUnder_ok hrec hi (ga.under hb).1 (gb.under hc).1 h
            rw [(ga.under hb).2, (gb.under hc).2] at this
            exact this.mono hkey (by simp only [Tm.height]; omega)) h
        exact both.congr (by simp only [Tm.app.injEq, Tm.binder.injEq, true_and])
      · next hk => exact no h (by simp [hk])
    | leaf l => exact no h (other (by cases l <;> simp [View.tag]))
    | _ => exact no h (other (by simp [View.tag]))
  | letE dep p x b v =>
    cases y with
    | letE pend q y c w =>
      obtain ⟨hp, hx, hb, rfl⟩ := hx
      obtain ⟨hq, hy, hc, rfl⟩ := hy
      simp only [sameViews] at h
      split at h
      · next hk =>
        subst hk
        have both := andThen_ok hkey (t' := .app (tb.here st.a D x) (tb.body st.a D b v))
          (u' := .app (tb.here st.b D y) (tb.body st.b D c w))
          (n := max (Tm.letE dep (tb.here st.a D p) (tb.here st.a D x) (tb.body st.a D b v)).height
            (Tm.letE dep (tb.here st.b D q) (tb.here st.b D y) (tb.body st.b D c w)).height)
          (fun h => (hrec hst hp hq h).mono hkey (by simp only [Tm.height]; omega)) (fun ga gb hi h => by
            refine andThen_ok hkey (fun h => ?_) (fun ga' gb' hi h => ?_) h
            · have := hrec hi (ga.placeOK hx) (gb.placeOK hy) h
              rw [ga.here hx, gb.here hy] at this
              exact this.mono hkey (by simp only [Tm.height]; omega)
            · have ga := ga.trans ga'
              have gb := gb.trans gb'
              have := sameUnder_ok hrec hi (ga.under hb).1 (gb.under hc).1 h
              rw [(ga.under hb).2, (gb.under hc).2] at this
              exact this.mono hkey (by simp only [Tm.height]; omega)) h
        exact both.congr (by simp only [Tm.app.injEq, Tm.letE.injEq, true_and])
      · next hk => exact no h (by simp [hk])
    | leaf l => exact no h (other (by cases l <;> simp [View.tag]))
    | _ => exact no h (other (by simp [View.tag]))
  | proj p i x =>
    cases y with
    | proj q j y =>
      obtain ⟨hx, rfl⟩ := hx
      obtain ⟨hy, rfl⟩ := hy
      simp only [sameViews] at h
      split at h
      · next hk => exact ((hrec hst hx hy h).congr (by simp [hk])).mono hkey (by simp only [Tm.height]; omega)
      · next hk => exact no h (by simpa using fun e e' => (hk ⟨e, e'⟩).elim)
    | leaf l => exact no h (other (by cases l <;> simp [View.tag]))
    | _ => exact no h (other (by simp [View.tag]))
  | data m x =>
    cases y with
    | data n y =>
      obtain ⟨hx, rfl⟩ := hx
      obtain ⟨hy, rfl⟩ := hy
      simp only [sameViews] at h
      split at h
      · next hk => exact ((hrec hst hx hy h).congr (by simp [hk])).mono hkey (by simp only [Tm.height]; omega)
      · next hk => exact no h (by simp [hk])
    | leaf l => exact no h (other (by cases l <;> simp [View.tag]))
    | _ => exact no h (other (by simp [View.tag]))

end

/-! ## A place that isn't a bound variable's holds none -/

theorem _root_.KernelKey.Tm.tag_inst {σ : Nat → Tm} {d : Nat} : ∀ {t : Tm}, t.tag ≠ 0 → (t.inst σ d).tag = t.tag
  | .bvar _, h => (h rfl).elim
  | .fvar _, _ | .hole, _ | .leaf _, _ | .app .., _ | .binder .., _ | .letE .., _ | .proj .., _ | .data .., _ => rfl

/-- Binding variables makes no term a bound variable but one of those. -/
theorem _root_.KernelKey.Tm.tag_close {ρ : V → Option Nat} {d : Nat} : ∀ {t : Tm}, t.tag ≠ 0 → (∀ x, t = .fvar x → ρ x = none) →
    (t.close ρ d).tag ≠ 0
  | .bvar _, h, _ => (h rfl).elim
  | .fvar x, _, h => by simp only [Tm.close, h x rfl]; simp [Tm.tag]
  | .hole, _, _ | .leaf _, _, _ | .app .., _, _ | .binder .., _, _ | .letE .., _, _ | .proj .., _, _ | .data .., _, _ => by
    simp [Tm.close, Tm.tag]

theorem _root_.KernelKey.Tm.tag_apps {f : Tm} : ∀ {args : List Tm}, args ≠ [] → (Tm.apps f args).tag = 3
  | [], h => (h rfl).elim
  | [_], _ => rfl
  | a :: b :: as, _ => Tm.tag_apps (f := .app f a) (args := b :: as) (by simp)

section

variable (wf : tb.WF)
include wf

theorem Tables.WF.tag_read {e : ExprId} (h : ∀ i, tb.shape e ≠ .bvar i) (sub : SubId) :
    (tb.read e sub).tag ≠ 0 ∧ (tb.read e sub).tag ≠ 1 := by
  rw [wf.read_eq]
  split
  · next i hi => exact (h i hi).elim
  all_goals simp [Tm.tag]

/-- Of a value's term that is a free variable, the value is that variable. -/
theorem Tables.WF.tag_term (v : V) : (tb.term v).tag ≠ 0 ∧ ∀ x, tb.term v = .fvar x → ∃ i, tb.node v = .fvar i ∧ x = v := by
  have hn := wf.nodes v
  rw [wf.term_eq]
  unfold Tables.NodeOK at hn
  split
  · exact ⟨by simp [Tm.tag], by simp⟩
  · next i hv => exact ⟨by simp [Tm.tag], fun x hx => ⟨i, hv, by cases hx; rfl⟩⟩
  · exact ⟨by simp [Tm.tag], by simp⟩
  · next hd before own n hv =>
    simp only [hv] at hn
    have ht := Tm.tag_apps (f := tb.term (before.getD hd)) (args := own.map tb.term) (by simpa using hn.2.1)
    exact ⟨by omega, fun x hx => by rw [hx] at ht; simp [Tm.tag] at ht⟩
  · exact ⟨by simp [Tm.tag], by simp⟩
  · exact ⟨by simp [Tm.tag], by simp⟩
  · next e env sub hv =>
    simp only [hv] at hn
    obtain ⟨h0, h1⟩ := wf.tag_read hn.1 sub
    have hi := Tm.tag_inst (σ := tb.around env) (d := 0) h0
    exact ⟨by omega, fun x hx => by rw [hx] at hi; exact (h1 hi.symm).elim⟩
  · exact ⟨by simp [Tm.tag], by simp⟩
  · exact ⟨by simp [Tm.tag], by simp⟩

theorem Tables.WF.not_bound {s : Side} {D : Nat} {x : At} (hr : tb.Ready s x) (hb : ∀ i, x ≠ .bound i) (j : Nat) :
    tb.here s D x ≠ .bvar j := by
  suffices h : (tb.here s D x).tag ≠ 0 from fun e => h (by rw [e]; rfl)
  cases x with
  | bound i => exact (hb i rfl).elim
  | fixed e sub => exact (wf.tag_read hr sub).1
  | term e i d =>
    obtain ⟨h0, h1⟩ := wf.tag_read hr (s.sub i)
    have hi := Tm.tag_inst (σ := tb.around (s.env i)) (d := d) h0
    exact Tm.tag_close (by omega) fun x hx => by rw [hx] at hi; exact (h1 hi.symm).elim
  | value v k =>
    simp only [Tables.Ready] at hr
    simp only [Tables.here, Tables.meaning]
    split at hr
    · next hd before own n hv =>
      obtain ⟨a, ha⟩ : ∃ a, own[own.length - 1 - k]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [tb.val_app hv hr ha]
      simp [Tm.close, Tm.tag]
    · next i hv =>
      obtain ⟨rfl, hf⟩ := hr
      rw [wf.val_zero, wf.term_fvar hv]
      simp only [Tm.close, Binders.rho_eq, hf, Option.map_none]
      simp [Tm.tag]
    · next hv =>
      subst hr
      rw [wf.val_zero]
      refine Tm.tag_close (wf.tag_term v).1 fun x hx => ?_
      obtain ⟨i, hi, _⟩ := (wf.tag_term v).2 x hx
      exact (hv i hi).elim

end

/-! ## The whole comparison -/

section

variable {K : Type} {key : V → K → Option (V × K)} {KInv : K → Prop} {Le : Nat → K → K → Prop} {rec : Compare K}

/-- `same_parts`: two places by their parts, or by a pair found before. -/
theorem Tables.WF.sameParts_ok (wf : tb.WF) (hkey : tb.KeyOK key KInv Le) (hrec : tb.CompareOK KInv Le rec) {x y : At} {D : Nat}
    {st st' : State K} {r : Bool} (hst : tb.Inv KInv st D) (hx : tb.PlaceOK st.a D x) (hy : tb.PlaceOK st.b D y)
    (rx : tb.Ready st.a x) (ry : tb.Ready st.b y) (h : tb.sameParts rec x y D st = some (r, st')) :
    tb.Said KInv Le (max (tb.here st.a D x).height (tb.here st.b D y).height) D st st' r (tb.here st.a D x) (tb.here st.b D y) := by
  simp only [Tables.sameParts] at h
  split at h
  · -- The pair was found equal before.
    next hc =>
    simp only [Bool.and_eq_true] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨hst.a, hst.b, hst.equal, hst.keys⟩, .refl _, .refl _, hkey.refl, ?_⟩
    have hp := hst.equal _ (Std.HashSet.mem_iff_contains.2 hc.2)
    have := hp.same D (tb.fits hst.a hx) (tb.fits hst.b hy) fun hne => by
      simp only [Tables.places] at hne ⊢
      rw [ite_eq_right hne]
    rw [wf.here_from hst.a hx, wf.here_from hst.b hy]
    simpa [Tables.places] using this
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨vx, a⟩, hvx, ⟨vy, b⟩, hvy, ⟨same, st₁⟩, hs, rfl, rfl⟩ := h
    obtain ⟨ha, ia⟩ := wf.view_ok hx rx hvx
    obtain ⟨hb, ib⟩ := wf.view_ok hy ry hvy
    have inv : tb.Inv KInv { st with steps := st.steps + 1, a, b } D :=
      ⟨ha.ok hst.a, hb.ok hst.b, fun p hp => (hst.equal p hp).keeps ha.keeps hb.keeps, hst.keys⟩
    have said := sameViews_ok hkey wf hrec inv ia ib hs
    have ga := ha.trans said.a
    have gb := hb.trans said.b
    split
    · next hk =>
      simp only [Bool.and_eq_true] at hk
      refine ⟨⟨said.inv.a, said.inv.b, fun p hp => ?_, said.inv.keys⟩, ga, gb, said.keys, said.iff⟩
      rcases Std.HashSet.mem_insert.1 hp with e | hp
      · rw [beq_iff_eq] at e
        subst e
        exact (wf.pairOK hst.a hst.b hx hy (said.iff.1 hk.1)).keeps ga.keeps gb.keeps
      · exact said.inv.equal p hp
    · exact ⟨said.inv, ga, gb, said.keys, said.iff⟩

/-- What `mk_apps` gives, in as many parts as it takes, is what was asked for. -/
theorem Tables.WF.mkSpine_ok (wf : tb.WF) : ∀ {args : List V} {f k : V}, tb.mkSpine f args = some k →
    tb.term k = .apps (tb.term f) (args.map tb.term) := by
  intro args
  induction hn : args.length using Nat.strongRecOn generalizing args with
  | _ n ih =>
    intro f k h
    rw [Tables.mkSpine] at h
    split at h
    · next e => cases h; rw [e]; rfl
    · next e =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      have less : (args.drop spinePart).length < n := by
        have : 0 < args.length := List.length_pos_iff.2 e
        simp only [List.length_drop, spinePart]
        omega
      have first : tb.term g = .apps (tb.term f) ((args.take spinePart).map tb.term) := by
        simp only [Tables.mkApps, Option.bind_eq_some_iff] at hg
        obtain ⟨g', _, hg⟩ := hg
        split at hg
        · next hd before own m hv =>
          split at hg
          · next e =>
            obtain ⟨rfl, rfl⟩ := e
            cases hg
            rw [wf.term_eq]; simp only [hv]
          · cases hg
        · cases hg
      rw [ih _ less rfl h, first, Tm.apps, Tm.apps, Tm.apps, ← List.foldl_append, ← List.map_append, List.take_append_drop]

/-- **The value that `eval` gives a term without loose variables stands for it.** -/
theorem Tables.WF.eval_ok (wf : tb.WF) {sub : SubId} (e : ExprId) : ∀ {args : List V} {v : V}, tb.range e = 0 →
    tb.eval sub e args = some v → tb.term v = .apps (tb.read e sub) (args.map tb.term) := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    intro args v hr h
    have hs := wf.shapes e
    rw [Tables.eval] at h
    rw [wf.read_eq]
    simp only [Tables.ShapeOK] at hs
    -- A binder's value, which has no environment, is its term.
    have closure {k : V} (hk : tb.mkClosure e sub = some k) : tb.term k = tb.read e sub := by
      simp only [Tables.mkClosure, Option.bind_eq_some_iff] at hk
      obtain ⟨k', _, hk⟩ := hk
      split at hk
      · next hv =>
        cases hk
        rw [wf.term_eq]
        simp only [hv]
        exact Tm.inst_below _ _ 0 (hr ▸ wf.below_read sub e)
      · cases hk
    split at h <;> rename_i he <;> simp only [he] at hs ⊢
    · next f a =>
      split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨x, hx, h⟩ := h
        have hx := ih a hs.2.1 (by omega) hx
        rw [ih f hs.1 (by omega) h, List.map_cons, hx]
        rfl
      · cases h
    · cases h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨f, hf, h⟩ := h
      rw [wf.mkSpine_ok h]
      simp only [Tables.mkLeaf, Option.bind_eq_some_iff] at hf
      obtain ⟨f', _, hf⟩ := hf
      split at hf
      · next hv => cases hf; rw [wf.term_eq]; simp only [hv]
      · cases hf
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨f, hf, h⟩ := h
      rw [wf.mkSpine_ok h, closure hf, wf.read_eq]; simp only [he]
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨f, hf, h⟩ := h
      rw [wf.mkSpine_ok h, closure hf, wf.read_eq]; simp only [he]
    · next s i x =>
      split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨f, ⟨y, hy, hf⟩, h⟩ := h
        rw [wf.mkSpine_ok h]
        simp only [Tables.mkProj, Option.bind_eq_some_iff] at hf
        obtain ⟨f', _, hf⟩ := hf
        split at hf
        · next hv => cases hf; rw [wf.term_eq]; simp only [hv, ih x hs.1 (by omega) hy]; rfl
        · cases hf
      · cases h
    · next m x =>
      split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨f, ⟨y, hy, hf⟩, h⟩ := h
        rw [wf.mkSpine_ok h]
        simp only [Tables.mkData, Option.bind_eq_some_iff] at hf
        obtain ⟨f', _, hf⟩ := hf
        split at hf
        · next hv => cases hf; rw [wf.term_eq]; simp only [hv, ih x hs.1 (by omega) hy]; rfl
        · cases hf
      · cases h

/-- The value of a place that names no variable bound around it stands for what is there. -/
theorem Tables.WF.valueAt_ok (wf : tb.WF) {s : Side} {D : Nat} (hs : s.b.OK tb D) {x : At} {v : V} (h : tb.isClosed x s = true)
    (hv : tb.valueAt x = some v) : tb.here s D x = tb.term v := by
  cases x with
  | value w k =>
    simp only [Tables.isClosed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨rfl, h⟩ := h
    cases hv
    exact wf.here_closed hs h
  | fixed e sub => exact (wf.eval_ok e (by simpa [Tables.isClosed] using h) hv).symm
  | term | bound => simp [Tables.isClosed] at h

/-- `same_at`, given one that's right for what it asks in turn. -/
theorem Tables.WF.sameAtStep_ok (wf : tb.WF) (hkey : tb.KeyOK key KInv Le) (hrec : tb.CompareOK KInv Le rec) :
    tb.CompareOK KInv Le (tb.sameAtStep key rec) := by
  intro x y D st r st' hst hx hy h
  simp only [Tables.sameAtStep, Option.bind_eq_some_iff] at h
  obtain ⟨x', hx', y', hy', h⟩ := h
  obtain ⟨ox, ex, rx⟩ := wf.resolve_ok hx hx'
  obtain ⟨oy, ey, ry⟩ := wf.resolve_ok hy hy'
  rw [← ex, ← ey]
  have parts : tb.sameParts rec x' y' D st = some (r, st') →
      tb.Said KInv Le (max (tb.here st.a D x').height (tb.here st.b D y').height + 1) D st st' r (tb.here st.a D x') (tb.here st.b D y') :=
    fun h => (wf.sameParts_ok hkey hrec hst ox oy rx ry h).mono hkey (Nat.le_succ _)
  split at h
  · next i j =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hst.said hkey (by simp only [decide_eq_true_eq, Tables.here, Tables.meaning, Tm.bvar.injEq])
  · next i hne =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine hst.said hkey ?_
    simp only [Bool.false_eq_true, false_iff]
    exact fun e => wf.not_bound ry (fun j hj => hne j hj) i e.symm
  · next i hne =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine hst.said hkey ?_
    simp only [Bool.false_eq_true, false_iff]
    exact fun e => wf.not_bound rx (fun j hj => hne j hj) i e
  · split at h
    · next he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hst.said hkey (by cases he; simp [Tables.here, Tables.meaning])
    · exact parts h
  · split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v, hv, w, hw, ⟨k, ks₁⟩, hk, ⟨l, ks₂⟩, hl, rfl, rfl⟩ := h
      obtain ⟨inv, le, e⟩ := hkey.two hst.keys hk hl
      rw [wf.valueAt_ok hst.a hc.1 hv, wf.valueAt_ok hst.b hc.2 hw]
      exact ⟨⟨hst.a, hst.b, hst.equal, inv⟩, .refl _, .refl _, le, by rw [decide_eq_true_iff, e]⟩
    · exact parts h

theorem Tables.WF.sameAt_ok (wf : tb.WF) (hkey : tb.KeyOK key KInv Le) : ∀ n, tb.CompareOK KInv Le (tb.sameAt key n)
  | 0 => fun _ _ _ h => by simp [Tables.sameAt] at h
  | n + 1 => wf.sameAtStep_ok hkey (wf.sameAt_ok hkey n)

/-- **The comparison says yes exactly where the two values stand for one term**, whatever the session's tables are, however many steps
it takes, and whatever keys were found before. What it adds to these are keys of terms lower than the two. -/
theorem Tables.WF.sameTerm_iff (wf : tb.WF) (hkey : tb.KeyOK key KInv Le) {n : Nat} {v w : V} {ks ks' : K} {r : Bool}
    (hv : ∀ i, tb.node v ≠ .fvar i) (hw : ∀ i, tb.node w ≠ .fvar i) (hks : KInv ks)
    (h : tb.sameTerm key n v w ks = some (r, ks')) :
    KInv ks' ∧ Le (max (tb.term v).height (tb.term w).height) ks ks' ∧ (r = true ↔ tb.term v = tb.term w) := by
  simp only [Tables.sameTerm, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨r, st⟩, h, rfl, rfl⟩ := h
  have inv : tb.Inv KInv { keys := ks } 0 := ⟨.init 0, .init 0, fun p hp => by simp at hp, hks⟩
  have ready : ∀ v, (∀ i, tb.node v ≠ .fvar i) → tb.Ready {} (.value v 0) := fun v hv => by
    have hp := wf.placeOK_value {} 0 v
    have hn := wf.nodes v
    simp only [Tables.Ready]
    split
    · next e => simp only [Tables.NodeOK, e] at hn; exact List.length_pos_iff.2 hn.2.1
    · next e => exact (hv _ e).elim
    · trivial
  have said := wf.sameParts_ok hkey (wf.sameAt_ok hkey n) inv (wf.placeOK_value _ 0 v) (wf.placeOK_value _ 0 w) (ready v hv)
    (ready w hw) h
  have here : ∀ v, tb.here {} 0 (.value v 0) = tb.term v := fun v => by
    simp only [Tables.here, Tables.meaning, wf.val_zero]
    exact Tm.close_none _ _
  rw [here, here] at said
  exact ⟨said.inv.keys, said.keys, said.iff⟩

end

end KernelKey

#print axioms KernelKey.Tables.WF.sameTerm_iff
