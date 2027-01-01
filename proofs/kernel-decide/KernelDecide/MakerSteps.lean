import KernelDecide.Looks
/-!
# The maker's steps that make no code (`Machine::step`, `Machine::unfold`)
-/
namespace Rules
variable {O : Type} {E : World O} {T : Theory E}

/-- `fun`s, and metadata between them, that a term begins with (`under_funs`): what's under `n` of them. -/
inductive Under : Nat → Tm → Tm → Prop where
  | none {e} : Under 0 e e
  | data {n m e b} (h : Under n e b) : Under n (.data m e) b
  | lam {n t e b} (h : Under n e b) : Under (n + 1) (.lam t e) b

/-- With as many arguments these `fun`s are the body, with the arguments for its variables. -/
theorem Under.apps {n : Nat} {e b : Tm} (h : Under n e b) : ∀ {as : List Tm} {ρ : Nat → Tm}, as.length = n → (∀ a ∈ as, a.Closed) → (∀ i, (ρ i).Closed) →
    T.ok ((e.inst ρ 0).apps as) → T.Same ((e.inst ρ 0).apps as) (b.inst (as.foldl (fun ρ a => Tm.cons a ρ) ρ) 0) := by
  induction h with
  | none => intro as ρ l _ _ _; cases as with | nil => exact .refl _ | cons => cases l
  | data _ ih =>
    intro as ρ l hs hρ k
    have q := Theory.Same.head k (.step (Theory.ok_apps k).1 .data (Tm.below_inst hρ) (Tm.below_inst hρ))
    exact .trans q (ih l hs hρ (q.good k))
  | lam _ ih =>
    intro as ρ l hs hρ k
    cases as with
    | nil => cases l
    | cons a as =>
      have ha := hs a (List.mem_cons_self ..)
      have q := Theory.Same.head (as := as) k (.step (Theory.ok_apps (f := .app _ a) (as := as) k).1 (.beta ha) ⟨⟨Tm.below_inst hρ, Tm.below_inst hρ⟩, ha⟩ (Tm.inst1_closed ha (Tm.below_inst hρ)))
      have k' := q.good k
      refine .trans q ?_
      rw [Tm.inst_inst hρ] at k' ⊢
      refine ih (by simpa using l) (fun b m => hs b (List.mem_cons_of_mem _ m)) (fun i => ?_) k'
      cases i with
      | zero => exact ha
      | succ i => exact hρ i

/-! ## What the kernel does at the head of a spine -/

/-- The arguments on top of what becomes of it, the first one first (`args_of`), and what's below them. -/
def argsOf : List Frame → List Nat × List Frame
  | .arg s :: ctx => (s :: (argsOf ctx).1, (argsOf ctx).2)
  | ctx => ([], ctx)

theorem argsOf_eq : ∀ ctx : List Frame, ctx = (argsOf ctx).1.map Frame.arg ++ (argsOf ctx).2
  | [] => rfl
  | .proj .. :: _ => rfl
  | .arg s :: ctx => by
    have := argsOf_eq ctx
    simp only [argsOf, List.map_cons, List.cons_append]
    rw [← this]

/-- The first `k` arguments are taken off. -/
theorem split_args {ctx : List Frame} {k : Nat} (h : k ≤ (argsOf ctx).1.length) : ctx = ((argsOf ctx).1.take k).map Frame.arg ++ ctx.drop k := by
  induction k generalizing ctx with
  | zero => simp
  | succ k ih =>
    cases ctx with
    | nil => simp [argsOf] at h
    | cons f ctx =>
      cases f with
      | proj => simp [argsOf] at h
      | arg s =>
        have := ih (ctx := ctx) (by simpa [argsOf] using h)
        simp only [argsOf, List.take_succ_cons, List.map_cons, List.cons_append, List.drop_succ_cons]
        rw [← this]

/-- What's meant, with the first `k` arguments put to the term. -/
theorem all_args (D : Den) (named : List Nat) (at_ : Look_) {ctx : List Frame} {k : Nat} (h : k ≤ (argsOf ctx).1.length) :
    D.all named at_ ctx = (ctx.drop k).foldl D.frame ((D.look named at_).apps (((argsOf ctx).1.take k).map fun s => (D s).1)) := by
  conv => lhs; rw [split_args h]
  unfold Den.all
  exact frames_args D _ _ _

theorem slots_closed (D : Den) (ss : List Nat) : ∀ a ∈ ss.map fun s => (D s).1, a.Closed := by
  intro a m
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 m
  exact (D s).2

/-- A closed term is itself under any environment. -/
theorem look_of_closed (D : Den) (named env : List Nat) {e : Tm} (h : e.Closed) : D.look named (.term e env) = e := Tm.inst_closed h 0

/-! ## The steps -/

/-- The slots of some terms under one environment, one after the other. -/
inductive SlotsOf (named env : List Nat) : Slots → List Tm → List Nat → Slots → Prop where
  | nil {S} : SlotsOf named env S [] [] S
  | cons {S S1 S2 e es s ss} (h : SlotOf named S e env s S1) (more : SlotsOf named env S1 es ss S2) : SlotsOf named env S (e :: es) (s :: ss) S2

theorem Alike.trans {n m : Nat} {D D' D'' : Den} (a : Alike n D D') (b : Alike m D' D'') (h : n ≤ m) : Alike n D D'' :=
  fun s hs => (a s hs).trans (b s (Nat.lt_of_lt_of_le hs h))

theorem SlotsOf.right {named env : List Nat} {S S' : Slots} {es : List Tm} {ss : List Nat} (h : SlotsOf named env S es ss S') : ∀ {D : Den} {σ : List CTm},
    Ok T D named σ S → (∀ s ∈ env, s < S.length) → (∀ e ∈ es, T.ok (e.inst (D.env named env) 0)) →
    ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ (∀ s ∈ ss, s < S'.length) ∧
      (ss.map fun s => (D' s).1) = es.map (·.inst (D.env named env) 0) := by
  induction h with
  | nil => intro D σ ok _ _; exact ⟨D, fun _ _ => rfl, ok, Nat.le_refl _, fun s m => by simp at m, rfl⟩
  | @cons S S1 S2 e es s ss h _ ih =>
    intro D σ ok he hk
    obtain ⟨D1, a1, ok1, l1, h1, t1⟩ := h.right ok he (hk _ (List.mem_cons_self ..))
    obtain ⟨D2, a2, ok2, l2, h2, t2⟩ := ih ok1 (fun s m => Nat.lt_of_lt_of_le (he s m) l1) fun e m => by
      rw [← env_alike a1 ok.first he]; exact hk e (List.mem_cons_of_mem _ m)
    refine ⟨D2, a1.trans a2 l1, ok2, Nat.le_trans l1 l2, fun i m => ?_, ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact Nat.lt_of_lt_of_le h1 l2
      · exact h2 i m
    · rw [List.map_cons, List.map_cons, t2, ← a2 s h1, t1, env_alike a1 ok.first he]

/-- What's known of a slot under other names for the same. -/
theorem Alike.le {n m : Nat} {D D' : Den} (a : Alike m D D') (h : n ≤ m) : Alike n D D' := fun s hs => a s (Nat.lt_of_lt_of_le hs h)

theorem There.more {n m : Nat} {at_ : Look_} {ctx : List Frame} (h : There n at_ ctx) (l : n ≤ m) : There m at_ ctx := by
  refine ⟨?_, fun f m => ?_⟩
  · cases at_ with
    | term e env => exact fun s m => Nat.lt_of_lt_of_le (h.1 s m) l
    | slot s => exact Nat.lt_of_lt_of_le h.1 l
  · have := h.2 f m
    cases f with
    | arg s => exact Nat.lt_of_lt_of_le this l
    | proj => trivial

/-- The constructor that a slot is, with its fields' slots, if that's known or its term is one (`as_con`). -/
inductive AsCon (E : World O) (named : List Nat) (S : Slots) (s : Nat) : Nat → List Nat → Slots → Prop where
  | known {x c its} (h : S.vals[s]? = some (.var x)) (f : .con x c its ∈ S.facts) : AsCon E named S s c its S
  | made {e env c its} (h : S.vals[s]? = some (.made e env c its)) : AsCon E named S s c its S
  /-- A constructor with all its arguments: its fields get slots. -/
  | term {e env c ls t np nf its S'} {as : List Tm} (h : S.vals[s]? = some (.term e env)) (is : e = (Tm.const c ls).apps as) (ctor : E.ctor c = some (t, np, nf)) (ns : ¬E.Succ c ls)
      (whole : as.length = np + nf) (fields : SlotsOf named env S (as.drop np) its S') : AsCon E named S s c its (S'.set s (.made e env c its))

theorem AsCon.right {named : List Nat} {S S' : Slots} {s c : Nat} {its : List Nat} (h : AsCon E named S s c its S') {D : Den} {σ : List CTm} (ok : Ok T D named σ S) :
    ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ (∀ i ∈ its, i < S'.length) ∧
      ∃ u, IsC E c (its.map fun i => (D' i).1) u ∧ T.Same (D' s).1 u := by
  cases h with
  | known h f =>
    obtain ⟨t, ht, e⟩ := ok.knows s _ h
    obtain ⟨t', ht', u, c, e'⟩ := ok.facts _ f
    rw [ht] at ht'; cases ht'
    exact ⟨D, fun _ _ => rfl, ok, Nat.le_refl _, fun i m => ok.facts_in _ f i m, u, c, .trans e.symm e'⟩
  | made h =>
    obtain ⟨_, c⟩ := ok.knows s _ h
    exact ⟨D, fun _ _ => rfl, ok, Nat.le_refl _, fun i m => ok.there s _ h i (.inl m), _, c, .refl _⟩
  | @term e env c ls t np nf its S1 as h is ctor ns whole fields =>
    have hs : s < S.length := (List.getElem?_eq_some_iff.1 h).1
    have he : ∀ i ∈ env, i < S.length := fun i m => ok.there s _ h i (.inl m)
    have k : (D s).1 = e.inst (D.env named env) 0 := ok.knows s _ h
    obtain ⟨D', a, ok', l, hi, t⟩ := fields.right ok he fun x m => by
      have g := ok.good s hs
      rw [k, is, Tm.inst_apps] at g
      exact (Theory.ok_apps g).2 _ (List.mem_map.2 ⟨x, List.mem_of_mem_drop m, rfl⟩)
    let ps := (as.take np).map (·.inst (D.env named env) 0)
    have eq : e.inst (D.env named env) 0 = (Tm.const c ls).apps (ps ++ its.map fun i => (D' i).1) := by
      rw [is, Tm.inst_apps, t, ← List.map_append, List.take_append_drop]; rfl
    have k' : (D' s).1 = e.inst (D.env named env) 0 := by rw [← a s hs]; exact k
    have isC : IsC E c (its.map fun i => (D' i).1) (D' s).1 := ⟨ls, ps, _, _, _, ctor, by simp [ps]; omega, k'.trans eq, fun p m => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 m; exact Tm.below_inst (D.env_closed named env), ns⟩
    refine ⟨D', a, ok'.learn (v := .made e env c its) (fun i m => ?_) ⟨by rw [k', env_alike a ok.first he], isC⟩, by rw [length_set]; exact l,
      by rw [length_set]; exact hi, _, isC, .refl _⟩
    rcases m with m | m | m
    · exact hi i m
    · exact Nat.lt_of_lt_of_le (he i m) l
    · exact Nat.lt_of_lt_of_le m (Nat.le_trans ok.first l)

/-- A step that makes no code, with what it knows of the slots afterwards. -/
inductive MStep (E : World O) (named : List Nat) : Look_ → List Frame → Slots → Look_ → List Frame → Slots → Prop where
  | data {m b env ctx S} : MStep E named (.term (.data m b) env) ctx S (.term b env) ctx S
  | app {f a env ctx S s S'} (h : SlotOf named S a env s S') : MStep E named (.term (.app f a) env) ctx S (.term f env) (.arg s :: ctx) S'
  | beta {t b env s ctx S} : MStep E named (.term (.lam t b) env) (.arg s :: ctx) S (.term b (s :: env)) ctx S
  | zeta {t v b env ctx S s S'} (h : SlotOf named S v env s S') : MStep E named (.term (.letE t v b) env) ctx S (.term b (s :: env)) ctx S'
  | var {i env ctx S s} (h : slotOf named env i = some s) : MStep E named (.term (.bvar i) env) ctx S (.slot s) ctx S
  | proj {s i x env ctx S} : MStep E named (.term (.proj s i x) env) ctx S (.term x env) (.proj s i :: ctx) S
  /-- The field of a constructor that stands there, if it's one of the type that the projection says. -/
  | field {s t i ctx S c its S' x np nf} (h : AsCon E named S s c its S') (ctor : E.ctor c = some (t, np, nf)) (nq : t ≠ E.quotient) (at_ : its[i]? = some x) :
      MStep E named (.slot s) (.proj t i :: ctx) S (.slot x) ctx S'
  /-- A definition that's a field of its last argument and nothing else. -/
  | projection {c ls v k t i env ctx S last} (value : E.value c ls = some v) (cl : v.Closed) (u : Under k v (.proj t i (.bvar 0))) (l : (argsOf ctx).1[k - 1]? = some last)
      (more : 0 < k) : MStep E named (.term (.const c ls) env) ctx S (.slot last) (.proj t i :: ctx.drop k) S
  /-- The value of a definition, or what a constant without a value is: closed. -/
  | delta {c ls v env ctx S} (value : E.value c ls = some v) (cl : v.Closed) : MStep E named (.term (.const c ls) env) ctx S (.term v []) ctx S
  /-- (It was asked whether a slot is a constructor.) -/
  | look {at_ ctx S s c its S'} (h : AsCon E named S s c its S') : MStep E named at_ ctx S at_ ctx S'
  /-- The field of a variable that was taken before. -/
  | taken {s t i ctx S x y} (h : S.vals[s]? = some (.var x)) (f : .field x i t y ∈ S.facts) : MStep E named (.slot s) (.proj t i :: ctx) S (.slot S.length) ctx (S.push (.var y))
  /-- A term that a variable stands for, in the variable's place. -/
  | shared {s e env ctx S} (h : S.vals[s]? = some (.term e env)) : MStep E named (.slot s) ctx S (.term e env) ctx S
  /-- A recursor's rule on a constructor that stands there. -/
  | rule {c ls r env ctx S major d its S' j nf side} (rec_ : E.recursor c = some r) (nk : r.k = false) (m : (argsOf ctx).1[r.major]? = some major)
      (h : AsCon E named S major d its S') (first : r.rules.findIdx? (·.1 = d) = some j) (it : r.rules[j]? = some (d, nf)) (l : its.length = nf)
      (s : E.side c j ls = some side) (cl : side.Closed) :
      MStep E named (.term (.const c ls) env) ctx S (.term side []) (((argsOf ctx).1.take r.first ++ its).map Frame.arg ++ ctx.drop (r.major + 1)) S'

/-- Some of these, one after the other. -/
inductive Walk (E : World O) (named : List Nat) : Look_ → List Frame → Slots → Look_ → List Frame → Slots → Prop where
  | none {a c S} : Walk E named a c S a c S
  | more {a c S a' c' S' a'' c'' S''} (w : Walk E named a c S a' c' S') (h : MStep E named a' c' S' a'' c'' S'') : Walk E named a c S a'' c'' S''

theorem Walk.trans {named : List Nat} {a a' a'' : Look_} {c c' c'' : List Frame} {S S' S'' : Slots} (w : Walk E named a c S a' c' S') (w' : Walk E named a' c' S' a'' c'' S'') :
    Walk E named a c S a'' c'' S'' := by
  induction w' with
  | none => exact w
  | more _ h ih => exact .more ih h

end Rules
