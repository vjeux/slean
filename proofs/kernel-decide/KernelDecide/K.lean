import KernelDecide.ValuesRight
/-!
# `K`: a proof is taken for its type's first constructor (`engines/slean-kernel/src/rules/kind.rs`)

What the maker finds out about a proof's type, and when two terms are alike. Again relations: which definitions are unfolded for it, and in which order things are asked, is a choice.
-/
namespace Rules
variable {O : Type} {E : World O} {T : Theory E}

/-! ## Steps -/

/-- Some steps that make no code, with what's found out of the slots on the way (`comes_to_a_type`). -/
inductive MSteps (E : World O) (named : List Nat) : Look_ → List Frame → Slots → Look_ → List Frame → Slots → Prop where
  | none {a c S} : MSteps E named a c S a c S
  | more {a c S a' c' S' a'' c'' S''} (h : MStep E named a c S a' c' S') (more : MSteps E named a' c' S' a'' c'' S'') : MSteps E named a c S a'' c'' S''
  /-- What's found out of the slots while a slot's term is looked at is so, wherever that leads. -/
  | aside {a : Look_} {c : List Frame} {S : Slots} {s : Nat} {e : Tm} {env : List Nat} {b : Look_} {cx : List Frame} {S1 : Slots} {a' : Look_} {c' : List Frame} {S' : Slots}
      (h : S.vals[s]? = some (.term e env)) (st : MSteps E named (.term e env) [] S b cx S1) (more : MSteps E named a c S1 a' c' S') :
      MSteps E named a c S a' c' S'
  /-- Where a slot's term comes to a variable, the slot is that one (`look_through`). -/
  | through {a : Look_} {c : List Frame} {S : Slots} {s : Nat} {e : Tm} {env : List Nat} {t x : Nat} {S1 : Slots} {a' : Look_} {c' : List Frame} {S' : Slots} (h : S.vals[s]? = some (.term e env)) (st : MSteps E named (.term e env) [] S (.slot t) [] S1) (hx : S1.vals[t]? = some (.var x))
      (more : MSteps E named a c (S1.set s (.var x)) a' c' S') : MSteps E named a c S a' c' S'

theorem steps_right {named : List Nat} {at_ at' : Look_} {ctx ctx' : List Frame} {S S' : Slots} (h : MSteps E named at_ ctx S at' ctx' S') : ∀ {D : Den} {σ : List CTm},
    Ok T D named σ S → There S.length at_ ctx → T.ok (D.all named at_ ctx) →
    ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ There S'.length at' ctx' ∧ T.Same (D.all named at_ ctx) (D'.all named at' ctx') := by
  induction h with
  | none => intro D σ ok th _; exact ⟨D, fun _ _ => rfl, ok, Nat.le_refl _, th, .refl _⟩
  | more h _ ih =>
    intro D σ ok th hk
    obtain ⟨D1, a1, ok1, l1, th1, e1⟩ := step_right h ok th hk
    obtain ⟨D2, a2, ok2, l2, th2, e2⟩ := ih ok1 th1 (e1.good hk)
    exact ⟨D2, a1.trans a2 l1, ok2, Nat.le_trans l1 l2, th2, .trans e1 e2⟩
  | @aside a c S s e env b cx S1 a' c' S' h _ _ ih1 ih2 =>
    intro D σ ok th hk
    have hs : s < S.length := (List.getElem?_eq_some_iff.1 h).1
    have ks : (D s).1 = e.inst (D.env named env) 0 := ok.knows s _ h
    obtain ⟨D1, a1, ok1, l1, _, _⟩ := ih1 ok ⟨fun i m => ok.there s _ h i (.inl m), fun g m => by simp at m⟩ (by show T.ok (e.inst (D.env named env) 0); rw [← ks]; exact ok.good s hs)
    obtain ⟨D2, a2, ok2, l2, th2, e2⟩ := ih2 ok1 (th.more l1) (by rw [← all_alike a1 ok.first th]; exact hk)
    refine ⟨D2, a1.trans a2 l1, ok2, Nat.le_trans l1 l2, th2, ?_⟩
    rw [all_alike a1 ok.first th]; exact e2
  | @through a c S s e env t x S1 a' c' S' h _ hx _ ih1 ih2 =>
    intro D σ ok th hk
    have hs : s < S.length := (List.getElem?_eq_some_iff.1 h).1
    have ks : (D s).1 = e.inst (D.env named env) 0 := ok.knows s _ h
    obtain ⟨D1, a1, ok1, l1, th1, e1⟩ := ih1 ok ⟨fun i m => ok.there s _ h i (.inl m), fun g m => by simp at m⟩ (by show T.ok (e.inst (D.env named env) 0); rw [← ks]; exact ok.good s hs)
    obtain ⟨u, hu, eu⟩ := ok1.knows t _ hx
    have k : Knows T D1 named σ s (.var x) := by
      refine ⟨u, hu, .trans eu (.symm ?_)⟩
      rw [← a1 s hs, show (D s).1 = _ from ok.knows s _ h]
      exact e1
    have ls := length_set S1 s (.var x)
    obtain ⟨D2, a2, ok2, l2, th2, e2⟩ := ih2 (ok1.learn (fun i m => m.elim) k) ((th.more l1).more (by rw [ls]; exact Nat.le_refl _)) (by rw [← all_alike a1 ok.first th]; exact hk)
    rw [ls] at a2 l2
    refine ⟨D2, a1.trans a2 l1, ok2, Nat.le_trans l1 l2, th2, ?_⟩
    rw [all_alike a1 ok.first th]; exact e2

theorem steps_vars {named : List Nat} {at_ at' : Look_} {ctx ctx' : List Frame} {S S' : Slots} (h : MSteps E named at_ ctx S at' ctx' S') {n : Nat} : Set_ n S → Set_ n S' := by
  induction h with
  | none => exact id
  | more h _ ih => exact fun f => ih (step_vars h f)
  | aside _ _ _ ih1 ih2 => exact fun f => ih2 (ih1 f)
  | through h _ hx _ ih1 ih2 =>
    intro f
    have g := ih1 f
    exact ih2 ⟨fun s y e => by rcases get_set e with ⟨_, e⟩ | e; cases e; exact g.1 _ _ hx; exact g.1 s y e, g.2⟩

/-! ## A constant with arguments -/

/-- The same term but for metadata around it, and around the functions of its applications. -/
inductive Plain : Tm → Tm → Prop where
  | refl {t} : Plain t t
  | data {m t u} (h : Plain t u) : Plain (.data m t) u
  | app {f g a} (h : Plain f g) : Plain (.app f a) (.app g a)

theorem Ty.of_app {g a : Tm} {T : Tm} (h : Ty E (.app g a) T) {f : Tm} (fg : ∀ T, Ty E g T → Ty E f T) : Ty E (.app f a) T := by
  generalize hx : Tm.app g a = x at h
  induction h with
  | const => cases hx
  | app h cl _ => cases hx; exact .app (fg _ h) cl
  | data _ ih => exact .data (ih hx)
  | mdata => cases hx

theorem Plain.ty {t u : Tm} (h : Plain t u) : ∀ {T : Tm}, Ty E u T → Ty E t T := by
  induction h with
  | refl => exact id
  | data _ ih => exact fun h => .mdata (ih h)
  | app _ ih => exact fun h => h.of_app fun _ => ih

theorem Plain.apps {t u : Tm} : ∀ {as : List Tm}, Plain t u → Plain (t.apps as) (u.apps as)
  | [], h => h
  | _ :: as, h => Plain.apps (as := as) (.app h)

theorem Plain.trans {t u v : Tm} (h : Plain t u) (h' : Plain u v) : Plain t v := by
  induction h generalizing v with
  | refl => exact h'
  | data _ ih => exact .data (ih h')
  | app h ih =>
    cases h' with
    | refl => exact .app h
    | app h' => exact .app (ih h')

/-- A term is, as it stands there, the constant `c` with arguments, metadata looked through; these get slots, and `as` come behind them. -/
inductive Heads (named : List Nat) (c ls : Nat) : Tm → List Nat → Slots → List Nat → Slots → List Nat → Prop where
  | const {env S as} : Heads named c ls (.const c ls) env S as S as
  | data {m e env S as S' ss} (h : Heads named c ls e env S as S' ss) : Heads named c ls (.data m e) env S as S' ss
  | app {f a env S s S1 as S' ss} (h : SlotOf named S a env s S1) (more : Heads named c ls f env S1 (s :: as) S' ss) : Heads named c ls (.app f a) env S as S' ss

theorem heads_right {named : List Nat} {c ls : Nat} {e : Tm} {env as ss : List Nat} {S S' : Slots} (h : Heads named c ls e env S as S' ss) : ∀ {D : Den} {σ : List CTm},
    Ok T D named σ S → (∀ s ∈ env, s < S.length) → (∀ s ∈ as, s < S.length) → T.ok (e.inst (D.env named env) 0) →
    ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ (∀ s ∈ ss, s < S'.length) ∧
      Plain ((e.inst (D'.env named env) 0).apps (as.map fun s => (D' s).1)) ((Tm.const c ls).apps (ss.map fun s => (D' s).1)) := by
  induction h with
  | const => intro D σ ok _ ha _; exact ⟨D, fun _ _ => rfl, ok, Nat.le_refl _, ha, .refl⟩
  | @data m e env S as S' ss _ ih =>
    intro D σ ok he ha hk
    have q : T.Same _ (e.inst (D.env named env) 0) := .step hk .data (Tm.below_inst (D.env_closed named env)) (Tm.below_inst (D.env_closed named env))
    obtain ⟨D', a, ok', l, hs, p⟩ := ih ok he ha (q.good hk)
    exact ⟨D', a, ok', l, hs, (Plain.apps (.data .refl)).trans p⟩
  | @app f a env S s S1 as S' ss h _ ih =>
    intro D σ ok he ha hk
    obtain ⟨D1, a1, ok1, l1, hs, t⟩ := h.right ok he (T.arg hk)
    obtain ⟨D2, a2, ok2, l2, hs2, p⟩ := ih ok1 (fun i m => Nat.lt_of_lt_of_le (he i m) l1) (fun i m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact hs
      · exact Nat.lt_of_lt_of_le (ha i m) l1) (by rw [← env_alike a1 ok.first he]; exact T.fn hk)
    have a3 := a1.trans a2 l1
    refine ⟨D2, a3, ok2, Nat.le_trans l1 l2, hs2, ?_⟩
    have e : a.inst (D2.env named env) 0 = (D2 s).1 := by rw [← a2 s hs, t, env_alike a3 ok.first he]
    simp only [Tm.inst, e]
    exact p

theorem heads_vars {named : List Nat} {c ls : Nat} {e : Tm} {env as ss : List Nat} {S S' : Slots} (h : Heads named c ls e env S as S' ss) {n : Nat} : Set_ n S → Set_ n S' := by
  induction h with
  | const => exact id
  | data _ ih => exact ih
  | app h _ ih => exact fun f => ih (h.vars f)

/-! ## A proof's type -/

/-- What the declared type of `c` at the levels `ls` is with these arguments: `b` under them (`declared`). -/
def Declared (E : World O) (c ls : Nat) (ss : List Nat) (b : Tm) : Prop := ∃ t, E.type c ls = some t ∧ t.Closed ∧ Binders ss.length t b

theorem env_args (D : Den) (named : List Nat) (ss : List Nat) : ((ss.map fun s => (D s).1).foldl (fun ρ a => Tm.cons a ρ) (D.env named [])) = D.env named ss.reverse := by
  have : ∀ (ss env : List Nat), ((ss.map fun s => (D s).1).foldl (fun ρ a => Tm.cons a ρ) (D.env named env)) = D.env named (ss.reverse ++ env) := by
    intro ss
    induction ss with
    | nil => intro env; rfl
    | cons s ss ih => intro env; simp only [List.map_cons, List.foldl_cons, ← D.env_cons, ih, List.reverse_cons, List.append_assoc]; rfl
  simpa using this ss []

/-- The kernel infers that type for the constant with these arguments. -/
theorem Declared.right {c ls : Nat} {ss : List Nat} {b : Tm} (h : Declared E c ls ss b) (D : Den) (named : List Nat) :
    Ty E ((Tm.const c ls).apps (ss.map fun s => (D s).1)) (D.look named (.term b ss.reverse)) := by
  obtain ⟨t, ht, cl, bi⟩ := h
  have := bi.ty (E := E) (f := .const c ls) (as := ss.map fun s => (D s).1) (ρ := D.env named []) (by simp) (slots_closed D ss) (D.env_closed named [])
    (by rw [Tm.inst_closed cl]; exact .const ht cl)
  rw [env_args] at this
  exact this

/-- A type or a constructor by its name, with its levels and its arguments' slots. -/
structure Type_ where
  c : Nat
  ls : Nat
  args : List Nat

def Type_.tm (D : Den) (C : Type_) : Tm := (Tm.const C.c C.ls).apps (C.args.map fun s => (D s).1)

/-- What's looked at comes to that type by steps (`comes_to_a_type`). -/
def Comes (E : World O) (named : List Nat) (at_ : Look_) (S : Slots) (C : Type_) (S' : Slots) : Prop :=
  ∃ e env, MSteps E named at_ [] S (.term e env) (C.args.map .arg) S' ∧ e = .const C.c C.ls

theorem Comes.right {named : List Nat} {at_ : Look_} {S S' : Slots} {C : Type_} (h : Comes E named at_ S C S') {D : Den} {σ : List CTm} (ok : Ok T D named σ S) (th : at_.in_ S.length) (hk : T.ok (D.look named at_)) :
    ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ (∀ s ∈ C.args, s < S'.length) ∧ T.Same (D.look named at_) (C.tm D') := by
  obtain ⟨e, env, st, rfl⟩ := h
  obtain ⟨D', a, ok', l, th', eq⟩ := steps_right st ok ⟨th, fun f m => by simp at m⟩ hk
  refine ⟨D', a, ok', l, slots_of_args th'.2, ?_⟩
  rw [const_args] at eq
  exact eq

theorem term_in {named : List Nat} {v : Val} {e : Tm} {env : List Nat} (h : v.term? = some (e, env)) : ∀ s ∈ env, v.slots named s := by
  cases v with
  | var x => cases h
  | term e' env' => cases h; exact fun s m => .inl m
  | made e' env' c its => cases h; exact fun s m => .inr (.inl m)

/-! ## What a slot stands for -/

/-- `t` is what `v` stands for. -/
def Is (D : Den) (named : List Nat) (σ : List CTm) (t : Tm) : Val → Prop
  | .var x => ∃ u, σ[x]? = some u ∧ u.1 = t
  | .term e env | .made e env _ _ => t = e.inst (D.env named env) 0

theorem Stands.is {D : Den} {named : List Nat} {σ : List CTm} {s : Nat} {v : Val} (h : Stands D named σ s v) : Is D named σ (D s).1 v := by
  cases v with
  | var x => exact ⟨_, h, rfl⟩
  | term => exact h
  | made => exact h

theorem Is.alike {n : Nat} {D D' : Den} (a : Alike n D D') {named : List Nat} (hn : named.length ≤ n) {σ : List CTm} {t : Tm} {v : Val} (hv : ∀ i, v.slots named i → i < n)
    (h : Is D named σ t v) : Is D' named σ t v := by
  cases v with
  | var x => exact h
  | term e env => simpa only [Is, ← env_alike a hn fun i h => hv i (.inl h)] using h
  | made e env c its => simpa only [Is, ← env_alike a hn fun i h => hv i (.inr (.inl h))] using h

/-- A term that's no variable of the maker's, or a variable of the function's: what `v` stands for, behind variables for which slots were put in (`stands_for`). -/
inductive StandsFor (named : List Nat) (S : Slots) : Val → (Tm × List Nat) ⊕ Nat → Prop where
  | var {x} : StandsFor named S (.var x) (.inr x)
  | term {v e env} (h : v.term? = some (e, env)) : StandsFor named S v (.inl (e, env))
  | bound {v i env s w r} (h : v.term? = some (.bvar i, env)) (hs : slotOf named env i = some s) (hw : S.terms[s]? = some w) (more : StandsFor named S w r) : StandsFor named S v r

/-- `t` is that term, or that variable's. -/
def IsIt (D : Den) (named : List Nat) (σ : List CTm) (t : Tm) : (Tm × List Nat) ⊕ Nat → Prop
  | .inl (e, env) => t = e.inst (D.env named env) 0
  | .inr x => ∃ u, σ[x]? = some u ∧ u.1 = t

theorem StandsFor.right {named : List Nat} {S : Slots} {v : Val} {r : (Tm × List Nat) ⊕ Nat} (h : StandsFor named S v r) {D : Den} {σ : List CTm} (ok : Ok T D named σ S) :
    ∀ {t : Tm}, Is D named σ t v → IsIt D named σ t r := by
  have term : ∀ {v : Val} {e : Tm} {env : List Nat} {t : Tm}, v.term? = some (e, env) → Is D named σ t v → t = e.inst (D.env named env) 0 := by
    intro v e env t h i
    cases v with
    | var x => cases h
    | term => cases h; exact i
    | made => cases h; exact i
  induction h with
  | var => intro t i; exact i
  | term h => intro t i; exact term h i
  | @bound v i env s w r h hs hw _ ih =>
    intro t i
    have e : t = (D s).1 := by rw [term h i]; simp [Tm.inst, Den.env, hs]
    rw [e]; exact ih (ok.stands _ _ hw).is

theorem StandsFor.in_ {named : List Nat} {S : Slots} {v : Val} {r : (Tm × List Nat) ⊕ Nat} (h : StandsFor named S v r) {D : Den} {σ : List CTm} (ok : Ok T D named σ S)
    (hv : ∀ i, v.slots named i → i < S.length) : ∀ {e env}, r = .inl (e, env) → ∀ s ∈ env, s < S.length := by
  induction h with
  | var => intro e env h; cases h
  | term h => intro e env h'; cases h'; exact fun s m => hv s (term_in h s m)
  | bound _ _ hw _ ih => exact ih (ok.there' _ _ hw)

/-- Two that are one term, whatever stands for their variables (`is_one`). -/
inductive IsOne (named : List Nat) (S : Slots) : Val → Val → Prop where
  | var {a b x} (ha : StandsFor named S a (.inr x)) (hb : StandsFor named S b (.inr x)) : IsOne named S a b
  | same {a b e env env'} (ha : StandsFor named S a (.inl (e, env))) (hb : StandsFor named S b (.inl (e, env'))) (is : env = env' ∨ e.Closed) : IsOne named S a b
  | app {a b f x g y env env'} (ha : StandsFor named S a (.inl (.app f x, env))) (hb : StandsFor named S b (.inl (.app g y, env'))) (h1 : IsOne named S (.term f env) (.term g env'))
      (h2 : IsOne named S (.term x env) (.term y env')) : IsOne named S a b
  | data {a b m x y env env'} (ha : StandsFor named S a (.inl (.data m x, env))) (hb : StandsFor named S b (.inl (.data m y, env'))) (h : IsOne named S (.term x env) (.term y env')) :
      IsOne named S a b
  | proj {a b s i x y env env'} (ha : StandsFor named S a (.inl (.proj s i x, env))) (hb : StandsFor named S b (.inl (.proj s i y, env'))) (h : IsOne named S (.term x env) (.term y env')) :
      IsOne named S a b

theorem IsOne.right {named : List Nat} {S : Slots} {a b : Val} (h : IsOne named S a b) {D : Den} {σ : List CTm} (ok : Ok T D named σ S) :
    ∀ {t u : Tm}, Is D named σ t a → Is D named σ u b → t = u := by
  induction h with
  | var ha hb =>
    intro t u i j
    obtain ⟨x, hx, rfl⟩ := ha.right ok i
    obtain ⟨y, hy, rfl⟩ := hb.right ok j
    rw [hx] at hy; cases hy; rfl
  | same ha hb is =>
    intro t u i j
    have e1 := ha.right ok i
    have e2 := hb.right ok j
    simp only [IsIt] at e1 e2
    rcases is with rfl | cl
    · exact e1.trans e2.symm
    · rw [e1, e2, Tm.inst_closed cl, Tm.inst_closed cl]
  | app ha hb _ _ ih1 ih2 =>
    intro t u i j
    have e1 := ha.right ok i
    have e2 := hb.right ok j
    simp only [IsIt, Tm.inst] at e1 e2
    rw [e1, e2, ih1 rfl rfl, ih2 rfl rfl]
  | data ha hb _ ih =>
    intro t u i j
    have e1 := ha.right ok i
    have e2 := hb.right ok j
    simp only [IsIt, Tm.inst] at e1 e2
    rw [e1, e2, ih rfl rfl]
  | proj ha hb _ ih =>
    intro t u i j
    have e1 := ha.right ok i
    have e2 := hb.right ok j
    simp only [IsIt, Tm.inst] at e1 e2
    rw [e1, e2, ih rfl rfl]

/-! ## By declarations -/

/-- A constant with arguments, and no metadata on the way to it. -/
def Tm.plain : Tm → Bool
  | .const .. => true
  | .app f _ => f.plain
  | _ => false

theorem plain_inst {ρ : Nat → Tm} {d : Nat} : ∀ {e : Tm}, e.plain = true → (e.inst ρ d).plain = true := by
  intro e
  induction e with
  | const => exact id
  | app f a ihf _ => exact fun h => ihf h
  | _ => intro h; cases h

theorem Plain.one {t u : Tm} (h : Plain t u) : t.plain = true → t = u := by
  induction h with
  | refl => intro _; rfl
  | data => intro h; cases h
  | app _ ih => intro h; rw [ih h]

/-- The type that the kernel infers for `v` by the declaration of the constant that it is: `b` under `env` (`type_of`). -/
inductive Typed (E : World O) (named : List Nat) (S : Slots) (v : Val) : Tm → List Nat → Slots → Prop where
  | is {e env c ls ss S' b} (h : StandsFor named S v (.inl (e, env))) (he : Heads named c ls e env S [] S' ss) (d : Declared E c ls ss b) : Typed E named S v b ss.reverse S'

theorem Typed.right {named : List Nat} {S S' : Slots} {v : Val} {b : Tm} {env : List Nat} (h : Typed E named S v b env S') {D : Den} {σ : List CTm} (ok : Ok T D named σ S)
    (hv : ∀ i, v.slots named i → i < S.length) {t : Tm} (i : Is D named σ t v) (hk : T.ok t) :
    ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ (∀ i ∈ env, i < S'.length) ∧ Ty E t (D'.look named (.term b env)) := by
  cases h with
  | is h he d =>
    have hin := h.in_ ok hv rfl
    have e := h.right ok i
    simp only [IsIt] at e
    obtain ⟨D', a, ok', l, hss, p⟩ := heads_right he ok hin (fun i m => by simp at m) (by rw [← e]; exact hk)
    rw [env_alike a ok.first hin] at e
    exact ⟨D', a, ok', l, fun i m => hss i (List.mem_reverse.1 m), e ▸ p.ty (d.right D' named)⟩

/-- The same for a constant that no rule of the kernel's looks at, without metadata (`says`). -/
inductive Says (E : World O) (named : List Nat) (S : Slots) (v : Val) : Tm → List Nat → Slots → Prop where
  | is {e env c ls ss S' b} (h : StandsFor named S v (.inl (e, env))) (he : Heads named c ls e env S [] S' ss) (p : e.plain = true) (still : E.Still c) (d : Declared E c ls ss b) :
      Says E named S v b ss.reverse S'

theorem Says.right {named : List Nat} {S S' : Slots} {v : Val} {b : Tm} {env : List Nat} (h : Says E named S v b env S') {D : Den} {σ : List CTm} (ok : Ok T D named σ S)
    (hv : ∀ i, v.slots named i → i < S.length) {t : Tm} (i : Is D named σ t v) (hk : T.ok t) :
    ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ (∀ i ∈ env, i < S'.length) ∧
      ∃ c ls as, E.Still c ∧ t = (Tm.const c ls).apps as ∧ Ty E t (D'.look named (.term b env)) := by
  cases h with
  | is h he pl still d =>
    have hin := h.in_ ok hv rfl
    have e := h.right ok i
    simp only [IsIt] at e
    obtain ⟨D', a, ok', l, hss, p⟩ := heads_right he ok hin (fun i m => by simp at m) (by rw [← e]; exact hk)
    rw [env_alike a ok.first hin] at e
    have p : Plain _ _ := p
    have e' := e.trans (p.one (plain_inst pl))
    exact ⟨D', a, ok', l, fun i m => hss i (List.mem_reverse.1 m), _, _, _, still, e', e' ▸ d.right D' named⟩

/-- The type `t` under `env` is a constant with arguments, and of the sort `l` by its declaration (`sort_of`). -/
inductive OfSort (E : World O) (named : List Nat) (S : Slots) (t : Tm) (env : List Nat) (l : Nat) : Slots → Prop where
  | is {c ls ss S'} {b : Tm} {env'} (he : Heads named c ls t env S [] S' ss) (p : t.plain = true) (d : Declared E c ls ss b) (so : StandsFor named S' (.term b ss.reverse) (.inl (.sort l, env'))) :
      OfSort E named S t env l S'

theorem OfSort.right {named : List Nat} {S S' : Slots} {t : Tm} {env : List Nat} {l : Nat} (h : OfSort E named S t env l S') {D : Den} {σ : List CTm} (ok : Ok T D named σ S)
    (hin : ∀ i ∈ env, i < S.length) (hk : T.ok (D.look named (.term t env))) : ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ Ty E (D.look named (.term t env)) (.sort l) := by
  cases h with
  | @is c ls ss _ b env' he pl d so =>
    obtain ⟨D', a, ok', le, hss, p⟩ := heads_right he ok hin (fun i m => by simp at m) hk
    have p : Plain _ _ := p
    have e : D.look named (.term t env) = (Tm.const c ls).apps (ss.map fun s => (D' s).1) := by
      rw [show D.look named (.term t env) = t.inst (D.env named env) 0 from rfl, env_alike a ok.first hin]; exact p.one (plain_inst pl)
    have q := d.right D' named
    have so := so.right ok' (t := D'.look named (.term b ss.reverse)) rfl
    simp only [IsIt, Tm.inst] at so
    exact ⟨D', a, ok', le, by rw [e, ← so]; exact q⟩

/-- Each two of these slots stand for one term. -/
def AllOne (named : List Nat) (S : Slots) (as bs : List Nat) : Prop := All (fun a b => ∃ v w, S.terms[a]? = some v ∧ S.terms[b]? = some w ∧ IsOne named S v w) as bs

theorem AllOne.right {named : List Nat} {S : Slots} {as bs : List Nat} (h : AllOne named S as bs) {D : Den} {σ : List CTm} (ok : Ok T D named σ S) :
    (as.map fun s => (D s).1) = bs.map fun s => (D s).1 := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨v, w, hv, hw, one⟩ := h
    rw [List.map_cons, List.map_cons, ih, one.right ok (ok.stands _ _ hv).is (ok.stands _ _ hw).is]

/-- Two proofs, by what's declared of them, and the first one's type is the second one's as it stands, or is unfolded to it (`are_proofs_of_one`). -/
inductive OneProp (E : World O) (named : List Nat) (S : Slots) (a b : Val) : Slots → Prop where
  | one {A envA B envB l S1 S2 S3} (h1 : Says E named S a A envA S1) (h2 : OfSort E named S1 A envA l S2) (hl : E.isZero l = true) (h3 : Says E named S2 b B envB S3)
      (h : IsOne named S3 (.term A envA) (.term B envB)) : OneProp E named S a b S3
  | unfolded {A envA B envB l c ls xs ys S1 S2 S3 S4 S5} (h1 : Says E named S a A envA S1) (h2 : OfSort E named S1 A envA l S2) (hl : E.isZero l = true) (h3 : Says E named S2 b B envB S3)
      (h4 : Heads named c ls B envB S3 [] S4 ys) (p : B.plain = true) (h5 : Comes E named (.term A envA) S4 ⟨c, ls, xs⟩ S5) (h : AllOne named S5 xs ys) : OneProp E named S a b S5

theorem OneProp.right {named : List Nat} {S S' : Slots} {a b : Val} (h : OneProp E named S a b S') {D : Den} {σ : List CTm} (ok : Ok T D named σ S)
    (ha : ∀ i, a.slots named i → i < S.length) (hb : ∀ i, b.slots named i → i < S.length) {t u : Tm} (i : Is D named σ t a) (j : Is D named σ u b) (kt : T.ok t) (ku : T.ok u) :
    ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ Same1 E T.eq t u := by
  cases h with
  | @one A envA B envB l S1 S2 _ h1 h2 hl h3 h =>
    obtain ⟨D1, a1, ok1, l1, he, c, ls, as, st, et, tt⟩ := h1.right ok ha i kt
    have kA := T.type kt tt
    obtain ⟨D2, a2, ok2, l2, pr⟩ := h2.right ok1 he kA
    have a02 := a1.trans a2 l1
    have l02 := Nat.le_trans l1 l2
    obtain ⟨D3, a3, ok3, l3, he', c', ls', bs, st', eu, tu⟩ := h3.right ok2 (fun i h => Nat.lt_of_lt_of_le (hb i h) l02) (j.alike a02 ok.first hb) ku
    have a13 := a2.trans a3 l2
    have e := h.right ok3 (t := D3.look named (.term A envA)) (u := D3.look named (.term B envB)) rfl rfl
    have e1 : D1.look named (.term A envA) = D3.look named (.term A envA) := look_alike a13 ok1.first (at_ := .term _ _) he
    refine ⟨D3, a02.trans a3 l02, ok3, Nat.le_trans l02 l3, ?_⟩
    rw [et] at tt ⊢
    rw [eu] at tu ⊢
    exact .proofs st st' tt pr hl tu (by rw [e1, e] at kA ⊢; exact T.refl kA)
  | @unfolded A envA B envB l c ls xs ys S1 S2 S3 S4 _ h1 h2 hl h3 h4 pl h5 h =>
    obtain ⟨D1, a1, ok1, l1, he, c1, ls1, as, st, et, tt⟩ := h1.right ok ha i kt
    have kA := T.type kt tt
    obtain ⟨D2, a2, ok2, l2, pr⟩ := h2.right ok1 he kA
    have a02 := a1.trans a2 l1
    have l02 := Nat.le_trans l1 l2
    obtain ⟨D3, a3, ok3, l3, he', c', ls', bs, st', eu, tu⟩ := h3.right ok2 (fun i h => Nat.lt_of_lt_of_le (hb i h) l02) (j.alike a02 ok.first hb) ku
    obtain ⟨D4, a4, ok4, l4, hys, p4⟩ := heads_right h4 ok3 he' (fun i m => by simp at m) (T.type ku tu)
    have p4 : Plain _ _ := p4
    have l14 : S1.length ≤ S4.length := Nat.le_trans l2 (Nat.le_trans l3 l4)
    have a14 := a2.trans (a3.trans a4 l3) l2
    have e1 : D1.look named (.term A envA) = D4.look named (.term A envA) := look_alike a14 ok1.first (at_ := .term _ _) he
    obtain ⟨D5, a5, ok5, l5, hxs, e5⟩ := h5.right ok4 (fun i m => Nat.lt_of_lt_of_le (he i m) l14) (by rw [← e1]; exact kA)
    have e2 : D3.look named (.term B envB) = (Tm.const c ls).apps (ys.map fun s => (D4 s).1) := by
      rw [show D3.look named (.term B envB) = B.inst (D3.env named envB) 0 from rfl, env_alike a4 ok3.first he']; exact p4.one (plain_inst pl)
    refine ⟨D5, (a02.trans (a3.trans (a4.trans a5 l4) l3) l02), ok5, Nat.le_trans l02 (Nat.le_trans l3 (Nat.le_trans l4 l5)), ?_⟩
    rw [et] at tt ⊢
    rw [eu] at tu ⊢
    refine .proofs st st' tt pr hl tu (Theory.Same.eq kA ?_)
    rw [e1, e2, map_alike a5 hys, ← h.right ok5]; exact e5

/-- Each two of these slots are one term, or two proofs of one proposition (`is_that`). At the end: whether there were such proofs. -/
inductive AreSame (E : World O) (named : List Nat) : List Nat → List Nat → Slots → Slots → Bool → Prop where
  | nil {S} : AreSame E named [] [] S S false
  | one {a b as bs S S' v w p} (ha : S.terms[a]? = some v) (hb : S.terms[b]? = some w) (h : IsOne named S v w) (more : AreSame E named as bs S S' p) : AreSame E named (a :: as) (b :: bs) S S' p
  | proofs {a b as bs S S1 S' v w p} (ha : S.terms[a]? = some v) (hb : S.terms[b]? = some w) (h : OneProp E named S v w S1) (more : AreSame E named as bs S1 S' p) :
      AreSame E named (a :: as) (b :: bs) S S' true

theorem AreSame.right {named : List Nat} {as bs : List Nat} {S S' : Slots} {p : Bool} (h : AreSame E named as bs S S' p) : ∀ {D : Den} {σ : List CTm}, Ok T D named σ S →
    (∀ s ∈ as, s < S.length) → (∀ s ∈ bs, s < S.length) →
    ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ Sames E T.eq (as.map fun s => (D' s).1) (bs.map fun s => (D' s).1) ∧
      (p = false → (as.map fun s => (D' s).1) = bs.map fun s => (D' s).1) := by
  induction h with
  | nil => intro D σ ok _ _; exact ⟨D, fun _ _ => rfl, ok, Nat.le_refl _, .nil, fun _ => rfl⟩
  | @one a b as bs S S' v w p ha hb h _ ih =>
    intro D σ ok la lb
    have e := h.right ok (ok.stands _ _ ha).is (ok.stands _ _ hb).is
    obtain ⟨D', a', ok', l, r, all⟩ := ih ok (fun s m => la s (List.mem_cons_of_mem _ m)) (fun s m => lb s (List.mem_cons_of_mem _ m))
    have e' : (D' a).1 = (D' b).1 := by rw [← a' a (la _ (List.mem_cons_self ..)), ← a' b (lb _ (List.mem_cons_self ..)), e]
    refine ⟨D', a', ok', l, .cons ?_ r, fun h => by rw [List.map_cons, List.map_cons, all h, e']⟩
    show Same1 E T.eq (D' a).1 (D' b).1
    rw [e']; exact .one _
  | @proofs a b as bs S S1 S' v w p ha hb h _ ih =>
    intro D σ ok la lb
    obtain ⟨D1, a1, ok1, l1, q⟩ := h.right ok (ok.there' _ _ ha) (ok.there' _ _ hb) (ok.stands _ _ ha).is (ok.stands _ _ hb).is (ok.good _ (la _ (List.mem_cons_self ..)))
      (ok.good _ (lb _ (List.mem_cons_self ..)))
    obtain ⟨D', a2, ok', l2, r, _⟩ := ih ok1 (fun s m => Nat.lt_of_lt_of_le (la s (List.mem_cons_of_mem _ m)) l1) (fun s m => Nat.lt_of_lt_of_le (lb s (List.mem_cons_of_mem _ m)) l1)
    have a3 := a1.trans a2 l1
    refine ⟨D', a3, ok', Nat.le_trans l1 l2, .cons ?_ r, fun h => by cases h⟩
    show Same1 E T.eq (D' a).1 (D' b).1
    rw [← a3 a (la _ (List.mem_cons_self ..)), ← a3 b (lb _ (List.mem_cons_self ..))]; exact q

/-- The type is of some sort by its declaration: the kernel asks for that before it looks at the parts of two types that aren't one term. -/
def HasSort (E : World O) (named : List Nat) (S : Slots) (C : Type_) : Prop :=
  ∃ b l env, Declared E C.c C.ls C.args b ∧ StandsFor named S (.term b C.args.reverse) (.inl (.sort l, env))

theorem HasSort.right {named : List Nat} {S : Slots} {C : Type_} (h : HasSort E named S C) {D : Den} {σ : List CTm} (ok : Ok T D named σ S) : ∃ l, Ty E (C.tm D) (.sort l) := by
  obtain ⟨b, l, env, d, so⟩ := h
  have q := d.right D named
  have so := so.right ok (t := D.look named (.term b C.args.reverse)) rfl
  simp only [IsIt, Tm.inst] at so
  exact ⟨l, by rw [← so]; exact q⟩

/-! ## They set no variable -/

theorem Comes.vars {named : List Nat} {at_ : Look_} {S S' : Slots} {C : Type_} (h : Comes E named at_ S C S') {n : Nat} (f : Set_ n S) : Set_ n S' := by
  obtain ⟨_, _, st, _⟩ := h
  exact steps_vars st f

theorem Typed.vars {named : List Nat} {S S' : Slots} {v : Val} {b : Tm} {env : List Nat} (h : Typed E named S v b env S') {n : Nat} (f : Set_ n S) : Set_ n S' := by
  cases h with
  | is _ he => exact heads_vars he f

theorem Says.vars {named : List Nat} {S S' : Slots} {v : Val} {b : Tm} {env : List Nat} (h : Says E named S v b env S') {n : Nat} (f : Set_ n S) : Set_ n S' := by
  cases h with
  | is _ he => exact heads_vars he f

theorem OfSort.vars {named : List Nat} {S S' : Slots} {t : Tm} {env : List Nat} {l : Nat} (h : OfSort E named S t env l S') {n : Nat} (f : Set_ n S) : Set_ n S' := by
  cases h with
  | is he => exact heads_vars he f

theorem OneProp.vars {named : List Nat} {S S' : Slots} {a b : Val} (h : OneProp E named S a b S') {n : Nat} (f : Set_ n S) : Set_ n S' := by
  cases h with
  | one h1 h2 _ h3 _ => exact h3.vars (h2.vars (h1.vars f))
  | unfolded h1 h2 _ h3 h4 _ h5 _ => exact h5.vars (heads_vars h4 (h3.vars (h2.vars (h1.vars f))))

theorem AreSame.vars {named : List Nat} {as bs : List Nat} {S S' : Slots} {p : Bool} (h : AreSame E named as bs S S' p) {n : Nat} : Set_ n S → Set_ n S' := by
  induction h with
  | nil => exact id
  | one _ _ _ _ ih => exact ih
  | proofs _ _ h _ ih => exact fun f => ih (h.vars f)

/-! ## The rule -/

/-- That the recursor `r` takes the proof in the slot `major` for its type's first constructor `d` (`rule_of_k`). -/
structure IsK (E : World O) (named : List Nat) (r : Recursor) (S : Slots) (major : Nat) (d : Nat) (S' : Slots) : Prop where
  is_ : ∃ (v : Val) (t u : Tm) (env : List Nat) (us : Nat) (its own : List Nat) (S1 S2 S3 : Slots) (p : Bool), S.terms[major]? = some v ∧ Typed E named S v t env S1 ∧
    Comes E named (.term t env) S1 ⟨r.of, us, its⟩ S2 ∧ r.params ≤ its.length ∧ E.firstCtor r.of = some d ∧ (E.ctor d).isSome ∧ Declared E d us (its.take r.params) u ∧
    Heads named r.of us u (its.take r.params).reverse S2 [] S3 own ∧ u.plain = true ∧ AreSame E named its own S3 S' p ∧ (p = true → HasSort E named S' ⟨r.of, us, its⟩)

theorem IsK.vars {named : List Nat} {r : Recursor} {S S' : Slots} {major d : Nat} (h : IsK E named r S major d S') {n : Nat} (f : Set_ n S) : Set_ n S' := by
  obtain ⟨v, t, u, env, us, its, own, S1, S2, S3, p, _, h1, h2, _, _, _, _, h3, _, h4, _⟩ := h
  exact h4.vars (heads_vars h3 (h2.vars (h1.vars f)))

/-- The recursor on that proof is the rule's side. -/
theorem IsK.right {named : List Nat} {r : Recursor} {S S' : Slots} {major d c : Nat} (h : IsK E named r S major d S') (hr : E.recursor c = some r) (k : r.k = true)
    {D : Den} {σ : List CTm} (ok : Ok T D named σ S) (hm : major < S.length) :
    ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ ∀ {ls j : Nat} {as : List Tm} {side : Tm},
      as.length = r.major → r.rules.findIdx? (·.1 = d) = some j → r.rules[j]? = some (d, 0) → E.side c j ls = some side →
      Red E T.eq (.app ((Tm.const c ls).apps as) (D' major).1) (side.apps (as.take r.first)) := by
  obtain ⟨v, t, u, env, us, its, own, S1, S2, S3, p, hv, h1, h2, lp, ct, is_, dc, h3, pl, h4, h5⟩ := h
  obtain ⟨D1, a1, ok1, l1, he, t1⟩ := h1.right ok (ok.there' _ _ hv) (ok.stands _ _ hv).is (ok.good _ hm)
  have k1 := T.type (ok.good _ hm) t1
  obtain ⟨D2, a2, ok2, l2, hi, e2⟩ := h2.right ok1 he k1
  have hi' : ∀ s ∈ its.take r.params, s < S2.length := fun s m => hi s (List.mem_of_mem_take m)
  -- the constructor with the type's parameters is good where the type is, and so is its own type
  have k2 : T.ok ((Tm.const r.of us).apps (((its.take r.params).map fun s => (D2 s).1) ++ ((its.drop r.params).map fun s => (D2 s).1))) := by
    rw [← List.map_append, List.take_append_drop]; exact e2.good k1
  have k3 := T.type (T.first hr k ct is_ (by simp; omega) k2) (dc.right D2 named)
  obtain ⟨D3, a3, ok3, l3, hj, p3⟩ := heads_right h3 ok2 (fun s m => hi' s (List.mem_reverse.1 m)) (fun i m => by simp at m) k3
  have p3 : Plain _ _ := p3
  obtain ⟨D4, a4, ok4, l4, al, all⟩ := h4.right ok3 (fun s m => Nat.lt_of_lt_of_le (hi s m) l3) hj
  have a34 := a3.trans a4 l3
  have a24 := a2.trans a34 l2
  have l24 := Nat.le_trans l3 l4
  refine ⟨D4, a1.trans a24 l1, ok4, Nat.le_trans l1 (Nat.le_trans l2 l24), fun n first it s => ?_⟩
  -- the proof's type, and the one that the constructor has with its parameters
  have m1 : (D major).1 = (D4 major).1 := by rw [a1 major hm, a24 major (Nat.lt_of_lt_of_le hm l1)]
  have split : ((its.take r.params).map fun s => (D4 s).1) ++ ((its.drop r.params).map fun s => (D4 s).1) = its.map fun s => (D4 s).1 := by
    rw [← List.map_append, List.take_append_drop]
  have w : T.Same (D1.look named (.term t env)) ((Tm.const r.of us).apps (((its.take r.params).map fun s => (D4 s).1) ++ ((its.drop r.params).map fun s => (D4 s).1))) := by
    rw [split, ← map_alike a34 hi]; exact e2
  have dt := dc.right D4 named
  have own_ : D4.look named (.term u (its.take r.params).reverse) = (Tm.const r.of us).apps (own.map fun s => (D4 s).1) := by
    have lk : D3.look named (.term u (its.take r.params).reverse) = D4.look named (.term u (its.take r.params).reverse) :=
      look_alike a4 ok3.first (at_ := .term _ _) fun s m => Nat.lt_of_lt_of_le (hi' s (List.mem_reverse.1 m)) l3
    rw [← lk, ← map_alike a4 hj]; exact p3.one (plain_inst pl)
  rw [own_] at dt
  refine .ruleK hr k n (m1 ▸ t1) (w.eq k1) (by simp; omega) ct is_ dt (by rw [split]; exact al) ?_ first it s
  rw [split]
  cases p with
  | false => exact .inl (all rfl)
  | true => exact .inr ((h5 rfl).right ok4)

end Rules
