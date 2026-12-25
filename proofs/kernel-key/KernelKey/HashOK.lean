import KernelKey.Hash
/-!
# A value's hash is its term's

`Tables.Right.hash_ok`: whatever was hashed before, and wherever the reading left off, what `hash_value` gives for a value is the hash
of the term that the value stands for. With it the key's proof (`KeyOK.lean`) has all that it asks of hashes.
-/

namespace KernelKey

theorem Tm.close_apps {ρ : V → Option Nat} {d : Nat} : ∀ (args : List Tm) (f : Tm),
    (Tm.apps f args).close ρ d = .apps (f.close ρ d) (args.map (·.close ρ d))
  | [], _ => rfl
  | a :: as, f => close_apps as (.app f a)

theorem Tm.close_of_none {ρ : V → Option Nat} (h : ∀ x, ρ x = none) (t : Tm) (d : Nat) : t.close ρ d = t :=
  Tm.close_eq_self t d fun x _ => h x

section

variable {m : Mix} {tb : Tables}

theorem Tables.hashOf_apps : ∀ (args : List Tm) (f : Tm),
    tb.hashOf m (.apps f args) = args.foldl (fun h a => m.node 7 h (tb.hashOf m a)) (tb.hashOf m f)
  | [], _ => rfl
  | a :: as, f => hashOf_apps as (.app f a)

/-- **What is kept for the session** are the hashes of the terms. -/
structure Tables.KeptOK (m : Mix) (tb : Tables) (kept : Hashes) : Prop where
  value : ∀ v h, kept[(v, 0)]? = some h → h = tb.hashOf m (tb.term v)
  term : ∀ e s h, kept[(e, s + 1)]? = some h → h = tb.hashOf m (tb.read e s)

/-- What a value's term is where the binders `vars` are among the `D` around it. -/
abbrev Tables.at (tb : Tables) (vars : List Bound) (D : Nat) (v : V) : Tm := (tb.term v).close (Binders.rho vars) D

/-- What is kept beside the binders: a hash under any binders among which the one numbered `n` is the innermost that counts. -/
def Tables.DoneOK (m : Mix) (tb : Tables) (b : Binders) (done : Std.HashMap (V × Nat × Nat) UInt64) : Prop :=
  ∀ v D n h, done[(v, D, n)]? = some h → n ≤ b.entered ∧ (b.On n → h = tb.hashOf m (tb.at (b.from n) D v))

structure Tables.Fine (m : Mix) (tb : Tables) (st : Read) : Prop where
  kept : tb.KeptOK m st.kept
  done : tb.DoneOK m st.b st.done

/-- A reading that went on from `st` to `st'` and is among the same binders again. -/
structure Tables.Goes (m : Mix) (tb : Tables) (st st' : Read) : Prop where
  fine : tb.Fine m st'
  vars : st'.b.vars = st.b.vars
  now : st'.b.now = st.b.now
  keeps : st.b.Keeps st'.b

theorem Tables.DoneOK.keeps {b b' : Binders} {done : Std.HashMap (V × Nat × Nat) UInt64} (h : tb.DoneOK m b done) (g : b.Keeps b') :
    tb.DoneOK m b' done := fun v D n x hx => by
  obtain ⟨hn, e⟩ := h v D n x hx
  refine ⟨Nat.le_trans hn g.entered, fun hon => ?_⟩
  obtain ⟨hon, e'⟩ := g.same n hn hon
  rw [e']
  exact e hon

theorem Tables.Goes.refl {st : Read} (h : tb.Fine m st) : tb.Goes m st st := ⟨h, rfl, rfl, .refl _⟩

theorem Tables.Goes.trans {a b c : Read} (h : tb.Goes m a b) (g : tb.Goes m b c) : tb.Goes m a c :=
  ⟨g.fine, g.vars.trans h.vars, g.now.trans h.now, h.keeps.trans g.keeps⟩

theorem Tables.Goes.ok {st st' : Read} (h : tb.Goes m st st') {D : Nat} (hb : st.b.OK tb D) : st'.b.OK tb D := by
  refine ⟨fun c hc => ?_, h.vars ▸ hb.order, by rw [h.now, h.vars, hb.now]⟩
  have := hb.each c (h.vars ▸ hc)
  have := h.keeps.entered
  exact ⟨by simp_all, by omega, by omega, by omega⟩

variable (ok : tb.Right)
include ok

/-- A value that can't name any of the binders' variables stands for its own term. -/
theorem Tables.Right.at_plain {b : Binders} {D : Nat} (hb : b.OK tb D) {v : V} (h : b.mayBeIn v (tb.isOpen v) = false) :
    tb.at b.vars D v = tb.term v := by
  refine Tm.close_eq_self _ _ fun x hx => ?_
  rw [Binders.rho_around ok.wf hb (ok.wf.names_term x v hx)]
  have : b.around v (tb.isOpen v) = 0 := by
    simp only [Binders.around]
    split
    · next ho =>
      simp only [Binders.mayBeIn, ho, Bool.true_and, List.any_eq_false, decide_eq_true_eq] at h
      have : b.vars.find? (fun c => decide (c.x ≤ v)) = none := by
        simp only [List.find?_eq_none, decide_eq_true_eq]
        exact h
      rw [this]; rfl
    · rfl
  rw [this, Binders.from_zero hb]
  rfl

theorem Tables.Right.keptHash_ok {st : Read} (hf : tb.Fine m st) {D : Nat} (hb : st.b.OK tb D) {v : V} {h : UInt64}
    (e : tb.keptHash v D st = some h) : h = tb.hashOf m (tb.at st.b.vars D v) := by
  simp only [Tables.keptHash] at e
  split at e
  · obtain ⟨_, e'⟩ := hf.done v D _ h e
    rw [← Binders.from_now hb]
    exact e' (Binders.on_now hb)
  · next hn => rw [ok.at_plain hb (by simpa using hn)]; exact hf.kept.value v h e

theorem Tables.Right.keepHash_ok {st : Read} (hf : tb.Fine m st) {D : Nat} (hb : st.b.OK tb D) {v : V} {h : UInt64}
    (e : h = tb.hashOf m (tb.at st.b.vars D v)) : tb.Goes m st (tb.keepHash v D h st) := by
  simp only [Tables.keepHash]
  split
  · refine ⟨⟨hf.kept, fun w E n x hx => ?_⟩, rfl, rfl, .refl _⟩
    simp only [Std.HashMap.getElem?_insert] at hx
    split at hx
    · next he =>
      simp only [beq_iff_eq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      cases hx
      exact ⟨(Binders.on_now hb).le hb, fun _ => by rw [Binders.from_now hb]; exact e⟩
    · exact hf.done w E n x hx
  · next hn =>
    rw [ok.at_plain hb (by simpa using hn)] at e
    refine ⟨⟨⟨fun w x hx => ?_, fun w s x hx => ?_⟩, hf.done⟩, rfl, rfl, .refl _⟩
    · simp only [Std.HashMap.getElem?_insert] at hx
      split at hx
      · next he => simp only [beq_iff_eq, Prod.mk.injEq, and_true] at he; cases hx; subst he; exact e
      · exact hf.kept.value w x hx
    · simp only [Std.HashMap.getElem?_insert] at hx
      split at hx
      · next he => simp at he
      · exact hf.kept.term w s x hx

omit ok in
/-- What hashes a value, and hashes it right. -/
def Tables.ValueOK (m : Mix) (tb : Tables) (value : HashValue) : Prop :=
  ∀ {v D st h st'}, tb.Fine m st → st.b.OK tb D → value v D st = some (h, st') →
    h = tb.hashOf m (tb.at st.b.vars D v) ∧ tb.Goes m st st'

omit ok in
theorem Tables.hashArgs_ok {value : HashValue} (hv : tb.ValueOK m value) {D : Nat} : ∀ {args : List V} {st st' : Read} {h h' : UInt64} {f : Tm},
    tb.Fine m st → st.b.OK tb D → h = tb.hashOf m f → hashArgs m value D args h st = some (h', st') →
    h' = tb.hashOf m (.apps f (args.map (tb.at st.b.vars D))) ∧ tb.Goes m st st'
  | [], st, st', h, h', f, hf, _, e, r => by
    simp only [hashArgs, Option.some.injEq, Prod.mk.injEq] at r
    obtain ⟨rfl, rfl⟩ := r
    exact ⟨e, .refl hf⟩
  | a :: as, st, st', h, h', f, hf, hb, e, r => by
    simp only [hashArgs, Option.bind_eq_some_iff] at r
    obtain ⟨⟨x, st₁⟩, hx, r⟩ := r
    obtain ⟨ex, g⟩ := hv hf hb hx
    obtain ⟨e', g'⟩ := hashArgs_ok hv g.fine (g.ok hb) (f := .app f (tb.at st.b.vars D a)) (by rw [e, ex]; rfl) r
    refine ⟨?_, g.trans g'⟩
    rw [e', g.vars]
    rfl

omit ok in
/-- The parts of an application, each on from the one before: the first from `f`, the last `v`. -/
def Tables.Linked (tb : Tables) (v : V) : V → List V → Prop
  | f, [] => f = v
  | f, p :: ps => (∃ hd before own n, tb.node p = .app hd before own n ∧ before.getD hd = f) ∧ Linked tb v p ps

theorem Tables.Right.hashFrom_ok {st : Read} (hf : tb.Fine m st) {D : Nat} (hb : st.b.OK tb D) {v hd : V} : ∀ {n : Nat} {p : V} {rest : List V}
    {r : Option UInt64} {parts : List V}, (∃ before own k, tb.node p = .app hd before own k) → tb.Linked v p rest →
    tb.hashFrom D st n p (p :: rest) = some (r, parts) →
    ∃ f, tb.Linked v f parts ∧ (r = none → f = hd) ∧ ∀ h, r = some h → h = tb.hashOf m (tb.at st.b.vars D f)
  | 0, _, _, _, _, _, _, h => by simp [Tables.hashFrom] at h
  | n + 1, p, rest, r, parts, ⟨before, own, k, hp⟩, hl, h => by
    simp only [Tables.hashFrom, hp] at h
    cases before with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hd, ⟨⟨hd, none, own, k, hp, rfl⟩, hl⟩, fun _ => rfl, fun _ e => by simp at e⟩
    | some b =>
      simp only at h
      split at h
      · next x hx =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨b, ⟨⟨hd, some b, own, k, hp, rfl⟩, hl⟩, fun e => by simp at e, fun _ e => by cases e; exact ok.keptHash_ok hf hb hx⟩
      · obtain ⟨b', o', hb'⟩ := (ok.once.apps p hd (some b) own k hp).2.2.2 b rfl
        have hl' : tb.Linked v b (p :: rest) := ⟨⟨hd, some b, own, k, hp, rfl⟩, hl⟩
        exact Right.hashFrom_ok hf hb ⟨b', o', _, hb'⟩ hl' h

/-- An application, by what it goes on from and its own arguments. -/
theorem Tables.Right.at_app {vars : List Bound} {D : Nat} {p hd : V} {before : Option V} {own : List V} {n : Nat}
    (hp : tb.node p = .app hd before own n) :
    tb.at vars D p = .apps (tb.at vars D (before.getD hd)) (own.map (tb.at vars D)) := by
  rw [Tables.at, ok.wf.term_eq]
  simp only [hp, Tm.close_apps, List.map_map]
  rfl

theorem Tables.Right.hashParts_ok {value : HashValue} (hv : tb.ValueOK m value) {v : V} {D : Nat} : ∀ {parts : List V} {f : V} {st st' : Read}
    {h h' : UInt64}, tb.Fine m st → st.b.OK tb D → h = tb.hashOf m (tb.at st.b.vars D f) → tb.Linked v f parts →
    tb.hashParts m value v D parts h st = some (h', st') → h' = tb.hashOf m (tb.at st.b.vars D v) ∧ tb.Goes m st st'
  | [], f, st, st', h, h', hf, _, e, hl, r => by
    simp only [Tables.hashParts, Option.some.injEq, Prod.mk.injEq] at r
    obtain ⟨rfl, rfl⟩ := r
    exact ⟨by rw [← show f = v from hl]; exact e, .refl hf⟩
  | p :: ps, f, st, st', h, h', hf, hb, e, ⟨⟨hd, before, own, n, hp, hf'⟩, hl⟩, r => by
    simp only [Tables.hashParts, hp, Option.bind_eq_some_iff] at r
    obtain ⟨⟨x, st₁⟩, hx, r⟩ := r
    obtain ⟨ex, g⟩ := Tables.hashArgs_ok hv hf hb e hx
    rw [← hf', ← ok.at_app hp] at ex
    have g' : tb.Goes m st₁ (if p = v then st₁ else tb.keepHash p D x st₁) := by
      split
      · exact .refl g.fine
      · exact ok.keepHash_ok g.fine (g.ok hb) (by rw [g.vars]; exact ex)
    have t := g.trans g'
    obtain ⟨e', g''⟩ := Right.hashParts_ok hv t.fine (t.ok hb) (by rw [t.vars]; exact ex) hl r
    exact ⟨by rw [e', t.vars], t.trans g''⟩

omit ok in
/-- Under one more binder. -/
theorem Tables.hashUnder_ok {value : HashValue} (hv : tb.ValueOK m value) {x : Option V} {t : V} {D : Nat} {st st' : Read} {h : UInt64}
    (hf : tb.Fine m st) (hb : st.b.OK tb D) (hx : ∀ y, x = some y → tb.isOpen y = true)
    (r : hashUnder value x t D st = some (h, st')) :
    h = tb.hashOf m ((Tm.bind x (tb.term t)).close (Binders.rho st.b.vars) (D + 1)) ∧ tb.Goes m st st' := by
  cases x with
  | none =>
    obtain ⟨e, g⟩ := hv hf hb.more r
    exact ⟨e, g⟩
  | some x =>
    simp only [hashUnder, Option.map_eq_some_iff, Prod.mk.injEq] at r
    obtain ⟨⟨h', st₁⟩, r, rfl, rfl⟩ := r
    have hent := hb.enter (hx x rfl)
    have kent := Binders.keeps_enter (b := st.b) x D
    obtain ⟨e, g⟩ := hv (st := { st with b := st.b.enter x D }) ⟨hf.kept, hf.done.keeps kent⟩ hent r
    have hvars : st₁.b.vars = (st.b.enter x D).vars := g.vars
    have ktail := Binders.keeps_leave (g.ok hent) st.b.now
    refine ⟨?_, ⟨⟨g.fine.kept, g.fine.done.keeps ktail⟩, ?_, rfl, kent.trans (g.keeps.trans ktail)⟩⟩
    · rw [e]
      have := Tm.close_only (Binders.rho st.b.vars) x D (tb.term t) 0
      simp only [Nat.add_zero] at this
      simp only [Tm.bind, this, Tables.at, Binders.rho_enter]
    · simp only [Binders.leave, hvars, Binders.enter, List.tail_cons]

/-! ## The terms of the store -/

omit ok in
def Tables.FixedOK (m : Mix) (tb : Tables) (fixed : HashFixed) : Prop :=
  ∀ {e sub kept h kept'}, tb.KeptOK m kept → fixed e sub kept = some (h, kept') → h = tb.hashOf m (tb.read e sub) ∧ tb.KeptOK m kept'

omit ok in
theorem Tables.KeptOK.insert_term {kept : Hashes} (hk : tb.KeptOK m kept) {e : ExprId} {s : SubId} {h : UInt64}
    (eh : h = tb.hashOf m (tb.read e s)) : tb.KeptOK m (kept.insert (e, s + 1) h) where
  value v x hx := by
    simp only [Std.HashMap.getElem?_insert] at hx
    split at hx
    · next he => simp at he
    · exact hk.value v x hx
  term f t x hx := by
    simp only [Std.HashMap.getElem?_insert] at hx
    split at hx
    · next he =>
      simp only [beq_iff_eq, Prod.mk.injEq, Nat.add_right_cancel_iff] at he
      obtain ⟨rfl, rfl⟩ := he
      cases hx
      exact eh
    · exact hk.term f t x hx

omit ok in
theorem Tables.WF.hashFixedParts_ok (wf : tb.WF) {fixed : HashFixed} (hf : tb.FixedOK m fixed) : tb.FixedOK m (tb.hashFixedParts m fixed) := by
  intro e sub kept h kept' hk r
  rw [wf.read_eq e sub]
  unfold Tables.hashFixedParts at r
  cases hs : tb.shape e <;> simp only [hs, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at r
  case bvar i => obtain ⟨rfl, rfl⟩ := r; exact ⟨rfl, hk⟩
  case leaf l => obtain ⟨rfl, rfl⟩ := r; exact ⟨rfl, hk⟩
  case app f a =>
    obtain ⟨⟨x, k₁⟩, hx, ⟨y, k₂⟩, hy, rfl, rfl⟩ := r
    obtain ⟨rfl, hk₁⟩ := hf hk hx
    obtain ⟨rfl, hk₂⟩ := hf hk₁ hy
    exact ⟨rfl, hk₂⟩
  case binder k t b =>
    obtain ⟨⟨x, k₁⟩, hx, ⟨y, k₂⟩, hy, rfl, rfl⟩ := r
    obtain ⟨rfl, hk₁⟩ := hf hk hx
    obtain ⟨rfl, hk₂⟩ := hf hk₁ hy
    exact ⟨rfl, hk₂⟩
  case letE dep t v b =>
    obtain ⟨⟨x, k₁⟩, hx, ⟨y, k₂⟩, hy, ⟨z, k₃⟩, hz, rfl, rfl⟩ := r
    obtain ⟨rfl, hk₁⟩ := hf hk hx
    obtain ⟨rfl, hk₂⟩ := hf hk₁ hy
    obtain ⟨rfl, hk₃⟩ := hf hk₂ hz
    exact ⟨rfl, hk₃⟩
  case proj s i x =>
    obtain ⟨⟨x, k₁⟩, hx, rfl, rfl⟩ := r
    obtain ⟨rfl, hk₁⟩ := hf hk hx
    exact ⟨rfl, hk₁⟩
  case data k x =>
    obtain ⟨⟨x, k₁⟩, hx, rfl, rfl⟩ := r
    obtain ⟨rfl, hk₁⟩ := hf hk hx
    exact ⟨rfl, hk₁⟩

omit ok in
theorem Tables.WF.hashFixedStep_ok (wf : tb.WF) {fixed : HashFixed} (hf : tb.FixedOK m fixed) : tb.FixedOK m (tb.hashFixedStep m fixed) := by
  intro e sub kept h kept' hk r
  simp only [Tables.hashFixedStep] at r
  split at r
  · exact wf.hashFixedParts_ok hf hk r
  · -- What's kept is kept under a substitution that says the same of the term.
    have hsub : tb.read e (if tb.params e then sub else 0) = tb.read e sub := wf.read_fixed e sub
    generalize (if tb.params e then sub else 0) = s at hsub r
    split at r
    · next x hx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at r
      obtain ⟨rfl, rfl⟩ := r
      exact ⟨by rw [← hsub]; exact hk.term e s x hx, hk⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at r
      obtain ⟨⟨x, k₁⟩, hx, rfl, rfl⟩ := r
      obtain ⟨ex, hk₁⟩ := wf.hashFixedParts_ok hf hk hx
      exact ⟨by rw [← hsub]; exact ex, hk₁.insert_term ex⟩

omit ok in
theorem Tables.WF.hashFixed_ok (wf : tb.WF) : ∀ n, tb.FixedOK m (tb.hashFixed m n)
  | 0 => fun _ r => by simp [Tables.hashFixed] at r
  | n + 1 => wf.hashFixedStep_ok (hashFixed_ok wf n)

/-! ## The terms of a closure -/

omit ok in
/-- What the term `e` of the closure `w` is under `d` of its binders, where the binders `vars` are among those around the closure. -/
abbrev Tables.inner (tb : Tables) (vars : List Bound) (w : Walk) (e : ExprId) (d : Nat) : Tm :=
  ((tb.read e w.sub).inst (tb.around w.env) d).close (Binders.rho vars) (w.depth + d)

omit ok in
def Tables.WalkOK (m : Mix) (tb : Tables) (vars : List Bound) (w : Walk) : Prop :=
  ∀ e d h, w.done[(e, d)]? = some h → h = tb.hashOf m (tb.inner vars w e d)

omit ok in
/-- The same closure, read on. -/
structure Tables.Walks (m : Mix) (tb : Tables) (vars : List Bound) (w w' : Walk) : Prop where
  env : w'.env = w.env
  sub : w'.sub = w.sub
  depth : w'.depth = w.depth
  ok : tb.WalkOK m vars w'

omit ok in
theorem Tables.Walks.inner {vars : List Bound} {w w' : Walk} (h : tb.Walks m vars w w') (e : ExprId) (d : Nat) :
    tb.inner vars w' e d = tb.inner vars w e d := by
  simp only [Tables.inner, h.env, h.sub, h.depth]

omit ok in
theorem Tables.Walks.trans {vars : List Bound} {a b c : Walk} (h : tb.Walks m vars a b) (g : tb.Walks m vars b c) : tb.Walks m vars a c :=
  ⟨g.env.trans h.env, g.sub.trans h.sub, g.depth.trans h.depth, g.ok⟩

omit ok in
/-- What came out of reading a closure's term `t` on from `w` and `st`. -/
structure Tables.Hashed (m : Mix) (tb : Tables) (t : Tm) (w : Walk) (st : Read) (h : UInt64) (w' : Walk) (st' : Read) : Prop where
  hash : h = tb.hashOf m t
  walks : tb.Walks m st.b.vars w w'
  goes : tb.Goes m st st'

omit ok in
def Tables.TermOK (m : Mix) (tb : Tables) (term : HashTerm) : Prop :=
  ∀ {e d w st h w' st'}, tb.Fine m st → st.b.OK tb (w.depth + d) → tb.WalkOK m st.b.vars w → term e d w st = some (h, w', st') →
    tb.Hashed m (tb.inner st.b.vars w e d) w st h w' st'

omit ok in
/-- One reading after another. -/
theorem Tables.TermOK.next {term : HashTerm} (ht : tb.TermOK m term) {e : ExprId} {d D : Nat} {w w₁ w' : Walk} {st st₁ st' : Read}
    {t : Tm} {h h' : UInt64} (f : tb.Hashed m t w st h w₁ st₁) (hD : w.depth + d = D) (hb : st.b.OK tb D)
    (r : term e d w₁ st₁ = some (h', w', st')) :
    h' = tb.hashOf m (tb.inner st.b.vars w e d) ∧ tb.Walks m st.b.vars w w' ∧ tb.Goes m st st' := by
  subst hD
  have g := ht f.goes.fine (by rw [f.walks.depth]; exact f.goes.ok hb) (by rw [f.goes.vars]; exact f.walks.ok) r
  refine ⟨by rw [g.hash, f.goes.vars, f.walks.inner], f.walks.trans ?_, f.goes.trans g.goes⟩
  have := g.walks
  rwa [f.goes.vars] at this

omit ok in
theorem Tables.WF.inner_eq (wf : tb.WF) (vars : List Bound) (w : Walk) (e : ExprId) (d : Nat) :
    tb.inner vars w e d = match tb.shape e with
      | .bvar i => ((if i < d then .bvar i else tb.around w.env (i - d) : Tm)).close (Binders.rho vars) (w.depth + d)
      | .leaf l => .leaf (tb.subst w.sub l)
      | .app f a => .app (tb.inner vars w f d) (tb.inner vars w a d)
      | .binder k t b => .binder k (tb.inner vars w t d) (tb.inner vars w b (d + 1))
      | .letE dep t v b => .letE dep (tb.inner vars w t d) (tb.inner vars w v d) (tb.inner vars w b (d + 1))
      | .proj s i x => .proj s i (tb.inner vars w x d)
      | .data k x => .data (tb.canon k) (tb.inner vars w x d) := by
  rw [Tables.inner, wf.read_eq]
  cases tb.shape e <;> rfl

omit ok in
/-- A term of the closure that has none of the closure's variables is itself. -/
theorem Tables.WF.inner_fixed (wf : tb.WF) (vars : List Bound) (w : Walk) {e : ExprId} {d : Nat} (h : tb.range e ≤ d) :
    tb.inner vars w e d = tb.read e w.sub := by
  rw [Tables.inner, Tm.inst_below _ _ _ ((wf.below_read w.sub e).mono h)]
  exact Tm.close_eq_self _ _ fun x hx => (wf.names_read w.sub x e hx).elim

omit ok in
theorem Tables.WF.spine_ok (wf : tb.WF) (vars : List Bound) (w : Walk) (d : Nat) : ∀ {n : Nat} {e f : ExprId} {args args' : List ExprId},
    tb.spine d n e args = some (f, args') →
    Tm.apps (tb.inner vars w e d) (args.map (tb.inner vars w · d)) = Tm.apps (tb.inner vars w f d) (args'.map (tb.inner vars w · d))
  | 0, _, _, _, _, h => by simp [Tables.spine] at h
  | n + 1, e, f, args, args', h => by
    simp only [Tables.spine] at h
    split at h
    · next g a hs =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      · rw [← spine_ok wf vars w d h, wf.inner_eq vars w e d]
        simp only [hs]
        rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

omit ok in
theorem Tables.hashTermArgs_ok {term : HashTerm} (ht : tb.TermOK m term) {d D : Nat} : ∀ {args : List ExprId} {w w₁ w' : Walk}
    {st st₁ st' : Read} {h h' : UInt64} {f : Tm}, tb.Hashed m f w st h w₁ st₁ → w.depth + d = D → st.b.OK tb D →
    hashTermArgs m term d args h w₁ st₁ = some (h', w', st') →
    tb.Hashed m (.apps f (args.map (tb.inner st.b.vars w · d))) w st h' w' st'
  | [], w, w₁, w', st, st₁, st', h, h', f, hf, _, _, r => by
    simp only [hashTermArgs, Option.some.injEq, Prod.mk.injEq] at r
    obtain ⟨rfl, rfl, rfl⟩ := r
    exact hf
  | a :: as, w, w₁, w', st, st₁, st', h, h', f, hf, hD, hb, r => by
    simp only [hashTermArgs, Option.bind_eq_some_iff] at r
    obtain ⟨⟨x, w₂, st₂⟩, hx, r⟩ := r
    obtain ⟨ex, hw, hg⟩ := ht.next hf hD hb hx
    exact hashTermArgs_ok ht (f := .app f (tb.inner st.b.vars w a d)) ⟨by rw [hf.hash, ex]; rfl, hw, hg⟩ hD hb r

omit ok in
theorem Tables.WF.hashTermParts_ok (wf : tb.WF) {term : HashTerm} (ht : tb.TermOK m term) (n : Nat) :
    tb.TermOK m (tb.hashTermParts m term n) := by
  intro e d w st h w' st' hf hb hw r
  unfold Tables.hashTermParts at r
  have first {e' : ExprId} {h₁ : UInt64} {w₁ : Walk} {st₁ : Read} (hx : term e' d w st = some (h₁, w₁, st₁)) :
      tb.Hashed m (tb.inner st.b.vars w e' d) w st h₁ w₁ st₁ := ht hf hb hw hx
  have he := wf.inner_eq st.b.vars w e d
  cases hs : tb.shape e <;> simp only [hs, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, reduceCtorEq] at r he
  case app f a =>
    obtain ⟨⟨g, args⟩, hg, ⟨x, w₁, st₁⟩, hx, r⟩ := r
    have := Tables.hashTermArgs_ok ht (first hx) rfl hb r
    rw [← wf.spine_ok st.b.vars w d hg] at this
    exact this
  case binder k t b =>
    obtain ⟨⟨x, w₁, st₁⟩, hx, ⟨y, w₂, st₂⟩, hy, rfl, rfl, rfl⟩ := r
    have f := first hx
    obtain ⟨ey, hw₂, hg₂⟩ := ht.next f (d := d + 1) rfl (by rw [← Nat.add_assoc]; exact hb.more) hy
    exact ⟨by rw [he, f.hash, ey]; rfl, hw₂, hg₂⟩
  case letE dep t v b =>
    obtain ⟨⟨x, w₁, st₁⟩, hx, ⟨y, w₂, st₂⟩, hy, ⟨z, w₃, st₃⟩, hz, rfl, rfl, rfl⟩ := r
    have f := first hx
    obtain ⟨ey, hw₂, hg₂⟩ := ht.next f rfl hb hy
    obtain ⟨ez, hw₃, hg₃⟩ := ht.next (t := tb.inner st.b.vars w v d) ⟨ey, hw₂, hg₂⟩ (d := d + 1) rfl
      (by rw [← Nat.add_assoc]; exact hb.more) hz
    exact ⟨by rw [he, f.hash, ey, ez]; rfl, hw₃, hg₃⟩
  case proj s i x =>
    obtain ⟨⟨x, w₁, st₁⟩, hx, rfl, rfl, rfl⟩ := r
    have f := first hx
    exact ⟨by rw [he, f.hash]; rfl, f.walks, f.goes⟩
  case data k x =>
    obtain ⟨⟨x, w₁, st₁⟩, hx, rfl, rfl, rfl⟩ := r
    have f := first hx
    exact ⟨by rw [he, f.hash]; rfl, f.walks, f.goes⟩

omit ok in
theorem Tables.WF.hashTermMet_ok (wf : tb.WF) {term : HashTerm} (ht : tb.TermOK m term) (n : Nat) :
    tb.TermOK m (tb.hashTermMet m term n) := by
  intro e d w st h w' st' hf hb hw r
  have hsame : tb.Walks m st.b.vars w w := ⟨rfl, rfl, rfl, hw⟩
  simp only [Tables.hashTermMet] at r
  split at r
  · next x hx =>
    simp only [Option.some.injEq, Prod.mk.injEq] at r
    obtain ⟨rfl, rfl, rfl⟩ := r
    split at hx
    · exact ⟨hw e d x hx, hsame, .refl hf⟩
    · simp at hx
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at r
    obtain ⟨⟨x, w₂, st₁⟩, hx, rfl, rfl, rfl⟩ := r
    have f := wf.hashTermParts_ok ht n hf hb hw hx
    refine ⟨f.hash, ?_, f.goes⟩
    split
    · refine ⟨f.walks.env, f.walks.sub, f.walks.depth, fun e' d' x' hx' => ?_⟩
      simp only [Std.HashMap.getElem?_insert] at hx'
      split at hx'
      · next he =>
        simp only [beq_iff_eq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        cases hx'
        rw [f.hash, ← f.walks.inner]
      · exact f.walks.ok e' d' x' hx'
    · exact f.walks

omit ok in
theorem Tables.WF.hashTermStep_ok (wf : tb.WF) {value : HashValue} (hv : tb.ValueOK m value) {term : HashTerm} (ht : tb.TermOK m term)
    {fixed : HashFixed} (hfix : tb.FixedOK m fixed) (n : Nat) : tb.TermOK m (tb.hashTermStep m value term fixed n) := by
  intro e d w st h w' st' hf hb hw r
  simp only [Tables.hashTermStep] at r
  split at r
  · next hr =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at r
    obtain ⟨⟨x, kept⟩, hx, rfl, rfl, rfl⟩ := r
    obtain ⟨rfl, hk⟩ := hfix hf.kept hx
    exact ⟨by rw [wf.inner_fixed _ _ hr], ⟨rfl, rfl, rfl, hw⟩, ⟨⟨hk, hf.done⟩, rfl, rfl, .refl _⟩⟩
  · next hr =>
    split at r
    · next i hs =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at r
      obtain ⟨v, hv', ⟨x, st₁⟩, hx, rfl, rfl, rfl⟩ := r
      obtain ⟨rfl, hg⟩ := hv hf hb hx
      have hi : ¬ i < d := by
        have := wf.shapes e
        simp only [Tables.ShapeOK, hs] at this
        omega
      refine ⟨?_, ⟨rfl, rfl, rfl, hw⟩, hg⟩
      rw [wf.inner_eq]
      simp only [hs, hi, ite_false, Tables.around, hv', Option.map_some, Option.getD_some]
    · have f := wf.hashTermMet_ok ht n (w := { w with steps := w.steps + 1 }) hf hb hw r
      exact ⟨f.hash, ⟨f.walks.env, f.walks.sub, f.walks.depth, f.walks.ok⟩, f.goes⟩

/-! ## The values -/

theorem Tables.Right.hashOfParts_ok {value : HashValue} (hv : tb.ValueOK m value) {term : HashTerm} (ht : tb.TermOK m term) (n : Nat) :
    tb.ValueOK m (tb.hashOfParts m value term n) := by
  intro v D st h st' hf hb r
  have wf := ok.wf
  have he : tb.at st.b.vars D v = _ := congrArg (·.close (Binders.rho st.b.vars) D) (wf.term_eq v)
  have hnode := wf.nodes v
  unfold Tables.hashOfParts at r
  unfold Tables.NodeOK at hnode
  split at r <;> rename_i hs <;> simp only [hs] at he hnode
  · next hd b own k =>
    simp only [Option.bind_eq_some_iff] at r
    obtain ⟨⟨h₀, parts⟩, hp, ⟨h₁, st₁⟩, h₁', r⟩ := r
    obtain ⟨f, hl, hnone, hsome⟩ := ok.hashFrom_ok hf hb (v := v) ⟨some b, own, k, hs⟩ (show tb.Linked v v [] from rfl) hp
    cases h₀ with
    | some x =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h₁'
      obtain ⟨rfl, rfl⟩ := h₁'
      exact ok.hashParts_ok hv hf hb (hsome x rfl) hl r
    | none =>
      obtain rfl := hnone rfl
      obtain ⟨e₁, g⟩ := hv hf hb h₁'
      obtain ⟨e₂, g'⟩ := ok.hashParts_ok hv g.fine (g.ok hb) (by rw [g.vars]; exact e₁) hl r
      exact ⟨by rw [e₂, g.vars], g.trans g'⟩
  · next hd own k =>
    simp only [Option.bind_eq_some_iff] at r
    obtain ⟨⟨h₁, st₁⟩, h₁', r⟩ := r
    obtain ⟨e₁, g⟩ := hv hf hb h₁'
    obtain ⟨e₂, g'⟩ := Tables.hashArgs_ok hv g.fine (g.ok hb) e₁ r
    refine ⟨?_, g.trans g'⟩
    rw [e₂, g.vars, ok.at_app hs]
    rfl
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at r
    obtain ⟨⟨x, st₁⟩, hx, rfl, rfl⟩ := r
    obtain ⟨rfl, g⟩ := hv hf hb hx
    exact ⟨by rw [he]; rfl, g⟩
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at r
    obtain ⟨⟨x, st₁⟩, hx, rfl, rfl⟩ := r
    obtain ⟨rfl, g⟩ := hv hf hb hx
    exact ⟨by rw [he]; rfl, g⟩
  · next e env sub =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at r
    obtain ⟨⟨x, w', st₁⟩, hx, rfl, rfl⟩ := r
    have f := ht hf (w := { env, sub, depth := D }) (d := 0) hb (fun _ _ _ hn => by simp at hn) hx
    exact ⟨by rw [he, f.hash]; rfl, f.goes⟩
  · next k x dom body =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at r
    obtain ⟨⟨h₁, st₁⟩, h₁', ⟨h₂, st₂⟩, h₂', rfl, rfl⟩ := r
    obtain ⟨rfl, g⟩ := hv hf hb h₁'
    obtain ⟨rfl, g'⟩ := Tables.hashUnder_ok hv g.fine (g.ok hb) (fun y hy => (hnode.2.2.2.2 y hy).1) h₂'
    exact ⟨by rw [he, g.vars]; rfl, g.trans g'⟩
  · next x ty val body =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at r
    obtain ⟨⟨h₁, st₁⟩, h₁', ⟨h₂, st₂⟩, h₂', ⟨h₃, st₃⟩, h₃', rfl, rfl⟩ := r
    obtain ⟨rfl, g⟩ := hv hf hb h₁'
    obtain ⟨rfl, g'⟩ := hv g.fine (g.ok hb) h₂'
    have t := g.trans g'
    obtain ⟨rfl, g''⟩ := Tables.hashUnder_ok hv t.fine (t.ok hb) (fun y hy => by cases hy; exact hnode.2.2.2.2.2.2.1) h₃'
    exact ⟨by rw [he, t.vars, g.vars]; rfl, t.trans g''⟩
  all_goals simp at r

theorem Tables.Right.hashValueStep_ok {value : HashValue} (hv : tb.ValueOK m value) {term : HashTerm} (ht : tb.TermOK m term) (n : Nat) :
    tb.ValueOK m (tb.hashValueStep m value term n) := by
  intro v D st h st' hf hb r
  have he : tb.at st.b.vars D v = _ := congrArg (·.close (Binders.rho st.b.vars) D) (ok.wf.term_eq v)
  simp only [Tables.hashValueStep] at r
  split at r
  · next l hs =>
    simp only [Option.some.injEq, Prod.mk.injEq] at r
    obtain ⟨rfl, rfl⟩ := r
    simp only [hs] at he
    exact ⟨by rw [he]; rfl, .refl hf⟩
  · simp at r
  · next i hs =>
    simp only [hs] at he
    split at r
    · next c hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at r
      obtain ⟨rfl, rfl⟩ := r
      exact ⟨by rw [he]; simp only [Tm.close, Binders.rho_eq, hc, Option.map_some]; rfl, .refl hf⟩
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at r
      obtain ⟨rfl, rfl⟩ := r
      exact ⟨by rw [he]; simp only [Tm.close, Binders.rho_eq, hc, Option.map_none, Tables.hashOf, Tables.fvarOf, hs], .refl hf⟩
  · split at r
    · next x hx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at r
      obtain ⟨rfl, rfl⟩ := r
      exact ⟨ok.keptHash_ok hf hb hx, .refl hf⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at r
      obtain ⟨⟨x, st₁⟩, hx, rfl, rfl⟩ := r
      obtain ⟨e, g⟩ := ok.hashOfParts_ok hv ht n hf hb hx
      exact ⟨e, g.trans (ok.keepHash_ok g.fine (g.ok hb) (by rw [g.vars]; exact e))⟩

theorem Tables.Right.hashes_ok : ∀ n, tb.ValueOK m (tb.hashValue m n) ∧ tb.TermOK m (tb.hashTerm m n)
  | 0 => ⟨fun _ _ r => by simp [Tables.hashValue] at r, fun _ _ _ r => by simp [Tables.hashTerm] at r⟩
  | n + 1 => by
    obtain ⟨hv, ht⟩ := hashes_ok n
    refine ⟨?_, ?_⟩
    · rw [Tables.hashValue]
      exact ok.hashValueStep_ok hv ht n
    · rw [Tables.hashTerm]
      exact ok.wf.hashTermStep_ok hv ht (ok.wf.hashFixed_ok n) n

/-- **The kernel's hashes are what the key asks of them:** a value's is its term's, whatever was hashed before. -/
theorem Tables.Right.hash_ok (n : Nat) : tb.HashOK (tb.hash m n) (tb.KeptOK m) (tb.hashOf m) where
  right := by
    intro v hs h hs' inv r
    simp only [Tables.hash, Option.map_eq_some_iff, Prod.mk.injEq] at r
    obtain ⟨⟨x, st⟩, hx, rfl, rfl⟩ := r
    have hf : tb.Fine m { kept := hs } := ⟨inv, fun _ _ _ _ hn => by simp at hn⟩
    obtain ⟨e, g⟩ := (ok.hashes_ok n).1 hf (Binders.OK.init 0) hx
    exact ⟨g.fine.kept, by rw [e]; exact congrArg _ (Tm.close_of_none (fun _ => rfl) _ _)⟩
  height := fun ht hu e => by rw [← tb.hashOf_height m _ ht, ← tb.hashOf_height m _ hu, e]

omit ok in
/-- Nothing kept yet. -/
theorem Tables.keptOK_none : tb.KeptOK m {} where
  value v h hn := by simp at hn
  term e s h hn := by simp at hn

/-- **The kernel's keys, with its own hashes: a key stands for its value's term,** whatever was asked before. -/
theorem Tables.Right.the_key_term {N n : Nat} {ks ks' : Keys Hashes} {v k : V} (h : tb.Asked (tb.hash m N) { hashes := {} } ks)
    (hk : tb.key (tb.hash m N) n v ks = some (k, ks')) : tb.term k = tb.term v :=
  ok.key_term (ok.hash_ok N) tb.keptOK_none h hk

/-- **And two values have one key exactly if they stand for one term,** whatever was asked before them and in between, and however
the hashes mix. -/
theorem Tables.Right.the_key_iff {N n n' : Nat} {ks ks₁ ks₂ ks₃ : Keys Hashes} {v w k l : V}
    (h : tb.Asked (tb.hash m N) { hashes := {} } ks) (hk : tb.key (tb.hash m N) n v ks = some (k, ks₁))
    (h' : tb.Asked (tb.hash m N) ks₁ ks₂) (hl : tb.key (tb.hash m N) n' w ks₂ = some (l, ks₃)) : k = l ↔ tb.term v = tb.term w :=
  ok.key_iff (ok.hash_ok N) tb.keptOK_none h hk h' hl

end

end KernelKey

#print axioms KernelKey.Tables.Right.the_key_term
#print axioms KernelKey.Tables.Right.the_key_iff
