import KernelKey.Term
/-!
# A session's tables, and the term that a value stands for

What a check has made, as it stands in memory: the values (`Vk::vals`, with `spine`), the environments (`Vk::env_get`), the store's
terms and the universe substitutions. All of them only grow while a declaration is checked, and none of their entries changes, so one
set of tables, that of its end, says of each value what it said when it was asked for.
-/

namespace KernelKey

/-- A term of the store (`Shape`), its parts by their numbers. -/
inductive Shape
  | bvar (i : Nat)
  /-- A sort, a constant or a literal. -/
  | leaf (l : Leaf)
  | app (f a : ExprId)
  | binder (k : Kind) (t b : ExprId)
  | letE (dep : Bool) (t v b : ExprId)
  | proj (s i : Nat) (x : ExprId)
  | data (m : Nat) (x : ExprId)
  deriving DecidableEq, Repr, Inhabited

/-- A value (`Node`), with what it names in other tables beside it. -/
inductive Node
  | leaf (l : Leaf)
  /-- The free variable of number `i`. -/
  | fvar (i : Nat)
  | unread
  /-- An application to `n` arguments: `own` are the last ones, those that the value holds itself, and `before` is the one that it goes
  on from, where it doesn't hold them all (`Vk::part_before`, `Vk::last_args`). -/
  | app (head : V) (before : Option V) (own : List V) (n : Nat)
  | proj (s i : Nat) (x : V)
  | data (m : Nat) (x : V)
  /-- `Lam`, `Pi` and `Let`: the term with its environment and its universe substitution. -/
  | closure (e : ExprId) (env : EnvId) (sub : SubId)
  /-- `PiTyped` and `Expansion`: a domain, and a body in which the free variable `x` is bound, none if the body doesn't name it. -/
  | typed (k : Kind) (x : Option V) (dom body : V)
  /-- `LetTyped`, with the type and the value that the local context has for its variable. -/
  | letTyped (x ty val body : V)
  deriving DecidableEq, Repr, Inhabited

structure Tables where
  node : V → Node
  /-- `Node::open`. -/
  isOpen : V → Bool
  shape : ExprId → Shape
  /-- `loose_bvar_range`. -/
  range : ExprId → Nat
  /-- `has_level_param`. -/
  params : ExprId → Bool
  /-- `Vk::env_get`: none where there's no such variable. -/
  env : EnvId → Nat → Option V
  /-- `Vk::subst_level`, `Vk::subst_levels`; nothing else has universe parameters. -/
  subst : SubId → Leaf → Leaf
  /-- `Vk::metadata`: the first map met that's the same to Lean's `==`. A value has its own, and stands for the term with the first one:
  what's found of a term is found of each that differs from it in the map alone. -/
  canon : Nat → Nat
  /-- `Node::binds`. -/
  binds : V → Bool
  /-- `Vk::big_hashes`: the hash of each big number's digits. -/
  bigHash : Nat → UInt64
  /-- `Vk::mk_apps`, `Vk::mk_proj` and `Vk::mk_mdata`, as the end of the check has them: the value of this content, which is there since the
  code asked for it. What they say is looked at before it's believed (`Tables.mkApps`). -/
  findApp : V → List V → Option V
  findProj : Nat → Nat → V → Option V
  findData : Nat → V → Option V
  /-- The same of a sort, a constant or a literal, and of a binder's term under a substitution and without an environment. -/
  findLeaf : Leaf → Option V
  findClosure : ExprId → SubId → Option V
  /-- After how many steps a comparison keeps what it finds equal, and a hash those of a closure's terms (`SEEN_FROM`, `KEPT_FROM`). -/
  keepsFrom : Nat
  /-- Not in the code, but what the check of the tables goes by: the free variables that a value may name. -/
  names : V → V → Bool

/-- The term of the store, its universe parameters substituted. (A part whose number isn't below its term's is no part: `WF`.) -/
def Tables.read (tb : Tables) (e : ExprId) (sub : SubId) : Tm :=
  match tb.shape e with
  | .bvar i => .bvar i
  | .leaf l => .leaf (tb.subst sub l)
  | .app f a => .app (if _h : f < e then tb.read f sub else .hole) (if _h : a < e then tb.read a sub else .hole)
  | .binder k t b => .binder k (if _h : t < e then tb.read t sub else .hole) (if _h : b < e then tb.read b sub else .hole)
  | .letE dep t v b => .letE dep (if _h : t < e then tb.read t sub else .hole) (if _h : v < e then tb.read v sub else .hole)
      (if _h : b < e then tb.read b sub else .hole)
  | .proj s i x => .proj s i (if _h : x < e then tb.read x sub else .hole)
  | .data m x => .data (tb.canon m) (if _h : x < e then tb.read x sub else .hole)
termination_by e

/-- The body of a binder under which `x` is bound, if it names one. -/
def Tm.bind (x : Option V) (t : Tm) : Tm :=
  match x with
  | some x => t.close (Tm.only x) 1
  | none => t

/-- **The term that the value `v` stands for.** -/
def Tables.term (tb : Tables) (v : V) : Tm :=
  match tb.node v with
  | .leaf l => .leaf l
  | .fvar _ => .fvar v
  | .unread => .hole
  | .app h before own _ =>
    let f := before.getD h
    .apps (if _h : f < v then tb.term f else .hole) (own.map fun a => if _h : a < v then tb.term a else .hole)
  | .proj s i x => .proj s i (if _h : x < v then tb.term x else .hole)
  | .data m x => .data (tb.canon m) (if _h : x < v then tb.term x else .hole)
  | .closure e env sub =>
    (tb.read e sub).inst (fun i => match tb.env env i with
      | some a => if _h : a < v then tb.term a else .hole
      | none => .hole) 0
  | .typed k x dom body =>
    .binder k (if _h : dom < v then tb.term dom else .hole) (Tm.bind x (if _h : body < v then tb.term body else .hole))
  | .letTyped x ty val body =>
    .letE false (if _h : ty < v then tb.term ty else .hole) (if _h : val < v then tb.term val else .hole)
      (Tm.bind (some x) (if _h : body < v then tb.term body else .hole))
termination_by v

variable (tb : Tables)

/-- What environment `env` has for each variable, as terms. -/
def Tables.around (env : EnvId) : Nat → Tm := fun i => ((tb.env env i).map tb.term).getD .hole

/-- What a term of the store has to say of its parts. -/
def Tables.ShapeOK (e : ExprId) : Prop :=
  match tb.shape e with
  | .bvar i => tb.range e = i + 1
  | .leaf l => tb.range e = 0 ∧ (tb.params e = false → ∀ sub, tb.subst sub l = l)
  | .app f a => f < e ∧ a < e ∧ tb.range f ≤ tb.range e ∧ tb.range a ≤ tb.range e ∧
      (tb.params e = false → tb.params f = false ∧ tb.params a = false)
  | .binder _ t b => t < e ∧ b < e ∧ tb.range t ≤ tb.range e ∧ tb.range b ≤ tb.range e + 1 ∧
      (tb.params e = false → tb.params t = false ∧ tb.params b = false)
  | .letE _ t v b => t < e ∧ v < e ∧ b < e ∧ tb.range t ≤ tb.range e ∧ tb.range v ≤ tb.range e ∧ tb.range b ≤ tb.range e + 1 ∧
      (tb.params e = false → tb.params t = false ∧ tb.params v = false ∧ tb.params b = false)
  | .proj _ _ x | .data _ x => x < e ∧ tb.range x ≤ tb.range e ∧ (tb.params e = false → tb.params x = false)

/-- What a value has to say of its parts: they were made before it, and the free variables that they name it names too, but for the
one that it binds. -/
def Tables.NodeOK (v : V) : Prop :=
  match tb.node v with
  | .leaf _ | .unread => True
  | .fvar i => tb.names v v = true ∧ ∀ w, tb.node w = .fvar i → w = v
  | .app h before own n => h < v ∧ own ≠ [] ∧ (∀ a ∈ own, a < v ∧ ∀ x, tb.names a x = true → tb.names v x = true) ∧
      (match before with
        | none => n = own.length ∧ ∀ x, tb.names h x = true → tb.names v x = true
        | some b => b < v ∧ own.length < n ∧ ∀ x, tb.names b x = true → tb.names v x = true)
  | .proj _ _ a | .data _ a => a < v ∧ ∀ x, tb.names a x = true → tb.names v x = true
  | .closure e env _ => (∀ i, tb.shape e ≠ .bvar i) ∧
      ∀ i a, i < tb.range e → tb.env env i = some a → a < v ∧ ∀ x, tb.names a x = true → tb.names v x = true
  | .typed _ x dom body => dom < v ∧ body < v ∧ (∀ y, tb.names dom y = true → tb.names v y = true) ∧
      (∀ y, tb.names body y = true → x = some y ∨ tb.names v y = true) ∧
      (∀ y, x = some y → tb.isOpen y = true ∧ ∃ i, tb.node y = .fvar i)
  | .letTyped x ty val body => ty < v ∧ val < v ∧ body < v ∧ (∀ y, tb.names ty y = true → tb.names v y = true) ∧
      (∀ y, tb.names val y = true → tb.names v y = true) ∧ (∀ y, tb.names body y = true → x = y ∨ tb.names v y = true) ∧
      tb.isOpen x = true ∧ ∃ i, tb.node x = .fvar i

/-- **Tables as a check makes them.** `Tie.lean` asks this of the tables that the kernel writes down. -/
structure Tables.WF : Prop where
  shapes : ∀ e, tb.ShapeOK e
  nodes : ∀ v, tb.NodeOK v
  /-- A value that names a variable which a binder may bind was made after it, and says that it's open. -/
  open_of_names : ∀ v x, tb.names v x = true → x ≤ v ∧ (tb.isOpen x = true → tb.isOpen v = true)
  /-- The substitution that changes nothing. -/
  subst_id : ∀ l, tb.subst 0 l = l
  /-- The first one is its own first one. -/
  canon_canon : ∀ m, tb.canon (tb.canon m) = tb.canon m

/-- `SPINE_PART`. -/
def spinePart : Nat := 32

/-- `own_args`: how many arguments an application of `n` holds itself. -/
def ownArgs (n : Nat) : Nat := (n - 1) % spinePart + 1

/-- A binder's or a `let`'s value: of these alone there can be several of one term, but for what has another map than the first one. -/
def Node.isBinder : Node → Bool
  | .closure .. | .typed .. | .letTyped .. => true
  | _ => false

/-- **Values are kept once** (`Vk::intern`), and an application holds its arguments in parts of `spinePart`. That a key is right doesn't
rest on this (`KeyOK.term`), only that a term has no second one. -/
structure Tables.Once : Prop where
  one : ∀ v w, (tb.node v).isBinder = false → tb.node v = tb.node w → v = w
  binds : ∀ v, tb.binds v = false → match tb.node v with
    | .leaf _ | .fvar _ | .unread => True
    | .app h before own _ => tb.binds (before.getD h) = false ∧ ∀ a ∈ own, tb.binds a = false
    | .proj _ _ x => tb.binds x = false
    | .data m x => tb.canon m = m ∧ tb.binds x = false
    | _ => False
  leaves : ∀ v, tb.binds v = true → (∀ l, tb.node v ≠ .leaf l) ∧ (∀ i, tb.node v ≠ .fvar i) ∧ tb.node v ≠ .unread
  apps : ∀ v h before own n, tb.node v = .app h before own n →
    (∀ h' b' o' n', tb.node h ≠ .app h' b' o' n') ∧ own.length = ownArgs n ∧ (before = none ↔ n ≤ spinePart) ∧
      ∀ b, before = some b → ∃ b' o', tb.node b = .app h b' o' (n - own.length)
  closures : ∀ v e env sub, tb.node v = .closure e env sub →
    (∃ k t b, tb.shape e = .binder k t b) ∨ ∃ dep t w b, tb.shape e = .letE dep t w b

variable {tb}

namespace Tables.WF

section Store

variable (wf : tb.WF)
include wf

theorem read_eq (e : ExprId) (sub : SubId) : tb.read e sub = match tb.shape e with
    | .bvar i => .bvar i
    | .leaf l => .leaf (tb.subst sub l)
    | .app f a => .app (tb.read f sub) (tb.read a sub)
    | .binder k t b => .binder k (tb.read t sub) (tb.read b sub)
    | .letE dep t v b => .letE dep (tb.read t sub) (tb.read v sub) (tb.read b sub)
    | .proj s i x => .proj s i (tb.read x sub)
    | .data m x => .data (tb.canon m) (tb.read x sub) := by
  have h := wf.shapes e
  rw [Tables.read]
  unfold Tables.ShapeOK at h
  split at h <;> simp_all

/-- A term of the store has no loose variable from its range on. -/
theorem below_read (sub : SubId) (e : ExprId) : (tb.read e sub).Below (tb.range e) := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    have h := wf.shapes e
    rw [wf.read_eq]
    unfold Tables.ShapeOK at h
    split at h <;> simp only [Tm.Below]
    · omega
    · exact ⟨(ih _ h.1).mono h.2.2.1, (ih _ h.2.1).mono h.2.2.2.1⟩
    · exact ⟨(ih _ h.1).mono h.2.2.1, (ih _ h.2.1).mono h.2.2.2.1⟩
    · exact ⟨(ih _ h.1).mono h.2.2.2.1, (ih _ h.2.1).mono h.2.2.2.2.1, (ih _ h.2.2.1).mono h.2.2.2.2.2.1⟩
    · exact (ih _ h.1).mono h.2.1
    · exact (ih _ h.1).mono h.2.1

/-- No term of the store names a free variable. -/
theorem names_read (sub : SubId) (x : V) (e : ExprId) : ¬ (tb.read e sub).Names x := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    have h := wf.shapes e
    rw [wf.read_eq]
    unfold Tables.ShapeOK at h
    split at h <;> simp only [Tm.Names, not_false_eq_true]
    · exact fun hn => hn.elim (ih _ h.1) (ih _ h.2.1)
    · exact fun hn => hn.elim (ih _ h.1) (ih _ h.2.1)
    · exact fun hn => hn.elim (ih _ h.1) fun hn => hn.elim (ih _ h.2.1) (ih _ h.2.2.1)
    · exact ih _ h.1
    · exact ih _ h.1

/-- A term without universe parameters is the same under every substitution. -/
theorem read_params (sub : SubId) (e : ExprId) : tb.params e = false → tb.read e sub = tb.read e 0 := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    intro hp
    have h := wf.shapes e
    rw [wf.read_eq, wf.read_eq e 0]
    unfold Tables.ShapeOK at h
    split at h
    · rfl
    · simp only [h.2 hp]
    · rw [ih _ h.1 (h.2.2.2.2 hp).1, ih _ h.2.1 (h.2.2.2.2 hp).2]
    · rw [ih _ h.1 (h.2.2.2.2 hp).1, ih _ h.2.1 (h.2.2.2.2 hp).2]
    · rw [ih _ h.1 (h.2.2.2.2.2.2 hp).1, ih _ h.2.1 (h.2.2.2.2.2.2 hp).2.1, ih _ h.2.2.1 (h.2.2.2.2.2.2 hp).2.2]
    · rw [ih _ h.1 (h.2.2 hp)]
    · rw [ih _ h.1 (h.2.2 hp)]

end Store

/-- What a term of the store reads as in place of its loose variables counts only for those it has. -/
theorem _root_.KernelKey.Tm.inst_congr {σ σ' : Nat → Tm} : ∀ (t : Tm) (d n : Nat), t.Below (d + n) → (∀ i, i < n → σ i = σ' i) →
    t.inst σ d = t.inst σ' d
  | .bvar i, d, n, h, hσ => by
    simp only [Tm.inst]
    split
    · rfl
    · exact hσ _ (by simp only [Tm.Below] at h; omega)
  | .fvar _, _, _, _, _ | .hole, _, _, _, _ | .leaf _, _, _, _, _ => rfl
  | .app f a, d, n, h, hσ => by simp only [Tm.inst, Tm.inst_congr f d n h.1 hσ, Tm.inst_congr a d n h.2 hσ]
  | .binder _ t b, d, n, h, hσ => by
    simp only [Tm.inst, Tm.inst_congr t d n h.1 hσ, Tm.inst_congr b (d + 1) n (by rw [show d + 1 + n = d + n + 1 by omega]; exact h.2) hσ]
  | .letE _ t v b, d, n, h, hσ => by
    simp only [Tm.inst, Tm.inst_congr t d n h.1 hσ, Tm.inst_congr v d n h.2.1 hσ,
      Tm.inst_congr b (d + 1) n (by rw [show d + 1 + n = d + n + 1 by omega]; exact h.2.2) hσ]
  | .proj _ _ y, d, n, h, hσ => by simp only [Tm.inst, Tm.inst_congr y d n h hσ]
  | .data _ y, d, n, h, hσ => by simp only [Tm.inst, Tm.inst_congr y d n h hσ]

variable (wf : tb.WF)
include wf

theorem term_eq (v : V) : tb.term v = match tb.node v with
    | .leaf l => .leaf l
    | .fvar _ => .fvar v
    | .unread => .hole
    | .app h before own _ => .apps (tb.term (before.getD h)) (own.map tb.term)
    | .proj s i x => .proj s i (tb.term x)
    | .data m x => .data (tb.canon m) (tb.term x)
    | .closure e env sub => (tb.read e sub).inst (tb.around env) 0
    | .typed k x dom body => .binder k (tb.term dom) (Tm.bind x (tb.term body))
    | .letTyped x ty val body => .letE false (tb.term ty) (tb.term val) (Tm.bind (some x) (tb.term body)) := by
  have h := wf.nodes v
  rw [Tables.term]
  unfold Tables.NodeOK at h
  split at h <;> rename_i hs <;> simp only [hs]
  · next hd before own n =>
    obtain ⟨h1, _, h3, h4⟩ := h
    have hf : before.getD hd < v := by
      cases before with
      | none => exact h1
      | some b => exact h4.1
    simp only [hf, dite_true]
    congr 1
    exact List.map_congr_left fun a ha => by simp only [(h3 a ha).1, dite_true]
  · simp only [h.1, dite_true]
  · simp only [h.1, dite_true]
  · next e env sub =>
    refine Tm.inst_congr _ 0 (tb.range e) (by rw [Nat.zero_add]; exact wf.below_read sub e) fun i hi => ?_
    simp only [Tables.around]
    cases ha : tb.env env i with
    | none => rfl
    | some a => simp only [(h.2 i a hi ha).1, dite_true, Option.map_some, Option.getD_some]
  · simp only [h.1, h.2.1, dite_true]
  · simp only [h.1, h.2.1, h.2.2.1, dite_true]

/-- A value's term has no loose variable. -/
theorem below_term (v : V) : (tb.term v).Below 0 := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    have h := wf.nodes v
    rw [wf.term_eq]
    unfold Tables.NodeOK at h
    split at h <;> rename_i hs <;> simp only [hs]
    · trivial
    · trivial
    · trivial
    · next hd before own n =>
      obtain ⟨h1, _, h3, h4⟩ := h
      refine Tm.below_apps _ _ (ih _ ?_) fun t ht => ?_
      · cases before with
        | none => exact h1
        | some b => exact h4.1
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
        exact ih a (h3 a ha).1
    · exact ih _ h.1
    · exact ih _ h.1
    · next e env sub =>
      -- (only the variables that the term has count)
      have hσ : (tb.read e sub).inst (tb.around env) 0 =
          (tb.read e sub).inst (fun i => if i < tb.range e then tb.around env i else .hole) 0 :=
        Tm.inst_congr _ 0 (tb.range e) (by rw [Nat.zero_add]; exact wf.below_read sub e) fun i hi => by simp only [hi, ite_true]
      rw [hσ]
      refine Tm.below_inst (fun i => ?_) _ 0
      split
      · next hi =>
        simp only [Tables.around]
        cases ha : tb.env env i with
        | none => trivial
        | some a => exact ih a (h.2 i a hi ha).1
      · trivial
    · next k x dom body =>
      refine ⟨ih _ h.1, ?_⟩
      cases x with
      | none => exact (ih _ h.2.1).mono (by omega)
      | some x => exact Tm.below_only x _ 0 (ih _ h.2.1)
    · next x ty val body => exact ⟨ih _ h.1, ih _ h.2.1, Tm.below_only x _ 0 (ih _ h.2.2.1)⟩

theorem below_around (env : EnvId) (i : Nat) : (tb.around env i).Below 0 := by
  simp only [Tables.around]
  cases tb.env env i with
  | none => trivial
  | some a => exact wf.below_term a

/-- The free variables that a value's term names are among those that its tables say. -/
theorem names_term (x v : V) : (tb.term v).Names x → tb.names v x = true := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    have h := wf.nodes v
    rw [wf.term_eq]
    unfold Tables.NodeOK at h
    split at h <;> rename_i hs <;> simp only [hs]
    · exact fun hn => hn.elim
    · exact fun hn => hn.elim
    · exact fun hn => by cases hn; exact h.1
    · next hd before own n =>
      obtain ⟨h1, _, h3, h4⟩ := h
      rw [Tm.names_apps]
      rintro (hn | ⟨t, ht, hn⟩)
      · cases before with
        | none => exact h4.2 _ (ih _ h1 hn)
        | some b => exact h4.2.2 _ (ih _ h4.1 hn)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
        exact (h3 a ha).2 _ (ih a (h3 a ha).1 hn)
    · exact fun hn => h.2 _ (ih _ h.1 hn)
    · exact fun hn => h.2 _ (ih _ h.1 hn)
    · next e env sub =>
      intro hn
      rcases Tm.names_inst _ 0 hn with hn | ⟨i, hn, hi⟩
      · exact (wf.names_read _ _ _ hn).elim
      · have hi : i < tb.range e := Nat.lt_of_not_le fun hle => hi ((wf.below_read sub e).mono (by omega))
        simp only [Tables.around] at hn
        cases ha : tb.env env i with
        | none => simp only [ha, Option.map_none, Option.getD_none, Tm.Names] at hn
        | some a =>
          simp only [ha, Option.map_some, Option.getD_some] at hn
          exact (h.2 i a hi ha).2 _ (ih a (h.2 i a hi ha).1 hn)
    · next k x' dom body =>
      rintro (hn | hn)
      · exact h.2.2.1 _ (ih _ h.1 hn)
      · cases x' with
        | none => exact (h.2.2.2.1 _ (ih _ h.2.1 hn)).resolve_left (by simp)
        | some y =>
          have hn := Tm.names_close _ _ hn
          refine (h.2.2.2.1 _ (ih _ h.2.1 hn.1)).resolve_left fun hy => ?_
          simp only [Option.some.injEq] at hy
          simp [Tm.only, hy] at hn
    · next y ty val body =>
      rintro (hn | hn | hn)
      · exact h.2.2.2.1 _ (ih _ h.1 hn)
      · exact h.2.2.2.2.1 _ (ih _ h.2.1 hn)
      · have hn := Tm.names_close _ _ hn
        refine (h.2.2.2.2.2.1 _ (ih _ h.2.2.1 hn.1)).resolve_left fun hy => ?_
        simp [Tm.only, hy] at hn

end Tables.WF
end KernelKey
