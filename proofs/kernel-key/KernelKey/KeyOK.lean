import KernelKey.Compare
/-!
# A term has one key

`Tables.Right.key_iff`: whatever values the checker asks for keys of, and in whatever order, two of them get one key exactly if they stand for
one term. That a key stands for its value's term (`Tables.Right.key_term`) is what the kernel's verdicts rest on, for it answers for a value by what it
found of the value's key. That a term has no second key is what spares it finding that again.
-/

namespace KernelKey

variable {tb : Tables} {H : Type}

/-- **What the key asks of hashes:** that a value's is its term's, and that terms of one hash are as high. Nothing is said of two terms of
one hash being one: they're compared. -/
structure Tables.HashOK (tb : Tables) (hash : V → H → Option (UInt64 × H)) (HInv : H → Prop) (of : Tm → UInt64) : Prop where
  right : ∀ {v hs h hs'}, HInv hs → hash v hs = some (h, hs') → HInv hs' ∧ h = of (tb.term v)
  height : ∀ {t u : Tm}, t.height < 2 ^ 32 → u.height < 2 ^ 32 → of t = of u → t.height = u.height

/-- Whether `c` is a binder's value that is a key. -/
def Keys.Has (ks : Keys H) (c : V) : Prop := ∃ h, c ∈ ks.metBy h

/-- Whether every binder in the value that isn't inside another one is a key, and every map the first one: such a value is one, too. -/
inductive Tables.Canon (tb : Tables) (Has : V → Prop) : V → Prop
  | leaf {k l} : tb.node k = .leaf l → tb.Canon Has k
  | fvar {k i} : tb.node k = .fvar i → tb.Canon Has k
  | unread {k} : tb.node k = .unread → tb.Canon Has k
  | app {k h before own n} : tb.node k = .app h before own n → tb.Canon Has (before.getD h) → (∀ a ∈ own, tb.Canon Has a) →
      tb.Canon Has k
  | proj {k s i x} : tb.node k = .proj s i x → tb.Canon Has x → tb.Canon Has k
  | data {k m x} : tb.node k = .data m x → tb.canon m = m → tb.Canon Has x → tb.Canon Has k
  | binder {k} : (tb.node k).isBinder = true → Has k → tb.Canon Has k

theorem Tables.Canon.mono {Has Has' : V → Prop} (h : ∀ c, Has c → Has' c) {k : V} (hk : tb.Canon Has k) : tb.Canon Has' k := by
  induction hk with
  | leaf e => exact .leaf e
  | fvar e => exact .fvar e
  | unread e => exact .unread e
  | app e _ _ ih iha => exact .app e ih iha
  | proj e _ ih => exact .proj e ih
  | data e first _ ih => exact .data e first ih
  | binder e hh => exact .binder e (h _ hh)

/-! ## Two keys of one term are one -/

/-- How many arguments the term is applied to. -/
def Tm.spine : Tm → Nat
  | .app f _ => f.spine + 1
  | _ => 0

theorem Tm.spine_apps : ∀ (args : List Tm) (f : Tm), (Tm.apps f args).spine = f.spine + args.length
  | [], _ => rfl
  | a :: as, f => by
    have := Tm.spine_apps as (.app f a)
    simp only [Tm.apps, List.foldl_cons, List.length_cons, Tm.spine] at this ⊢
    omega

theorem Tm.apps_inj : ∀ {xs ys : List Tm} {f g : Tm}, xs.length = ys.length → Tm.apps f xs = Tm.apps g ys → f = g ∧ xs = ys
  | [], [], _, _, _, h => ⟨h, rfl⟩
  | x :: xs, y :: ys, f, g, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨e, rfl⟩ := Tm.apps_inj (f := .app f x) (g := .app g y) hl h
    simp only [Tm.app.injEq] at e
    exact ⟨e.1, by rw [e.2]⟩

/-- Which kind of term a value stands for. -/
def Node.tags : Node → List Nat
  | .leaf _ => [2]
  | .fvar _ => [1]
  | .unread => [8]
  | .app .. => [3]
  | .proj .. => [6]
  | .data .. => [7]
  | .closure .. | .typed .. | .letTyped .. => [4, 5]

/-- What all the tables of a check are like. -/
structure Tables.Right (tb : Tables) : Prop where
  wf : tb.WF
  once : tb.Once
  /-- A term is less than 2^32 high: past that, its hash wouldn't say its height. -/
  low : ∀ v, (tb.term v).height < 2 ^ 32

namespace Tables.Right

variable (ok : tb.Right)
include ok

theorem tag_term (v : V) : (tb.term v).tag ∈ (tb.node v).tags := by
  have hn := ok.wf.nodes v
  rw [ok.wf.term_eq]
  cases hv : tb.node v with
  | app hd before own n =>
    simp only [Tables.NodeOK, hv] at hn
    have := Tm.tag_apps (f := tb.term (before.getD hd)) (args := own.map tb.term) (by simpa using hn.2.1)
    simp [this, Node.tags]
  | closure e env sub =>
    simp only [Tables.NodeOK, hv] at hn
    have h0 := (ok.wf.tag_read hn.1 sub).1
    simp only [Node.tags]
    rw [Tm.tag_inst h0, ok.wf.read_eq]
    rcases ok.once.closures v e env sub hv with ⟨k, t, b, he⟩ | ⟨dep, t, w, b, he⟩ <;> simp [he, Tm.tag]
  | _ => simp [Tm.tag, Node.tags]

/-- An application's term has as many arguments as it says. -/
theorem spine_term (v : V) : ∀ {h before own n}, tb.node v = .app h before own n → (tb.term v).spine = n := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    intro h before own n hv
    have hn := ok.wf.nodes v
    simp only [Tables.NodeOK, hv] at hn
    obtain ⟨hh, _, _, hb⟩ := ok.once.apps v h before own n hv
    rw [ok.wf.term_eq]
    simp only [hv]
    rw [Tm.spine_apps, List.length_map]
    cases before with
    | none =>
      have : (tb.term h).spine = 0 := by
        have ht := ok.tag_term h
        cases e : tb.term h with
        | app f a =>
          rw [e] at ht
          cases hq : tb.node h with
          | app h' b' o' n' => exact (hh _ _ _ _ hq).elim
          | _ => simp [hq, Tm.tag, Node.tags] at ht
        | _ => rfl
      simp only [Option.getD_none, this, hn.2.2.2.1, Nat.zero_add]
    | some b =>
      obtain ⟨b', o', hb⟩ := hb b rfl
      simp only [Option.getD_some, ih b hn.2.2.2.1 hb]
      omega

/-- **Two keys of one term are one.** -/
theorem canon_unique {Has : V → Prop} (one : ∀ c c', Has c → Has c' → tb.term c = tb.term c' → c = c') {k : V} (hk : tb.Canon Has k) :
    ∀ {k' : V}, tb.Canon Has k' → tb.term k = tb.term k' → k = k' := by
  -- Of one term the values are of one kind.
  have kinds : ∀ {k k' : V}, tb.term k = tb.term k' → ∃ t, t ∈ (tb.node k).tags ∧ t ∈ (tb.node k').tags := fun {k k'} e =>
    ⟨_, ok.tag_term k, e ▸ ok.tag_term k'⟩
  induction hk with
  | @leaf k l hv =>
    intro k' hk' e
    have ⟨t, ht, ht'⟩ := kinds e
    cases hv' : tb.node k' with
    | leaf m =>
      rw [ok.wf.term_eq, ok.wf.term_eq k'] at e
      simp only [hv, hv', Tm.leaf.injEq] at e
      exact ok.once.one _ _ (by simp [hv, Node.isBinder]) (by rw [hv, hv', e])
    | _ => simp only [hv, hv', Node.tags] at ht ht'; simp_all
  | @fvar k i hv =>
    intro k' hk' e
    have ⟨t, ht, ht'⟩ := kinds e
    cases hv' : tb.node k' with
    | fvar j =>
      rw [ok.wf.term_fvar hv, ok.wf.term_fvar hv', Tm.fvar.injEq] at e
      exact e
    | _ => simp only [hv, hv', Node.tags] at ht ht'; simp_all
  | @unread k hv =>
    intro k' hk' e
    have ⟨t, ht, ht'⟩ := kinds e
    cases hv' : tb.node k' with
    | unread => exact ok.once.one _ _ (by simp [hv, Node.isBinder]) (by rw [hv, hv'])
    | _ => simp only [hv, hv', Node.tags] at ht ht'; simp_all
  | @app k h before own n hv hf ha ihf iha =>
    intro k' hk' e
    have ⟨t, ht, ht'⟩ := kinds e
    cases hk' with
    | @app k' h' before' own' n' hv' hf' ha' =>
      have en : n = n' := by rw [← ok.spine_term k hv, ← ok.spine_term k' hv', e]
      subst en
      obtain ⟨_, hl, hb, hbn⟩ := ok.once.apps k h before own n hv
      obtain ⟨_, hl', hb', hbn'⟩ := ok.once.apps k' h' before' own' n hv'
      rw [ok.wf.term_eq, ok.wf.term_eq k'] at e
      simp only [hv, hv'] at e
      obtain ⟨ef, ea⟩ := Tm.apps_inj (by simp [hl, hl']) e
      have ef := ihf hf' ef
      have ea : own = own' := by
        clear hv hv' hl hl' hbn hbn' e
        induction own generalizing own' with
        | nil => cases own' with
          | nil => rfl
          | cons b bs => simp at ea
        | cons a as ih => cases own' with
          | nil => simp at ea
          | cons b bs =>
            simp only [List.map_cons, List.cons.injEq] at ea
            have hab := iha a List.mem_cons_self (ha' b List.mem_cons_self) ea.1
            have hs : as = bs := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (fun x hx _ => iha x (List.mem_cons_of_mem _ hx))
              (fun x hx => ha' x (List.mem_cons_of_mem _ hx)) ea.2
            rw [hab, hs]
      subst ea
      refine ok.once.one _ _ (by simp [hv, Node.isBinder]) ?_
      rw [hv, hv']
      cases before with
      | none => cases before' with
        | none => simp only [Option.getD_none] at ef; rw [ef]
        | some b' => exact absurd (hb'.2 (hb.1 rfl)) (by simp)
      | some b => cases before' with
        | none => exact absurd (hb.2 (hb'.1 rfl)) (by simp)
        | some b' =>
          simp only [Option.getD_some] at ef
          subst ef
          obtain ⟨_, _, e1⟩ := hbn b rfl
          obtain ⟨_, _, e2⟩ := hbn' b rfl
          rw [e1] at e2
          cases e2
          rfl
    | binder hb _ => cases hv' : tb.node k' <;> simp_all [Node.isBinder, Node.tags]
    | leaf hv' | fvar hv' | unread hv' | proj hv' _ | data hv' _ _ =>
      simp only [hv, hv', Node.tags] at ht ht'; simp_all
  | @proj k s i x hv hx ih =>
    intro k' hk' e
    have ⟨t, ht, ht'⟩ := kinds e
    cases hk' with
    | @proj k' s' i' x' hv' hx' =>
      rw [ok.wf.term_eq, ok.wf.term_eq k'] at e
      simp only [hv, hv', Tm.proj.injEq] at e
      exact ok.once.one _ _ (by simp [hv, Node.isBinder]) (by rw [hv, hv', e.1, e.2.1, ih hx' e.2.2])
    | binder hb _ => cases hv' : tb.node k' <;> simp_all [Node.isBinder, Node.tags]
    | leaf hv' | fvar hv' | unread hv' | app hv' _ _ | data hv' _ _ =>
      simp only [hv, hv', Node.tags] at ht ht'; simp_all
  | @data k m x hv first hx ih =>
    intro k' hk' e
    have ⟨t, ht, ht'⟩ := kinds e
    cases hk' with
    | @data k' m' x' hv' first' hx' =>
      rw [ok.wf.term_eq, ok.wf.term_eq k'] at e
      simp only [hv, hv', first, first', Tm.data.injEq] at e
      exact ok.once.one _ _ (by simp [hv, Node.isBinder]) (by rw [hv, hv', e.1, ih hx' e.2])
    | binder hb _ => cases hv' : tb.node k' <;> simp_all [Node.isBinder, Node.tags]
    | leaf hv' | fvar hv' | unread hv' | app hv' _ _ | proj hv' _ =>
      simp only [hv, hv', Node.tags] at ht ht'; simp_all
  | @binder k hb hh =>
    intro k' hk' e
    have ⟨t, ht, ht'⟩ := kinds e
    cases hk' with
    | binder _ hh' => exact one _ _ hh hh' e
    | leaf hv' | fvar hv' | unread hv' | app hv' _ _ | proj hv' _ | data hv' _ _ =>
      cases hv : tb.node k <;> simp_all [Node.isBinder, Node.tags]

/-! ## What the checker keeps -/

variable {hash : V → H → Option (UInt64 × H)} {HInv : H → Prop} {of : Tm → UInt64}

/-- The checker's keeps, as they come about. -/
structure _root_.KernelKey.Tables.KeysOK (tb : Tables) (HInv : H → Prop) (of : Tm → UInt64) (ks : Keys H) : Prop where
  memo : ∀ v k, ks.memo[v]? = some k → tb.term k = tb.term v ∧ tb.Canon ks.Has k
  met : ∀ h c, c ∈ ks.metBy h → h = of (tb.term c) ∧ (tb.node c).isBinder = true
  one : ∀ c c', ks.Has c → ks.Has c' → tb.term c = tb.term c' → c = c'
  hashes : HInv ks.hashes

/-- `ks'` came from `ks` by keys of terms less than `n` high. -/
structure _root_.KernelKey.Tables.Grows (tb : Tables) (n : Nat) (ks ks' : Keys H) : Prop where
  old : ∀ c, ks.Has c → ks'.Has c
  new : ∀ c, ks'.Has c → ks.Has c ∨ (tb.term c).height < n

omit ok in
theorem grows_refl {n : Nat} {ks : Keys H} : tb.Grows n ks ks := ⟨fun _ h => h, fun _ h => .inl h⟩

omit ok in
theorem _root_.KernelKey.Tables.Grows.trans {n : Nat} {a b c : Keys H} (h : tb.Grows n a b) (g : tb.Grows n b c) : tb.Grows n a c where
  old x hx := g.old x (h.old x hx)
  new x hx := (g.new x hx).elim (h.new x) .inr

omit ok in
theorem _root_.KernelKey.Tables.Grows.mono {n m : Nat} {a b : Keys H} (hn : n ≤ m) (h : tb.Grows n a b) : tb.Grows m a b where
  old := h.old
  new x hx := (h.new x hx).imp id fun h => Nat.lt_of_lt_of_le h hn

/-- What asking for the key of a term leaves. -/
structure _root_.KernelKey.Tables.Found (tb : Tables) (HInv : H → Prop) (of : Tm → UInt64) (t : Tm) (ks : Keys H) (k : V) (ks' : Keys H) :
    Prop where
  inv : tb.KeysOK HInv of ks'
  grows : tb.Grows (t.height + 1) ks ks'
  term : tb.term k = t
  canon : tb.Canon ks'.Has k

/-- What gives keys, and gives them right. -/
def _root_.KernelKey.Tables.KeyRight (tb : Tables) (HInv : H → Prop) (of : Tm → UInt64) (key : KeyOf H) : Prop :=
  ∀ {v ks k ks'}, tb.KeysOK HInv of ks → key v ks = some (k, ks') → tb.Found HInv of (tb.term v) ks k ks'

theorem keyOK {key : KeyOf H} (h : tb.KeyRight HInv of key) : tb.KeyOK key (tb.KeysOK HInv of) (tb.Grows (H := H)) where
  refl := grows_refl
  trans := .trans
  mono := .mono
  two hks hk hl := by
    have f := h hks hk
    have g := h f.inv hl
    refine ⟨g.inv, (f.grows.mono (by omega)).trans (g.grows.mono (by omega)), ?_⟩
    rw [← f.term, ← g.term]
    exact ⟨fun e => by rw [e], ok.canon_unique g.inv.one (f.canon.mono g.grows.old) g.canon⟩

omit ok in
/-- A key noted. -/
theorem keysOK_note {ks : Keys H} (h : tb.KeysOK HInv of ks) {v k : V} (hk : tb.term k = tb.term v) (hc : tb.Canon ks.Has k) :
    tb.KeysOK HInv of (ks.note v k) where
  memo w l hl := by
    simp only [Keys.note, Std.HashMap.getElem?_insert] at hl
    split at hl
    · next e => rw [beq_iff_eq] at e; cases hl; subst e; exact ⟨rfl, hc⟩
    · split at hl
      · next e => rw [beq_iff_eq] at e; cases hl; subst e; exact ⟨hk, hc⟩
      · exact h.memo w l hl
  met := h.met
  one := h.one
  hashes := h.hashes

omit ok in
theorem _root_.KernelKey.Tables.Found.note {t : Tm} {ks ks' : Keys H} {v k : V} (h : tb.Found HInv of t ks k ks') (ht : t = tb.term v) :
    tb.Found HInv of t ks k (ks'.note v k) :=
  ⟨keysOK_note h.inv (h.term.trans ht) h.canon, ⟨h.grows.old, h.grows.new⟩, h.term, h.canon⟩

omit ok in
/-- The keys of arguments. -/
theorem keysOf_ok {key : KeyOf H} (h : tb.KeyRight HInv of key) {n : Nat} : ∀ {as : List V} {ks ks' : Keys H} {l : List V},
    tb.KeysOK HInv of ks → (∀ a ∈ as, (tb.term a).height < n) → keysOf key as ks = some (l, ks') →
    tb.KeysOK HInv of ks' ∧ tb.Grows n ks ks' ∧ l.map tb.term = as.map tb.term ∧ ∀ k ∈ l, tb.Canon ks'.Has k
  | [], ks, ks', l, hks, _, hl => by
    simp only [keysOf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨hks, grows_refl, rfl, by simp⟩
  | a :: as, ks, ks', l, hks, hn, hl => by
    simp only [keysOf, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hl
    obtain ⟨⟨k, ks₁⟩, hk, ⟨l', ks₂⟩, hl', rfl, rfl⟩ := hl
    have f := h hks hk
    obtain ⟨g1, g2, g3, g4⟩ := keysOf_ok h f.inv (fun x hx => hn x (List.mem_cons_of_mem _ hx)) hl'
    have := hn a List.mem_cons_self
    refine ⟨g1, (f.grows.mono (by omega)).trans g2, by simp [f.term, g3], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact f.canon.mono g2.old
    · exact g4 x hx

/-- What `mk_apps` gives is what was asked for. -/
theorem mkApps_ok {f k : V} {args : List V} (h : tb.mkApps f args = some k) {Has : V → Prop} (hf : tb.Canon Has f)
    (ha : ∀ a ∈ args, tb.Canon Has a) : tb.term k = .apps (tb.term f) (args.map tb.term) ∧ tb.Canon Has k := by
  simp only [Tables.mkApps, Option.bind_eq_some_iff] at h
  obtain ⟨k', _, h⟩ := h
  split at h
  · next hd before own n hv =>
    split at h
    · next e =>
      obtain ⟨rfl, rfl⟩ := e
      cases h
      exact ⟨by rw [ok.wf.term_eq]; simp only [hv], .app hv hf ha⟩
    · cases h
  · cases h

omit ok in
/-- What is applied is lower than the application. -/
theorem _root_.KernelKey.Tm.height_apps : ∀ (args : List Tm) (f : Tm), f.height ≤ (Tm.apps f args).height ∧
    ∀ a ∈ args, a.height < (Tm.apps f args).height
  | [], f => ⟨Nat.le_refl _, by simp⟩
  | a :: as, f => by
    obtain ⟨h1, h2⟩ := Tm.height_apps as (.app f a)
    simp only [Tm.apps, List.foldl_cons, Tm.height] at h1 h2 ⊢
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact h2 x hx

/-- An application's own key, from those of what it goes on from and of its own arguments. -/
theorem app_ok {key : KeyOf H} (h : tb.KeyRight HInv of key) {v hd : V} {before : Option V} {own : List V} {n : Nat}
    (hv : tb.node v = .app hd before own n) {ks ks₁ ks₂ : Keys H} {f k : V} {args : List V} (hks : tb.KeysOK HInv of ks)
    (hf : key (before.getD hd) ks = some (f, ks₁)) (ha : keysOf key own ks₁ = some (args, ks₂))
    (hk : (if f = before.getD hd ∧ args = own then some v else tb.mkApps f args) = some k) :
    tb.Found HInv of (tb.term v) ks k (ks₂.note v k) := by
  have ht : tb.term v = .apps (tb.term (before.getD hd)) (own.map tb.term) := by rw [ok.wf.term_eq]; simp only [hv]
  have hh := Tm.height_apps (own.map tb.term) (tb.term (before.getD hd))
  rw [← ht] at hh
  have g := h hks hf
  obtain ⟨g1, g2, g3, g4⟩ := keysOf_ok h (n := (tb.term v).height) g.inv
    (fun a ha => hh.2 _ (List.mem_map.2 ⟨a, ha, rfl⟩)) ha
  have grows : tb.Grows ((tb.term v).height + 1) ks ks₂ := (g.grows.mono (by omega)).trans (g2.mono (by omega))
  have cf := g.canon.mono g2.old
  refine (Tables.Found.mk g1 grows ?_ ?_).note rfl
  · split at hk
    · cases hk; rfl
    · rw [(ok.mkApps_ok hk cf g4).1, ht, g.term, g3]
  · split at hk
    · next e =>
      cases hk
      obtain ⟨rfl, rfl⟩ := e
      exact .app hv cf g4
    · exact (ok.mkApps_ok hk cf g4).2

/-- The parts of a long application whose keys are asked for: the last is the application itself, and each other one is lower than what
goes on from it. -/
theorem partsBefore_ok {ks : Keys H} {m : Nat} {v : V} : ∀ {n : Nat} {p : V} {parts l : List V},
    parts ≠ [] → parts.getLast? = some v → (tb.term p).height ≤ m → (∀ q ∈ parts, (tb.term q).height ≤ m) →
    tb.partsBefore ks n p parts = some l → l ≠ [] ∧ l.getLast? = some v ∧ ∀ q ∈ l, (tb.term q).height ≤ m
  | 0, _, _, _, _, _, _, _, h => by simp [Tables.partsBefore] at h
  | n + 1, p, parts, l, hne, hlast, hp, hq, h => by
    simp only [Tables.partsBefore] at h
    split at h
    · next hd before own k hv =>
      split at h
      · have hb : (tb.term before).height ≤ m := by
          have ht : tb.term p = .apps (tb.term before) (own.map tb.term) := by rw [ok.wf.term_eq]; simp only [hv, Option.getD_some]
          have := (Tm.height_apps (own.map tb.term) (tb.term before)).1
          rw [← ht] at this
          omega
        refine partsBefore_ok (by simp) ?_ hb (fun q hq' => ?_) h
        · cases parts with
          | nil => exact (hne rfl).elim
          | cons a as => simpa using hlast
        · rcases List.mem_cons.1 hq' with rfl | hq'
          · exact hb
          · exact hq q hq'
      · cases h; exact ⟨hne, hlast, hq⟩
    · cases h; exact ⟨hne, hlast, hq⟩

/-- The keys of the parts, each from the one before it: the last one's is the key that was asked for. -/
theorem partKeys_ok {key : KeyOf H} (h : tb.KeyRight HInv of key) {m : Nat} {v : V} : ∀ {parts : List V} {k₀ k : V} {ks ks' : Keys H},
    tb.KeysOK HInv of ks → parts ≠ [] → parts.getLast? = some v → (∀ q ∈ parts, (tb.term q).height ≤ m) →
    tb.partKeys key parts k₀ ks = some (k, ks') →
    tb.KeysOK HInv of ks' ∧ tb.Grows (m + 1) ks ks' ∧ tb.term k = tb.term v ∧ tb.Canon ks'.Has k
  | [], _, _, _, _, _, hne, _, _, _ => (hne rfl).elim
  | p :: parts, k₀, k, ks, ks', hks, _, hlast, hm, hk => by
    -- One step gives `p`'s key.
    obtain ⟨k₁, ks₁, f, hrest⟩ : ∃ k₁ ks₁, tb.Found HInv of (tb.term p) ks k₁ ks₁ ∧ tb.partKeys key parts k₁ ks₁ = some (k, ks') := by
      simp only [Tables.partKeys] at hk
      split at hk
      · next hd before own n hv =>
        simp only [Option.bind_eq_some_iff] at hk
        obtain ⟨⟨f, ks₁⟩, hf, ⟨args, ks₂⟩, ha, k₁, hk₁, hk⟩ := hk
        exact ⟨k₁, _, ok.app_ok h hv hks hf ha hk₁, hk⟩
      · simp only [Option.bind_eq_some_iff] at hk
        obtain ⟨⟨k₁, ks₁⟩, hk₁, hk⟩ := hk
        exact ⟨k₁, ks₁, h hks hk₁, hk⟩
    have grows := f.grows.mono (Nat.succ_le_succ (hm p List.mem_cons_self))
    cases parts with
    | nil =>
      simp only [Tables.partKeys, Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨f.inv, grows, f.term, f.canon⟩
    | cons q qs =>
      obtain ⟨g1, g2, g3, g4⟩ := partKeys_ok h f.inv (by simp) (by simpa using hlast)
        (fun x hx => hm x (List.mem_cons_of_mem _ hx)) hrest
      exact ⟨g1, grows.trans g2, g3, g4⟩

/-- The first of the values of `v`'s hash that is one term with it, if there is one. -/
theorem twin_ok {key : KeyOf H} (h : tb.KeyRight HInv of key) {n : Nat} {v : V} (hv : (tb.node v).isBinder = true) :
    ∀ {cs : List V} {ks ks' : Keys H} {r : Option V}, tb.KeysOK HInv of ks →
    (∀ c ∈ cs, (tb.node c).isBinder = true ∧ (tb.term c).height = (tb.term v).height) →
    twin (tb.sameTerm key n) v cs ks = some (r, ks') →
    tb.KeysOK HInv of ks' ∧ tb.Grows (tb.term v).height ks ks' ∧ (∀ c, r = some c → c ∈ cs ∧ tb.term c = tb.term v) ∧
      (r = none → ∀ c ∈ cs, tb.term c ≠ tb.term v)
  | [], ks, ks', r, hks, _, hr => by
    simp only [twin, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hks, grows_refl, by simp, by simp⟩
  | c :: cs, ks, ks', r, hks, hcs, hr => by
    simp only [twin] at hr
    split at hr
    · next e =>
      subst e
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hks, grows_refl, fun c' e => by cases e; exact ⟨List.mem_cons_self, rfl⟩, by simp⟩
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨⟨same, ks₁⟩, hs, hr⟩ := hr
      obtain ⟨hb, hh⟩ := hcs c List.mem_cons_self
      have no : ∀ {w : V}, (tb.node w).isBinder = true → ∀ i, tb.node w ≠ .fvar i := fun hw i e => by simp [e, Node.isBinder] at hw
      obtain ⟨s1, s2, s3⟩ := ok.wf.sameTerm_iff (ok.keyOK h) (no hv) (no hb) hks hs
      rw [hh, Nat.max_self] at s2
      cases same with
      | true =>
        simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨s1, s2, fun c' e => by cases e; exact ⟨List.mem_cons_self, (s3.1 rfl).symm⟩, by simp⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hr
        obtain ⟨t1, t2, t3, t4⟩ := twin_ok h hv s1 (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hr
        refine ⟨t1, s2.trans t2, fun c' e => ⟨List.mem_cons_of_mem _ (t3 c' e).1, (t3 c' e).2⟩, fun e x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact fun e => by simp [e] at s3
        · exact t4 e x hx

variable (hh : tb.HashOK hash HInv of)
include hh

/-- `closure_key`: a binder's value has the key of its term, the first value met of it. -/
theorem closureKey_ok {key : KeyOf H} (h : tb.KeyRight HInv of key) {n : Nat} {v k : V} (hv : (tb.node v).isBinder = true)
    {ks ks' : Keys H} (hks : tb.KeysOK HInv of ks) (hk : closureKey hash (tb.sameTerm key n) v ks = some (k, ks')) :
    tb.Found HInv of (tb.term v) ks k ks' := by
  simp only [closureKey, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
  obtain ⟨⟨h₀, hs⟩, hhash, ⟨r, ks₁⟩, ht, hk⟩ := hk
  obtain ⟨inv, rfl⟩ := hh.right hks.hashes hhash
  -- The hashes kept since are no keys.
  let ks₀ : Keys H := { ks with hashes := hs }
  have hks₀ : tb.KeysOK HInv of ks₀ := ⟨hks.memo, hks.met, hks.one, inv⟩
  have cand : ∀ c ∈ ks₀.metBy (of (tb.term v)), (tb.node c).isBinder = true ∧ (tb.term c).height = (tb.term v).height := fun c hc =>
    ⟨(hks₀.met _ c hc).2, (hh.height (ok.low v) (ok.low c) (hks₀.met _ c hc).1).symm⟩
  obtain ⟨t1, t2, t3, t4⟩ := ok.twin_ok h hv hks₀ cand ht
  have grows : tb.Grows ((tb.term v).height + 1) ks ks₁ := ⟨t2.old, fun c hc => (t2.mono (Nat.le_succ _)).new c hc⟩
  cases r with
  | some c =>
    simp only [Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    obtain ⟨hc, e⟩ := t3 c rfl
    exact ⟨t1, grows, e, .binder (cand c hc).1 (t2.old c ⟨_, hc⟩)⟩
  | none =>
    simp only [Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    -- No key before is of this term: those of its hash were compared, and those added since are lower.
    have fresh : ∀ c, ks₁.Has c → tb.term c ≠ tb.term v := fun c hc e => by
      rcases t2.new c hc with ⟨h', hc'⟩ | hl
      · have := (hks₀.met h' c hc').1
        rw [e] at this
        exact t4 rfl c (this ▸ hc') e
      · rw [e] at hl; omega
    let ks₂ : Keys H := { ks₁ with met := ks₁.met.insert (of (tb.term v)) (v :: ks₁.metBy (of (tb.term v))) }
    have by_ : ∀ h' c, c ∈ ks₂.metBy h' ↔ c ∈ ks₁.metBy h' ∨ (h' = of (tb.term v) ∧ c = v) := fun h' c => by
      simp only [ks₂, Keys.metBy, Std.HashMap.getElem?_insert]
      split
      · next e => rw [beq_iff_eq] at e; subst e; simp [or_comm]
      · next e =>
        have : h' ≠ of (tb.term v) := fun e' => e (by simp [e'])
        simp [this]
    have has : ∀ c, ks₂.Has c ↔ ks₁.Has c ∨ c = v := fun c => by
      constructor
      · rintro ⟨h', hc⟩
        exact ((by_ h' c).1 hc).imp (fun h => ⟨h', h⟩) (·.2)
      · rintro (⟨h', hc⟩ | rfl)
        · exact ⟨h', (by_ h' c).2 (.inl hc)⟩
        · exact ⟨_, (by_ _ c).2 (.inr ⟨rfl, rfl⟩)⟩
    have more : ∀ c, ks₁.Has c → ks₂.Has c := fun c hc => (has c).2 (.inl hc)
    refine ⟨⟨fun w l hl => ?_, fun h' c hc => ?_, fun c c' hc hc' e => ?_, t1.hashes⟩, ⟨fun c hc => more c (grows.old c hc), fun c hc => ?_⟩,
      rfl, .binder hv ((has v).2 (.inr rfl))⟩
    · exact ⟨(t1.memo w l hl).1, (t1.memo w l hl).2.mono more⟩
    · rcases (by_ h' c).1 hc with hc | ⟨rfl, rfl⟩
      · exact t1.met h' c hc
      · exact ⟨rfl, hv⟩
    · rcases (has c).1 hc with h1 | h1 <;> rcases (has c').1 hc' with h2 | h2
      · exact t1.one c c' h1 h2 e
      · exact (fresh c h1 (h2 ▸ e)).elim
      · exact (fresh c' h2 (h1 ▸ e.symm)).elim
      · rw [h1, h2]
    · rcases (has c).1 hc with hc | rfl
      · exact grows.new c hc
      · exact .inr (Nat.lt_succ_self _)

omit hh in
/-- A value without a binder in it, and with no map but a first one, is its own key. -/
theorem canon_plain (Has : V → Prop) (v : V) : tb.binds v = false → tb.Canon Has v := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    intro hb
    have hn := ok.wf.nodes v
    have ho := ok.once.binds v hb
    cases hv : tb.node v with
    | leaf l => exact .leaf hv
    | fvar i => exact .fvar hv
    | unread => exact .unread hv
    | app hd before own n =>
      simp only [Tables.NodeOK, hv] at hn ho
      refine .app hv (ih _ ?_ ho.1) fun a ha => ih a (hn.2.2.1 a ha).1 (ho.2 a ha)
      cases before with
      | none => exact hn.1
      | some b => exact hn.2.2.2.1
    | proj s i x => simp only [Tables.NodeOK, hv] at hn ho; exact .proj hv (ih x hn.1 ho)
    | data m x => simp only [Tables.NodeOK, hv] at hn ho; exact .data hv ho.1 (ih x hn.1 ho.2)
    | _ => simp only [hv] at ho

/-- **`Vk::key` is right**, however many calls it takes inside one another. -/
theorem key_ok : ∀ (n : Nat) (v : V) (ks : Keys H) (k : V) (ks' : Keys H), tb.KeysOK HInv of ks →
    tb.key hash n v ks = some (k, ks') → tb.Found HInv of (tb.term v) ks k ks'
  | 0, _, _, _, _, _, h => by simp [Tables.key] at h
  | n + 1, v, ks, k, ks', hks, hk => by
    have ih : tb.KeyRight HInv of (tb.key hash n) := @(key_ok n)
    simp only [Tables.key] at hk
    split at hk
    · next hb =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨hks, grows_refl, rfl, ok.canon_plain _ _ (by simpa using hb)⟩
    · next hb =>
      have hb := ok.once.leaves v (by simpa using hb)
      split at hk
      · next k' hm =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact ⟨hks, grows_refl, (hks.memo v _ hm).1, (hks.memo v _ hm).2⟩
      · cases hv : tb.node v with
        | app hd before own m =>
          cases before with
          | some b =>
            simp only [hv, Option.bind_eq_some_iff] at hk
            obtain ⟨parts, hp, hk⟩ := hk
            obtain ⟨p1, p2, p3⟩ := ok.partsBefore_ok (m := (tb.term v).height) (v := v) (by simp) (by simp) (Nat.le_refl _)
              (fun q hq => by rw [List.mem_singleton.1 hq]; exact Nat.le_refl _) hp
            obtain ⟨g1, g2, g3, g4⟩ := ok.partKeys_ok ih hks p1 p2 p3 hk
            exact ⟨g1, g2, g3, g4⟩
          | none =>
            simp only [hv, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hk
            obtain ⟨⟨f, ks₁⟩, hf, ⟨args, ks₂⟩, ha, k', hk', rfl, rfl⟩ := hk
            exact ok.app_ok ih hv hks hf ha hk'
        | proj s i x =>
          simp only [hv, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hk
          obtain ⟨⟨kx, ks₁⟩, hx, k', hk', rfl, rfl⟩ := hk
          have f := ih hks hx
          have ht : tb.term v = .proj s i (tb.term x) := by rw [ok.wf.term_eq]; simp only [hv]
          have hc : tb.term k' = tb.term v ∧ tb.Canon ks₁.Has k' := by
            split at hk'
            · next e => cases hk'; subst e; exact ⟨rfl, .proj hv f.canon⟩
            · simp only [Tables.mkProj, Option.bind_eq_some_iff] at hk'
              obtain ⟨q, _, hk'⟩ := hk'
              split at hk'
              · next hq => cases hk'; exact ⟨by rw [ok.wf.term_eq, ht]; simp only [hq, f.term], .proj hq f.canon⟩
              · cases hk'
          exact (Tables.Found.mk f.inv (f.grows.mono (by rw [ht]; simp only [Tm.height]; omega)) hc.1 hc.2).note rfl
        | data m x =>
          simp only [hv, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hk
          obtain ⟨⟨kx, ks₁⟩, hx, k', hk', rfl, rfl⟩ := hk
          have f := ih hks hx
          have ht : tb.term v = .data (tb.canon m) (tb.term x) := by rw [ok.wf.term_eq]; simp only [hv]
          have first := ok.wf.canon_canon m
          simp only [Tables.mkData, Option.bind_eq_some_iff] at hk'
          obtain ⟨q, _, hk'⟩ := hk'
          split at hk'
          · next hq =>
            cases hk'
            exact (Tables.Found.mk f.inv (f.grows.mono (by rw [ht]; simp only [Tm.height]; omega))
              (by rw [ok.wf.term_eq, ht]; simp only [hq, f.term, first]) (.data hq first f.canon)).note rfl
          · cases hk'
        | leaf l => exact (hb.1 l hv).elim
        | fvar i => exact (hb.2.1 i hv).elim
        | unread => exact (hb.2.2 hv).elim
        | closure e env sub | typed kd x dom body | letTyped x ty val body =>
          simp only [hv, Option.map_eq_some_iff, Prod.mk.injEq] at hk
          obtain ⟨⟨k', ks₁⟩, hk', rfl, rfl⟩ := hk
          exact (ok.closureKey_ok hh ih (by rw [hv]; rfl) hks hk').note rfl

end Tables.Right

/-! ## Every key of a check -/

/-- What the checker keeps once it asked for some more keys, any number of them and in any order. -/
inductive Tables.Asked (tb : Tables) (hash : V → H → Option (UInt64 × H)) : Keys H → Keys H → Prop
  | none (ks) : tb.Asked hash ks ks
  | more {ks ks₁ ks₂ n v k} : tb.Asked hash ks ks₁ → tb.key hash n v ks₁ = some (k, ks₂) → tb.Asked hash ks ks₂

variable {hash : V → H → Option (UInt64 × H)} {HInv : H → Prop} {of : Tm → UInt64}

theorem Tables.Right.asked (ok : tb.Right) (hh : tb.HashOK hash HInv of) {ks ks' : Keys H} (h : tb.Asked hash ks ks')
    (hks : tb.KeysOK HInv of ks) : tb.KeysOK HInv of ks' ∧ ∀ c, ks.Has c → ks'.Has c := by
  induction h with
  | none => exact ⟨hks, fun _ h => h⟩
  | more _ hk ih =>
    have f := ok.key_ok hh _ _ _ _ _ ih.1 hk
    exact ⟨f.inv, fun c hc => f.grows.old c (ih.2 c hc)⟩

/-- Nothing kept yet, as a check begins. -/
theorem Tables.keysOK_none {hs : H} (h : HInv hs) : tb.KeysOK HInv of { hashes := hs } where
  memo v k hk := by simp at hk
  met h c hc := by simp [Keys.metBy] at hc
  one c c' hc := by obtain ⟨h, hc⟩ := hc; simp [Keys.metBy] at hc
  hashes := h

/-- **A key stands for its value's term.** What the kernel found of a key, it found of the value. -/
theorem Tables.Right.key_term (ok : tb.Right) (hh : tb.HashOK hash HInv of) {hs : H} (h₀ : HInv hs) {ks ks' : Keys H} {n : Nat} {v k : V}
    (h : tb.Asked hash { hashes := hs } ks) (hk : tb.key hash n v ks = some (k, ks')) : tb.term k = tb.term v :=
  (ok.key_ok hh _ _ _ _ _ (ok.asked hh h (tb.keysOK_none h₀)).1 hk).term

/-- **Two values have one key exactly if they stand for one term**, whatever was asked before them and in between. -/
theorem Tables.Right.key_iff (ok : tb.Right) (hh : tb.HashOK hash HInv of) {hs : H} (h₀ : HInv hs) {ks ks₁ ks₂ ks₃ : Keys H} {n m : Nat}
    {v w k l : V} (h : tb.Asked hash { hashes := hs } ks) (hk : tb.key hash n v ks = some (k, ks₁)) (h' : tb.Asked hash ks₁ ks₂)
    (hl : tb.key hash m w ks₂ = some (l, ks₃)) : k = l ↔ tb.term v = tb.term w := by
  have f := ok.key_ok hh _ _ _ _ _ (ok.asked hh h (tb.keysOK_none h₀)).1 hk
  obtain ⟨inv, old⟩ := ok.asked hh h' f.inv
  have g := ok.key_ok hh _ _ _ _ _ inv hl
  rw [← f.term, ← g.term]
  exact ⟨fun e => by rw [e], ok.canon_unique g.inv.one (f.canon.mono fun c hc => g.grows.old c (old c hc)) g.canon⟩

end KernelKey

#print axioms KernelKey.Tables.Right.key_term
#print axioms KernelKey.Tables.Right.key_iff
