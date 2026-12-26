import Lcnf.Eval

/-!
# When one term does all that another does

`Le P a b`: whatever `a` gives in the program `P`, `b` gives as well, and nobody who goes on with the two values can tell them apart. It's
the largest such relation (`Le.unfold`, `Le.fold`). `Up O N a b` is the same for two programs, built up from the parts of the terms: `a`
is worked out in `O`, `b` in `N`. `refines`: if each function's code in `O` is `Le` its code in `N`, then whatever a term gives in `O` it
gives in `N`. So a pass is right if it's right for each function's code by itself, in the program that it makes.
-/

namespace Lcnf
variable {P : Prog}

/-- A function that is a value. (A join point without parameters is none.) -/
def isFun (P : Prog) : T → Prop
  | .clo _ ps _ => ps ≠ []
  | .const f _ _ => P.ctor f = Option.none
  | _ => False

/-- Two values with one head, whose parts are in `R`: functions by what they do. -/
inductive Alike (P : Prog) (R : T → T → Prop) : T → T → Prop where
  | lit (l) : Alike P R (.lit l) (.lit l)
  | erased : Alike P R .erased .erased
  | ctor {c n as bs p k} (hc : P.ctor c = some (p, k)) (len : n = p + k) (each : ∀ i, i < k → R (as (p + i)) (bs (p + i))) :
      Alike P R (.const c n as) (.const c n bs)
  | fn {v w} (hv : isFun P v) (hw : isFun P w) (each : ∀ n as, R (.app v n as) (.app w n as)) : Alike P R v w
  | jp {σ τ b c} (h : R (.run σ b) (.run τ c)) : Alike P R (.clo σ [] b) (.clo τ [] c)

theorem Alike.mono {R S : T → T → Prop} (h : ∀ a b, R a b → S a b) {v w} : Alike P R v w → Alike P S v w
  | .lit l => .lit l
  | .erased => .erased
  | .ctor hc len each => .ctor hc len fun i hi => h _ _ (each i hi)
  | .fn hv hw each => .fn hv hw fun n as => h _ _ (each n as)
  | .jp e => .jp (h _ _ e)

/-- Whatever the one gives, the other gives something alike. -/
def Closed (P : Prog) (R : T → T → Prop) : Prop :=
  ∀ a b, R a b → ∀ v, Gives P a v → ∃ w, Gives P b w ∧ Alike P R v w

def Le (P : Prog) (a b : T) : Prop := ∃ R, Closed P R ∧ R a b

theorem Le.unfold {a b v} (h : Le P a b) (hv : Gives P a v) : ∃ w, Gives P b w ∧ Alike P (Le P) v w :=
  have ⟨R, hR, hab⟩ := h
  have ⟨w, hw, k⟩ := hR a b hab v hv
  ⟨w, hw, k.mono fun _ _ h => ⟨R, hR, h⟩⟩

theorem Le.fold {a b} (h : ∀ v, Gives P a v → ∃ w, Gives P b w ∧ Alike P (Le P) v w) : Le P a b := by
  refine ⟨fun x y => Le P x y ∨ (x = a ∧ y = b), ?_, .inr ⟨rfl, rfl⟩⟩
  rintro x y (hxy | ⟨rfl, rfl⟩) v hv
  · exact (hxy.unfold hv).imp fun w hw => ⟨hw.1, hw.2.mono fun _ _ => .inl⟩
  · exact (h v hv).imp fun w hw => ⟨hw.1, hw.2.mono fun _ _ => .inl⟩

theorem value_kind {v} (h : frame P v = .done) : (∃ l, v = .lit l) ∨ v = .erased ∨
    (∃ c n as p k, v = .const c n as ∧ P.ctor c = some (p, k) ∧ n = p + k) ∨ (∃ σ b, v = .clo σ [] b) ∨ isFun P v := by
  cases v with
  | lit l => exact .inl ⟨l, rfl⟩
  | erased => exact .inr (.inl rfl)
  | clo σ ps b => cases ps with
    | nil => exact .inr (.inr (.inr (.inl ⟨σ, b, rfl⟩)))
    | cons => exact .inr (.inr (.inr (.inr (fun e => nomatch e))))
  | enter => cases h
  | const f n as =>
    cases hf : P.ctor f with
    | none => exact .inr (.inr (.inr (.inr hf)))
    | some pk =>
      refine .inr (.inr (.inl ⟨f, n, as, pk.1, pk.2, rfl, hf, ?_⟩))
      change (match P.ctor f with | some (p, k) => if n = p + k then Frame.done else .next .none | Option.none => _) = _ at h
      rw [hf] at h
      change (if n = pk.1 + pk.2 then Frame.done else .next .none) = _ at h
      split at h
      · assumption
      · cases h
  | none => cases h
  | proj => cases h
  | app => cases h
  | run σ c => cases c with
    | jmp j as => cases as <;> cases h
    | _ => cases h

theorem Alike.refl {R : T → T → Prop} (h : ∀ a, R a a) {v} (hv : frame P v = .done) : Alike P R v v := by
  rcases value_kind hv with ⟨l, rfl⟩ | rfl | ⟨c, n, as, p, k, rfl, hc, len⟩ | ⟨σ, b, rfl⟩ | hf
  · exact .lit l
  · exact .erased
  · exact .ctor hc len fun _ _ => h _
  · exact .jp (h _)
  · exact .fn hf hf fun _ _ => h _

theorem Le.refl (a : T) : Le P a a :=
  ⟨(· = ·), fun a b e v hv => ⟨v, e ▸ hv, .refl (fun _ => rfl) hv.done⟩, rfl⟩

theorem Alike.trans {R S : T → T → Prop} {u v w} (h : Alike P R u v) (k : Alike P S v w) : Alike P (fun a c => ∃ b, R a b ∧ S b c) u w := by
  cases h with
  | lit => cases k with
    | lit => exact .lit _
    | fn hv => exact hv.elim
  | erased => cases k with
    | erased => exact .erased
    | fn hv => exact hv.elim
  | ctor hc len each => cases k with
    | ctor hc' _ each' =>
      cases hc.symm.trans hc'
      exact .ctor hc len fun i hi => ⟨_, each i hi, each' i hi⟩
    | fn hv => exact absurd (hc.symm.trans hv) (by simp)
  | fn hu hv each => cases k with
    | lit => exact hv.elim
    | erased => exact hv.elim
    | ctor hc => exact absurd (hc.symm.trans hv) (by simp)
    | fn _ hw each' => exact .fn hu hw fun n as => ⟨_, each n as, each' n as⟩
    | jp => exact absurd rfl hv
  | jp e => cases k with
    | fn hv => exact absurd rfl hv
    | jp e' => exact .jp ⟨_, e, e'⟩

theorem Le.trans {a b c} (h : Le P a b) (k : Le P b c) : Le P a c := by
  refine ⟨fun a c => ∃ b, Le P a b ∧ Le P b c, ?_, b, h, k⟩
  rintro a c ⟨b, h, k⟩ v hv
  obtain ⟨w, hw, e⟩ := h.unfold hv
  obtain ⟨x, hx, f⟩ := k.unfold hw
  exact ⟨x, hx, e.trans f⟩

/-- A term that gives all that another does, for one: its next step. -/
theorem Le.of_gives {a b} (h : ∀ v, Gives P a v → Gives P b v) : Le P a b :=
  .fold fun v hv => ⟨v, h v hv, Alike.refl Le.refl hv.done⟩

theorem Le.has {a b} (h : Le P a b) : Has P a → Has P b := fun ⟨_, hv⟩ => (h.unfold hv).imp fun _ => And.left

/-- A value, and what gives it. -/
theorem Gives.le {t v} (h : Gives P t v) : Le P t v := .of_gives fun _ hw => h.one hw ▸ h.self
theorem Gives.ge {t v} (h : Gives P t v) : Le P v t := .of_gives fun _ hw => h.self.one hw ▸ h

/-! ### Built up from the parts -/

/-- `g` is said to be a copy of `f`: with the arguments `θ` it's to do what `f` does with `E θ`. -/
structure Copied where
  f : Glob
  n : Nat
  g : Glob
  m : Nat
  E : (Nat → T) → Nat → T

section copies
variable (N : Prog) (K : Copied → Prop)

/-- `c'` is `c`, but some calls of functions are calls of their copies there: those whose arguments are the copy's by what `I` says of the variables
of which `keep` is true. (No other variable has the name of one of these.) -/
inductive Swap (I : (Var → T) → Prop) (keep : Var → Prop) : Code → Code → Prop where
  | same {c} : Swap I keep c c
  | call {d x as bs k k'} (hd : K d) (la : as.length = d.n) (lb : bs.length = d.m)
      (is : ∀ τ, I τ → ∀ i, i < d.n → args τ as i = d.E (args τ bs) i)
      (there : ∀ τ, I τ → ∀ j, j < d.m → (∃ i, i < d.n ∧ d.E (args τ bs) i = args τ bs j) ∨ Has N (args τ bs j))
      (hx : ¬ keep x) (r : Swap I keep k k') : Swap I keep (.let_ x (.const d.f as) k) (.let_ x (.const d.g bs) k')
  | let_ {x v k k'} (hx : ¬ keep x) (r : Swap I keep k k') : Swap I keep (.let_ x v k) (.let_ x v k')
  | func {jp x ps b b' k k'} (hx : ¬ keep x) (hp : ∀ y, y ∈ ps → ¬ keep y) (rb : Swap I keep b b') (r : Swap I keep k k') :
      Swap I keep (.func jp x ps b k) (.func jp x ps b' k')
  | cases {t x a a'} (r : Swap I keep a a') : Swap I keep (.cases t x a) (.cases t x a')
  | alt {c ys b b' r r'} (hy : ∀ y, y ∈ ys → ¬ keep y) (rb : Swap I keep b b') (rr : Swap I keep r r') :
      Swap I keep (.alt c ys b r) (.alt c ys b' r')
  | rest {b b'} (r : Swap I keep b b') : Swap I keep (.rest b) (.rest b')

/-- What `I` says stays so where other variables get other values. -/
def Stable (I : (Var → T) → Prop) (keep : Var → Prop) : Prop := ∀ τ x u, I τ → ¬ keep x → I (set τ x u)

/-- The code `c` or, with its variables standing for `τ` and `ps` still open, one with calls of copies. -/
def Sw (τ : Var → T) (ps : List Var) (c c' : Code) : Prop :=
  c = c' ∨ ∃ I keep, Stable I keep ∧ I τ ∧ (∀ y, y ∈ ps → ¬ keep y) ∧ Swap N K I keep c c'

/-- `b` does in `N` all that a term does whose parts do all that the parts of `a` do, calls of a function being calls of a copy here and there. -/
inductive Up : T → T → Prop where
  | lit {l b} (h : Le N (.lit l) b) : Up (.lit l) b
  | erased {b} (h : Le N .erased b) : Up .erased b
  | none {b} : Up .none b
  | proj {i t u b} (p : Up t u) (h : Le N (.proj i u) b) : Up (.proj i t) b
  | const {f n as bs b} (p : ∀ i, i < n → Up (as i) (bs i)) (h : Le N (.const f n bs) b) : Up (.const f n as) b
  | app {t u n as bs b} (q : Up t u) (p : ∀ i, i < n → Up (as i) (bs i)) (h : Le N (.app u n bs) b) : Up (.app t n as) b
  | enter {t u b} (p : Up t u) (h : Le N (.enter u) b) : Up (.enter t) b
  | clo {σ τ ps c c' b} (s : Sw N K τ ps c c') (p : ∀ x, x ∉ ps → c.uses x → Up (σ x) (τ x)) (h : Le N (.clo τ ps c') b) : Up (.clo σ ps c) b
  | run {σ τ c c' b} (s : Sw N K τ [] c c') (p : ∀ x, c.uses x → Up (σ x) (τ x)) (h : Le N (.run τ c') b) : Up (.run σ c) b
  | copy {d as θ b} (hd : K d) (p : ∀ i, i < d.n → Up (as i) (d.E θ i))
      (there : ∀ j, j < d.m → (∃ i, i < d.n ∧ d.E θ i = θ j) ∨ Has N (θ j)) (h : Le N (.const d.g d.m θ) b) : Up (.const d.f d.n as) b

end copies

variable {N : Prog} {K : Copied → Prop}

theorem Up.trans {a b c} (h : Up N K a b) (k : Le N b c) : Up N K a c := by
  cases h with
  | lit h => exact .lit (h.trans k)
  | erased h => exact .erased (h.trans k)
  | none => exact .none
  | proj p h => exact .proj p (h.trans k)
  | const p h => exact .const p (h.trans k)
  | app q p h => exact .app q p (h.trans k)
  | enter p h => exact .enter p (h.trans k)
  | clo s p h => exact .clo s p (h.trans k)
  | run s p h => exact .run s p (h.trans k)
  | copy d p t h => exact .copy d p t (h.trans k)

theorem Up.refl : ∀ a : T, Up N K a a
  | .lit _ => .lit (.refl _)
  | .erased => .erased (.refl _)
  | .none => .none
  | .proj _ t => .proj (refl t) (.refl _)
  | .const _ _ as => .const (fun i _ => refl (as i)) (.refl _)
  | .app t _ as => .app (refl t) (fun i _ => refl (as i)) (.refl _)
  | .enter t => .enter (refl t) (.refl _)
  | .clo σ _ _ => .clo (.inl rfl) (fun x _ _ => refl (σ x)) (.refl _)
  | .run σ _ => .run (.inl rfl) (fun x _ => refl (σ x)) (.refl _)

/-- The same, where the parts are the same but for what's `Up`. -/
theorem Up.proj' {i t u} (p : Up N K t u) : Up N K (.proj i t) (.proj i u) := .proj p (.refl _)
theorem Up.const' {f n as bs} (p : ∀ i, i < n → Up N K (as i) (bs i)) : Up N K (.const f n as) (.const f n bs) := .const p (.refl _)
theorem Up.app' {t u n as bs} (q : Up N K t u) (p : ∀ i, i < n → Up N K (as i) (bs i)) : Up N K (.app t n as) (.app u n bs) := .app q p (.refl _)
theorem Up.enter' {t u} (p : Up N K t u) : Up N K (.enter t) (.enter u) := .enter p (.refl _)
theorem Up.clo' {σ τ ps c} (p : ∀ x, x ∉ ps → c.uses x → Up N K (σ x) (τ x)) : Up N K (.clo σ ps c) (.clo τ ps c) := .clo (.inl rfl) p (.refl _)
theorem Up.run' {σ τ c} (p : ∀ x, c.uses x → Up N K (σ x) (τ x)) : Up N K (.run σ c) (.run τ c) := .run (.inl rfl) p (.refl _)

section env
variable {R : T → T → Prop} {σ τ : Var → T} {as bs : Nat → T}

theorem set_rel {y : Var} {x t u} (k : R t u) (h : y ≠ x → R (σ y) (τ y)) : R (set σ x t y) (set τ x u y) := by
  unfold set; split
  · exact k
  · next e => exact h e

theorem bind_rel {y : Var} : ∀ {xs : List Var} {σ τ : Var → T} {as bs : Nat → T}, (∀ i, i < xs.length → R (as i) (bs i)) → (y ∉ xs → R (σ y) (τ y)) →
    R (bind σ xs as y) (bind τ xs bs y)
  | [], _, _, _, _, _, h => h (fun e => nomatch e)
  | x :: xs, σ, τ, as, bs, k, h => by
    unfold bind
    exact bind_rel (fun i hi => k (i + 1) (Nat.succ_lt_succ hi)) fun hy =>
      set_rel (k 0 (Nat.succ_pos _)) fun e => h fun m => (List.mem_cons.mp m).elim e hy

theorem args_rel (none : R .none .none) (erased : R .erased .erased) : ∀ {as : List Arg}, (∀ x, .var x ∈ as → R (σ x) (τ x)) →
    ∀ i, R (args σ as i) (args τ as i)
  | [], _, _ => none
  | .var x :: _, h, 0 => h x (.head _)
  | .erased :: _, _, 0 => erased
  | _ :: as, h, i + 1 => args_rel none erased (as := as) (fun x hx => h x (.tail _ hx)) i

theorem bind_out {x : Var} : ∀ {xs : List Var} {σ : Var → T} {as : Nat → T}, x ∉ xs → bind σ xs as x = σ x
  | [], _, _, _ => rfl
  | y :: xs, σ, as, h => by
    unfold bind
    rw [bind_out fun m => h (List.mem_cons_of_mem _ m)]
    exact ite_eq_right fun e => h (by rw [e]; exact List.mem_cons_self ..)

theorem more_rel {m n} (h : ∀ i, i < m → R (as i) (bs i)) {cs ds : Nat → T} (k : ∀ i, i < n → R (cs i) (ds i)) :
    ∀ i, i < m + n → R (more m as cs i) (more m bs ds i) := fun i hi => by
  unfold more; split
  · next hm => exact h i hm
  · exact k _ (by omega)

theorem cut_rel {n} (none : R .none .none) (h : ∀ i, i < n → R (as i) (bs i)) : ∀ i, R (cut n as i) (cut n bs i) := fun i => by
  unfold cut; split
  · next hi => exact h i hi
  · exact none

end env

theorem Stable.bind {I : (Var → T) → Prop} {keep : Var → Prop} (st : Stable I keep) : ∀ {ps : List Var} {τ : Var → T} {as : Nat → T}, I τ →
    (∀ y, y ∈ ps → ¬ keep y) → I (Lcnf.bind τ ps as)
  | [], _, _, h, _ => h
  | x :: ps, _, _, h, k => Stable.bind st (ps := ps) (st _ x _ h (k x (List.mem_cons_self ..))) fun y hy => k y (List.mem_cons_of_mem _ hy)

theorem Sw.bind {τ : Var → T} {ps qs : List Var} {c c' as} (s : Sw N K τ (ps ++ qs) c c') : Sw N K (Lcnf.bind τ ps as) qs c c' :=
  s.imp id fun ⟨I, keep, st, h, k, w⟩ => ⟨I, keep, st, st.bind h fun y hy => k y (List.mem_append_left _ hy), fun y hy => k y (List.mem_append_right _ hy), w⟩

theorem Up.val {σ τ : Var → T} (v : Val) (h : ∀ x, v.uses x → Up N K (σ x) (τ x)) : Up N K (val σ v) (val τ v) := by
  cases v with
  | lit l => exact .refl _
  | erased => exact .refl _
  | proj i x => exact .proj' (h x rfl)
  | const f as => exact .const' fun i _ => args_rel .none (.refl _) h i
  | app x as => exact .app' (h x (.inl rfl)) fun i _ => args_rel .none (.refl _) (fun y hy => h y (.inr hy)) i

/-! ### Working the two out side by side -/

/-- What doesn't differ between two versions of a program. -/
structure Same (O N : Prog) : Prop where
  ctor : O.ctor = N.ctor
  zero : O.zero = N.zero
  succ : O.succ = N.succ
  ext : O.ext = N.ext
  arity : O.arity = N.arity

/-- What the parts of two terms have, the terms have. -/
structure Parts (R : T → T → Prop) : Prop where
  lit (l) : R (.lit l) (.lit l)
  erased : R .erased .erased
  none : R .none .none
  proj {i t u} : R t u → R (.proj i t) (.proj i u)
  const {f n as bs} : (∀ i, i < n → R (as i) (bs i)) → R (.const f n as) (.const f n bs)
  app {t u n as bs} : R t u → (∀ i, i < n → R (as i) (bs i)) → R (.app t n as) (.app u n bs)

/-- Two values with one head, whose parts are in `R`. -/
inductive Head (P : Prog) (R : T → T → Prop) : T → T → Prop where
  | lit (l) : Head P R (.lit l) (.lit l)
  | erased : Head P R .erased .erased
  | ctor {c n as bs p k} (hc : P.ctor c = some (p, k)) (len : n = p + k) (each : ∀ i, i < k → R (as (p + i)) (bs (p + i))) :
      Head P R (.const c n as) (.const c n bs)
  | fn {v w} (hv : isFun P v) (hw : isFun P w) : Head P R v w
  | jp {σ τ b c} (h : R (.run σ b) (.run τ c)) : Head P R (.clo σ [] b) (.clo τ [] c)

/-- Two next steps that keep `R`, where a value that was asked for is in `V`. -/
inductive Steps (R V : T → T → Prop) : Frame → Frame → Prop where
  | done : Steps R V .done .done
  | next {t u} (h : R t u) : Steps R V (.next t) (.next u)
  | ask {s t j k} (h : R s t) (each : ∀ v w, V v w → R (j v) (k w)) : Steps R V (.ask s j) (.ask t k)
  /-- (Nothing comes of the one, so the other may do what it likes.) -/
  | none {g} : Steps R V (.next .none) g

theorem Steps.on {R V : T → T → Prop} (none : R .none .none) {f g} (h : Steps R V f g) : Steps R V f.on g.on := by
  cases h with
  | done => exact .next none
  | next h => exact .next h
  | ask h each => exact .ask h each
  | none => exact .none

/-- **What's taken for granted of the runtime's functions and of C's:** they see of what they're given only the values' heads and their
parts, and make something of these. So what they do with alike arguments is alike. -/
def Fair (P : Prog) : Prop := ∀ (R V : T → T → Prop), Parts R → (∀ v w, V v w → R v w ∧ Head P R v w) →
  ∀ f as bs, (∀ i, R (as i) (bs i)) → Steps R V (P.ext f as) (P.ext f bs)

theorem Up.parts : Parts (Up N K) where
  lit _ := .refl _
  erased := .refl _
  none := .none
  proj := .proj'
  const := .const'
  app := .app'

/-- What two values that were asked for have in common. -/
structure Both (N : Prog) (K : Copied → Prop) (v w : T) : Prop where
  up : Up N K v w
  value : Gives N w w
  head : Head N (Up N K) v w
  /-- Given alike arguments they do alike. -/
  apply {n as bs} : (∀ i, i < n → Up N K (as i) (bs i)) → (∀ i, i < n → Has N (bs i)) → Up N K (Lcnf.apply N v n as) (Lcnf.apply N w n bs)

theorem isFun_frame {v} (h : isFun P v) (r : frame P v = .done) : frame P v = .done := r

theorem app_gives {t n as v} : Gives P (.app t n as) v ↔ (∀ i, i < n → Has P (as i)) ∧ ∃ u, Gives P t u ∧ Gives P (apply P u n as) v :=
  gives_iff

/-- A value given arguments that are there. -/
theorem apply_le {m n as} (hm : Gives P m m) (h : ∀ i, i < n → Has P (as i)) : Le P (apply P m n as) (.app m n as) :=
  .of_gives fun _ hv => app_gives.mpr ⟨h, m, hm, hv⟩

theorem app_le {t v n as} (hm : Gives P t v) : Le P (.app t n as) (apply P v n as) :=
  .of_gives fun _ hv => by
    obtain ⟨_, u, hu, hv⟩ := app_gives.mp hv
    exact hm.one hu ▸ hv

theorem mem_split {ps : List Var} {n : Nat} {x : Var} (h : x ∉ ps.take n) (k : x ∉ ps.drop n) : x ∉ ps := fun m => by
  rw [← List.take_append_drop n ps] at m
  exact (List.mem_append.mp m).elim h k

theorem apply_clo {σ ps b n as} (h : n ≠ 0) (k : ps ≠ []) : apply P (.clo σ ps b) n as =
    if n < ps.length then .clo (bind σ (ps.take n) as) (ps.drop n) b
    else if n = ps.length then .run (bind σ ps as) b
    else .app (.run (bind σ ps as) b) (n - ps.length) fun i => as (ps.length + i) := by
  unfold apply
  rw [ite_eq_right h]
  cases ps with
  | nil => exact absurd rfl k
  | cons => rfl

/-- A local function and one of the same code, or with calls of copies in it, given alike arguments. -/
theorem clo_apply {σ τ : Var → T} {ps c c' n as bs} (s : Sw N K τ ps c c') (p : ∀ x, x ∉ ps → c.uses x → Up N K (σ x) (τ x))
    (same : ∀ i, i < n → Up N K (as i) (bs i)) : Up N K (apply N (.clo σ ps c) n as) (apply N (.clo τ ps c') n bs) := by
  by_cases zero : n = 0
  · unfold apply; rw [ite_eq_left zero, ite_eq_left zero]; exact .clo s p (.refl _)
  · by_cases none_ : ps = []
    · subst none_; unfold apply; rw [ite_eq_right zero]; exact .none
    · rw [apply_clo zero none_, apply_clo zero none_]
      split
      · refine .clo (Sw.bind (qs := ps.drop n) (by rw [List.take_append_drop]; exact s)) (fun x hx hc => ?_) (.refl _)
        exact bind_rel (fun i hi => same i (Nat.lt_of_lt_of_le hi (List.length_take_le ..))) fun hy => p x (mem_split hy hx) hc
      · next h =>
        have some_ : ∀ i, i < ps.length → Up N K (as i) (bs i) := fun i hi => same i (Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt h))
        have run : Up N K (.run (bind σ ps as) c) (.run (bind τ ps bs) c') :=
          .run (Sw.bind (qs := []) (by rw [List.append_nil]; exact s)) (fun x hc => bind_rel some_ fun hy => p x hy hc) (.refl _)
        split
        · exact run
        · exact .app' run fun i hi => same _ (by omega)

theorem const_apply {f m n} {as bs cs ds : Nat → T} (p : ∀ i, i < m → Up N K (as i) (bs i)) (same : ∀ i, i < n → Up N K (cs i) (ds i)) :
    Up N K (apply N (.const f m as) n cs) (apply N (.const f m bs) n ds) := by
  unfold apply
  split
  · exact .const' p
  · dsimp only
    split
    · exact .none
    · exact .const' (more_rel p same)

/-- What a value has in common with another, it has with what does all that that one does. -/
theorem Both.trans {v m b} (h : Both N K v m) (le : Le N m b) : ∃ w, Gives N b w ∧ Both N K v w := by
  obtain ⟨w, hw, k⟩ := le.unfold h.value
  have mw : Le N m w := le.trans hw.le
  refine ⟨w, hw, h.up.trans mw, hw.self, ?_, fun {n as bs} same there => ?_⟩
  · cases h.head with
    | lit => cases k with
      | lit => exact .lit _
      | fn hv => exact hv.elim
    | erased => cases k with
      | erased => exact .erased
      | fn hv => exact hv.elim
    | ctor hc len each => cases k with
      | ctor hc' _ each' =>
        cases hc.symm.trans hc'
        exact .ctor hc len fun i hi => (each i hi).trans (each' i hi)
      | fn hv => exact absurd (hc.symm.trans hv) (by simp)
    | fn hv hm => cases k with
      | lit => exact hm.elim
      | erased => exact hm.elim
      | ctor hc => exact absurd (hc.symm.trans hm) (by simp)
      | fn _ hw' => exact .fn hv hw'
      | jp => exact absurd rfl hm
    | jp e => cases k with
      | fn hv => exact absurd rfl hv
      | jp e' => exact .jp (e.trans e')
  · have go : Le N (.app m n bs) (.app w n bs) → Up N K (Lcnf.apply N v n as) (Lcnf.apply N w n bs) := fun e =>
      (h.apply same there).trans ((apply_le h.value there).trans (e.trans (app_le hw.self)))
    by_cases zero : n = 0
    · unfold Lcnf.apply; rw [ite_eq_left zero, ite_eq_left zero]; exact h.up.trans mw
    · cases k with
      | lit => exact h.apply same there
      | erased => exact h.apply same there
      | fn _ _ each => exact go (each n bs)
      | ctor hc => cases h.head with
        | ctor => unfold Lcnf.apply; rw [ite_eq_right zero]; dsimp only; rw [hc]; exact .none
        | fn _ hm => exact absurd (hc.symm.trans hm) (by simp)
      | jp => cases h.head with
        | fn _ hm => exact absurd rfl hm
        | jp => unfold Lcnf.apply; rw [ite_eq_right zero]; exact .none

theorem Same.field (S : Same O N) {i v} : field O i v = field N i v := by unfold Lcnf.field; rw [S.ctor]

theorem Same.apply (S : Same O N) {v n as} : apply O v n as = apply N v n as := by unfold Lcnf.apply; rw [S.ctor]

theorem Same.con (S : Same O N) {v} : con O v = con N v := by unfold Lcnf.con; rw [S.ctor, S.zero, S.succ]

theorem field_up {i v w} (h : Both N K v w) : Up N K (field N i v) (field N i w) := by
  cases h.head with
  | lit => exact .refl _
  | erased => exact .refl _
  | ctor hc _ each =>
    unfold field; dsimp only; rw [hc]; dsimp only
    split
    · next hi => exact each _ hi
    · exact .none
  | fn hv =>
    cases v with
    | clo => exact .none
    | const f n as => unfold field; dsimp only; rw [show N.ctor f = Option.none from hv]; exact .none
    | _ => exact hv.elim
  | jp => exact .none

theorem into_up {v w} (h : Both N K v w) : Up N K (into v) (into w) := by
  cases h.head with
  | lit => exact .none
  | erased => exact .none
  | ctor => exact .none
  | fn hv => cases v with
    | clo σ ps b => cases ps with
      | nil => exact absurd rfl hv
      | cons => exact .none
    | _ => exact .none
  | jp e => exact e

theorem pick_up {σ τ : Var → T} {s t c} (h : Up N K s t) : ∀ {alts alts' : Code}, Sw N K τ [] alts alts' → (∀ x, alts.uses x → Up N K (σ x) (τ x)) →
    Up N K (pick σ s c alts) (pick τ t c alts') := by
  intro alts
  induction alts with
  | alt d ys b rest _ ih =>
    intro alts' sw p
    have go : ∀ {b' rest'}, Sw N K τ ys b b' → Sw N K τ [] rest rest' → Up N K (pick σ s c (.alt d ys b rest)) (pick τ t c (.alt d ys b' rest')) := fun sb sr => by
      unfold pick; split
      · exact .run (Sw.bind (qs := []) (by rw [List.append_nil]; exact sb)) (fun x hx => bind_rel (fun _ _ => .proj' h) fun hy => p x (.inl ⟨hy, hx⟩)) (.refl _)
      · exact ih sr fun x hx => p x (.inr hx)
    rcases sw with rfl | ⟨I, keep, st, hI, _, sw⟩
    · exact go (.inl rfl) (.inl rfl)
    · cases sw with
      | same => exact go (.inl rfl) (.inl rfl)
      | alt hy rb rr => exact go (.inr ⟨I, keep, st, hI, hy, rb⟩) (.inr ⟨I, keep, st, hI, (fun _ h => nomatch h), rr⟩)
  | rest b _ =>
    intro alts' sw p
    rcases sw with rfl | ⟨I, keep, st, hI, _, sw⟩
    · exact .run' p
    · cases sw with
      | same => exact .run' p
      | rest r => exact .run (.inr ⟨I, keep, st, hI, (fun _ h => nomatch h), r⟩) p (.refl _)
  | _ => intros; exact .none

theorem con_up {v w} (h : Both N K v w) : con N v = Option.none ∨ con N v = con N w := by
  cases h.head with
  | lit => exact .inr rfl
  | erased => exact .inr rfl
  | ctor => exact .inr rfl
  | fn hv =>
    refine .inl ?_
    cases v with
    | clo => rfl
    | const f n as => unfold con; dsimp only; rw [show N.ctor f = Option.none from hv]; rfl
    | _ => exact hv.elim
  | jp => exact .inr rfl

theorem choose_up {σ τ : Var → T} {s t v w alts alts'} (sw : Sw N K τ [] alts alts') (p : ∀ x, alts.uses x → Up N K (σ x) (τ x)) (h : Up N K s t)
    (b : Both N K v w) : Up N K (choose N σ s alts v) (choose N τ t alts' w) := by
  unfold choose
  rcases con_up b with e | e
  · rw [e]; exact .none
  · rw [e]; split
    · exact pick_up h sw p
    · exact .none

/-- What's taken for granted, and what's checked: `O` and `N` differ in their functions' code, and what the code of one gives in `O` the
code of the other gives in `N`, for any arguments that are there. -/
structure Better (O N : Prog) : Prop where
  same : Same O N
  fair : Fair N
  /-- What has no code in `O` has none in `N`, or it's a function that the pass has made: its name is no function's in `O`, and nothing comes of it there. -/
  none : ∀ f, O.body f = Option.none → N.body f = Option.none ∨ ∀ as, O.ext f as = .next .none
  body : ∀ f ps b, O.ctor f = Option.none → O.body f = some (ps, b) → ∃ qs c, N.body f = some (qs, c) ∧
    ∀ as, (∀ i, i < N.arity f → Has N (as i)) →
      Le N (.run (bind nowhere ps (cut (N.arity f) as)) b) (.run (bind nowhere qs (cut (N.arity f) as)) c)

variable {O : Prog}

theorem run_steps (B : Better O N) {σ τ : Var → T} {c c' : Code} (s : Sw N K τ [] c c') (p : ∀ x, c.uses x → Up N K (σ x) (τ x)) :
    Steps (Up N K) (Both N K) (step O σ c) (step N τ c') := by
  -- the two begin with the same, what comes then being one code or with calls of copies
  have let_ {x v k k'} (s : ∀ w, Sw N K (set τ x w) [] k k') (p : ∀ y, (Code.let_ x v k).uses y → Up N K (σ y) (τ y)) :
      Steps (Up N K) (Both N K) (step O σ (.let_ x v k)) (step N τ (.let_ x v k')) :=
    .ask (.val v fun y hy => p y (.inl hy)) fun u w b => .run (s w) (fun y hy => set_rel b.up fun e => p y (.inr ⟨e, hy⟩)) (.refl _)
  have func {jp x ps b b' k k'} (sb : Sw N K τ ps b b') (s : ∀ w, Sw N K (set τ x w) [] k k') (p : ∀ y, (Code.func jp x ps b k).uses y → Up N K (σ y) (τ y)) :
      Steps (Up N K) (Both N K) (step O σ (.func jp x ps b k)) (step N τ (.func jp x ps b' k')) :=
    .next (.run (s _) (fun y hy => set_rel (.clo sb (fun z hz hc => p z (.inl ⟨hz, hc⟩)) (.refl _)) fun e => p y (.inr ⟨e, hy⟩)) (.refl _))
  have cases_ {t x alts alts'} (s : Sw N K τ [] alts alts') (p : ∀ y, (Code.cases t x alts).uses y → Up N K (σ y) (τ y)) :
      Steps (Up N K) (Both N K) (step O σ (.cases t x alts)) (step N τ (.cases t x alts')) := by
    refine .ask (p x (.inl rfl)) fun v w b => ?_
    unfold choose; rw [B.same.con]; exact choose_up s (fun y hy => p y (.inr hy)) (p x (.inl rfl)) b
  have same : ∀ c : Code, (∀ x, c.uses x → Up N K (σ x) (τ x)) → Steps (Up N K) (Both N K) (step O σ c) (step N τ c) := by
    intro c p
    cases c with
    | let_ x v k => exact let_ (fun _ => .inl rfl) p
    | func jp x ps b k => exact func (.inl rfl) (fun _ => .inl rfl) p
    | jmp j as => cases as with
      | nil => exact .next (.enter' (p j (.inl rfl)))
      | cons a as => exact .next (.app' (p j (.inl rfl)) fun i _ => args_rel .none (.refl _) (fun x hx => p x (.inr hx)) i)
    | cases type x alts => exact cases_ (.inl rfl) p
    | ret x => exact .next (p x rfl)
    | unreach => exact .next .none
    | alt => exact .next .none
    | rest => exact .next .none
    | none => exact .next .none
  rcases s with rfl | ⟨I, keep, st, hI, _, s⟩
  · exact same c p
  · have no : ∀ y, y ∈ ([] : List Var) → ¬ keep y := fun _ h => nomatch h
    cases s with
    | same => exact same c p
    | @call d x as bs k k' hd la lb is there hx r =>
      refine .ask (?_ : Up N K (.const d.f as.length (args σ as)) (.const d.g bs.length (args τ bs))) fun u w b =>
        .run (.inr ⟨I, keep, st, st _ x _ hI hx, no, r⟩) (fun y hy => set_rel b.up fun e => p y (.inr ⟨e, hy⟩)) (.refl _)
      rw [la, lb]
      refine .copy hd (fun i hi => ?_) (there τ hI) (.refl _)
      rw [← is τ hI i hi]
      exact args_rel .none (.refl _) (fun y hy => p y (.inl hy)) i
    | let_ hx r => exact let_ (fun w => .inr ⟨I, keep, st, st _ _ _ hI hx, no, r⟩) p
    | func hx hp rb r => exact func (.inr ⟨I, keep, st, hI, hp, rb⟩) (fun w => .inr ⟨I, keep, st, st _ _ _ hI hx, no, r⟩) p
    | cases r => exact cases_ (.inr ⟨I, keep, st, hI, no, r⟩) p
    | alt => exact .next .none
    | rest => exact .next .none

theorem frame_ctor {P : Prog} {f p k n as} (h : P.ctor f = some (p, k)) :
    frame P (.const f n as) = if n = p + k then .done else .next .none := by
  show (match P.ctor f with | some (p, k) => if n = p + k then Frame.done else .next .none | Option.none => _) = _
  rw [h]

/-- What a call of a function does. -/
theorem frame_fn {P : Prog} {f n as} (h : P.ctor f = Option.none) : frame P (.const f n as) =
    if n < P.arity f then .done
    else if n = P.arity f then match P.body f with
      | some (ps, b) => .next (.run (bind nowhere ps (cut n as)) b)
      | Option.none => (P.ext f (cut n as)).on
    else .next (.app (.const f (P.arity f) as) (n - P.arity f) fun i => as (P.arity f + i)) := by
  show (match P.ctor f with | some (_, _) => _ | Option.none => _) = _
  rw [h]; rfl

theorem const_steps (B : Better O N) {f n} {as bs : Nat → T} (p : ∀ i, i < n → Up N K (as i) (bs i)) (there : ∀ i, i < n → Has N (bs i)) :
    Steps (Up N K) (Both N K) (frame O (.const f n as)) (frame N (.const f n bs)) := by
  cases hc : N.ctor f with
  | some pk =>
    rw [frame_ctor (p := pk.1) (k := pk.2) (B.same.ctor ▸ hc), frame_ctor (p := pk.1) (k := pk.2) hc]
    split
    · exact .done
    · exact .next .none
  | none =>
    have ho : O.ctor f = Option.none := by rw [B.same.ctor]; exact hc
    rw [frame_fn ho, frame_fn hc, B.same.arity]
    split
    · exact .done
    · split
      · next hn =>
        cases hb : O.body f with
        | none =>
          rcases B.none f hb with e | e
          · rw [e, B.same.ext]
            exact (B.fair (Up N K) (Both N K) Up.parts (fun v w b => ⟨b.up, b.head⟩) f _ _ (cut_rel .none p)).on .none
          · -- (nothing comes of it in `O`, whatever it does in `N`)
            rw [e]; exact .none
        | some b =>
          obtain ⟨ps, b⟩ := b
          obtain ⟨qs, c, hq, le⟩ := B.body f ps b ho hb
          rw [hq]
          subst hn
          exact .next ((Up.run' fun x _ => bind_rel (fun i _ => cut_rel .none p i) fun _ => .none).trans (le bs there))
      · exact .next (Up.app' (.const' fun i hi => p i (by omega)) fun i hi => p _ (by omega))

/-- A function that's a value in one program is in the other. -/
theorem const_both {f n} {as bs : Nat → T} (p : ∀ i, i < n → Up N K (as i) (bs i)) (hm : frame N (.const f n bs) = .done)
    (there : Ready N (.const f n bs)) : Both N K (.const f n as) (.const f n bs) where
  up := .const' p
  value := gives_iff.mpr ⟨there, by rw [hm]⟩
  head := by
    cases hc : N.ctor f with
    | some pk =>
      rw [frame_ctor (p := pk.1) (k := pk.2) hc] at hm
      split at hm
      · next len => exact .ctor (p := pk.1) (k := pk.2) hc len fun i hi => p _ (by omega)
      · cases hm
    | none => exact .fn hc hc
  apply same _ := const_apply p same

theorem step_goes_on {P : Prog} (σ : Var → T) (c : Code) : step P σ c ≠ .done := by
  cases c with
  | jmp j as => cases as <;> exact fun h => nomatch h
  | _ => exact fun h => nomatch h

/-- What's checked of a copy: what the code of `f` with `E θ`, some of its calls being calls of copies, gives, `g` gives with `θ`. -/
structure Copied.Right (O N : Prog) (K : Copied → Prop) (d : Copied) : Prop where
  ctor : N.ctor d.f = Option.none
  arity : N.arity d.f = d.n
  code : ∃ ps b b' I keep, ∃ τ : (Nat → T) → Var → T, O.body d.f = some (ps, b) ∧ ps.length = d.n ∧ Stable I keep ∧ Swap N K I keep b b' ∧
    ∀ θ, (∀ j, j < d.m → Has N (θ j)) → (∀ i, i < d.n → Has N (d.E θ i)) → I (τ θ) ∧ (∀ x, x ∈ ps → b.uses x → τ θ x = bind nowhere ps (d.E θ) x) ∧
      Le N (.run (τ θ) b') (.const d.g d.m θ)

/-- **What a term gives in the old program, one whose parts are better gives in the new one.** -/
theorem Better.sim (B : Better O N) (C : ∀ d, K d → d.Right O N K) : ∀ {n a b v}, Up N K a b → ev O n a = some v → ∃ w, Gives N b w ∧ Both N K v w
  | 0, _, _, _, _, h => by cases h
  | n + 1, a, b, v, up, h => by
    obtain ⟨ready, h⟩ := ev_succ.mp h
    -- `m` has the head of `a`, and parts that are better
    have go : ∀ m, Le N m b → (∀ i, i < a.needs.1 → Up N K (a.needs.2 i) (m.needs.2 i)) → a.needs.1 = m.needs.1 →
        (Ready N m → Steps (Up N K) (Both N K) (frame O a) (frame N m)) → (frame O a = .done → frame N m = .done → Ready N m → Both N K a m) →
        ∃ w, Gives N b w ∧ Both N K v w := by
      intro m le needs count steps value
      have there : Ready N m := fun i hi => by
        obtain ⟨u, hu⟩ := ready i (count ▸ hi)
        obtain ⟨w, hw, _⟩ := B.sim C (needs i (count ▸ hi)) hu
        exact ⟨w, hw⟩
      have both : ∃ w, Gives N m w ∧ Both N K v w := by
        have st := steps there
        have val := value
        cases ha : frame O a with
        | done =>
          rw [ha] at h st
          subst h
          have hm : frame N m = .done := by
            generalize frame N m = f at st
            cases st; rfl
          exact ⟨m, gives_iff.mpr ⟨there, by rw [hm]⟩, value ha hm there⟩
        | next t =>
          rw [ha] at h st
          generalize hm : frame N m = f at st
          cases st with
          | next p =>
            obtain ⟨w, hw, k⟩ := B.sim C p h
            exact ⟨w, gives_iff.mpr ⟨there, by rw [hm]; exact hw⟩, k⟩
          | none => exact absurd ⟨n, h⟩ not_none
        | ask s j =>
          rw [ha] at h st
          obtain ⟨u, hu, h⟩ := h
          generalize hm : frame N m = f at st
          cases st with
          | ask p each =>
            obtain ⟨x, hx, bx⟩ := B.sim C p hu
            obtain ⟨w, hw, k⟩ := B.sim C (each _ _ bx) h
            exact ⟨w, gives_iff.mpr ⟨there, by rw [hm]; exact ⟨x, hx, hw⟩⟩, k⟩
      obtain ⟨w, hw, k⟩ := both
      exact k.trans (hw.ge.trans le)
    have none_ : ∀ {k : Nat → T}, ∀ i, Up N K ((fun _ => T.none) i) (k i) := fun _ => .none
    cases up with
    | lit le => exact go _ le (fun _ _ => .none) rfl (fun _ => .done) fun _ _ r => ⟨.refl _, gives_iff.mpr ⟨r, rfl⟩, .lit _, fun _ _ => by
      unfold Lcnf.apply; split
      · exact .refl _
      · exact .none⟩
    | erased le => exact go _ le (fun _ _ => .none) rfl (fun _ => .done) fun _ _ r => ⟨.refl _, gives_iff.mpr ⟨r, rfl⟩, .erased, fun _ _ => by
      unfold Lcnf.apply; split <;> exact .refl _⟩
    | none => exact absurd ⟨n + 1, ev_succ.mpr ⟨ready, h⟩⟩ not_none
    | proj p le =>
      exact go _ le (fun _ _ => .none) rfl (fun _ => .ask p fun v w b => by rw [B.same.field]; exact field_up b) fun e => nomatch e
    | const p le => exact go _ le p rfl (const_steps B p) fun _ => const_both p
    | app q p le => exact go _ le p rfl (fun r => .ask q fun v w b => by rw [B.same.apply]; exact b.apply p r) fun e => nomatch e
    | enter p le => exact go _ le (fun _ _ => .none) rfl (fun _ => .ask p fun v w b => into_up b) fun e => nomatch e
    | @clo σ τ ps c c' b sw p le =>
      refine go _ le (fun _ _ => .none) rfl (fun _ => .done) fun _ _ r =>
        ⟨.clo sw p (.refl _), gives_iff.mpr ⟨r, rfl⟩, ?_, fun same _ => clo_apply sw p same⟩
      cases ps with
      | nil => exact .jp (.run sw (fun x hx => p x (fun e => nomatch e) hx) (.refl _))
      | cons => exact .fn (fun e => nomatch e) (fun e => nomatch e)
    | run sw p le =>
      exact go _ le (fun _ _ => .none) rfl (fun _ => run_steps B sw p) fun e => absurd e (step_goes_on _ _)
    | @copy d as θ b hd p there le =>
      -- the arguments are there, so those of the copy are; and then the one's code gives what the copy gives
      have ready : ∀ i, i < d.n → ∃ u, ev O n (as i) = some u := ready
      have hasE : ∀ i, i < d.n → Has N (d.E θ i) := fun i hi => by
        obtain ⟨u, hu⟩ := ready i hi
        obtain ⟨w, hw, _⟩ := B.sim C (p i hi) hu
        exact ⟨w, hw⟩
      have has : ∀ j, j < d.m → Has N (θ j) := fun j hj => (there j hj).elim (fun ⟨i, hi, e⟩ => e ▸ hasE i hi) id
      obtain ⟨ps, c, c', I, keep, τ, body, len, st, sw, right⟩ := (C d hd).code
      obtain ⟨hI, env, le'⟩ := right θ has hasE
      rw [frame_fn (B.same.ctor ▸ (C d hd).ctor), B.same.arity, (C d hd).arity, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, body] at h
      have up : Up N K (.run (bind nowhere ps (cut d.n as)) c) (.run (τ θ) c') :=
        .run (.inr ⟨I, keep, st, hI, (fun _ h => nomatch h), sw⟩) (fun x hx => by
          by_cases hp : x ∈ ps
          · rw [env x hp hx]
            exact bind_rel (R := Up N K) (fun i hi => by unfold cut; rw [ite_eq_left (len ▸ hi)]; exact p i (len ▸ hi)) fun h => absurd hp h
          · rw [show bind nowhere ps (cut d.n as) x = .none from bind_out hp]; exact .none) (.refl _)
      obtain ⟨w, hw, k⟩ := B.sim C up h
      exact k.trans (hw.ge.trans (le'.trans le))

/-! ### What can be seen of a program -/

/-- A value as anybody can see it: a constructor with what can be seen of its fields, a number, a string. Of a function nothing is seen. -/
inductive Seen where
  | lit (l : Lit)
  | erased
  | ctor (c : Glob) (fields : List Seen)
  | fn

mutual
/-- What `t` gives is seen as this. -/
inductive Shows (P : Prog) : T → Seen → Prop where
  | lit {t l} (h : Gives P t (.lit l)) : Shows P t (.lit l)
  | erased {t} (h : Gives P t .erased) : Shows P t .erased
  | ctor {t c n as p k ds} (h : Gives P t (.const c n as)) (hc : P.ctor c = some (p, k)) (each : AllShow P k (fun i => as (p + i)) ds) :
      Shows P t (.ctor c ds)
  | fn {t v} (h : Gives P t v) (hv : isFun P v) : Shows P t .fn
inductive AllShow (P : Prog) : Nat → (Nat → T) → List Seen → Prop where
  | nil {as} : AllShow P 0 as []
  | cons {n as d ds} (h : Shows P (as 0) d) (rest : AllShow P n (fun i => as (i + 1)) ds) : AllShow P (n + 1) as (d :: ds)
end

theorem isFun_same (S : Same O N) {v} (h : isFun O v) : isFun N v := by
  cases v with
  | clo => exact h
  | const f n as => exact show N.ctor f = _ from S.ctor ▸ h
  | _ => exact h.elim

mutual
/-- **What's seen of a term in the old program is seen of it in the new one.** -/
theorem Better.shows (B : Better O N) (C : ∀ d, K d → d.Right O N K) : ∀ {t u d}, Up N K t u → Shows O t d → Shows N u d
  | _, _, _, up, .lit ⟨n, h⟩ => by
    obtain ⟨w, hw, k⟩ := B.sim C up h
    cases k.head with
    | lit => exact .lit hw
    | fn hv => exact hv.elim
  | _, _, _, up, .erased ⟨n, h⟩ => by
    obtain ⟨w, hw, k⟩ := B.sim C up h
    cases k.head with
    | erased => exact .erased hw
    | fn hv => exact hv.elim
  | _, _, _, up, .ctor ⟨n, h⟩ hc each => by
    obtain ⟨w, hw, k⟩ := B.sim C up h
    cases k.head with
    | ctor hc' _ p =>
      cases (B.same.ctor ▸ hc).symm.trans hc'
      exact .ctor hw hc' (B.allShow C p each)
    | fn hv => exact absurd ((B.same.ctor ▸ hc).symm.trans hv) (by simp)
  | _, _, _, up, .fn ⟨n, h⟩ hv => by
    obtain ⟨w, hw, k⟩ := B.sim C up h
    have hv := isFun_same B.same hv
    cases k.head with
    | lit => exact hv.elim
    | erased => exact hv.elim
    | ctor hc => exact absurd (hc.symm.trans hv) (by simp)
    | fn _ hw' => exact .fn hw hw'
    | jp => exact absurd rfl hv
theorem Better.allShow (B : Better O N) (C : ∀ d, K d → d.Right O N K) : ∀ {n as bs ds}, (∀ i, i < n → Up N K (as i) (bs i)) → AllShow O n as ds → AllShow N n bs ds
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, p, .cons h rest => .cons (B.shows C (p 0 (Nat.succ_pos _)) h) (B.allShow C (fun i hi => p (i + 1) (Nat.succ_lt_succ hi)) rest)
end

/-- **If each function's code is right by itself, the program is:** whatever is seen of a term in the old one is seen of it in the new one. -/
theorem refines (B : Better O N) {t d} : Shows O t d → Shows N t d := B.shows (K := fun _ => False) (fun _ h => h.elim) (.refl t)

#print axioms refines

end Lcnf
