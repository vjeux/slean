import Lcnf.Sim

/-!
# What the comparison of two codes may do

Each rule speaks of terms without variables, in the program `P` that a pass makes. `Le P a b`: whatever the old side `a` gives, the new side
`b` gives. The old side ends, that's given; so what it has worked out on its way is there (`Has`), and the new side may count on it.
-/

namespace Lcnf
variable {P : Prog}

/-! ### Parts of a term may be worked out -/

/-- A program is as good as itself. -/
theorem Better.refl (fair : Fair P) : Better P P where
  same := ⟨rfl, rfl, rfl, rfl, rfl⟩
  fair := fair
  none _ h := .inl h
  body _ ps b _ h := ⟨ps, b, h, fun _ _ => .refl _⟩

/-- A term does all that one does whose parts do less. -/
theorem Up.le' (fair : Fair P) {K : Copied → Prop} (C : ∀ d, K d → d.Right P P K) {a b} (h : Up P K a b) : Le P a b := by
  refine ⟨Up P K, fun a b h v hv => ?_, h⟩
  obtain ⟨n, hn⟩ := hv
  obtain ⟨w, hw, k⟩ := (Better.refl fair).sim C h hn
  refine ⟨w, hw, ?_⟩
  cases k.head with
  | lit => exact .lit _
  | erased => exact .erased
  | ctor hc len each => exact .ctor hc len each
  | fn hv hw' => exact .fn hv hw' fun n as => .app' k.up fun _ _ => .refl _
  | jp e => exact .jp e

/-- No copies. -/
abbrev Alone : Copied → Prop := fun _ => False
theorem Up.le (fair : Fair P) {a b} (h : Up P Alone a b) : Le P a b := h.le' fair fun _ h => h.elim

theorem Le.up {a b} (h : Le P a b) : Up P Alone a b := (Up.refl a).trans h

/-- **A copy of a function does what the function does,** if its code does what the function's code does where the calls that are the copy's are calls
of the copy. -/
theorem copy_le (fair : Fair P) {K : Copied → Prop} (C : ∀ d, K d → d.Right P P K) {d} (hd : K d) {θ : Nat → T} (h : ∀ j, j < d.m → Has P (θ j)) :
    Le P (.const d.f d.n (d.E θ)) (.const d.g d.m θ) :=
  (Up.copy hd (fun _ _ => .refl _) (fun j hj => .inr (h j hj)) (.refl _)).le' fair C

/-- Both do what the other does. -/
def Eqv (P : Prog) (a b : T) : Prop := Le P a b ∧ Le P b a

theorem Eqv.refl (a : T) : Eqv P a a := ⟨.refl _, .refl _⟩
theorem Eqv.symm {a b} (h : Eqv P a b) : Eqv P b a := ⟨h.2, h.1⟩
theorem Eqv.trans {a b c} (h : Eqv P a b) (k : Eqv P b c) : Eqv P a c := ⟨h.1.trans k.1, k.2.trans h.2⟩
theorem Eqv.has {a b} (h : Eqv P a b) : Has P a ↔ Has P b := ⟨h.1.has, h.2.has⟩
theorem Eqv.of_gives {a b} (h : ∀ v, Gives P a v ↔ Gives P b v) : Eqv P a b := ⟨.of_gives fun v => (h v).mp, .of_gives fun v => (h v).mpr⟩
theorem Gives.eqv {t v} (h : Gives P t v) : Eqv P t v := ⟨h.le, h.ge⟩

section parts
variable (fair : Fair P)
include fair

theorem Le.run {σ τ : Var → T} {c} (h : ∀ x, c.uses x → Le P (σ x) (τ x)) : Le P (.run σ c) (.run τ c) :=
  (Up.run' fun x hx => (h x hx).up).le fair
theorem Le.clo {σ τ : Var → T} {ps c} (h : ∀ x, x ∉ ps → c.uses x → Le P (σ x) (τ x)) : Le P (.clo σ ps c) (.clo τ ps c) :=
  (Up.clo' fun x hx hc => (h x hx hc).up).le fair
theorem Le.proj {i t u} (h : Le P t u) : Le P (.proj i t) (.proj i u) := (Up.proj' h.up).le fair
theorem Le.const {f n} {as bs : Nat → T} (h : ∀ i, i < n → Le P (as i) (bs i)) : Le P (.const f n as) (.const f n bs) :=
  (Up.const' fun i hi => (h i hi).up).le fair
theorem Le.app {t u n} {as bs : Nat → T} (q : Le P t u) (h : ∀ i, i < n → Le P (as i) (bs i)) : Le P (.app t n as) (.app u n bs) :=
  (Up.app' q.up fun i hi => (h i hi).up).le fair

theorem Le.set {σ : Var → T} {x t u c} (h : Le P t u) : Le P (.run (set σ x t) c) (.run (set σ x u) c) :=
  .run fair fun _ _ => set_rel h fun _ => .refl _

end parts

/-! ### Code, a step at a time -/

theorem gives_run {σ c v} : Gives P (.run σ c) v ↔ match step P σ c with
    | .done => v = .run σ c
    | .next u => Gives P u v
    | .ask s k => ∃ u, Gives P s u ∧ Gives P (k u) v :=
  gives_iff.trans ⟨And.right, fun h => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), h⟩⟩

theorem gives_let {σ x v k w} : Gives P (.run σ (.let_ x v k)) w ↔ ∃ u, Gives P (val σ v) u ∧ Gives P (.run (set σ x u) k) w := gives_run

/-- What code gives after a `let`, it gives with the term in the variable's place. -/
theorem let_eqv (fair : Fair P) {σ x v k} (h : Has P (val σ v)) : Eqv P (.run σ (.let_ x v k)) (.run (set σ x (val σ v)) k) := by
  obtain ⟨u, hu⟩ := h
  have one : Eqv P (.run σ (.let_ x v k)) (.run (set σ x u) k) := .of_gives fun w =>
    gives_let.trans ⟨fun ⟨u', hu', hw⟩ => hu'.one hu ▸ hw, fun hw => ⟨u, hu, hw⟩⟩
  exact one.trans ⟨.set fair hu.ge, .set fair hu.le⟩

/-- The value of a `let` is there if anything comes of the code. -/
theorem let_has {σ x v k} (h : Has P (.run σ (.let_ x v k))) : Has P (val σ v) :=
  have ⟨_, hw⟩ := h
  have ⟨u, hu, _⟩ := gives_let.mp hw
  ⟨u, hu⟩

theorem func_eqv {σ jp x ps b k} : Eqv P (.run σ (.func jp x ps b k)) (.run (set σ x (.clo σ ps b)) k) := .of_gives fun _ => gives_run
theorem jmp_eqv {σ j a as} : Eqv P (.run σ (.jmp j (a :: as))) (.app (σ j) (as.length + 1) (args σ (a :: as))) := .of_gives fun _ => gives_run
theorem enter_eqv {σ j} : Eqv P (.run σ (.jmp j [])) (.enter (σ j)) := .of_gives fun _ => gives_run
theorem ret_eqv {σ x} : Eqv P (.run σ (.ret x)) (σ x) := .of_gives fun _ => gives_run

/-- The term `s` has a value, which the constructor `c` made. -/
def Is (P : Prog) (s : T) (c : Glob) : Prop := ∃ v, Gives P s v ∧ con P v = some c

theorem Is.has {s c} (h : Is P s c) : Has P s := h.imp fun _ => And.left

theorem Is.one {s c d} (h : Is P s c) (k : Is P s d) : c = d := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨w, hw, k⟩ := k
  cases hv.one hw
  exact Option.some.inj (h.symm.trans k)

theorem con_alike {R v w} (h : Alike P R v w) : con P v = con P w := by
  cases h with
  | lit => rfl
  | erased => rfl
  | ctor => rfl
  | fn hv hw =>
    have none_ : ∀ {v}, isFun P v → con P v = Option.none := by
      intro v hv
      cases v with
      | clo => rfl
      | const f n as => unfold con; dsimp only; rw [show P.ctor f = Option.none from hv]; rfl
      | _ => exact hv.elim
    rw [none_ hv, none_ hw]
  | jp => rfl

theorem Le.is {s t c} (h : Le P s t) (k : Is P s c) : Is P t c := by
  obtain ⟨v, hv, k⟩ := k
  obtain ⟨w, hw, e⟩ := h.unfold hv
  exact ⟨w, hw, con_alike e ▸ k⟩

theorem gives_cases {σ type x alts w} : Gives P (.run σ (.cases type x alts)) w ↔ ∃ u, Gives P (σ x) u ∧ Gives P (choose P σ (σ x) alts u) w :=
  gives_run

theorem cases_eqv {σ type x alts c} (h : Is P (σ x) c) : Eqv P (.run σ (.cases type x alts)) (pick σ (σ x) c alts) := by
  obtain ⟨u, hu, hc⟩ := h
  have e : choose P σ (σ x) alts u = pick σ (σ x) c alts := by unfold choose; rw [hc]
  exact .of_gives fun w => gives_cases.trans ⟨fun ⟨u', hu', hw⟩ => e ▸ hu'.one hu ▸ hw, fun hw => ⟨u, hu, e ▸ hw⟩⟩

/-- What a `cases` is on was made by a constructor. -/
theorem cases_is {σ type x alts} (h : Has P (.run σ (.cases type x alts))) : ∃ c, Is P (σ x) c := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨u, hu, hw⟩ := gives_cases.mp hw
  unfold choose at hw
  split at hw
  · next c hc => exact ⟨c, u, hu, hc⟩
  · exact absurd hw not_none

/-- Code with a `cases` does what other code does, if it does so for each constructor. -/
theorem le_cases {σ type x alts g} (h : Has P g → ∃ c, Is P (σ x) c) (each : ∀ c, Is P (σ x) c → Le P g (pick σ (σ x) c alts)) :
    Le P g (.run σ (.cases type x alts)) := by
  refine .fold fun v hv => ?_
  obtain ⟨c, hc⟩ := h ⟨v, hv⟩
  exact ((each c hc).trans (cases_eqv hc).2).unfold hv

/-- And so does code with a `cases` on the old side. -/
theorem cases_le {σ type x alts t} (each : ∀ c, Is P (σ x) c → Le P (pick σ (σ x) c alts) t) : Le P (.run σ (.cases type x alts)) t := by
  refine .fold fun v hv => ?_
  obtain ⟨c, hc⟩ := cases_is ⟨v, hv⟩
  exact ((cases_eqv hc).1.trans (each c hc)).unfold hv

/-! ### Calls -/

theorem gives_const {f n as v} (h : P.ctor f = Option.none) {ps b} (k : P.body f = some (ps, b)) (len : n = P.arity f) :
    Gives P (.const f n as) v ↔ (∀ i, i < n → Has P (as i)) ∧ Gives P (.run (bind nowhere ps (cut n as)) b) v := by
  refine gives_iff.trans ?_
  rw [frame_fn h, ite_eq_right (len ▸ Nat.lt_irrefl _), ite_eq_left len, k]
  exact Iff.rfl

/-- A call is the function's code. -/
theorem call_eqv {f n as} (h : P.ctor f = Option.none) {ps b} (k : P.body f = some (ps, b)) (len : n = P.arity f)
    (there : ∀ i, i < n → Has P (as i)) : Eqv P (.const f n as) (.run (bind nowhere ps (cut n as)) b) :=
  .of_gives fun _ => (gives_const h k len).trans ⟨And.right, fun h => ⟨there, h⟩⟩

theorem call_has {f n as} (h : Has P (.const f n as)) : ∀ i, i < n → Has P (as i) :=
  have ⟨_, hv⟩ := h
  (gives_iff.mp hv).1

theorem app_has {t n as} (h : Has P (.app t n as)) : Has P t ∧ ∀ i, i < n → Has P (as i) := by
  obtain ⟨_, hv⟩ := h
  obtain ⟨r, u, hu, _⟩ := app_gives.mp hv
  exact ⟨⟨u, hu⟩, r⟩

theorem app_eqv {t v n as} (hv : Gives P t v) (there : ∀ i, i < n → Has P (as i)) : Eqv P (.app t n as) (apply P v n as) :=
  ⟨app_le hv, .of_gives fun _ hw => app_gives.mpr ⟨there, v, hv, hw⟩⟩

theorem clo_self {σ ps b} : Gives P (.clo σ ps b) (.clo σ ps b) := gives_iff.mpr ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩

/-- A local function given all its arguments is its code. -/
theorem beta {σ ps b n as} (pos : ps ≠ []) (len : n = ps.length) (there : ∀ i, i < n → Has P (as i)) :
    Eqv P (.app (.clo σ ps b) n as) (.run (bind σ ps as) b) := by
  have e : apply P (.clo σ ps b) n as = .run (bind σ ps as) b := by
    rw [apply_clo (fun e => pos (List.length_eq_zero_iff.mp (len ▸ e))) pos, ite_eq_right (len ▸ Nat.lt_irrefl _), ite_eq_left len]
  exact e ▸ app_eqv clo_self there

/-- A join point without parameters is its code. -/
theorem into_eqv {σ b} : Eqv P (.enter (.clo σ [] b)) (.run σ b) := .of_gives fun _ => gives_iff.trans
  ⟨fun ⟨_, u, hu, hw⟩ => by cases hu.one clo_self; exact hw, fun h => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), _, clo_self, h⟩⟩

/-! ### Fields -/

theorem gives_proj {i t v} : Gives P (.proj i t) v ↔ ∃ u, Gives P t u ∧ Gives P (field P i u) v :=
  gives_iff.trans ⟨And.right, fun h => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), h⟩⟩

theorem proj_eqv {i t v} (h : Gives P t v) : Eqv P (.proj i t) (field P i v) :=
  .of_gives fun _ => gives_proj.trans ⟨fun ⟨_, hu, hw⟩ => h.one hu ▸ hw, fun hw => ⟨v, h, hw⟩⟩

theorem ctor_field {c n as p k i} (hc : P.ctor c = some (p, k)) (hi : i < k) : field P i (.const c n as) = as (p + i) := by
  unfold field; dsimp only; rw [hc]; exact ite_eq_left hi

theorem ctor_len {c n as p k} (hc : P.ctor c = some (p, k)) (h : frame P (.const c n as) = .done) : n = p + k := by
  rw [frame_ctor hc] at h
  by_cases e : n = p + k
  · exact e
  · rw [ite_eq_right e] at h; cases h

/-- A constructor's value has as many arguments as the constructor takes, each of them there. -/
theorem ctor_value {t c n as p k} (hc : P.ctor c = some (p, k)) (h : Gives P t (.const c n as)) :
    n = p + k ∧ (∀ i, i < n → Has P (as i)) := ⟨ctor_len hc h.done, (gives_iff.mp h.self).1⟩

/-- The other way round: that's a value. -/
theorem ctor_self {c n as p k} (hc : P.ctor c = some (p, k)) (len : n = p + k) (there : ∀ i, i < n → Has P (as i)) :
    Gives P (.const c n as) (.const c n as) :=
  gives_iff.mpr ⟨there, by rw [frame_ctor hc, ite_eq_left len]⟩

/-- The field of a constructor. -/
theorem proj_ctor {c n as p k i} (hc : P.ctor c = some (p, k)) (len : n = p + k) (there : ∀ i, i < n → Has P (as i)) (hi : i < k) :
    Eqv P (.proj i (.const c n as)) (as (p + i)) := by
  have h := proj_eqv (i := i) (ctor_self hc len there)
  rwa [ctor_field hc hi] at h

/-- Two constructors are alike if their fields are. -/
theorem ctor_le {c n p k} {as bs : Nat → T} (hc : P.ctor c = some (p, k)) (there : ∀ i, i < n → Has P (bs i))
    (each : ∀ i, i < k → Le P (as (p + i)) (bs (p + i))) : Le P (.const c n as) (.const c n bs) := by
  refine .fold fun v hv => ?_
  have ⟨_, hf⟩ := gives_iff.mp hv
  rw [frame_ctor hc] at hf
  by_cases len : n = p + k
  · rw [ite_eq_left len] at hf
    subst hf
    exact ⟨_, ctor_self hc len there, .ctor hc len each⟩
  · rw [ite_eq_right len] at hf
    exact absurd hf not_none

/-- Numbers aren't made by constructors. -/
structure Nats (P : Prog) : Prop where
  zero : P.ctor P.zero = Option.none
  succ : P.ctor P.succ = Option.none

theorem Is.value {s c p k} (nats : Nats P) (hc : P.ctor c = some (p, k)) (h : Is P s c) :
    ∃ as, Gives P s (.const c (p + k) as) ∧ ∀ i, i < p + k → Has P (as i) := by
  obtain ⟨v, hv, h⟩ := h
  have ⟨n, as, e⟩ : ∃ n as, v = .const c n as := by
    cases v with
    | const d n as =>
      cases hd : P.ctor d with
      | none => unfold con at h; dsimp only at h; rw [hd] at h; cases h
      | some x => unfold con at h; dsimp only at h; rw [hd] at h; cases h; exact ⟨n, as, rfl⟩
    | lit l => cases l with
      | nat m => cases m with
        | zero => cases h; exact absurd (hc.symm.trans nats.zero) (by simp)
        | succ => cases h; exact absurd (hc.symm.trans nats.succ) (by simp)
      | _ => cases h
    | _ => cases h
  subst e
  have ⟨len, r⟩ := ctor_value hc hv
  subst len
  exact ⟨as, hv, r⟩

theorem Is.proj_has {s c p k i} (nats : Nats P) (hc : P.ctor c = some (p, k)) (h : Is P s c) (hi : i < k) : Has P (.proj i s) := by
  obtain ⟨as, hv, r⟩ := h.value nats hc
  have e := proj_eqv (i := i) hv
  rw [ctor_field hc hi] at e
  exact e.has.mpr (r _ (Nat.add_lt_add_left hi p))

/-- What the constructor `c` made is that constructor with its fields. -/
theorem ctor_eta {s c p k} (nats : Nats P) (hc : P.ctor c = some (p, k)) (h : Is P s c) {ps : Nat → T} (hp : ∀ i, i < p → Has P (ps i)) :
    Eqv P s (.const c (p + k) (more p ps fun i => .proj i s)) := by
  obtain ⟨as, hv, r⟩ := h.value nats hc
  have field_ : ∀ i, i < k → Eqv P (as (p + i)) (more p ps (fun i => .proj i s) (p + i)) := fun i hi => by
    have e := proj_eqv (i := i) hv
    rw [ctor_field hc hi] at e
    unfold more
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right p i)), Nat.add_sub_cancel_left]
    exact e.symm
  have there : ∀ i, i < p + k → Has P (more p ps (fun i => .proj i s) i) := fun i hi => by
    unfold more
    split
    · next hp' => exact hp i hp'
    · next hp' => exact h.proj_has nats hc (by omega)
  exact hv.eqv.trans ⟨ctor_le hc there fun i hi => (field_ i hi).1, ctor_le hc r fun i hi => (field_ i hi).2⟩

theorem Is.zero {s} (nats : Nats P) (h : Is P s P.zero) (diff : P.zero ≠ P.succ) : Eqv P s (.lit (.nat 0)) := by
  obtain ⟨v, hv, h⟩ := h
  suffices v = .lit (.nat 0) from this ▸ hv.eqv
  cases v with
  | const d n as =>
    unfold con at h; dsimp only at h
    cases hd : P.ctor d with
    | none => rw [hd] at h; cases h
    | some x => rw [hd] at h; cases h; exact absurd (hd.symm.trans nats.zero) (by simp)
  | lit l => cases l with
    | nat m => cases m with
      | zero => rfl
      | succ => exact absurd (Option.some.inj h).symm diff
    | _ => cases h
  | _ => cases h

/-! ### Two applications, one after the other -/

theorem more_more {k n : Nat} {as bs cs : Nat → T} : more (k + n) (more k as bs) cs = more k as (more n bs cs) := by
  funext i
  unfold more
  by_cases h : i < k
  · rw [ite_eq_left (Nat.lt_of_lt_of_le h (Nat.le_add_right k n)), ite_eq_left h, ite_eq_left h]
  · by_cases h' : i < k + n
    · rw [ite_eq_left h', ite_eq_right h, ite_eq_right h, ite_eq_left (by omega)]
    · rw [ite_eq_right h', ite_eq_right h, ite_eq_right (by omega)]
      congr 1; omega

theorem more_at {m i : Nat} {as bs : Nat → T} : more m as bs (m + i) = bs i := by
  unfold more; rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right m i)), Nat.add_sub_cancel_left]

theorem more_lt {m i : Nat} {as bs : Nat → T} (h : i < m) : more m as bs i = as i := by unfold more; exact ite_eq_left h

/-- Only the first arguments are bound. -/
theorem bind_eq : ∀ {xs : List Var} {σ : Var → T} {as bs : Nat → T}, (∀ i, i < xs.length → as i = bs i) → bind σ xs as = bind σ xs bs
  | [], _, _, _, _ => rfl
  | x :: xs, σ, as, bs, h => by
    unfold bind
    rw [h 0 (Nat.succ_pos _)]
    exact bind_eq fun i hi => h (i + 1) (Nat.succ_lt_succ hi)

theorem bind_bind : ∀ {n : Nat} {xs : List Var} {σ : Var → T} {as bs : Nat → T}, n ≤ xs.length →
    bind (bind σ (xs.take n) as) (xs.drop n) bs = bind σ xs (more n as bs)
  | 0, xs, σ, as, bs, _ => by
    rw [List.take_zero, List.drop_zero]
    show bind σ xs bs = _
    congr 1
  | n + 1, [], _, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, x :: xs, σ, as, bs, h => by
    rw [List.take_succ_cons, List.drop_succ_cons]
    show bind (bind (set σ x (as 0)) (xs.take n) fun i => as (i + 1)) (xs.drop n) bs =
      bind (set σ x (more (n + 1) as bs 0)) xs fun i => more (n + 1) as bs (i + 1)
    rw [bind_bind (Nat.le_of_succ_le_succ h), more_lt (Nat.succ_pos n)]
    congr 1
    funext i
    unfold more
    by_cases hi : i < n
    · rw [ite_eq_left hi, ite_eq_left (Nat.succ_lt_succ hi)]
    · rw [ite_eq_right hi, ite_eq_right (by omega)]; congr 1; omega

theorem more_shift {a l : Nat} {xs bs : Nat → T} (h : l ≤ a) : (fun i => more a xs bs (l + i)) = more (a - l) (fun i => xs (l + i)) bs := by
  funext i
  unfold more
  by_cases hi : l + i < a
  · rw [ite_eq_left hi, ite_eq_left (by omega)]
  · rw [ite_eq_right hi, ite_eq_right (by omega)]; congr 1; omega

theorem cut_more {n : Nat} {as bs : Nat → T} : cut n (more n as bs) = cut n as := by
  funext i
  unfold cut
  split
  · next h => exact more_lt h
  · rfl

theorem on_done {f : Frame} : f.on ≠ .done := by cases f <;> exact fun h => nomatch h

/-- What a function without enough arguments gives: itself. -/
theorem few {f n as} (h : P.ctor f = Option.none) (l : n < P.arity f) (there : ∀ i, i < n → Has P (as i)) :
    Gives P (.const f n as) (.const f n as) := gives_iff.mpr ⟨there, by rw [frame_fn h, ite_eq_left l]⟩

/-- A call sees its arguments, and nothing after them. -/
theorem gives_exact {f} {as bs : Nat → T} {v} (h : P.ctor f = Option.none) (e : ∀ i, i < P.arity f → as i = bs i) :
    Gives P (.const f (P.arity f) as) v ↔ Gives P (.const f (P.arity f) bs) v := by
  have c : cut (P.arity f) as = cut (P.arity f) bs := by
    funext i; unfold cut; split
    · next hi => exact e i hi
    · rfl
  have r : Ready P (.const f (P.arity f) as) ↔ Ready P (.const f (P.arity f) bs) :=
    ⟨fun r i hi => show Has P (bs i) from e i hi ▸ r i hi, fun r i hi => show Has P (as i) from (e i hi).symm ▸ r i hi⟩
  have e : frame P (.const f (P.arity f) as) = frame P (.const f (P.arity f) bs) := by
    rw [frame_fn h, frame_fn h, c]
    rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, ite_eq_left rfl]
  have d : frame P (.const f (P.arity f) bs) ≠ .done := by
    rw [frame_fn h, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
    split
    · exact fun e => nomatch e
    · exact on_done
  rw [gives_iff, gives_iff, r, e]
  refine and_congr Iff.rfl ?_
  split
  · next e => exact absurd e d
  · exact Iff.rfl
  · exact Iff.rfl

theorem many {f n as} (h : P.ctor f = Option.none) (l : P.arity f < n) :
    frame P (.const f n as) = .next (.app (.const f (P.arity f) as) (n - P.arity f) fun i => as (P.arity f + i)) := by
  rw [frame_fn h, ite_eq_right (Nat.lt_asymm l), ite_eq_right (Nat.ne_of_gt l)]

theorem apply_zero {v as} : apply P v 0 as = v := by unfold apply; exact ite_eq_left rfl

theorem apply_erased {n as} : apply P .erased n as = .erased := by unfold apply; split <;> rfl

theorem apply_fn {f n k as cs} (h : P.ctor f = Option.none) (pos : n ≠ 0) : apply P (.const f k cs) n as = .const f (k + n) (more k cs as) := by
  unfold apply; rw [ite_eq_right pos]; dsimp only; rw [h]

theorem more_has {n m : Nat} {as bs : Nat → T} (h : ∀ i, i < n → Has P (as i)) (k : ∀ i, i < m → Has P (bs i)) :
    ∀ i, i < n + m → Has P (more n as bs i) := fun i hi => by
  unfold more; split
  · next e => exact h i e
  · exact k _ (by omega)

theorem ev_app {k t n as v} (h : ev P (k + 1) (.app t n as) = some v) : (∀ i, i < n → Has P (as i)) ∧
    ∃ u, ev P k t = some u ∧ ev P k (apply P u n as) = some v :=
  have ⟨r, h⟩ := ev_succ.mp h
  ⟨fun i hi => (r i hi).imp fun _ h => ⟨k, h⟩, h⟩

/-- What a local function gives with more arguments than it takes. -/
theorem apply_clo_many {σ ps b n as} (pos : ps ≠ []) (h : ps.length < n) : apply P (.clo σ ps b) n as =
    .app (.run (bind σ ps as) b) (n - ps.length) fun i => as (ps.length + i) := by
  rw [apply_clo (by omega) pos, ite_eq_right (Nat.lt_asymm h), ite_eq_right (Nat.ne_of_gt h)]

theorem apply_clo_all {σ ps b as} (pos : ps ≠ []) : apply P (.clo σ ps b) ps.length as = .run (bind σ ps as) b := by
  rw [apply_clo (fun e => pos (List.length_eq_zero_iff.mp e)) pos, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]

theorem apply_clo_few {σ ps b n as} (h : n < ps.length) : apply P (.clo σ ps b) n as = .clo (bind σ (ps.take n) as) (ps.drop n) b := by
  by_cases z : n = 0
  · subst z; rw [apply_zero]; rfl
  · rw [apply_clo z (fun e => by subst e; exact absurd h (Nat.not_lt_zero _)), ite_eq_left h]

/-- A local function that has got some of its arguments, given others. -/
theorem apply_twice {σ ps b n m as bs} (h : n < ps.length) :
    apply P (.clo (bind σ (ps.take n) as) (ps.drop n) b) m bs = apply P (.clo σ ps b) (n + m) (more n as bs) := by
  have len : (ps.drop n).length = ps.length - n := List.length_drop ..
  have pos : ps ≠ [] := fun e => by subst e; exact absurd h (Nat.not_lt_zero _)
  have pos' : ps.drop n ≠ [] := fun e => by rw [e] at len; exact absurd len.symm (Nat.sub_ne_zero_of_lt h)
  rcases Nat.lt_trichotomy (n + m) ps.length with l | l | l
  · rw [apply_clo_few l, apply_clo_few (by omega)]
    congr 1
    · have := bind_bind (n := n) (xs := ps.take (n + m)) (σ := σ) (as := as) (bs := bs) (by rw [List.length_take]; omega)
      rw [← this, List.take_take, Nat.min_eq_left (Nat.le_add_right n m), List.drop_take, Nat.add_sub_cancel_left]
    · rw [List.drop_drop]
  · have e : m = (ps.drop n).length := by omega
    have e' : n + m = ps.length := l
    subst e
    rw [apply_clo_all pos', e', apply_clo_all pos, bind_bind (Nat.le_of_lt h)]
  · rw [apply_clo_many pos l, apply_clo_many pos' (by omega), bind_bind (Nat.le_of_lt h)]
    congr 1
    · omega
    · funext i
      rw [len]
      unfold more
      rw [ite_eq_right (by omega)]
      congr 1; omega

mutual
/-- What an application gives, given more, one of all the arguments gives. -/
theorem app_more : ∀ {k t n as u m bs w}, ev P k (.app t n as) = some u → 0 < m → (∀ i, i < m → Has P (bs i)) →
    Gives P (apply P u m bs) w → Gives P (.app t (n + m) (more n as bs)) w
  | 0, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | k + 1, t, n, as, u, m, bs, w, h, pos, there, hw => by
    obtain ⟨r, v, hv, hu⟩ := ev_app h
    refine app_gives.mpr ⟨more_has r there, v, ⟨k, hv⟩, ?_⟩
    by_cases zero : n = 0
    · subst zero
      rw [apply_zero] at hu
      cases Gives.one ⟨k, hu⟩ (Gives.self ⟨k, hv⟩)
      have e : more 0 as bs = bs := by funext i; exact ite_eq_right (Nat.not_lt_zero i)
      rwa [Nat.zero_add, e]
    rcases value_kind (ev_done hv).1 with ⟨l, rfl⟩ | rfl | ⟨c, _, _, _, _, rfl, hc, _⟩ | ⟨σ, b, rfl⟩ | hf
    · unfold apply at hu; rw [ite_eq_right zero] at hu
      exact absurd ⟨k, hu⟩ not_none
    · unfold apply at hu; rw [ite_eq_right zero] at hu
      cases Gives.one ⟨k, hu⟩ (gives_iff.mpr ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩ : Gives P .erased .erased)
      rw [apply_erased] at hw ⊢
      exact hw
    · unfold apply at hu; rw [ite_eq_right zero] at hu; dsimp only at hu; rw [hc] at hu
      exact absurd ⟨k, hu⟩ not_none
    · unfold apply at hu; rw [ite_eq_right zero] at hu
      exact absurd ⟨k, hu⟩ not_none
    · cases v with
      | clo σ ps b =>
        have fn : ps ≠ [] := hf
        rcases Nat.lt_trichotomy n ps.length with l | l | l
        · rw [apply_clo_few l] at hu
          cases Gives.one ⟨k, hu⟩ clo_self
          rwa [apply_twice l] at hw
        · subst l
          rw [apply_clo_all fn] at hu
          rw [apply_clo_many fn (by omega)]
          refine app_gives.mpr ⟨fun i hi => more_at ▸ there i (by omega), u, ?_, ?_⟩
          · rw [bind_eq (bs := as) fun i hi => more_lt hi]; exact ⟨k, hu⟩
          · rw [Nat.add_sub_cancel_left]; simp only [more_at]; exact hw
        · rw [apply_clo_many fn l] at hu
          have := app_more hu pos there hw
          rw [apply_clo_many fn (by omega), bind_eq (bs := as) fun i hi => more_lt (Nat.lt_trans hi l), more_shift (Nat.le_of_lt l)]
          rwa [show n + m - ps.length = n - ps.length + m by omega]
      | const f a cs =>
        rw [apply_fn hf zero] at hu
        rw [apply_fn hf (by omega)]
        rw [← more_more, ← Nat.add_assoc]
        exact const_more hf hu pos there hw
      | _ => exact hf.elim
theorem const_more : ∀ {k f a xs u m bs w}, P.ctor f = Option.none → ev P k (.const f a xs) = some u → 0 < m → (∀ i, i < m → Has P (bs i)) →
    Gives P (apply P u m bs) w → Gives P (.const f (a + m) (more a xs bs)) w
  | 0, _, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | k + 1, f, a, xs, u, m, bs, w, hf, h, pos, there, hw => by
    have ⟨r, h⟩ := ev_succ.mp h
    have r : ∀ i, i < a → Has P (xs i) := fun i hi => (r i hi).imp fun _ h => ⟨k, h⟩
    rcases Nat.lt_trichotomy a (P.arity f) with l | l | l
    · rw [frame_fn hf, ite_eq_left l] at h
      subst h
      rwa [apply_fn hf (by omega)] at hw
    · subst l
      refine gives_iff.mpr ⟨more_has r there, ?_⟩
      rw [many hf (by omega)]
      refine app_gives.mpr ⟨fun i hi => more_at ▸ there i (by omega), u, (gives_exact hf fun i hi => more_lt hi).mpr ⟨k + 1, by assumption⟩, ?_⟩
      rw [Nat.add_sub_cancel_left]; simp only [more_at]; exact hw
    · rw [many hf l] at h
      have := app_more h pos there hw
      refine gives_iff.mpr ⟨more_has r there, ?_⟩
      rw [many hf (by omega), more_shift (Nat.le_of_lt l), show a + m - P.arity f = a - P.arity f + m by omega]
      obtain ⟨r', v, hv, hw⟩ := app_gives.mp this
      exact app_gives.mpr ⟨r', v, (gives_exact hf fun i hi => more_lt (Nat.lt_trans hi l)).mpr hv, hw⟩
end

mutual
/-- And what one of all the arguments gives, it gives after the first ones have given something. -/
theorem app_split : ∀ {k t n as m bs w}, ev P k (.app t (n + m) (more n as bs)) = some w → 0 < m →
    ∃ u, Gives P (.app t n as) u ∧ Gives P (apply P u m bs) w
  | 0, _, _, _, _, _, _, h, _ => by cases h
  | k + 1, t, n, as, m, bs, w, h, pos => by
    obtain ⟨r, v, hv, hw⟩ := ev_app h
    have r1 : ∀ i, i < n → Has P (as i) := fun i hi => more_lt (as := as) (bs := bs) hi ▸ r i (by omega)
    have go : ∀ {u}, Gives P (apply P v n as) u → Gives P (.app t n as) u := fun hu => app_gives.mpr ⟨r1, v, ⟨k, hv⟩, hu⟩
    by_cases zero : n = 0
    · subst zero
      have e : more 0 as bs = bs := by funext i; exact ite_eq_right (Nat.not_lt_zero i)
      rw [Nat.zero_add, e] at hw
      exact ⟨v, go (apply_zero ▸ Gives.self ⟨k, hv⟩), ⟨k, hw⟩⟩
    rcases value_kind (ev_done hv).1 with ⟨l, rfl⟩ | rfl | ⟨c, _, _, _, _, rfl, hc, _⟩ | ⟨σ, b, rfl⟩ | hf
    · unfold apply at hw; rw [ite_eq_right (by omega)] at hw
      exact absurd ⟨k, hw⟩ not_none
    · rw [apply_erased] at hw
      refine ⟨.erased, go ?_, ?_⟩ <;> rw [apply_erased]
      · exact gives_iff.mpr ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
      · exact ⟨k, hw⟩
    · unfold apply at hw; rw [ite_eq_right (by omega)] at hw; dsimp only at hw; rw [hc] at hw
      exact absurd ⟨k, hw⟩ not_none
    · unfold apply at hw; rw [ite_eq_right (by omega)] at hw
      exact absurd ⟨k, hw⟩ not_none
    · cases v with
      | clo σ ps b =>
        have fn : ps ≠ [] := hf
        rcases Nat.lt_trichotomy n ps.length with l | l | l
        · refine ⟨_, go (apply_clo_few l ▸ clo_self), ?_⟩
          rw [apply_clo_few l, apply_twice l]
          exact ⟨k, hw⟩
        · subst l
          rw [apply_clo_many fn (by omega)] at hw
          obtain ⟨_, u, hu, hw⟩ := app_gives.mp ⟨k, hw⟩
          rw [bind_eq (bs := as) fun i hi => more_lt hi] at hu
          rw [Nat.add_sub_cancel_left] at hw; simp only [more_at] at hw
          exact ⟨u, go (apply_clo_all fn ▸ hu), hw⟩
        · rw [apply_clo_many fn (by omega), bind_eq (bs := as) fun i hi => more_lt (Nat.lt_trans hi l), more_shift (Nat.le_of_lt l),
            show n + m - ps.length = n - ps.length + m by omega] at hw
          obtain ⟨u, hu, hw⟩ := app_split hw pos
          exact ⟨u, go (apply_clo_many fn l ▸ hu), hw⟩
      | const f a cs =>
        rw [apply_fn hf (by omega), ← more_more, ← Nat.add_assoc] at hw
        have r2 := (gives_iff.mp ⟨k, hv⟩).1
        obtain ⟨u, hu, hw⟩ := const_split hf hw pos
        exact ⟨u, go (apply_fn hf zero ▸ hu), hw⟩
      | _ => exact hf.elim
theorem const_split : ∀ {k f a xs m bs w}, P.ctor f = Option.none → ev P k (.const f (a + m) (more a xs bs)) = some w → 0 < m →
    ∃ u, Gives P (.const f a xs) u ∧ Gives P (apply P u m bs) w
  | 0, _, _, _, _, _, _, _, h, _ => by cases h
  | k + 1, f, a, xs, m, bs, w, hf, h, pos => by
    have ⟨r, h'⟩ := ev_succ.mp h
    have r : ∀ i, i < a → Has P (xs i) := fun i hi => more_lt (as := xs) (bs := bs) hi ▸ (r i (by show i < a + m; omega)).imp fun _ h => ⟨k, h⟩
    rcases Nat.lt_trichotomy a (P.arity f) with l | l | l
    · exact ⟨_, few hf l r, (apply_fn hf (Nat.ne_of_gt pos)).symm ▸ ⟨k + 1, h⟩⟩
    · subst l
      rw [many hf (by omega)] at h'
      obtain ⟨_, u, hu, hw⟩ := app_gives.mp ⟨k, h'⟩
      rw [Nat.add_sub_cancel_left] at hw; simp only [more_at] at hw
      exact ⟨u, (gives_exact hf fun i hi => more_lt hi).mp hu, hw⟩
    · rw [many hf (by omega), more_shift (Nat.le_of_lt l), show a + m - P.arity f = a - P.arity f + m by omega] at h'
      obtain ⟨u, hu, hw⟩ := app_split h' pos
      obtain ⟨r', v, hv, hu⟩ := app_gives.mp hu
      refine ⟨u, gives_iff.mpr ⟨r, ?_⟩, hw⟩
      rw [many hf l]
      exact app_gives.mpr ⟨r', v, (gives_exact hf fun i hi => more_lt (Nat.lt_trans hi l)).mp hv, hu⟩
end

/-- **An application after another is one of all the arguments.** -/
theorem app_app {t n m as bs} (pos : 0 < m) : Eqv P (.app (.app t n as) m bs) (.app t (n + m) (more n as bs)) := .of_gives fun w => by
  constructor
  · intro h
    obtain ⟨r, u, ⟨k, hu⟩, hw⟩ := app_gives.mp h
    exact app_more hu pos r hw
  · rintro ⟨k, h⟩
    obtain ⟨u, hu, hw⟩ := app_split h pos
    have ⟨r, _⟩ := app_gives.mp ⟨k, h⟩
    exact app_gives.mpr ⟨fun i hi => more_at (as := as) (bs := bs) ▸ r (n + i) (by omega), u, hu, hw⟩

/-- A call given more arguments is a call with all of them. -/
theorem const_app {f n m as bs} (h : P.ctor f = Option.none) (pos : 0 < m) :
    Eqv P (.app (.const f n as) m bs) (.const f (n + m) (more n as bs)) := .of_gives fun w => by
  constructor
  · intro h'
    obtain ⟨r, u, ⟨k, hu⟩, hw⟩ := app_gives.mp h'
    exact const_more h hu pos r hw
  · rintro ⟨k, h'⟩
    obtain ⟨u, hu, hw⟩ := const_split h h' pos
    have r := (gives_iff.mp ⟨k, h'⟩).1
    exact app_gives.mpr ⟨fun i hi => more_at (as := as) (bs := bs) ▸ r (n + i) (by show n + i < n + m; omega), u, hu, hw⟩

/-! ### Functions that do the same -/

/-- What two functions have in common of which the one does all that the other does with `r` arguments, and which are functions still
with fewer. -/
structure Ext (P : Prog) (r : Nat) (a b : T) : Prop where
  old : ∀ v, Gives P a v → isFun P v
  mid : ∀ n as u, 0 < n → n < r → (∀ i, i < n → Has P (as i)) → Gives P (.app a n as) u → isFun P u
  new : ∃ w, Gives P b w ∧ isFun P w
  few : ∀ n as, 0 < n → n < r → (∀ i, i < n → Has P (as i)) → ∃ u, Gives P (.app b n as) u ∧ isFun P u
  all : ∀ as, (∀ i, i < r → Has P (as i)) → Le P (.app a r as) (.app b r as)

/-- An application sees only the function's value. -/
theorem app_value {t v n as w} (h : Gives P t v) : Gives P (.app v n as) w ↔ Gives P (.app t n as) w := by
  rw [app_gives, app_gives]
  refine and_congr Iff.rfl ⟨fun ⟨u, hu, hw⟩ => ⟨v, h, h.self.one hu ▸ hw⟩, fun ⟨u, hu, hw⟩ => ⟨v, h.self, h.one hu ▸ hw⟩⟩

theorem app_none {t as} {w} : Gives P (.app t 0 as) w ↔ Gives P t w := by
  rw [app_gives]
  constructor
  · rintro ⟨_, u, hu, hw⟩
    rw [apply_zero] at hw
    exact hu.self.one hw ▸ hu
  · exact fun h => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), w, h, by rw [apply_zero]; exact h.self⟩

theorem app_app_gives {t n m as bs w} (pos : 0 < m) : Gives P (.app (.app t n as) m bs) w ↔ Gives P (.app t (n + m) (more n as bs)) w := by
  constructor
  · intro h
    obtain ⟨r, u, ⟨k, hu⟩, hw⟩ := app_gives.mp h
    exact app_more hu pos r hw
  · rintro ⟨k, h⟩
    obtain ⟨u, hu, hw⟩ := app_split h pos
    have ⟨r, _⟩ := app_gives.mp ⟨k, h⟩
    exact app_gives.mpr ⟨fun i hi => more_at (as := as) (bs := bs) ▸ r (n + i) (by omega), u, hu, hw⟩

theorem more_self {r : Nat} {as : Nat → T} : more r as (fun i => as (r + i)) = as := by
  funext i
  unfold more
  split
  · rfl
  · next h => exact congrArg as (Nat.add_sub_cancel' (Nat.le_of_not_lt h))

/-- **Two functions of which one does all that the other does with `r` arguments:** nobody sees a difference with fewer or with more. -/
theorem Ext.le (fair : Fair P) {r a b} (pos : 0 < r) (h : Ext P r a b) : Le P a b := by
  refine ⟨fun a b => Le P a b ∨ ∃ r, 0 < r ∧ Ext P r a b, ?_, .inr ⟨r, pos, h⟩⟩
  rintro a b (h | ⟨r, pos, h⟩) v hv
  · exact (h.unfold hv).imp fun w hw => ⟨hw.1, hw.2.mono fun _ _ => .inl⟩
  · obtain ⟨w, hw, fw⟩ := h.new
    refine ⟨w, hw, .fn (h.old v hv) fw fun n as => ?_⟩
    -- with arguments that aren't there nothing comes of it
    by_cases there : ∀ i, i < n → Has P (as i)
    · rcases Nat.eq_zero_or_pos n with z | pn
      · subst z
        have v0 {n bs u} : Gives P (.app (.app v 0 as) n bs) u ↔ Gives P (.app a n bs) u :=
          (app_value (app_none.mpr hv.self)).symm.trans (app_value hv)
        have w0 {n bs u} : Gives P (.app (.app w 0 as) n bs) u ↔ Gives P (.app b n bs) u :=
          (app_value (app_none.mpr hw.self)).symm.trans (app_value hw)
        exact .inr ⟨r, pos, {
          old := fun u hu => h.old u (hv.self.one (app_none.mp hu) ▸ hv)
          mid := fun n bs u pn hn r hu => h.mid n bs u pn hn r (v0.mp hu)
          new := ⟨w, app_none.mpr hw.self, fw⟩
          few := fun n bs pn hn r => (h.few n bs pn hn r).imp fun _ e => ⟨w0.mpr e.1, e.2⟩
          all := fun bs r => (Le.of_gives fun _ => v0.mp).trans ((h.all bs r).trans (.of_gives fun _ => w0.mpr)) }⟩
      · have vn {m bs u} (pm : 0 < m) : Gives P (.app (.app v n as) m bs) u ↔ Gives P (.app a (n + m) (more n as bs)) u :=
          (app_app_gives pm).trans (app_value hv)
        have wn {m bs u} (pm : 0 < m) : Gives P (.app (.app w n as) m bs) u ↔ Gives P (.app b (n + m) (more n as bs)) u :=
          (app_app_gives pm).trans (app_value hw)
        rcases Nat.lt_trichotomy n r with l | l | l
        · exact .inr ⟨r - n, by omega, {
            old := fun u hu => h.mid n as u pn l there ((app_value hv).mp hu)
            mid := fun m bs u pm hm r hu => h.mid (n + m) _ u (by omega) (by omega) (more_has there r) ((vn pm).mp hu)
            new := (h.few n as pn l there).imp fun _ e => ⟨(app_value hw).mpr e.1, e.2⟩
            few := fun m bs pm hm r => (h.few (n + m) _ (by omega) (by omega) (more_has there r)).imp fun _ e => ⟨(wn pm).mpr e.1, e.2⟩
            all := fun bs r' => by
              have e : n + (r - n) = r := by omega
              have := h.all (more n as bs) (e ▸ more_has there r')
              exact (Le.of_gives fun _ hx => e ▸ (vn (by omega)).mp hx).trans
                (this.trans (.of_gives fun _ hx => (wn (by omega)).mpr (e.symm ▸ hx))) }⟩
        · subst l
          exact .inl ((Le.of_gives fun _ => (app_value hv).mp).trans ((h.all as there).trans (.of_gives fun _ => (app_value hw).mpr)))
        · -- the first `r` of them, and then the others
          refine .inl ?_
          have all_ {t u} : Gives P (.app (.app t r as) (n - r) fun i => as (r + i)) u ↔ Gives P (.app t n as) u := by
            rw [app_app_gives (by omega), more_self, show r + (n - r) = n by omega]
          refine (Le.of_gives fun _ hx => all_.mpr ((app_value hv).mp hx)).trans (Le.trans ?_ (.of_gives fun _ hx => (app_value hw).mpr (all_.mp hx)))
          exact .app fair (h.all as fun i hi => there i (Nat.lt_trans hi l)) fun _ _ => .refl _
    · exact .inl (.of_gives fun x hx => absurd (app_gives.mp hx).1 there)

/-! ### Which functions take how many arguments -/

/-- The value of a function that wants `r` more arguments. -/
inductive Wants (P : Prog) : Nat → T → Prop where
  | clo {σ ps b} (h : ps ≠ []) : Wants P ps.length (.clo σ ps b)
  | const {f n as r} (h : P.ctor f = Option.none) (e : P.arity f = n + r) (pos : 0 < r) (there : ∀ i, i < n → Has P (as i)) : Wants P r (.const f n as)

theorem Wants.self {r v} (h : Wants P r v) : Gives P v v ∧ isFun P v ∧ 0 < r := by
  cases h with
  | clo h => exact ⟨clo_self, h, List.length_pos_iff.mpr h⟩
  | const h e pos there => exact ⟨Lcnf.few h (by omega) there, h, pos⟩

theorem Wants.few {r v n as} (h : Wants P r v) (l : n < r) (there : ∀ i, i < n → Has P (as i)) :
    ∃ u, Gives P (.app v n as) u ∧ Wants P (r - n) u := by
  refine ⟨apply P v n as, app_gives.mpr ⟨there, v, h.self.1, ?_⟩, ?_⟩
  all_goals cases h with
  | @clo σ ps b h => 
    rw [apply_clo_few l]
    first
      | exact clo_self
      | (have := Wants.clo (P := P) (σ := bind σ (ps.take n) as) (b := b) (ps := ps.drop n) (fun e => by
          have := List.length_drop (i := n) (l := ps); rw [e] at this; exact absurd this.symm (Nat.sub_ne_zero_of_lt l))
         rwa [List.length_drop] at this)
  | @const f m bs r hf e pos have_ =>
    by_cases z : n = 0
    · subst z
      rw [apply_zero]
      first
        | exact Lcnf.few hf (by omega) have_
        | exact .const hf e pos have_
    · rw [apply_fn hf z]
      first
        | exact Lcnf.few hf (by omega) (more_has have_ there)
        | exact .const hf (by omega) (by omega) (more_has have_ there)

/-- With fewer than `r` arguments (also with none), whatever `t` gives is a function. -/
def Takes (P : Prog) (r : Nat) (t : T) : Prop := ∀ n as u, n < r → (∀ i, i < n → Has P (as i)) → Gives P (.app t n as) u → isFun P u

theorem Takes.mono {r r' t} (h : Takes P r' t) (l : r ≤ r') : Takes P r t := fun n as u hn => h n as u (Nat.lt_of_lt_of_le hn l)

theorem Alike.isFun {R v w} (h : Alike P R v w) (k : Lcnf.isFun P w) : Lcnf.isFun P v := by
  cases h with
  | lit | erased => exact k
  | ctor hc => exact k
  | fn hv => exact hv
  | jp => exact absurd rfl k

theorem Takes.le (fair : Fair P) {r t t'} (e : Le P t t') (h : Takes P r t') : Takes P r t := fun n as u hn there hu => by
  obtain ⟨w, hw, k⟩ := (Le.app (n := n) (as := as) (bs := as) fair e fun _ _ => .refl _).unfold hu
  exact k.isFun (h n as w hn there hw)

theorem Wants.takes {r r' v} (h : Wants P r' v) (l : r ≤ r') : Takes P r v := fun n as u hn there hu => by
  obtain ⟨x, hx, k⟩ := h.few (Nat.lt_of_lt_of_le hn l) there
  exact hx.one hu ▸ k.self.2.1

/-- With some of its arguments. -/
theorem Takes.app {r k t as} (h : Takes P (r + k) t) : Takes P r (.app t k as) := fun n bs u hn there hu => by
  have r1 : ∀ i, i < k → Has P (as i) := by
    obtain ⟨_, x, hx, _⟩ := app_gives.mp hu; exact (app_gives.mp hx).1
  rcases Nat.eq_zero_or_pos n with z | pos
  · subst z; exact h k as u (by omega) r1 (app_none.mp hu)
  · exact h (k + n) (more k as bs) u (by omega) (more_has r1 there) ((app_app_gives pos).mp hu)

/-- One that takes `k` arguments and gives a function then. -/
theorem Wants.stage {k r v} (h : Wants P k v) (then_ : ∀ as, (∀ i, i < k → Has P (as i)) → Takes P (r - k) (.app v k as)) : Takes P r v :=
  fun n as u hn there hu => by
    by_cases l : n < k
    · exact h.takes (Nat.le_refl k) n as u l there hu
    · have t := then_ as fun i hi => there i (by omega)
      by_cases e : n = k
      · subst e
        exact t 0 (fun _ => .none) u (by omega) (fun _ h => absurd h (Nat.not_lt_zero _)) (app_none.mpr hu)
      · refine t (n - k) (fun i => as (k + i)) u (by omega) (fun i hi => there _ (by omega)) ?_
        rw [app_app_gives (by omega), more_self, show k + (n - k) = n by omega]
        exact hu

/-- Two functions, of which one does all that the other does with as many arguments as it wants, the other still being a function with fewer. -/
theorem fn_le (fair : Fair P) {r a w} (ta : Takes P r a) (hw : Wants P r w)
    (all : ∀ as, (∀ i, i < r → Has P (as i)) → Le P (.app a r as) (.app w r as)) : Le P a w :=
  Ext.le fair hw.self.2.2 {
    old := fun u hu => ta 0 (fun _ => .none) u hw.self.2.2 (fun _ h => absurd h (Nat.not_lt_zero _)) (app_none.mpr hu)
    mid := fun n as u _ hn r hu => ta n as u hn r hu
    new := ⟨w, hw.self.1, hw.self.2.1⟩
    few := fun n as _ hn r => (hw.few hn r).imp fun _ e => ⟨e.1, e.2.self.2.1⟩
    all }

/-! ### More of the old side's steps -/

theorem no_unreach {σ v} : ¬ Gives P (.run σ .unreach) v := fun h => not_none (gives_run.mp h)
theorem no_alt {σ c ys b r v} : ¬ Gives P (.run σ (.alt c ys b r)) v := fun h => not_none (gives_run.mp h)
theorem no_rest {σ b v} : ¬ Gives P (.run σ (.rest b)) v := fun h => not_none (gives_run.mp h)
theorem no_code {σ v} : ¬ Gives P (.run σ .none) v := fun h => not_none (gives_run.mp h)

/-- The constructors that the alternatives name. -/
def Code.named : Code → List Glob
  | .alt c _ _ r => c :: r.named
  | _ => []

/-- What's there for the others. -/
def Code.other : Code → Option Code
  | .alt _ _ _ r => r.other
  | .rest b => some b
  | _ => Option.none

/-- What the code for the others gives. -/
def others (σ : Var → T) (alts : Code) : T := match alts.other with
  | some b => .run σ b
  | Option.none => .none

theorem others_some {σ : Var → T} {alts b : Code} (h : alts.other = some b) : others σ alts = .run σ b := by unfold others; rw [h]
theorem others_none {σ : Var → T} {alts : Code} (h : alts.other = Option.none) : others σ alts = .none := by unfold others; rw [h]

theorem pick_other {σ s c} {alts : Code} (h : c ∉ alts.named) : pick σ s c alts = others σ alts := by
  induction alts with
  | alt d ys b r _ ih =>
    unfold pick
    have ne : c ≠ d := fun e => h (List.mem_cons.mpr (.inl e))
    rw [ite_eq_right ne, ih fun m => h (List.mem_cons_of_mem _ m)]
    rfl
  | _ => rfl

/-- A `cases` on what none of the named constructors made. -/
theorem cases_other {σ type x alts} (h : ∃ c, Is P (σ x) c) (no : ∀ c, c ∈ alts.named → ¬ Is P (σ x) c) :
    Eqv P (.run σ (.cases type x alts)) (others σ alts) := by
  obtain ⟨c, h⟩ := h
  have := cases_eqv (type := type) (alts := alts) h
  rwa [pick_other fun m => no c m h] at this

/-- The alternative for `c`. -/
def Code.at_ (c : Glob) : Code → Option (List Var × Code)
  | .alt d ys b r => if c = d then some (ys, b) else r.at_ c
  | _ => Option.none

theorem pick_at {σ s c ys b} {alts : Code} (h : alts.at_ c = some (ys, b)) : pick σ s c alts = .run (bind σ ys fun i => .proj i s) b := by
  induction alts with
  | alt d zs k r _ ih =>
    unfold Code.at_ at h; unfold pick
    split at h
    · next e => cases h; exact ite_eq_left e
    · next e => rw [ite_eq_right e]; exact ih h
  | _ => cases h

theorem named_at {c} {alts : Code} (h : alts.at_ c = Option.none) : c ∉ alts.named := by
  induction alts with
  | alt d zs k r _ ih =>
    unfold Code.at_ at h
    split at h
    · cases h
    · next e => exact fun m => (List.mem_cons.mp m).elim e (ih h)
  | _ => exact fun m => nomatch m

theorem lit_self {l} : Gives P (.lit l) (.lit l) := gives_iff.mpr ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
theorem erased_self : Gives P .erased .erased := gives_iff.mpr ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩

/-- The number before a number. -/
theorem proj_nat {n} : Eqv P (.proj 0 (.lit (.nat (n + 1)))) (.lit (.nat n)) := proj_eqv lit_self
theorem proj_erased {i} : Eqv P (.proj i .erased) .erased := proj_eqv erased_self

theorem app_erased {n as} (there : ∀ i, i < n → Has P (as i)) : Eqv P (.app .erased n as) .erased := by
  have := app_eqv (n := n) (as := as) (erased_self (P := P)) there
  rwa [apply_erased] at this

/-- A local function given some of its arguments. -/
theorem beta_few {σ ps b n as} (l : n < ps.length) (there : ∀ i, i < n → Has P (as i)) :
    Eqv P (.app (.clo σ ps b) n as) (.clo (bind σ (ps.take n) as) (ps.drop n) b) := by
  have := app_eqv (n := n) (as := as) (clo_self (P := P) (σ := σ) (ps := ps) (b := b)) there
  rwa [apply_clo_few l] at this

/-- What has a value is no constructor given more arguments. -/
theorem app_const {f n m as bs} (h : Has P (.app (.const f n as) m bs)) (pos : 0 < m) :
    Eqv P (.app (.const f n as) m bs) (.const f (n + m) (more n as bs)) := by
  cases hc : P.ctor f with
  | none => exact const_app hc pos
  | some pk =>
    obtain ⟨v, hv⟩ := h
    obtain ⟨r, u, hu, hw⟩ := app_gives.mp hv
    refine absurd ?_ (not_none (P := P) (v := v))
    have e : u = .const f n as := by
      have ⟨_, hf⟩ := gives_iff.mp hu
      rw [frame_ctor hc] at hf
      split at hf
      · next e =>
        split at e
        · exact hf
        · cases e
      · next e => split at e <;> cases e; exact absurd hf not_none
      · next e => split at e <;> cases e
    subst e
    unfold apply at hw
    rw [ite_eq_right (Nat.ne_of_gt pos)] at hw
    dsimp only at hw; rw [hc] at hw
    exact hw

theorem proj_has_of {i t} (h : Has P (.proj i t)) : Has P t := by
  obtain ⟨_, hv⟩ := h
  obtain ⟨u, hu, _⟩ := gives_proj.mp hv
  exact ⟨u, hu⟩

theorem enter_has {t} (h : Has P (.enter t)) : Has P t := by
  obtain ⟨_, hv⟩ := h
  obtain ⟨_, u, hu, _⟩ := gives_iff.mp hv
  exact ⟨u, hu⟩

section parts
variable (fair : Fair P)
include fair

theorem Le.enter {t u} (h : Le P t u) : Le P (.enter t) (.enter u) := (Up.enter' h.up).le fair

theorem Eqv.proj {i t u} (h : Eqv P t u) : Eqv P (.proj i t) (.proj i u) := ⟨.proj fair h.1, .proj fair h.2⟩
theorem Eqv.enter {t u} (h : Eqv P t u) : Eqv P (.enter t) (.enter u) := ⟨.enter fair h.1, .enter fair h.2⟩
theorem Eqv.app {t u n as} (h : Eqv P t u) : Eqv P (.app t n as) (.app u n as) :=
  ⟨.app fair h.1 fun _ _ => .refl _, .app fair h.2 fun _ _ => .refl _⟩
theorem Eqv.const {f n} {as bs : Nat → T} (h : ∀ i, i < n → Eqv P (as i) (bs i)) : Eqv P (.const f n as) (.const f n bs) :=
  ⟨.const fair fun i hi => (h i hi).1, .const fair fun i hi => (h i hi).2⟩
theorem Eqv.run {σ τ : Var → T} {c} (h : ∀ x, c.uses x → Eqv P (σ x) (τ x)) : Eqv P (.run σ c) (.run τ c) :=
  ⟨.run fair fun x hx => (h x hx).1, .run fair fun x hx => (h x hx).2⟩
theorem Eqv.clo {σ τ : Var → T} {ps c} (h : ∀ x, x ∉ ps → c.uses x → Eqv P (σ x) (τ x)) : Eqv P (.clo σ ps c) (.clo τ ps c) :=
  ⟨.clo fair fun x hx hc => (h x hx hc).1, .clo fair fun x hx hc => (h x hx hc).2⟩
theorem Eqv.set {σ : Var → T} {x t u c} (h : Eqv P t u) : Eqv P (.run (Lcnf.set σ x t) c) (.run (Lcnf.set σ x u) c) := ⟨.set fair h.1, .set fair h.2⟩

end parts

/-- A constructor that has a value has all its arguments. -/
theorem ctor_full {c n as p k} (hc : P.ctor c = some (p, k)) (h : Has P (.const c n as)) : n = p + k := by
  obtain ⟨v, hv⟩ := h
  have ⟨_, hf⟩ := gives_iff.mp hv
  rw [frame_ctor hc] at hf
  by_cases e : n = p + k
  · exact e
  · rw [ite_eq_right e] at hf; exact absurd hf not_none

/-- Join points without parameters are alike if their code is. -/
theorem jp_le {σ τ b c} (h : Le P (.run σ b) (.run τ c)) : Le P (.clo σ [] b) (.clo τ [] c) :=
  .fold fun _ hv => hv.one clo_self ▸ ⟨_, clo_self, .jp h⟩

/-- What gives nothing does all that is asked of it. -/
theorem Le.none {t u} (h : ∀ v, ¬ Gives P t v) : Le P t u := .of_gives fun v hv => absurd hv (h v)

/-- An application to nothing is the function. -/
theorem app_nothing {t n as} (h : n = 0) : Eqv P (.app t n as) t := .of_gives fun _ => by subst h; exact app_none

/-- What `succ` made is a number that isn't 0. -/
theorem Is.succ {s} (nats : Nats P) (h : Is P s P.succ) (diff : P.zero ≠ P.succ) : ∃ n, Gives P s (.lit (.nat (n + 1))) := by
  obtain ⟨v, hv, h⟩ := h
  cases v with
  | const d n as =>
    unfold con at h; dsimp only at h
    cases hd : P.ctor d with
    | none => rw [hd] at h; cases h
    | some x => rw [hd] at h; cases h; exact absurd (hd.symm.trans nats.succ) (by simp)
  | lit l => cases l with
    | nat m => cases m with
      | zero => exact absurd (Option.some.inj h) diff
      | succ n => exact ⟨n, hv⟩
    | _ => cases h
  | _ => cases h

/-- The number before one that has a value has one, too. -/
theorem Is.pred {s} (nats : Nats P) (h : Is P s P.succ) (diff : P.zero ≠ P.succ) : ∃ n, Gives P s (.lit (.nat (n + 1))) ∧ Gives P (.proj 0 s) (.lit (.nat n)) := by
  obtain ⟨n, hn⟩ := h.succ nats diff
  exact ⟨n, hn, gives_proj.mpr ⟨_, hn, lit_self⟩⟩

/-- Two that give the same. -/
theorem Gives.same {a b v} (h : Gives P a v) (k : Gives P b v) : Eqv P a b := h.eqv.trans k.eqv.symm

/-- What does all that a literal does gives it. -/
theorem Le.lit {l t} (h : Le P (.lit l) t) : Gives P t (.lit l) := by
  obtain ⟨w, hw, k⟩ := h.unfold lit_self
  cases k with
  | lit => exact hw
  | fn hv => exact hv.elim

/-- A `let` whose value is what's given. -/
theorem let_ret_le {σ x v} : Le P (.run σ (.let_ x v (.ret x))) (val σ v) := .of_gives fun w h => by
  obtain ⟨u, hu, hw⟩ := gives_let.mp h
  have k : Gives P (set σ x u x) w := gives_run.mp hw
  rw [show set σ x u x = u from ite_eq_left rfl] at k
  exact hu.self.one k ▸ hu

/-! ### What the types say -/

/-- The function `f` looks at what it's given before it gives it back: whether it's a function, and one still with fewer than `n` arguments
(it does so where it's applied). Where it isn't, there's no value. -/
structure Checks (P : Prog) (f : Glob) (n : Nat) : Prop where
  le {as} : Le P (.const f 1 as) (as 0)
  takes {as} : Takes P n (.const f 1 as)
  same {as} : Takes P n (as 0) → Eqv P (.const f 1 as) (as 0)
  one {as} : n = 1 → Has P (.const f 1 as) → Takes P 1 (as 0)
  app {as k bs} : n ≤ k → Has P (.app (.const f 1 as) k bs) → Eqv P (.app (.const f 1 as) k bs) (.app (as 0) k bs)

/-- The function `f` looks at what it's given, whether one of these constructors made it, and gives it back. If none did, there's no value. -/
structure OneOf (P : Prog) (f : Glob) (cs : List Glob) : Prop where
  same {as} : Has P (.const f 1 as) → Eqv P (.const f 1 as) (as 0)
  one {as} : Has P (.const f 1 as) → ∃ c, c ∈ cs ∧ Is P (as 0) c

/-- What `zero` or `succ` made is a number. -/
theorem Is.number {s c} (nats : Nats P) (diff : P.zero ≠ P.succ) (h : Is P s c) (hc : c = P.zero ∨ c = P.succ) : ∃ n, Gives P s (.lit (.nat n)) := by
  rcases hc with e | e
  · exact ⟨0, Le.lit (Is.zero nats (e ▸ h) diff).2⟩
  · exact (Is.succ nats (e ▸ h) diff).imp' (· + 1) fun _ => id

end Lcnf
