import KernelKey.Model
/-!
# A comparison says yes exactly where the two terms are one

`Tables.sameTerm_iff`: on tables as a check makes them, and with keys that are right for the values that the comparison asks for keys
of, `sameTerm` answers yes where the two values stand for one term, and no where they stand for two.

The delicate part is `State.equal`, the pairs of places found equal, which are looked up again under other binders. What such a pair says
is `PairOK`: under any binders under which the same pair of places comes again, the two are one term. Its `ax` and `ay` name the innermost
binder that the places may name, by a number that no other binder ever gets.
-/

namespace KernelKey

namespace Binders

/-- What the variables bound around a place are bound by: so many binders outside of each. -/
def rho (vars : List Bound) (x : V) : Option Nat := (vars.find? fun c => c.x == x).map (·.outside)

/-- The binders from the one numbered `n` outwards: none for 0. -/
def «from» (b : Binders) (n : Nat) : List Bound := b.vars.dropWhile fun c => c.id != n

/-- Whether the binder numbered `n` is around the place; 0 is none. -/
def On (b : Binders) (n : Nat) : Prop := n = 0 ∨ ∃ c ∈ b.vars, c.id = n

/-- Binders as the code enters and leaves them, `depth` of them (those without a variable among them) around the place. -/
structure OK (tb : Tables) (b : Binders) (depth : Nat) : Prop where
  each : ∀ c ∈ b.vars, tb.isOpen c.x = true ∧ c.outside < depth ∧ 0 < c.id ∧ c.id ≤ b.entered
  order : b.vars.Pairwise fun c c' => c'.id < c.id
  now : b.now = (b.vars.head?.map (·.id)).getD 0

variable {tb : Tables} {b : Binders} {depth : Nat}

theorem OK.init (depth : Nat) : OK tb {} depth := ⟨by simp, by simp, rfl⟩

theorem OK.enter (h : b.OK tb depth) {x : V} (hx : tb.isOpen x = true) : (b.enter x depth).OK tb (depth + 1) where
  each c hc := by
    simp only [Binders.enter, List.mem_cons] at hc ⊢
    rcases hc with rfl | hc
    · exact ⟨hx, Nat.lt_succ_self _, Nat.succ_pos _, Nat.le_refl _⟩
    · have := h.each c hc
      exact ⟨this.1, by omega, by omega, by omega⟩
  order := by
    simp only [Binders.enter, List.pairwise_cons]
    refine ⟨fun c hc => ?_, h.order⟩
    have := h.each c hc
    show c.id < b.entered + 1
    omega
  now := rfl

/-- Of more binders around, without a variable. -/
theorem OK.more (h : b.OK tb depth) : b.OK tb (depth + 1) :=
  ⟨fun c hc => by have := h.each c hc; exact ⟨this.1, by omega, by omega, by omega⟩, h.order, h.now⟩

theorem from_zero (h : b.OK tb depth) : b.from 0 = [] := by
  have he : ∀ c ∈ b.vars, (c.id != 0) = true := fun c hc => by
    have := h.each c hc
    simp only [bne_iff_ne, ne_eq]
    omega
  rw [Binders.from]
  generalize b.vars = l at he
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.dropWhile_cons, he c List.mem_cons_self, ite_true]
    exact ih fun d hd => he d (List.mem_cons_of_mem _ hd)

theorem from_now (h : b.OK tb depth) : b.from b.now = b.vars := by
  rw [h.now]
  cases hv : b.vars with
  | nil => simp [Binders.from, hv]
  | cons c cs => simp [Binders.from, hv]

theorem on_now (h : b.OK tb depth) : b.On b.now := by
  rw [h.now]
  cases hv : b.vars with
  | nil => exact .inl rfl
  | cons c cs => exact .inr ⟨c, by simp [hv], by simp⟩

theorem On.le (h : b.OK tb depth) {n : Nat} (hn : b.On n) : n ≤ b.entered := by
  rcases hn with rfl | ⟨c, hc, rfl⟩
  · omega
  · exact (h.each c hc).2.2.2

theorem around_on (v : V) (isOpen : Bool) : b.On (b.around v isOpen) := by
  simp only [Binders.around]
  split
  · cases hf : b.vars.find? fun c => decide (c.x ≤ v) with
    | none => exact .inl rfl
    | some c => exact .inr ⟨c, List.mem_of_find?_eq_some hf, rfl⟩
  · exact .inl rfl

theorem mem_from {c : Bound} {n : Nat} (hc : c ∈ b.from n) : c ∈ b.vars := (List.dropWhile_suffix _).subset hc

/-- Below `n`, the binders after some were entered or left are those from before. -/
structure Keeps (b b' : Binders) : Prop where
  entered : b.entered ≤ b'.entered
  same : ∀ n, n ≤ b.entered → b'.On n → b.On n ∧ b'.from n = b.from n

theorem Keeps.refl (b : Binders) : Keeps b b := ⟨Nat.le_refl _, fun _ _ h => ⟨h, rfl⟩⟩

theorem Keeps.trans {a b c : Binders} (h : Keeps a b) (g : Keeps b c) : Keeps a c where
  entered := Nat.le_trans h.entered g.entered
  same n hn hc := by
    obtain ⟨hb, e⟩ := g.same n (Nat.le_trans hn h.entered) hc
    obtain ⟨ha, e'⟩ := h.same n hn hb
    exact ⟨ha, e.trans e'⟩

theorem keeps_enter (x : V) (outside : Nat) : Keeps b (b.enter x outside) where
  entered := by simp only [Binders.enter]; omega
  same n hn h := by
    refine ⟨?_, ?_⟩
    · rcases h with h | ⟨c, hc, h⟩
      · exact .inl h
      · simp only [Binders.enter, List.mem_cons] at hc
        rcases hc with rfl | hc
        · simp only at h; omega
        · exact .inr ⟨c, hc, h⟩
    · simp only [Binders.from, Binders.enter]
      rw [List.dropWhile_cons_of_pos]
      simp only [bne_iff_ne, ne_eq]
      omega

theorem keeps_leave (h : b.OK tb depth) (outer : Nat) : Keeps b (b.leave outer) where
  entered := Nat.le_refl _
  same n hn hon := by
    cases hv : b.vars with
    | nil =>
      refine ⟨?_, by simp [Binders.from, Binders.leave, hv]⟩
      rcases hon with hon | ⟨c, hc, _⟩
      · exact .inl hon
      · simp [Binders.leave, hv] at hc
    | cons c cs =>
      have hne : c.id ≠ n := by
        rcases hon with rfl | ⟨d, hd, rfl⟩
        · have := h.each c (by simp [hv]); omega
        · have ho := h.order
          rw [hv, List.pairwise_cons] at ho
          have := ho.1 d (by simpa [Binders.leave, hv] using hd)
          omega
      refine ⟨?_, ?_⟩
      · rcases hon with hon | ⟨d, hd, e⟩
        · exact .inl hon
        · exact .inr ⟨d, by simp only [Binders.leave, hv, List.tail_cons] at hd; simp [hv, hd], e⟩
      · simp only [Binders.from, Binders.leave, hv, List.tail_cons]
        rw [List.dropWhile_cons_of_pos]
        simpa only [bne_iff_ne, ne_eq] using hne

/-- With the same binders, however many were entered between. -/
theorem keeps_same {b' : Binders} (hv : b'.vars = b.vars) (he : b.entered ≤ b'.entered) : Keeps b b' where
  entered := he
  same n _ h := by
    refine ⟨?_, by simp only [Binders.from, hv]⟩
    rcases h with h | ⟨c, hc, h⟩
    · exact .inl h
    · exact .inr ⟨c, hv ▸ hc, h⟩

end Binders

/-- The value's term without its last `k` arguments. -/
def Tables.val (tb : Tables) (v : V) (k : Nat) : Tm :=
  match tb.node v with
  | .app h before own _ => .apps (tb.term (before.getD h)) ((own.take (own.length - k)).map tb.term)
  | _ => tb.term v

/-- **The term at the place `x` of `s`**, with `D` binders around it, those of `vars` with a variable. -/
def Tables.meaning (tb : Tables) (vars : List Bound) (s : Side) (D : Nat) : At → Tm
  | .value v k => (tb.val v k).close (Binders.rho vars) D
  | .term e i d => ((tb.read e (s.sub i)).inst (tb.around (s.env i)) d).close (Binders.rho vars) D
  | .fixed e sub => tb.read e sub
  | .bound i => .bvar i

/-- The term at a place where the comparison is. -/
abbrev Tables.here (tb : Tables) (s : Side) (D : Nat) (x : At) : Tm := tb.meaning s.b.vars s D x

/-- A place as the comparison comes to it. -/
def Tables.PlaceOK (tb : Tables) (s : Side) (D : Nat) : At → Prop
  | .value v k => match tb.node v with
    | .app _ before own _ => k ≤ own.length ∧ (before ≠ none → k < own.length)
    | _ => k = 0
  | .term _ i d => ∃ c, s.closures[i]? = some c ∧ c.now = s.b.now ∧ c.outside + d = D
  | .fixed .. | .bound _ => True

/-- The binders that a pair of places found equal goes by, by the innermost: for a closure's term those where it was entered. -/
def Side.from (s : Side) (x : At) (ar : Nat) : Nat :=
  match x with
  | .term _ i _ => (s.closures[i]?.map (·.now)).getD 0
  | _ => ar

/-- Whether `x` can be come to again, by the binder `ar`, under `D` binders. -/
structure Side.Fits (s : Side) (x : At) (ar D : Nat) : Prop where
  on : s.b.On (s.from x ar)
  small : ∀ c ∈ s.b.from (s.from x ar), c.outside < D
  depth : match x with
    | .term _ i d => ∃ c, s.closures[i]? = some c ∧ c.outside + d = D
    | _ => True

def Side.Has (s : Side) : At → Prop
  | .term _ i _ => i < s.closures.size
  | _ => True

/-- **What a pair of places found equal says:** wherever the pair comes again, the two are one term. -/
structure Tables.PairOK (tb : Tables) (a b : Side) (p : Places) : Prop where
  hasX : a.Has p.x
  hasY : b.Has p.y
  oldX : a.from p.x p.ax ≤ a.b.entered
  oldY : b.from p.y p.ay ≤ b.b.entered
  same : ∀ D, a.Fits p.x p.ax D → b.Fits p.y p.ay D → (p.x.byIndex ≠ p.y.byIndex → D = p.depth) →
    tb.meaning (a.b.from (a.from p.x p.ax)) a D p.x = tb.meaning (b.b.from (b.from p.y p.ay)) b D p.y

/-- What a side keeps while the comparison goes on: the closures entered stay, and so do the binders of old. -/
structure Side.Keeps (s s' : Side) : Prop where
  size : s.closures.size ≤ s'.closures.size
  closures : ∀ i, i < s.closures.size → s'.closures[i]? = s.closures[i]?
  b : s.b.Keeps s'.b

/-- [`Side.Keeps`], and the same binders are around again. -/
structure Side.After (s s' : Side) : Prop where
  keeps : s.Keeps s'
  vars : s'.b.vars = s.b.vars
  now : s'.b.now = s.b.now

section

variable {tb : Tables} {s s' : Side}

theorem Side.Keeps.refl (s : Side) : s.Keeps s := ⟨Nat.le_refl _, fun _ _ => rfl, .refl _⟩

theorem Side.Keeps.trans {a b c : Side} (h : a.Keeps b) (g : b.Keeps c) : a.Keeps c where
  size := Nat.le_trans h.size g.size
  closures i hi := (g.closures i (Nat.lt_of_lt_of_le hi h.size)).trans (h.closures i hi)
  b := h.b.trans g.b

theorem Side.After.refl (s : Side) : s.After s := ⟨.refl s, rfl, rfl⟩

theorem Side.After.trans {a b c : Side} (h : a.After b) (g : b.After c) : a.After c :=
  ⟨h.keeps.trans g.keeps, g.vars.trans h.vars, g.now.trans h.now⟩

theorem Side.Keeps.sub (h : s.Keeps s') {i : Nat} (hi : i < s.closures.size) : s'.sub i = s.sub i := by
  simp only [Side.sub, h.closures i hi]

theorem Side.Keeps.env (h : s.Keeps s') {i : Nat} (hi : i < s.closures.size) : s'.env i = s.env i := by
  simp only [Side.env, h.closures i hi]

theorem Side.Keeps.from (h : s.Keeps s') {x : At} (hx : s.Has x) (ar : Nat) : s'.from x ar = s.from x ar := by
  cases x with
  | term e i d => simp only [Side.from, h.closures i hx]
  | _ => rfl

theorem Side.Keeps.has (h : s.Keeps s') {x : At} (hx : s.Has x) : s'.Has x := by
  cases x with
  | term e i d => exact Nat.lt_of_lt_of_le hx h.size
  | _ => trivial

theorem Side.Keeps.meaning (h : s.Keeps s') {x : At} (hx : s.Has x) (vars : List Bound) (D : Nat) :
    tb.meaning vars s' D x = tb.meaning vars s D x := by
  cases x with
  | term e i d => simp only [Tables.meaning, h.sub hx, h.env hx]
  | _ => rfl

theorem Side.Keeps.fits (h : s.Keeps s') {x : At} (hx : s.Has x) {ar D : Nat} (ho : s.from x ar ≤ s.b.entered)
    (hf : s'.Fits x ar D) : s.Fits x ar D ∧ s'.b.from (s'.from x ar) = s.b.from (s.from x ar) := by
  have e := h.from hx ar
  obtain ⟨on, e'⟩ := h.b.same _ ho (e ▸ hf.on)
  refine ⟨⟨on, ?_, ?_⟩, by rw [e, e']⟩
  · have := hf.small
    rwa [e, e'] at this
  · have := hf.depth
    cases x with
    | term e i d => simpa only [h.closures i hx] using this
    | _ => trivial

/-- A pair found equal stays one, whatever binders are entered and left and whatever closures are entered. -/
theorem Tables.PairOK.keeps {a b a' b' : Side} {p : Places} (h : tb.PairOK a b p) (ha : a.Keeps a') (hb : b.Keeps b') :
    tb.PairOK a' b' p where
  hasX := ha.has h.hasX
  hasY := hb.has h.hasY
  oldX := by rw [ha.from h.hasX]; exact Nat.le_trans h.oldX ha.b.entered
  oldY := by rw [hb.from h.hasY]; exact Nat.le_trans h.oldY hb.b.entered
  same D fa fb hd := by
    obtain ⟨fa, ea⟩ := ha.fits h.hasX h.oldX fa
    obtain ⟨fb, eb⟩ := hb.fits h.hasY h.oldY fb
    rw [ea, eb, ha.meaning h.hasX, hb.meaning h.hasY]
    exact h.same D fa fb hd

theorem Tables.PlaceOK.has {D : Nat} {x : At} (h : tb.PlaceOK s D x) : s.Has x := by
  cases x with
  | term e i d =>
    obtain ⟨c, hc, _⟩ := h
    exact (Array.getElem?_eq_some_iff.1 hc).1
  | _ => trivial

theorem Side.After.placeOK (h : s.After s') {D : Nat} {x : At} (hx : tb.PlaceOK s D x) : tb.PlaceOK s' D x := by
  cases x with
  | term e i d =>
    obtain ⟨c, hc, hn, hd⟩ := hx
    exact ⟨c, by rw [h.keeps.closures i (Array.getElem?_eq_some_iff.1 hc).1, hc], by rw [hn, h.now], hd⟩
  | _ => exact hx

theorem Side.After.here (h : s.After s') {D : Nat} {x : At} (hx : tb.PlaceOK s D x) : tb.here s' D x = tb.here s D x := by
  simp only [Tables.here, h.vars]
  exact h.keeps.meaning hx.has _ _

theorem Side.After.ok (h : s.After s') {D : Nat} (hs : s.b.OK tb D) : s'.b.OK tb D := by
  refine ⟨fun c hc => ?_, h.vars ▸ hs.order, by rw [h.now, h.vars, hs.now]⟩
  have := hs.each c (h.vars ▸ hc)
  have := h.keeps.b.entered
  exact ⟨by simp_all, by omega, by omega, by omega⟩

end

/-! ## The binders that a place may name -/

section

variable {tb : Tables} (wf : tb.WF)
include wf

/-- What a value without its last arguments names, the value names. -/
theorem Tables.WF.names_val {v x : V} {k : Nat} (h : (tb.val v k).Names x) : tb.names v x = true := by
  refine wf.names_term x v ?_
  rw [wf.term_eq]
  simp only [Tables.val] at h
  split at h
  · next hs =>
    simp only [hs]
    rw [Tm.names_apps] at h ⊢
    refine h.imp id fun ⟨a, ha, hn⟩ => ⟨a, ?_, hn⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 ha
    exact List.mem_map.2 ⟨b, List.mem_of_mem_take hb, e⟩
  · rwa [wf.term_eq] at h

theorem Tables.WF.val_zero (v : V) : tb.val v 0 = tb.term v := by
  simp only [Tables.val]
  split
  · next hs => rw [wf.term_eq v]; simp only [hs, Nat.sub_zero, List.take_length]
  · rfl

theorem Tables.WF.below_val (v : V) (k : Nat) : (tb.val v k).Below 0 := by
  simp only [Tables.val]
  split
  · next hs =>
    refine Tm.below_apps _ _ (wf.below_term _) fun t ht => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 ht
    exact wf.below_term a
  · exact wf.below_term v

/-- Of the binders around a place, a value names those from [`Binders.around`] on alone. -/
theorem Binders.rho_around {b : Binders} {D : Nat} (hb : b.OK tb D) {v x : V} (hx : tb.names v x = true) :
    Binders.rho b.vars x = Binders.rho (b.from (b.around v (tb.isOpen v))) x := by
  have hle : x ≤ v := (wf.open_of_names v x hx).1
  -- (none of them is `x`, unless the value is open)
  by_cases ho : tb.isOpen v = true
  · simp only [Binders.around, ho, ite_true]
    cases hf : b.vars.find? fun c => decide (c.x ≤ v) with
    | none =>
      rw [Option.map_none, Option.getD_none, Binders.from_zero hb]
      simp only [List.find?_eq_none, decide_eq_true_eq] at hf
      have : b.vars.find? (fun c => c.x == x) = none := by
        simp only [List.find?_eq_none, beq_iff_eq]
        intro c hc e
        exact hf c hc (e ▸ hle)
      simp only [Binders.rho, this, List.find?_nil]
    | some c =>
      simp only [Option.map_some, Option.getD_some]
      obtain ⟨hc, pre, post, e, hpre⟩ := List.find?_eq_some_iff_append.1 hf
      -- What's inside of `c` was made after `v`.
      have hids : ∀ d ∈ pre, (d.id != c.id) = true := fun d hd => by
        have ho := hb.order
        rw [e, List.pairwise_append] at ho
        have := ho.2.2 d hd c (by simp)
        simp only [bne_iff_ne, ne_eq]
        omega
      have hfrom : b.from c.id = c :: post := by
        rw [Binders.from, e, List.dropWhile_append_of_pos hids, List.dropWhile_cons_of_neg (by simp)]
      have hnone : pre.find? (fun d => d.x == x) = none := by
        simp only [List.find?_eq_none, beq_iff_eq]
        intro d hd he
        have := hpre d hd
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
        exact this (he ▸ hle)
      rw [hfrom, Binders.rho, Binders.rho, e, List.find?_append, hnone, Option.none_or]
  · simp only [Binders.around, ho, Bool.false_eq_true, ite_false]
    rw [Binders.from_zero hb]
    have : b.vars.find? (fun c => c.x == x) = none := by
      simp only [List.find?_eq_none, beq_iff_eq]
      intro c hc e
      exact ho ((wf.open_of_names v x hx).2 (e ▸ (hb.each c hc).1))
    simp only [Binders.rho, this, List.find?_nil]

/-- The term at a place, by the binders that a pair keeps of it alone. -/
theorem Tables.WF.here_from {s : Side} {D : Nat} (hs : s.b.OK tb D) {x : At} (hx : tb.PlaceOK s D x) :
    tb.here s D x = tb.meaning (s.b.from (s.from x (tb.aroundAt x s))) s D x := by
  cases x with
  | value v k =>
    simp only [Tables.here, Tables.meaning, Side.from, Tables.aroundAt]
    exact Tm.close_congr _ _ fun x hx => Binders.rho_around wf hs (wf.names_val hx)
  | term e i d =>
    obtain ⟨c, hc, hn, hd⟩ := hx
    have : s.from (.term e i d) (tb.aroundAt (.term e i d) s) = s.b.now := by
      simp only [Side.from, hc, Option.map_some, Option.getD_some, hn]
    rw [this, Binders.from_now hs]
  | _ => rfl

omit wf in
/-- A place where the comparison is can be come to. -/
theorem Tables.fits {s : Side} {D : Nat} (hs : s.b.OK tb D) {x : At} (hx : tb.PlaceOK s D x) :
    s.Fits x (tb.aroundAt x s) D where
  on := by
    cases x with
    | value v k => exact Binders.around_on v _
    | term e i d =>
      obtain ⟨c, hc, hn, hd⟩ := hx
      simp only [Side.from, hc, Option.map_some, Option.getD_some, hn]
      exact Binders.on_now hs
    | _ => exact .inl rfl
  small c hc := (hs.each c (Binders.mem_from hc)).2.1
  depth := by
    cases x with
    | term e i d =>
      obtain ⟨c, hc, hn, hd⟩ := hx
      exact ⟨c, hc, hd⟩
    | _ => trivial

/-- Without a binder around that it may name, a value is what it stands for. -/
theorem Tables.WF.here_closed {s : Side} {D : Nat} (hs : s.b.OK tb D) {v : V} (h : s.b.mayBeIn v (tb.isOpen v) = false) :
    tb.here s D (.value v 0) = tb.term v := by
  simp only [Tables.here, Tables.meaning, wf.val_zero]
  refine Tm.close_eq_self _ _ fun x hx => ?_
  have hn := wf.names_term x v hx
  have hle := wf.open_of_names v x hn
  have : s.b.vars.find? (fun c => c.x == x) = none := by
    simp only [List.find?_eq_none, beq_iff_eq]
    rintro c hc rfl
    simp only [Binders.mayBeIn, hle.2 (hs.each c hc).1, Bool.true_and, List.any_eq_false, decide_eq_true_eq] at h
    exact h c hc hle.1
  simp only [Binders.rho, this, Option.map_none]

end

/-- A pair just found equal says so wherever it comes again. -/
theorem Tables.WF.pairOK {tb : Tables} (wf : tb.WF) {a b : Side} {D : Nat} (ha : a.b.OK tb D) (hb : b.b.OK tb D) {x y : At}
    (hx : tb.PlaceOK a D x) (hy : tb.PlaceOK b D y) (h : tb.here a D x = tb.here b D y) :
    tb.PairOK a b (tb.places x a y b D) where
  hasX := hx.has
  hasY := hy.has
  oldX := (tb.fits ha hx).on.le ha
  oldY := (tb.fits hb hy).on.le hb
  same D' fa fb hd := by
    simp only [Tables.places] at fa fb hd ⊢
    rw [wf.here_from ha hx, wf.here_from hb hy] at h
    -- Under as many binders it's what was found.
    by_cases hD : D' = D
    · rw [hD]; exact h
    -- Else both are values: a closure's term comes again under as many, and a term beside a value too.
    cases x with
    | bound i => cases y <;> first | exact h | exact absurd (by simpa [At.byIndex] using hd) hD
    | fixed e sub => cases y <;> first | exact h | exact absurd (by simpa [At.byIndex] using hd) hD
    | term e i d =>
      obtain ⟨c, hc, hn, he⟩ := hx
      obtain ⟨c', hc', he'⟩ := fa.depth
      rw [hc] at hc'
      cases hc'
      exact absurd (he'.symm.trans he) hD
    | value v k =>
      cases y with
      | bound i => exact absurd (by simpa [At.byIndex] using hd) hD
      | fixed e sub => exact absurd (by simpa [At.byIndex] using hd) hD
      | term e i d =>
        obtain ⟨c, hc, hn, he⟩ := hy
        obtain ⟨c', hc', he'⟩ := fb.depth
        rw [hc] at hc'
        cases hc'
        exact absurd (he'.symm.trans he) hD
      | value w l =>
        have small : ∀ {s : Side} {x : At} {ar : Nat}, s.Fits x ar D → s.Fits x ar D' → ∀ z o,
            Binders.rho (s.b.from (s.from x ar)) z = some o → o < D ∧ o < D' := fun h h' z o hz => by
          simp only [Binders.rho, Option.map_eq_some_iff] at hz
          obtain ⟨c, hc, rfl⟩ := hz
          have hc := List.mem_of_find?_eq_some hc
          exact ⟨h.small c hc, h'.small c hc⟩
        exact Tm.close_shift (D := D) (D' := D') (small (tb.fits ha hx) fa) (small (tb.fits hb hy) fb) _ _ 0
          (wf.below_val v k) (wf.below_val w l) h

end KernelKey
