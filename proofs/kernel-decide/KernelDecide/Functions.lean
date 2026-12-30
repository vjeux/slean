import KernelDecide.StepsRight
/-!
# What the functions stand for

The kernel's side of the run (`Kernel`), with its terms: a function is a constant at its levels, or a term with the variables that it names and its first arguments (`Whose`).
-/
namespace Rules
variable {O : Type} {E : World O} {T : Theory E}

/-- What a function stands for (`Whose`), with what the maker fixed when it was made: how many arguments it takes, and the variables that its term names (`Function::named`). -/
inductive Fn where
  | const (c ls params : Nat)
  | term (e : Tm) (named : List Nat) (lams : Nat)
  deriving DecidableEq

/-- The variables of a function's term: the `k`-th one that it names is the `k`-th argument. -/
def ofNamed (named : List Nat) (ts : List Tm) (i : Nat) : Tm := match named.idxOf? i with
  | some k => (ts[k]?).getD (.sort 0)
  | none => .sort 0

def Fn.params : Fn → Nat
  | .const _ _ n => n
  | .term _ named lams => named.length + lams

def Fn.least : Fn → Nat
  | .const .. => 0
  | .term _ named _ => named.length

/-- What a function is with some arguments. -/
def Fn.term_ : Fn → List Tm → Tm
  | .const c ls _, ts => (Tm.const c ls).apps ts
  | .term e named _, ts => (e.inst (ofNamed named (ts.take named.length)) 0).apps (ts.drop named.length)

theorem ofNamed_closed {named : List Nat} {ts : List Tm} (h : ∀ t ∈ ts, t.Closed) (i : Nat) : (ofNamed named ts i).Closed := by
  unfold ofNamed; split
  · rename_i k _
    cases hk : ts[k]? with
    | none => trivial
    | some t => exact h t (List.mem_of_getElem? hk)
  · trivial

theorem Fn.term_closed (f : Fn) {ts : List Tm} (h : ∀ t ∈ ts, t.Closed) : (f.term_ ts).Closed := by
  cases f with
  | const c ls _ => exact closed_apps (f := .const c ls) trivial h
  | term e named n => exact closed_apps (Tm.below_inst (ofNamed_closed fun t m => h t (List.mem_of_mem_take m))) fun t m => h t (List.mem_of_mem_drop m)

theorem ofNamed_same {named : List Nat} {ts us : List Tm} (h : All T.Same ts us) (i : Nat) : T.Same (ofNamed named ts i) (ofNamed named us i) := by
  unfold ofNamed; split
  · rename_i k _
    cases hk : ts[k]? with
    | none =>
      have : us[k]? = none := List.getElem?_eq_none (by rw [← h.length]; exact List.getElem?_eq_none_iff.1 hk)
      rw [this]; exact .refl _
    | some t => obtain ⟨u, hu, e⟩ := h.get hk; rw [hu]; exact e
  · exact .refl _

theorem all_take' {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All R as bs) (n : Nat) : All R (as.take n) (bs.take n) := all_take h n

/-! ## The kernel's side -/

/-- `t` equals the constructor `c`, at some levels and as many parameters as it has, with these fields. -/
def isCon (E : World O) (c : Nat) (fs : List CTm) (t : CTm) : Prop := IsC E c (fs.map (·.1)) t.1

/-- A function with equal arguments. -/
theorem fn_same (f : Fn) {ts us : List Tm} (ct : ∀ t ∈ ts, t.Closed) (cu : ∀ t ∈ us, t.Closed) (k : T.ok (f.term_ ts)) (h : All T.Same ts us) : T.Same (f.term_ ts) (f.term_ us) := by
  cases f with
  | const c ls n => exact .apps k (.refl _) h
  | term e named n =>
    exact .apps k (.vars (ofNamed_closed fun t m => ct t (List.mem_of_mem_take m)) (ofNamed_closed fun t m => cu t (List.mem_of_mem_take m)) (ofNamed_same (all_take h _))
      (Theory.ok_apps k).1) (all_drop h _)

theorem closed_terms (ts : List CTm) : ∀ t ∈ ts.map (·.1), t.Closed := fun t m => by obtain ⟨u, _, rfl⟩ := List.mem_map.1 m; exact u.2

/-- The run's `Kernel`: closed terms up to the equality of a theory. `terms`: the machine's closed terms, by their numbers; `fns`: its functions, by theirs. -/
def theKernel (T : Theory E) (terms : Nat → CTm) (fns : Nat → Fn) : Kernel CTm Nat where
  ok a := T.ok a.1
  eqv a b := T.Same a.1 b.1
  refl a := .refl _
  symm h := h.symm
  trans h h' := h.trans h'
  ok_eqv h k := h.good k
  app f a := ⟨.app f.1 a.1, closed_app f.2 a.2⟩
  ok_fn := T.fn
  ok_arg := T.arg
  app_eqv k h := .app k h (.refl _)
  num n := ⟨.num n, trivial⟩
  bool b := ⟨.const (E.bool b) E.noLevels, trivial⟩
  term := terms
  isCon := isCon E
  ok_con h k a m := by
    obtain ⟨_, _, _, _, _, _, _, e, _⟩ := h
    rw [e] at k
    exact (Theory.ok_apps k).2 _ (List.mem_append_right _ (List.mem_map.2 ⟨a, m, rfl⟩))
  params f := (fns f).params
  least f := (fns f).least
  fn f ts := ⟨(fns f).term_ (ts.map (·.1)), (fns f).term_closed fun t m => by obtain ⟨u, _, rfl⟩ := List.mem_map.1 m; exact u.2⟩
  fn_app {f as a} l _ := by
    revert l
    generalize fns f = f
    intro l
    apply Subtype.ext
    cases f with
    | const c ls n => simp only [Fn.term_, List.map_append, List.map_cons, List.map_nil, Tm.apps_append]; rfl
    | term e named n =>
      have l' : named.length ≤ (as.map (·.1)).length := by simpa [Fn.least] using l
      simp only [Fn.term_, List.map_append, List.map_cons, List.map_nil]
      rw [List.take_append_of_le_length l', List.drop_append_of_le_length l', Tm.apps_append]
      rfl
  fn_eqv {f as bs} k h := by
    have h' : All T.Same (as.map (·.1)) (bs.map (·.1)) := by
      clear k
      induction h with
      | nil => exact .nil
      | cons r _ ih => exact .cons r ih
    exact fn_same (fns f) (closed_terms as) (closed_terms bs) k h'

theorem theKernel_apps (terms : Nat → CTm) (fns : Nat → Fn) : ∀ (ts : List CTm) (f : CTm), ((theKernel T terms fns).apps f ts).1 = f.1.apps (ts.map (·.1))
  | [], _ => rfl
  | t :: ts, f => theKernel_apps terms fns ts ⟨.app f.1 t.1, closed_app f.2 t.2⟩

/-! ## Functions of a term under an environment -/

theorem idxOf_get {named : List Nat} {i k : Nat} (h : named.idxOf? i = some k) : named[k]? = some i := by
  have := List.findIdx?_eq_some_iff_getElem.1 (by simpa [List.idxOf?] using h)
  obtain ⟨h1, h2, _⟩ := this
  rw [List.getElem?_eq_getElem h1]; simpa using h2

/-- The loose variables of a term are among these. -/
def Tm.NamesOf (named : List Nat) : Nat → Tm → Prop
  | d, .bvar i => i < d ∨ (i - d) ∈ named
  | _, .sort _ | _, .const .. | _, .num _ | _, .str _ => True
  | d, .app f a => f.NamesOf named d ∧ a.NamesOf named d
  | d, .lam t b | d, .pi t b => t.NamesOf named d ∧ b.NamesOf named (d + 1)
  | d, .letE t v b => t.NamesOf named d ∧ v.NamesOf named d ∧ b.NamesOf named (d + 1)
  | d, .proj _ _ x | d, .data _ x => x.NamesOf named d

/-- Only what's put in for these variables matters. -/
theorem Tm.inst_names {named : List Nat} {ρ ρ' : Nat → Tm} (h : ∀ i ∈ named, ρ i = ρ' i) : ∀ {t : Tm} {d : Nat}, t.NamesOf named d → t.inst ρ d = t.inst ρ' d := by
  intro t
  induction t with
  | bvar i =>
    intro d hn
    simp only [Tm.inst]
    split
    · rfl
    · rename_i hi; rcases hn with hn | hn
      · exact absurd hn hi
      · exact h _ hn
  | app f a ihf iha => intro d hn; simp only [Tm.inst, ihf hn.1, iha hn.2]
  | lam t b iht ihb => intro d hn; simp only [Tm.inst, iht hn.1, ihb hn.2]
  | pi t b iht ihb => intro d hn; simp only [Tm.inst, iht hn.1, ihb hn.2]
  | letE t v b iht ihv ihb => intro d hn; simp only [Tm.inst, iht hn.1, ihv hn.2.1, ihb hn.2.2]
  | proj s i x ih => intro d hn; simp only [Tm.inst, ih hn]
  | data m x ih => intro d hn; simp only [Tm.inst, ih hn]
  | _ => intro _ _; rfl

/-- A term under an environment is the function of it on what its variables stand for there (`lift`). -/
theorem lift_right (D : Den) (named env inner : List Nat) {e : Tm} (hn : e.NamesOf inner 0) {ss : List Nat} (h : All (fun i s => slotOf named env i = some s) inner ss)
    (lams : Nat) (more : List Tm) :
    (Fn.term e inner lams).term_ ((ss.map fun s => (D s).1) ++ more) = (e.inst (D.env named env) 0).apps more := by
  have l : (ss.map fun s => (D s).1).length = inner.length := by simp [h.length]
  simp only [Fn.term_]
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega), List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.nil_append]
  rw [Tm.inst_names (ρ := ofNamed inner (ss.map fun s => (D s).1)) (ρ' := D.env named env) (fun i m => ?_) hn]
  unfold ofNamed Den.env
  cases hk : inner.idxOf? i with
  | none => simp [List.idxOf?_eq_none_iff] at hk; exact absurd m hk
  | some k =>
    obtain ⟨s, hs, e'⟩ := h.get (idxOf_get hk)
    simp [hs, e']

end Rules
