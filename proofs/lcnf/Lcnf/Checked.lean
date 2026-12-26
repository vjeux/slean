import Lcnf.Rules

/-!
# There are functions that check what the types say

`Tables.Fit` takes two kinds of functions for granted that no program has: `Checks P f n` looks whether something is a function that takes `n`
arguments, `OneOf P f cs` whether one of the constructors `cs` made it, and each gives it back. Here are functions that do that, and that see no
more of what they're given than the runtime's functions do (`Fair`).

That there's a program for which everything in `Tables.Fit` is true at once is in `Exists.lean`.
-/

namespace Lcnf
variable {P : Prog}

/-- Whether a value is a function. -/
def T.isFn (P : Prog) : T → Bool
  | .clo _ ps _ => !ps.isEmpty
  | .const f _ _ => (P.ctor f).isNone
  | _ => false

theorem isFn_iff {v} : v.isFn P = true ↔ isFun P v := by
  cases v with
  | clo σ ps b => cases ps <;> simp [T.isFn, isFun]
  | const f => simp [T.isFn, isFun]
  | _ => simp [T.isFn, isFun]

/-- `one n` looks whether what it's given is a function, and `two n` stands for one that's still to be looked at when it has its next argument:
whether it's one that takes `n` more then. -/
structure Checking (P : Prog) (one two : Nat → Glob) : Prop where
  ctor1 n : P.ctor (one n) = Option.none
  ctor2 n : P.ctor (two n) = Option.none
  arity1 n : P.arity (one n) = 1
  arity2 n : P.arity (two n) = 2
  body1 n : P.body (one n) = Option.none
  body2 n : P.body (two n) = Option.none
  ext1 n as : P.ext (one n) as = .ask (as 0) fun v => if v.isFn P then if n = 0 then v else .const (two n) 1 fun _ => v else .none
  ext2 n as : P.ext (two (n + 1)) as = .next (.const (one n) 1 fun _ => .app (as 0) 1 fun _ => as 1)

section
variable {one two : Nat → Glob} (h : Checking P one two)
include h

/-- What `one n` gives for the function `u`. -/
theorem Checking.held {n u} (hu : Gives P u u) : Gives P (.const (two n) 1 fun _ => u) (.const (two n) 1 fun _ => u) :=
  gives_iff.mpr ⟨fun _ _ => ⟨u, hu⟩, by rw [frame_fn (h.ctor2 n), h.arity2 n, ite_eq_left (by omega)]⟩

theorem Checking.gives {n as v} : Gives P (.const (one n) 1 as) v ↔
    ∃ u, Gives P (as 0) u ∧ isFun P u ∧ v = if n = 0 then u else .const (two n) 1 fun _ => u := by
  refine gives_iff.trans ?_
  rw [frame_fn (h.ctor1 n), h.arity1 n, ite_eq_right (Nat.lt_irrefl 1), ite_eq_left rfl, h.body1 n, h.ext1 n]
  show Ready P _ ∧ (∃ u, Gives P (cut 1 as 0) u ∧ Gives P (if u.isFn P then _ else _) v) ↔ _
  rw [show cut 1 as 0 = as 0 from ite_eq_left (Nat.zero_lt_one)]
  constructor
  · rintro ⟨_, u, hu, hv⟩
    by_cases f : u.isFn P = true
    · rw [ite_eq_left f] at hv
      refine ⟨u, hu, isFn_iff.mp f, ?_⟩
      by_cases z : n = 0
      · rw [ite_eq_left z] at hv ⊢; exact (hu.self.one hv).symm
      · rw [ite_eq_right z] at hv ⊢; exact ((h.held hu.self).one hv).symm
    · rw [ite_eq_right f] at hv; exact absurd hv not_none
  · rintro ⟨u, hu, f, e⟩
    refine ⟨fun i hi => by rw [show i = 0 from Nat.lt_one_iff.mp hi]; exact ⟨u, hu⟩, u, hu, ?_⟩
    rw [ite_eq_left (isFn_iff.mpr f), e]
    by_cases z : n = 0
    · rw [ite_eq_left z]; exact hu.self
    · rw [ite_eq_right z]; exact h.held hu.self

/-- With one argument more it looks at what that gives. -/
theorem Checking.goes (fair : Fair P) {n u bs} (hu : Gives P u u) (there : ∀ i, i < 1 → Has P (bs i)) :
    Eqv P (.app (.const (two (n + 1)) 1 fun _ => u) 1 bs) (.const (one n) 1 fun _ => .app u 1 bs) := by
  refine (const_app (h.ctor2 _) Nat.zero_lt_one).trans (Eqv.trans (b := .const (one n) 1 fun _ => .app u 1 fun _ => bs 0) (.of_gives fun v => ?_) ?_)
  · refine gives_iff.trans ?_
    rw [frame_fn (h.ctor2 _), h.arity2, ite_eq_right (Nat.lt_irrefl 2), ite_eq_left rfl, h.body2, h.ext2]
    show Ready P _ ∧ Gives P (.const (one n) 1 fun _ => .app (cut 2 _ 0) 1 fun _ => cut 2 _ 1) v ↔ _
    refine ⟨And.right, fun k => ⟨fun i hi => ?_, k⟩⟩
    match i, hi with
    | 0, _ => exact ⟨u, hu⟩
    | 1, _ => exact there 0 Nat.zero_lt_one
  · refine .const fair fun _ _ => ⟨.app fair (.refl _) fun i hi => ?_, .app fair (.refl _) fun i hi => ?_⟩
    all_goals rw [show i = 0 from Nat.lt_one_iff.mp hi]; exact .refl _

omit h in
/-- One argument, and then the others. -/
theorem app_first {t k} {bs : Nat → T} (hk : 1 < k) : Eqv P (.app t k bs) (.app (.app t 1 bs) (k - 1) fun i => bs (1 + i)) := by
  refine Eqv.symm ((app_app (by omega)).trans ?_)
  rw [more_self, show 1 + (k - 1) = k by omega]; exact .refl _

/-- **They check what the types say.** -/
theorem Checking.checks (fair : Fair P) : ∀ n, Checks P (one n) (n + 1)
  | 0 => by
    have value {as v} (hv : Gives P (.const (one 0) 1 as) v) : Gives P (as 0) v ∧ isFun P v := by
      obtain ⟨u, hu, f, e⟩ := h.gives.mp hv
      rw [ite_eq_left rfl] at e
      exact e ▸ ⟨hu, f⟩
    refine { le := .of_gives fun v hv => (value hv).1, takes := ?_, same := ?_, one := ?_, app := ?_ }
    · intro as k bs u hk _ hu
      rw [show k = 0 by omega] at hu
      exact (value (app_none.mp hu)).2
    · intro as t
      refine .of_gives fun v => ⟨fun hv => (value hv).1, fun hv => h.gives.mpr ⟨v, hv, ?_, by rw [ite_eq_left rfl]⟩⟩
      exact t 0 (fun _ => .none) v Nat.zero_lt_one (fun _ h => absurd h (Nat.not_lt_zero _)) (app_none.mpr hv)
    · rintro as _ ⟨u, hu⟩ k bs w hk _ hw
      rw [show k = 0 by omega] at hw
      exact (value hu).1.one (app_none.mp hw) ▸ (value hu).2
    · intro as k bs _ has
      obtain ⟨u, hu⟩ := (app_has has).1
      exact .of_gives fun w => (app_value hu).symm.trans (app_value (value hu).1)
  | n + 1 => by
    have ih := Checking.checks fair n
    have value {as v} (hv : Gives P (.const (one (n + 1)) 1 as) v) : ∃ u, Gives P (as 0) u ∧ isFun P u ∧ v = .const (two (n + 1)) 1 fun _ => u := by
      obtain ⟨u, hu, f, e⟩ := h.gives.mp hv
      exact ⟨u, hu, f, by rwa [ite_eq_right (Nat.succ_ne_zero n)] at e⟩
    -- with one argument more it's the look at what that gives
    have next {as u bs} (hu : Gives P (as 0) u) (f : isFun P u) (there : ∀ i, i < 1 → Has P (bs i)) :
        Eqv P (.app (.const (one (n + 1)) 1 as) 1 bs) (.const (one n) 1 fun _ => .app (as 0) 1 bs) := by
      have hc : Gives P (.const (one (n + 1)) 1 as) (.const (two (n + 1)) 1 fun _ => u) := h.gives.mpr ⟨u, hu, f, by rw [ite_eq_right (Nat.succ_ne_zero n)]⟩
      refine (Eqv.of_gives fun _ => (app_value hc).symm).trans ((h.goes fair hu.self there).trans (.const fair fun _ _ => ?_))
      exact .of_gives fun _ => app_value hu
    have le {as} : Le P (.const (one (n + 1)) 1 as) (as 0) := .fold fun v hv => by
      obtain ⟨u, hu, f, _⟩ := value hv
      refine (Ext.le fair Nat.zero_lt_one {
        old := fun w hw => by obtain ⟨_, _, _, e⟩ := value hw; rw [e]; exact h.ctor2 _
        mid := fun k _ _ p l => absurd l (by omega)
        new := ⟨u, hu, f⟩
        few := fun k _ p l => absurd l (by omega)
        all := fun bs there => (next hu f there).1.trans ih.le }).unfold hv
    refine { le, takes := ?_, same := ?_, one := fun e => absurd e (by omega), app := ?_ }
    · intro as k bs w hk there hw
      obtain ⟨v, hv⟩ := (app_has ⟨w, hw⟩).1
      obtain ⟨u, hu, f, e⟩ := value hv
      have wants : Wants P 1 (.const (two (n + 1)) 1 fun _ => u) := .const (h.ctor2 _) (by rw [h.arity2]) Nat.zero_lt_one fun _ _ => ⟨u, hu.self⟩
      have t : Takes P (n + 1 + 1) (.const (two (n + 1)) 1 fun _ => u) := wants.stage fun cs there => ih.takes.le fair (h.goes fair hu.self there).1
      exact t.le fair (e ▸ hv.le) k bs w hk there hw
    · intro as t
      refine ⟨le, .fold fun u hu => ?_⟩
      have isFun0 {w} (hw : Gives P (as 0) w) : isFun P w :=
        t 0 (fun _ => .none) w (Nat.succ_pos _) (fun _ h => absurd h (Nat.not_lt_zero _)) (app_none.mpr hw)
      have f := isFun0 hu
      refine (Ext.le fair Nat.zero_lt_one {
        old := fun w hw => isFun0 hw
        mid := fun k _ _ p l => absurd l (by omega)
        new := ⟨_, h.gives.mpr ⟨u, hu, f, rfl⟩, by rw [ite_eq_right (Nat.succ_ne_zero n)]; exact h.ctor2 _⟩
        few := fun k _ p l => absurd l (by omega)
        all := fun bs there => (ih.same (as := fun _ => .app (as 0) 1 bs) (Takes.app (k := 1) t)).2.trans (next hu f there).2 }).unfold hu
    · intro as k bs hk has
      obtain ⟨v, hv⟩ := (app_has has).1
      obtain ⟨u, hu, f, _⟩ := value hv
      have there := (app_has has).2
      have e1 : Eqv P (.app (.const (one (n + 1)) 1 as) k bs) (.app (.const (one n) 1 fun _ => .app (as 0) 1 bs) (k - 1) fun i => bs (1 + i)) :=
        (app_first (by omega)).trans (.app fair (next hu f fun i hi => there i (by omega)))
      exact e1.trans ((ih.app (by omega) (e1.has.mp has)).trans (app_first (by omega)).symm)

end

/-- They go by what they're given in no other way than the runtime's functions do (`Fair`). -/
theorem Checking.fair {one two : Nat → Glob} (h : Checking P one two) {R V : T → T → Prop} (p : Parts R) (hV : ∀ v w, V v w → R v w ∧ Head P R v w) {as bs : Nat → T}
    (e : ∀ i, R (as i) (bs i)) (n : Nat) : Steps R V (P.ext (one n) as) (P.ext (one n) bs) ∧ Steps R V (P.ext (two (n + 1)) as) (P.ext (two (n + 1)) bs) := by
  constructor
  · rw [h.ext1, h.ext1]
    refine .ask (e 0) fun v w k => ?_
    obtain ⟨r, hd⟩ := hV v w k
    have same : v.isFn P = w.isFn P := by
      cases hd with
      | lit | erased => rfl
      | ctor => rfl
      | fn hv hw => rw [isFn_iff.mpr hv, isFn_iff.mpr hw]
      | jp => rfl
    rw [same]
    split
    · split
      · exact r
      · exact p.const fun _ _ => r
    · exact p.none
  · rw [h.ext2, h.ext2]
    exact .next (p.const fun _ _ => p.app (e 0) fun _ _ => e 1)

/-! ### Which constructor made it -/

/-- `f` looks whether one of the constructors `cs` made what it's given. -/
structure Sorting (P : Prog) (f : Glob) (cs : List Glob) : Prop where
  ctor : P.ctor f = Option.none
  arity : P.arity f = 1
  body : P.body f = Option.none
  ext as : P.ext f as = .ask (as 0) fun v => if (con P v).any cs.contains then v else .none

theorem Sorting.gives {f cs} (h : Sorting P f cs) {as v} : Gives P (.const f 1 as) v ↔ Gives P (as 0) v ∧ (con P v).any cs.contains = true := by
  refine gives_iff.trans ?_
  rw [frame_fn h.ctor, h.arity, ite_eq_right (Nat.lt_irrefl 1), ite_eq_left rfl, h.body, h.ext]
  show Ready P _ ∧ (∃ u, Gives P (cut 1 as 0) u ∧ Gives P (if (con P u).any cs.contains then u else .none) v) ↔ _
  rw [show cut 1 as 0 = as 0 from ite_eq_left (Nat.zero_lt_one)]
  constructor
  · rintro ⟨_, u, hu, hv⟩
    by_cases c : (con P u).any cs.contains = true
    · rw [ite_eq_left c] at hv; cases hu.self.one hv; exact ⟨hu, c⟩
    · rw [ite_eq_right c] at hv; exact absurd hv not_none
  · rintro ⟨hu, c⟩
    exact ⟨fun i hi => by rw [show i = 0 from Nat.lt_one_iff.mp hi]; exact ⟨v, hu⟩, v, hu, by rw [ite_eq_left c]; exact hu.self⟩

/-- **It checks which constructor made something.** -/
theorem Sorting.oneOf {f cs} (h : Sorting P f cs) : OneOf P f cs where
  same := fun ⟨_, hu⟩ => hu.same (h.gives.mp hu).1
  one := fun ⟨u, hu⟩ => by
    obtain ⟨k, c⟩ := h.gives.mp hu
    cases e : con P u with
    | none => rw [e] at c; cases c
    | some d => rw [e] at c; exact ⟨d, by simpa using c, u, k, e⟩

theorem con_fun {v} (h : isFun P v) : con P v = Option.none := by
  cases v with
  | clo => rfl
  | const f => show (P.ctor f).map _ = _; rw [show P.ctor f = Option.none from h]; rfl
  | _ => cases h

theorem con_head {R v w} (h : Head P R v w) : con P v = con P w := by
  cases h with
  | lit | erased | ctor | jp => rfl
  | fn hv hw => rw [con_fun hv, con_fun hw]

theorem Sorting.fair {f cs} (h : Sorting P f cs) {R V : T → T → Prop} (p : Parts R) (hV : ∀ v w, V v w → R v w ∧ Head P R v w) {as bs : Nat → T}
    (e : ∀ i, R (as i) (bs i)) : Steps R V (P.ext f as) (P.ext f bs) := by
  rw [h.ext, h.ext]
  refine .ask (e 0) fun v w k => ?_
  obtain ⟨r, hd⟩ := hV v w k
  rw [con_head hd]
  split
  · exact r
  · exact p.none

#print axioms Checking.checks
#print axioms Sorting.oneOf
end Lcnf
