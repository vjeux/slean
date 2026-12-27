import KernelLevels.Value

/-!
Lean's canonical forms of universe levels (`Lean.Level.Canonical`, `src/Lean/Level.lean`, v4.38.0), step by step as the module `canonical` of
`engines/slean-kernel/src/level.rs` takes them. A level is the largest of its parts; a part is there only where none of some parameters is 0.
In which order the parameters come changes no answer: the code has the numbers of its store there, and this model its own.

`form_right`: a level's form is the universe that the level is. So two levels of one form are one universe, and one whose parts another one covers
is at most that one (`same_right`, `atMost_right`).
-/

namespace KernelLevels

/-- A parameter, or a metavariable (`var`). -/
abbrev Var := Nat

/-- The parts that are there under one condition. -/
structure Parts where
  number : Nat := 0
  vars : List (Var × Nat) := []
  deriving DecidableEq, Inhabited

/-- A level's parts, by the parameters that must not be 0. -/
abbrev Form := List (List Var × Parts)

/-- `Parts::add` -/
def addPart (v k : Nat) : List (Var × Nat) → List (Var × Nat)
  | [] => [(v, k)]
  | (w, l) :: xs => if w < v then (w, l) :: addPart v k xs else if w = v then (w, max l k) :: xs else (v, k) :: (w, l) :: xs

/-- `with`, for a parameter that isn't there. -/
def insertVar (v : Var) : List Var → List Var
  | [] => [v]
  | x :: xs => if x < v then x :: insertVar v xs else v :: x :: xs

/-- `at`, and what's done to the parts there. -/
def atPath (path : List Var) (f : Parts → Parts) : Form → Form
  | [] => [(path, f {})]
  | (p, x) :: xs => if p = path then (p, f x) :: xs else (p, x) :: atPath path f xs

/-- `add_number` -/
def addNumber (to : Form) (k : Nat) (path : List Var) : Form :=
  if k > 1 ∨ (k = 1 ∧ path = []) then atPath path (fun x => { x with number := max x.number k }) to else to

/-- `add_var`, up to what it does for `u`: the longer path, and the parts. -/
def addVar (to : Form) (v : Var) (k : Nat) (path : List Var) : List Var × Form :=
  let longer := if v ∈ path then path else insertVar v path
  (longer, atPath longer (fun x => { x with vars := addPart v k x.vars }) (if v ∈ path then to else addNumber to k path))

theorem sizeOf_level (l : Level) : 0 < sizeOf l := by cases l <;> simp <;> omega

/-- `add` (of `l`), and `add_imax` (of `imax u l`). -/
def addLevel (u : Option Level) (l : Level) (path : List Var) (k : Nat) (to : Form) : Form :=
  match u, l with
  | _, .zero => addNumber to k path
  | none, .succ l => addLevel none l path (k + 1) to
  | none, .max a b => addLevel none b path k (addLevel none a path k to)
  | none, .imax a b => addLevel (some a) b path k to
  | some u, .succ l => addLevel none (.succ l) path k (addLevel none u path k to)
  | some u, .max a b => addLevel (some u) b path k (addLevel (some u) a path k to)
  | some u, .imax a b => addLevel (some a) b path k (addLevel (some u) b path k to)
  | none, .param n => (addVar to (2 * n) k path).2
  | none, .mvar n => (addVar to (2 * n + 1) k path).2
  | some u, .param n => addLevel none u (addVar to (2 * n) k path).1 k (addVar to (2 * n) k path).2
  | some u, .mvar n => addLevel none u (addVar to (2 * n + 1) k path).1 k (addVar to (2 * n + 1) k path).2
termination_by (match u with | none => 0 | some u => sizeOf u) + sizeOf l
decreasing_by all_goals (try have := sizeOf_level u); simp <;> omega

/-- `within` -/
def within (p q : List Var) : Bool := p.all fun v => decide (v ∈ q)

/-- `most` of `without`: a parameter of a condition is 1 at least. -/
def least (vars : List (Var × Nat)) : Nat := vars.foldr (fun x r => max (x.2 + 1) r) 0

/-- `without` -/
def without (a b : Parts) (isOwn : Bool) : Parts where
  number := if a.number ≤ max (if isOwn then 0 else b.number) (least b.vars) then 0 else a.number
  vars := if isOwn then a.vars else a.vars.filter fun x => !b.vars.any fun y => decide (y.1 = x.1 ∧ x.2 ≤ y.2)

def isEmpty (x : Parts) : Bool := x.number == 0 && x.vars.isEmpty

/-- What `form`'s inner loop leaves of the parts `x` at `p`. -/
def leftOf (p : List Var) (x : Parts) (all : Form) : Parts :=
  all.foldl (fun left e => if within e.1 p then without left e.2 (e.1.length == p.length) else left) x

/-- `form`'s outer loop, before `i` and from there on. -/
def fewer (done : Form) : Form → Form
  | [] => done
  | (p, x) :: rest =>
    let left := leftOf p x (done ++ (p, x) :: rest)
    if isEmpty left then fewer done rest else fewer (done ++ [(p, left)]) rest

/-- `form` -/
def form (l : Level) : Form := fewer [] (addLevel none l [] 0 [])

/-- `same` -/
def same (a b : Form) : Bool := (a.all fun x => decide (x ∈ b)) && b.all fun x => decide (x ∈ a)

/-- `at_most` -/
def atMost (a b : Form) : Bool :=
  a.all fun x => isEmpty ((b.filter fun e => within e.1 x.1).foldl (fun left e => without left e.2 false) x.2)

/-! What they mean. -/

variable (ρ : Values)

def Values.at (v : Var) : Nat := if v % 2 = 0 then ρ.param (v / 2) else ρ.mvar (v / 2)

theorem at_param (n : Nat) : ρ.at (2 * n) = ρ.param n := by simp [Values.at]
theorem at_mvar (n : Nat) : ρ.at (2 * n + 1) = ρ.mvar n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [Values.at, h1, h2]

/-- The largest of them. -/
def largest (f : α → Nat) (xs : List α) : Nat := xs.foldr (fun x r => max (f x) r) 0

theorem le_largest {f : α → Nat} {xs : List α} {x : α} (h : x ∈ xs) : f x ≤ largest f xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [largest, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; simp only [largest] at this; omega

theorem largest_le {f : α → Nat} {xs : List α} {n : Nat} (h : ∀ x ∈ xs, f x ≤ n) : largest f xs ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    simp only [largest, List.foldr_cons]
    have := h y (by simp); have := ih fun x hx => h x (by simp [hx]); simp only [largest] at this; omega

theorem largest_append (f : α → Nat) (xs ys : List α) : largest f (xs ++ ys) = max (largest f xs) (largest f ys) := by
  induction xs with
  | nil => simp [largest]
  | cons x xs ih => simp only [largest, List.cons_append, List.foldr_cons] at *; omega

/-- Whether none of `p` is 0. -/
def Holds (p : List Var) : Prop := ∀ v ∈ p, ρ.at v ≠ 0
instance (p : List Var) : Decidable (Holds ρ p) := inferInstanceAs (Decidable (∀ v ∈ p, ρ.at v ≠ 0))

def ofVars (vars : List (Var × Nat)) : Nat := largest (fun x => ρ.at x.1 + x.2) vars
def ofParts (x : Parts) : Nat := max x.number (ofVars ρ x.vars)
def ofEntry (e : List Var × Parts) : Nat := if Holds ρ e.1 then ofParts ρ e.2 else 0
/-- The universe that a form is. -/
def ofForm (f : Form) : Nat := largest (ofEntry ρ) f

/-- Each part's parameter is one of its condition's. -/
def Good (f : Form) : Prop := ∀ e ∈ f, ∀ x ∈ e.2.vars, x.1 ∈ e.1

theorem ofVars_addPart (v k : Nat) (vars : List (Var × Nat)) : ofVars ρ (addPart v k vars) = max (ofVars ρ vars) (ρ.at v + k) := by
  induction vars with
  | nil => simp [addPart, ofVars, largest]
  | cons x xs ih =>
    obtain ⟨w, l⟩ := x
    simp only [addPart]
    split
    · simp only [ofVars, largest, List.foldr_cons] at *; omega
    · split
      · rename_i e; subst e; simp only [ofVars, largest, List.foldr_cons] at *; omega
      · simp only [ofVars, largest, List.foldr_cons] at *; omega

theorem mem_addPart {v k : Nat} {vars : List (Var × Nat)} {x : Var × Nat} (h : x ∈ addPart v k vars) : x.1 = v ∨ ∃ y ∈ vars, y.1 = x.1 := by
  induction vars with
  | nil => simp [addPart] at h; exact .inl (by rw [h])
  | cons y ys ih =>
    obtain ⟨w, l⟩ := y
    simp only [addPart] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨(w, l), by simp, rfl⟩
      · rcases ih h with h | ⟨y, hy, e⟩
        · exact .inl h
        · exact .inr ⟨y, by simp [hy], e⟩
    · split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr ⟨(w, l), by simp, rfl⟩
        · exact .inr ⟨x, by simp [h], rfl⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl rfl
        · exact .inr ⟨x, h, rfl⟩

theorem mem_insertVar {v x : Var} {p : List Var} : x ∈ insertVar v p ↔ x = v ∨ x ∈ p := by
  induction p with
  | nil => simp [insertVar]
  | cons y ys ih =>
    simp only [insertVar]
    split
    · simp only [List.mem_cons, ih]; constructor <;> (rintro (h | h | h) <;> simp [h])
    · simp

theorem ofForm_atPath {path : List Var} {f : Parts → Parts} {c : Nat} (h : ∀ x, ofParts ρ (f x) = max (ofParts ρ x) c) (to : Form) :
    ofForm ρ (atPath path f to) = max (ofForm ρ to) (if Holds ρ path then c else 0) := by
  induction to with
  | nil =>
    have := h {}
    have e : ofParts ρ {} = 0 := by simp [ofParts, ofVars, largest]
    simp only [atPath, ofForm, largest, List.foldr_cons, List.foldr_nil, ofEntry, this, e]
    split <;> omega
  | cons x xs ih =>
    obtain ⟨p, x⟩ := x
    simp only [atPath]
    split
    · rename_i e; subst e
      simp only [ofForm, largest, List.foldr_cons, ofEntry, h]
      split <;> omega
    · simp only [ofForm, largest, List.foldr_cons] at *; omega

theorem good_atPath {path : List Var} {f : Parts → Parts} (h : ∀ x : Parts, (∀ y ∈ x.vars, y.1 ∈ path) → ∀ y ∈ (f x).vars, y.1 ∈ path) {to : Form}
    (g : Good to) : Good (atPath path f to) := by
  induction to with
  | nil =>
    intro e he
    simp only [atPath, List.mem_singleton] at he
    subst he
    exact h {} (by simp)
  | cons x xs ih =>
    obtain ⟨p, x⟩ := x
    have g1 : ∀ y ∈ x.vars, y.1 ∈ p := g (p, x) (by simp)
    have g2 : Good xs := fun e he => g e (by simp [he])
    simp only [atPath]
    split
    · rename_i e; subst e
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact h x g1
      · exact g2 e he
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact g1
      · exact ih g2 e he

/-- Whoever puts a parameter into a path adds it as a part: so where none of the path is 0, the level is 1 at least. -/
def Begun (to : Form) (path : List Var) : Prop := path ≠ [] → Holds ρ path → 1 ≤ ofForm ρ to

theorem ofForm_addNumber {to : Form} {k : Nat} {path : List Var} (b : Begun ρ to path) :
    ofForm ρ (addNumber to k path) = max (ofForm ρ to) (if Holds ρ path then k else 0) := by
  unfold addNumber
  split
  · exact ofForm_atPath ρ (fun x => by simp only [ofParts]; omega) to
  · rename_i h
    by_cases hp : Holds ρ path
    · simp only [hp, ite_true]
      by_cases k0 : k = 0
      · omega
      · have k1 : k = 1 := by omega
        have := b (fun e => h (.inr ⟨k1, e⟩)) hp
        omega
    · simp [hp]

theorem good_addNumber {to : Form} {k : Nat} {path : List Var} (g : Good to) : Good (addNumber to k path) := by
  unfold addNumber; split
  · exact good_atPath (f := fun x => { x with number := max x.number k }) (fun x h => h) g
  · exact g

theorem addVar_right {to : Form} {v : Var} {k : Nat} {path : List Var} (b : Begun ρ to path) (g : Good to) :
    ofForm ρ (addVar to v k path).2 = max (ofForm ρ to) (if Holds ρ path then ρ.at v + k else 0) ∧
    (Holds ρ (addVar to v k path).1 ↔ Holds ρ path ∧ ρ.at v ≠ 0) ∧ Begun ρ (addVar to v k path).2 (addVar to v k path).1 ∧ Good (addVar to v k path).2 := by
  have there : v ∈ (addVar to v k path).1 := by
    simp only [addVar]; split
    · assumption
    · exact mem_insertVar.2 (.inl rfl)
  have paths : Holds ρ (addVar to v k path).1 ↔ Holds ρ path ∧ ρ.at v ≠ 0 := by
    simp only [addVar]; split
    · rename_i h; exact ⟨fun x => ⟨x, x v h⟩, fun x => x.1⟩
    · constructor
      · intro x; exact ⟨fun w hw => x w (mem_insertVar.2 (.inr hw)), x v (mem_insertVar.2 (.inl rfl))⟩
      · intro x w hw
        rcases mem_insertVar.1 hw with rfl | hw
        · exact x.2
        · exact x.1 w hw
  have value : ofForm ρ (addVar to v k path).2 = max (ofForm ρ to) (if Holds ρ path then ρ.at v + k else 0) := by
    have e : ofForm ρ (addVar to v k path).2 =
        max (ofForm ρ (if v ∈ path then to else addNumber to k path)) (if Holds ρ (addVar to v k path).1 then ρ.at v + k else 0) :=
      ofForm_atPath ρ (fun x => by simp only [ofParts, ofVars_addPart]; omega) _
    rw [e]
    split
    · rename_i h
      by_cases hp : Holds ρ path
      · have := paths.2 ⟨hp, hp v h⟩; simp only [this, hp, ite_true]
      · have : ¬ Holds ρ (addVar to v k path).1 := fun x => hp (paths.1 x).1
        simp only [this, hp, ite_false]
    · rw [ofForm_addNumber ρ b]
      by_cases hp : Holds ρ path
      · by_cases v0 : ρ.at v = 0
        · have : ¬ Holds ρ (addVar to v k path).1 := fun x => (paths.1 x).2 v0
          simp only [this, hp, ite_false, ite_true, v0]; omega
        · have := paths.2 ⟨hp, v0⟩; simp only [this, hp, ite_true]; omega
      · have : ¬ Holds ρ (addVar to v k path).1 := fun x => hp (paths.1 x).1
        simp only [this, hp, ite_false]; omega
  refine ⟨value, paths, fun _ h => ?_, ?_⟩
  · have h := paths.1 h; rw [value]; simp only [h.1, ite_true]; omega
  · refine good_atPath (fun x h y hy => ?_) (by split; exact g; exact good_addNumber g)
    rcases mem_addPart hy with e | ⟨z, hz, e⟩
    · rw [e]; exact there
    · rw [← e]; exact h z hz

/-- What `add` and `add_imax` are asked for. -/
def asked (u : Option Level) (l : Level) : Nat := match u with
  | none => l.eval ρ
  | some u => (Level.imax u l).eval ρ

theorem Begun.more {to to' : Form} {path : List Var} {c : Nat} (b : Begun ρ to path) (h : ofForm ρ to' = max (ofForm ρ to) c) : Begun ρ to' path :=
  fun e hp => by have := b e hp; omega

theorem imax_max (x y z : Nat) : (if max y z = 0 then 0 else max x (max y z)) = max (if y = 0 then 0 else max x y) (if z = 0 then 0 else max x z) := by
  repeat' split
  all_goals omega

theorem imax_imax (x y z : Nat) :
    (if (if z = 0 then 0 else max y z) = 0 then 0 else max x (if z = 0 then 0 else max y z)) =
      max (if z = 0 then 0 else max x z) (if z = 0 then 0 else max y z) := by
  repeat' split
  all_goals omega

theorem addLevel_right (u : Option Level) (l : Level) (path : List Var) (k : Nat) (to : Form) (b : Begun ρ to path) (g : Good to) :
    ofForm ρ (addLevel u l path k to) = max (ofForm ρ to) (if Holds ρ path then asked ρ u l + k else 0) ∧ Good (addLevel u l path k to) := by
  fun_induction addLevel u l path k to with
  | case1 u path k to =>
    refine ⟨?_, good_addNumber g⟩
    rw [ofForm_addNumber ρ b]
    cases u <;> simp [asked, Level.eval]
  | case2 path k to l ih =>
    refine ⟨?_, (ih b g).2⟩
    rw [(ih b g).1]; simp only [asked, Level.eval]; split <;> omega
  | case3 path k to a c ih1 ih2 =>
    have h1 := ih1 b g
    have h2 := ih2 (b.more ρ h1.1) h1.2
    refine ⟨?_, h2.2⟩
    rw [h2.1, h1.1]; simp only [asked, Level.eval]; split <;> omega
  | case4 path k to a c ih => exact ih b g
  | case5 path k to u l ih1 ih2 =>
    have h1 := ih1 b g
    have h2 := ih2 (b.more ρ h1.1) h1.2
    refine ⟨?_, h2.2⟩
    rw [h2.1, h1.1]; simp only [asked, Level.eval]; split <;> simp <;> omega
  | case6 path k to u a c ih1 ih2 =>
    have h1 := ih1 b g
    have h2 := ih2 (b.more ρ h1.1) h1.2
    refine ⟨?_, h2.2⟩
    rw [h2.1, h1.1]
    have e : asked ρ (some u) (.max a c) = max (asked ρ (some u) a) (asked ρ (some u) c) := imax_max ..
    rw [e]; split <;> omega
  | case7 path k to u a c ih1 ih2 =>
    have h1 := ih1 b g
    have h2 := ih2 (b.more ρ h1.1) h1.2
    refine ⟨?_, h2.2⟩
    rw [h2.1, h1.1]
    have e : asked ρ (some u) (.imax a c) = max (asked ρ (some u) c) (asked ρ (some a) c) := imax_imax ..
    rw [e]; split <;> omega
  | case8 path k to n =>
    have h := addVar_right ρ (v := 2 * n) (k := k) b g
    exact ⟨by rw [h.1, at_param]; rfl, h.2.2.2⟩
  | case9 path k to n =>
    have h := addVar_right ρ (v := 2 * n + 1) (k := k) b g
    exact ⟨by rw [h.1, at_mvar]; rfl, h.2.2.2⟩
  | case10 path k to u n ih =>
    have h := addVar_right ρ (v := 2 * n) (k := k) b g
    have i := ih h.2.2.1 h.2.2.2
    refine ⟨?_, i.2⟩
    rw [i.1, h.1]; simp only [asked, Level.eval, h.2.1, at_param]
    by_cases hp : Holds ρ path <;> by_cases v0 : ρ.param n = 0 <;> simp [hp, v0] <;> omega
  | case11 path k to u n ih =>
    have h := addVar_right ρ (v := 2 * n + 1) (k := k) b g
    have i := ih h.2.2.1 h.2.2.2
    refine ⟨?_, i.2⟩
    rw [i.1, h.1]; simp only [asked, Level.eval, h.2.1, at_mvar]
    by_cases hp : Holds ρ path <;> by_cases v0 : ρ.mvar n = 0 <;> simp [hp, v0] <;> omega

/-! What others cover is left out. -/

theorem mem_within {p q : List Var} (h : within p q = true) : ∀ v ∈ p, v ∈ q := by simpa [within] using h

theorem Holds.of_within {p q : List Var} (h : within p q = true) (hq : Holds ρ q) : Holds ρ p := fun v hv => hq v (mem_within h v hv)

theorem isEmpty_right {x : Parts} (h : isEmpty x = true) : ofParts ρ x = 0 := by
  simp only [isEmpty, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  simp [ofParts, ofVars, h.1, h.2, largest]

theorem least_le {p : List Var} {vars : List (Var × Nat)} (h : ∀ y ∈ vars, y.1 ∈ p) (hp : Holds ρ p) : least vars ≤ ofVars ρ vars := by
  induction vars with
  | nil => simp [least, ofVars, largest]
  | cons x xs ih =>
    have h1 := hp x.1 (h x (by simp))
    have h2 := ih fun y hy => h y (by simp [hy])
    simp only [least, ofVars, largest, List.foldr_cons] at *; omega

/-- What's left out is covered: by `b`, or, of its own condition, by its own parameter. -/
theorem without_right {p : List Var} {a b : Parts} {isOwn : Bool} (hb : ∀ y ∈ b.vars, y.1 ∈ p) (hp : Holds ρ p) :
    ofParts ρ (without a b isOwn) ≤ ofParts ρ a ∧
    ofParts ρ a ≤ max (ofParts ρ (without a b isOwn)) (if isOwn then ofVars ρ b.vars else ofParts ρ b) := by
  have l := least_le ρ hb hp
  have n1 : (without a b isOwn).number ≤ a.number := by
    simp only [without]; repeat' split
    all_goals omega
  have n2 : a.number ≤ max (without a b isOwn).number (if isOwn then ofVars ρ b.vars else ofParts ρ b) := by
    simp only [without, ofParts]; repeat' split
    all_goals omega
  have v1 : ofVars ρ (without a b isOwn).vars ≤ ofVars ρ a.vars := by
    refine largest_le fun x hx => le_largest (f := fun x : Var × Nat => ρ.at x.1 + x.2) ?_
    simp only [without] at hx
    split at hx
    · exact hx
    · exact (List.mem_filter.1 hx).1
  have v2 : ofVars ρ a.vars ≤ max (ofVars ρ (without a b isOwn).vars) (if isOwn then ofVars ρ b.vars else ofParts ρ b) := by
    refine largest_le fun x hx => ?_
    cases isOwn with
    | true => have := le_largest (f := fun x => ρ.at x.1 + x.2) hx; simp only [without, ite_true, ofVars] at *; omega
    | false =>
      by_cases c : b.vars.any (fun y => decide (y.1 = x.1 ∧ x.2 ≤ y.2)) = true
      · obtain ⟨y, hy, e⟩ := List.any_eq_true.1 c
        have e := of_decide_eq_true e
        have := le_largest (f := fun x => ρ.at x.1 + x.2) hy
        simp only [ofParts, ofVars, e.1, Bool.false_eq_true, ite_false] at *; omega
      · have hx : x ∈ (without a b false).vars := by
          simp only [without, Bool.false_eq_true, ite_false]; exact List.mem_filter.2 ⟨hx, by simpa using c⟩
        have := le_largest (f := fun x => ρ.at x.1 + x.2) hx
        simp only [ofVars] at *; omega
  simp only [ofParts] at *
  constructor
  · omega
  · split at n2 <;> rename_i o <;> simp only [o, ite_true, Bool.false_eq_true, ite_false] at * <;> omega

theorem good_without {p : List Var} {a b : Parts} {isOwn : Bool} (h : ∀ y ∈ a.vars, y.1 ∈ p) : ∀ y ∈ (without a b isOwn).vars, y.1 ∈ p := by
  intro y hy
  simp only [without] at hy
  split at hy
  · exact h y hy
  · exact h y (List.mem_filter.1 hy).1

theorem without_vars {a b : Parts} {isOwn : Bool} : ofVars ρ a.vars ≤ max (ofVars ρ (without a b isOwn).vars) (if isOwn then 0 else ofVars ρ b.vars) := by
  refine largest_le fun x hx => ?_
  cases isOwn with
  | true => have := le_largest (f := fun x : Var × Nat => ρ.at x.1 + x.2) hx; simp only [without, ite_true, ofVars] at *; omega
  | false =>
    by_cases c : b.vars.any (fun y => decide (y.1 = x.1 ∧ x.2 ≤ y.2)) = true
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.1 c
      have e := of_decide_eq_true e
      have := le_largest (f := fun x : Var × Nat => ρ.at x.1 + x.2) hy
      simp only [ofVars, e.1, Bool.false_eq_true, ite_false] at *; omega
    · have hx : x ∈ (without a b false).vars := by
        simp only [without, Bool.false_eq_true, ite_false]; exact List.mem_filter.2 ⟨hx, by simpa using c⟩
      have := le_largest (f := fun x : Var × Nat => ρ.at x.1 + x.2) hx
      simp only [ofVars] at *; omega

/-- What `form`'s inner loop leaves of `x` at `p`, where all the others together are `c`: what it left out, they or what's left cover. -/
theorem leftOf_right {p : List Var} {x : Parts} {c : Nat} (hp : Holds ρ p) (own : ∀ y ∈ x.vars, y.1 ∈ p) (all : Form)
    (h : ∀ e ∈ all, e = (p, x) ∨ (∀ y ∈ e.2.vars, y.1 ∈ e.1) ∧ ofEntry ρ e ≤ c) (left : Parts)
    (i1 : ofVars ρ x.vars ≤ max (ofVars ρ left.vars) c) (i2 : ofParts ρ x ≤ max (ofParts ρ left) (max c (ofVars ρ x.vars)))
    (i3 : ofParts ρ left ≤ ofParts ρ x) :
    let r := all.foldl (fun left e => if within e.1 p then without left e.2 (e.1.length == p.length) else left) left
    ofParts ρ x ≤ max (ofParts ρ r) c ∧ ofParts ρ r ≤ ofParts ρ x := by
  induction all generalizing left with
  | nil =>
    refine ⟨?_, i3⟩
    have : ofVars ρ left.vars ≤ ofParts ρ left := by simp only [ofParts]; omega
    simp only [List.foldl_nil]; omega
  | cons e es ih =>
    simp only [List.foldl_cons]
    have ih := ih fun e he => h e (by simp [he])
    split
    · rename_i w
      rcases h e (by simp) with rfl | ⟨g, le⟩
      · have r := without_right ρ (a := left) (isOwn := true) own hp
        have v := without_vars ρ (a := left) (b := x) (isOwn := true)
        simp only [beq_self_eq_true, ite_true] at *
        exact ih _ (by omega) (by omega) (by omega)
      · have he := Holds.of_within ρ w hp
        simp only [ofEntry, he, ite_true] at le
        have r := without_right ρ (a := left) (b := e.2) (isOwn := e.1.length == p.length) g he
        have v := without_vars ρ (a := left) (b := e.2) (isOwn := e.1.length == p.length)
        have b : ofVars ρ e.2.vars ≤ ofParts ρ e.2 := by simp only [ofParts]; omega
        refine ih _ ?_ ?_ (by omega)
        · split at v <;> omega
        · have := r.2; split at this <;> omega
    · exact ih left i1 i2 i3

theorem good_leftOf {p : List Var} {x : Parts} (own : ∀ y ∈ x.vars, y.1 ∈ p) (all : Form) : ∀ y ∈ (leftOf p x all).vars, y.1 ∈ p := by
  unfold leftOf
  induction all generalizing x with
  | nil => exact own
  | cons e es ih =>
    simp only [List.foldl_cons]
    refine ih ?_
    split
    · exact good_without own
    · exact own

theorem Good.append {f g : Form} : Good (f ++ g) ↔ Good f ∧ Good g := by
  simp only [Good, List.mem_append, or_imp, forall_and]

theorem ofForm_append (f g : Form) : ofForm ρ (f ++ g) = max (ofForm ρ f) (ofForm ρ g) := largest_append ..

theorem ofForm_cons (e : List Var × Parts) (f : Form) : ofForm ρ (e :: f) = max (ofEntry ρ e) (ofForm ρ f) := rfl

/-- `form`'s outer loop leaves the universe that the form is. -/
theorem fewer_right (done rest : Form) (g : Good (done ++ rest)) : ofForm ρ (fewer done rest) = ofForm ρ (done ++ rest) ∧ Good (fewer done rest) := by
  induction rest generalizing done with
  | nil => rw [List.append_nil] at g ⊢; exact ⟨rfl, g⟩
  | cons e rest ih =>
    obtain ⟨p, x⟩ := e
    obtain ⟨g1, g2⟩ := Good.append.1 g
    have own : ∀ y ∈ x.vars, y.1 ∈ p := g2 (p, x) (by simp)
    have g3 : Good rest := fun e he => g2 e (by simp [he])
    have kept := good_leftOf own (done ++ (p, x) :: rest)
    -- the entry before and after, beside all the others
    have key : max (ofEntry ρ (p, leftOf p x (done ++ (p, x) :: rest))) (max (ofForm ρ done) (ofForm ρ rest)) =
        max (ofEntry ρ (p, x)) (max (ofForm ρ done) (ofForm ρ rest)) := by
      simp only [ofEntry]
      split
      · rename_i hp
        have r := leftOf_right ρ (c := max (ofForm ρ done) (ofForm ρ rest)) hp own (done ++ (p, x) :: rest) (fun e he => by
          rcases List.mem_append.1 he with he | he
          · exact .inr ⟨g1 e he, by have := le_largest (f := ofEntry ρ) he; simp only [ofForm]; omega⟩
          · rcases List.mem_cons.1 he with he | he
            · exact .inl he
            · exact .inr ⟨g3 e he, by have := le_largest (f := ofEntry ρ) he; simp only [ofForm]; omega⟩) x (by omega) (by omega) (by omega)
        simp only [leftOf] at *
        omega
      · rfl
    simp only [fewer]
    split
    · rename_i none
      have z := isEmpty_right ρ none
      have r := ih done (Good.append.2 ⟨g1, g3⟩)
      refine ⟨?_, r.2⟩
      rw [r.1, ofForm_append, ofForm_append, ofForm_cons]
      have : ofEntry ρ (p, leftOf p x (done ++ (p, x) :: rest)) = 0 := by simp only [ofEntry, z]; split <;> rfl
      omega
    · have r := ih (done ++ [(p, leftOf p x (done ++ (p, x) :: rest))]) (by
        rw [List.append_assoc]
        refine Good.append.2 ⟨g1, fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact kept
        · exact g3 e (by simpa using he))
      refine ⟨?_, r.2⟩
      rw [r.1]
      simp only [ofForm_append, ofForm_cons]
      have : ofForm ρ [] = 0 := rfl
      omega

/-- **Theorem.** A level's form is the universe that the level is, whatever its parameters and metavariables stand for. -/
theorem form_right (l : Level) : ofForm ρ (form l) = l.eval ρ := by
  have h := addLevel_right ρ none l [] 0 [] (fun e => absurd rfl e) (fun e he => by cases he)
  rw [form, (fewer_right ρ [] _ h.2).1, List.nil_append, h.1]
  have : Holds ρ [] := fun v hv => by cases hv
  simp [this, asked, ofForm, largest]

theorem good_form (l : Level) : Good (form l) :=
  let ρ : Values := ⟨fun _ => 0, fun _ => 0⟩
  (fewer_right ρ [] _ (addLevel_right ρ none l [] 0 [] (fun e => absurd rfl e) (fun e he => by cases he)).2).2

/-- Two forms with the same parts are one universe. -/
theorem same_right {a b : Form} (h : same a b = true) : ofForm ρ a = ofForm ρ b := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact Nat.le_antisymm (largest_le fun x hx => le_largest (h.1 x hx)) (largest_le fun x hx => le_largest (h.2 x hx))

theorem same_symm (a b : Form) : same a b = same b a := by simp only [same, Bool.and_comm]

/-- A form whose parts another one covers is at most that one. -/
theorem atMost_right {a b : Form} (g : Good b) (h : atMost a b = true) : ofForm ρ a ≤ ofForm ρ b := by
  refine largest_le fun x hx => ?_
  have h := isEmpty_right ρ (List.all_eq_true.1 h x hx)
  simp only [ofEntry]
  split
  · rename_i hp
    have covered (es : Form) (hs : ∀ e ∈ es, e ∈ b ∧ within e.1 x.1 = true) (left : Parts) :
        ofParts ρ left ≤ max (ofParts ρ (es.foldl (fun left e => without left e.2 false) left)) (ofForm ρ b) := by
      induction es generalizing left with
      | nil => simp only [List.foldl_nil]; omega
      | cons e es ih =>
        obtain ⟨he, w⟩ := hs e (by simp)
        have hp := Holds.of_within ρ w hp
        have r := (without_right ρ (a := left) (b := e.2) (isOwn := false) (g e he) hp).2
        have le := le_largest (f := ofEntry ρ) he
        have i := ih (fun e he => hs e (by simp [he])) (without left e.2 false)
        simp only [List.foldl_cons, ofEntry, hp, ite_true, ofForm, Bool.false_eq_true, ite_false] at *
        omega
    have := covered _ (fun e he => List.mem_filter.1 he) x.2
    omega
  · exact Nat.zero_le _

end KernelLevels
