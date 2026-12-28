/-!
# Which modules begin by themselves, asked for one at a time (spec 023 FR120)

A program begins the modules that a file imports without `meta`, those that they import so, and so on. Slean's compiler asks of the few modules
whose code a file uses whether they are among these (`read_unset`, `engines/slean-ir/src/late_modules.rs`). It went through all of them first, thousands in
a file of Mathlib. Now it goes through them the nearest first, and only until the one that is asked for is met (`Begin::has`); the next question goes on
from there.

`asked_is_right`: whatever was asked before, the answer is whether the module begins by itself (`Begins`), as far as it's known what the modules import. And once
the files say what wasn't known (`Begin::look`), it's that by what they say (`looked_is_right`).

| here | in the code |
|---|---|
| `Of` | `Imports::of`, without the `meta` imports; `none` where it says that it doesn't know |
| `State.met`, `State.todo`, `State.unknown` | `Begin::met`, `Begin::todo`, `Begin::unknown` |
| `opened` | what `Begin::has` does with a module that waits |
| `Asks` | `Begin::has`: a question, the state that it leaves behind, and the answer |
| `looked` | `Begin::look` |

A question has an answer, too (`is_answered`). Not here: that what `Imports::of` says is what the module imports.

| here | in the code | as read |
|---|---|---|
| `begun` | `engines/slean-ir/src/late_modules.rs` `Begin::with` | `d195d1be` |
| `opened`, `Asks` | `engines/slean-ir/src/late_modules.rs` `Begin::has` | `54bd303f` |
| `looked` | `engines/slean-ir/src/late_modules.rs` `Begin::look` | `087d8f6d` |
| the questions, and when the files are asked | `engines/slean-ir/src/late_modules.rs` `read_unset` | `7f7a3339` |
-/

namespace BegunModules

variable {M : Type} [DecidableEq M]

/-- What each module imports without `meta`; `none` where nothing says it. -/
abbrev Of (M : Type) := M → Option (List M)

/-- The modules that are come to from `plain` by such imports. -/
inductive Come (of : Of M) (plain : List M) : M → Prop where
  | plain {m : M} (h : m ∈ plain) : Come of plain m
  | next {m k : M} {l : List M} (h : Come of plain m) (o : of m = some l) (i : k ∈ l) : Come of plain k

/-- The module begins by itself, as far as it's known. -/
def Begins (of : Of M) (plain : List M) (m : M) : Prop :=
  Come of plain m ∧ of m ≠ none

/-- `Met`. -/
inductive Met where
  | waits | known | unknown

structure State (M : Type) where
  met : M → Option Met
  todo : List M
  unknown : List M

/-- Each of `l` that isn't met waits from now on. -/
def meet (s : State M) : List M → State M
  | [] => s
  | k :: l =>
    match s.met k with
    | none => meet ⟨fun x => if x = k then some .waits else s.met x, s.todo ++ [k], s.unknown⟩ l
    | some _ => meet s l

/-- The module `m`, which waits, is asked what it imports. -/
def opened (of : Of M) (s : State M) (m : M) : State M :=
  match of m with
  | some l => let s := meet s l; ⟨fun x => if x = m then some .known else s.met x, s.todo, s.unknown⟩
  | none => ⟨fun x => if x = m then some .unknown else s.met x, s.todo, s.unknown ++ [m]⟩

/-- As it begins: the file's own imports wait. -/
def begun (plain : List M) : State M :=
  ⟨fun x => if x ∈ plain then some .waits else none, plain, []⟩

/-- A question whether `m` begins by itself: the state before, the one after, and the answer. -/
inductive Asks (of : Of M) (m : M) : State M → State M → Bool → Prop where
  | known {s} (h : s.met m = some .known) : Asks of m s s true
  | unknown {s} (h : s.met m = some .unknown) : Asks of m s s false
  | nobody {s} (h : s.met m = none) (e : s.todo = []) : Asks of m s s false
  | itself {s s'} {b : Bool} (h : s.met m = some .waits) (r : Asks of m (opened of s m) s' b) : Asks of m s s' b
  | next {s s'} {b : Bool} {k : M} {l : List M} (h : s.met m = none) (e : s.todo = k :: l) (w : s.met k = some .waits)
      (r : Asks of m (opened of ⟨s.met, l, s.unknown⟩ k) s' b) : Asks of m s s' b
  -- one that was asked for itself meanwhile
  | stale {s s'} {b : Bool} {k : M} {l : List M} (h : s.met m = none) (e : s.todo = k :: l) (w : s.met k ≠ some .waits)
      (r : Asks of m ⟨s.met, l, s.unknown⟩ s' b) : Asks of m s s' b

/-- What holds between the questions. -/
structure Right (of : Of M) (plain : List M) (s : State M) : Prop where
  come : ∀ m, s.met m ≠ none → Come of plain m
  known : ∀ m, s.met m = some .known → ∃ l, of m = some l ∧ ∀ k ∈ l, s.met k ≠ none
  unknown : ∀ m, s.met m = some .unknown → of m = none
  begins : ∀ m ∈ plain, s.met m ≠ none
  waits : ∀ m, s.met m = some .waits → m ∈ s.todo
  listed : ∀ m, s.met m = some .unknown → m ∈ s.unknown

theorem begun_is_right (of : Of M) (plain : List M) : Right of plain (begun plain) where
  come m h := by
    simp only [begun] at h
    split at h
    · exact .plain ‹_›
    · exact absurd rfl h
  known m h := by simp only [begun] at h; split at h <;> cases h
  unknown m h := by simp only [begun] at h; split at h <;> cases h
  begins m h := by simp [begun, h]
  waits m h := by
    simp only [begun] at h ⊢
    split at h
    · assumption
    · cases h
  listed m h := by simp only [begun] at h; split at h <;> cases h

/-- What `meet` leaves: what was met is as it was, all of the list is met, what's new waits and is of the list. -/
theorem met_by_meet (l : List M) (s : State M) :
    (∀ x, s.met x ≠ none → (meet s l).met x = s.met x) ∧ (∀ k ∈ l, (meet s l).met k ≠ none) ∧
    (∀ x, s.met x = none → (meet s l).met x ≠ none → x ∈ l ∧ (meet s l).met x = some .waits ∧ x ∈ (meet s l).todo) ∧
    (∀ x ∈ s.todo, x ∈ (meet s l).todo) ∧ (meet s l).unknown = s.unknown := by
  induction l generalizing s with
  | nil => exact ⟨fun _ _ => rfl, by simp, fun x h h' => absurd h h', fun _ h => h, rfl⟩
  | cons k l ih =>
    unfold meet
    split
    next hk =>
      obtain ⟨a, b, c, d, u⟩ := ih ⟨fun x => if x = k then some .waits else s.met x, s.todo ++ [k], s.unknown⟩
      have ne {x : M} (h : s.met x ≠ none) : x ≠ k := fun e => h (e ▸ hk)
      have waits := a k (by simp)
      simp only [ite_true] at waits
      refine ⟨fun x h => ?_, fun x h => ?_, fun x h h' => ?_, fun x h => d x (by simp [h]), u⟩
      · have := a x (by simpa [ne h] using h)
        simpa [ne h] using this
      · rcases List.mem_cons.1 h with rfl | h
        · rw [waits]; simp
        · exact b x h
      · if e : x = k then
          subst e
          exact ⟨by simp, waits, d x (by simp)⟩
        else
          obtain ⟨i, w, t⟩ := c x (by simpa [e] using h) h'
          exact ⟨by simp [i], w, t⟩
    next v hk =>
      obtain ⟨a, b, c, d⟩ := ih s
      refine ⟨a, fun x h => ?_, fun x h h' => ?_, d⟩
      · rcases List.mem_cons.1 h with rfl | h
        · rw [a x (by simp [hk]), hk]; simp
        · exact b x h
      · obtain ⟨i, r⟩ := c x h h'
        exact ⟨by simp [i], r⟩

/-- Asking a module that waits what it imports keeps all of it right. The module may have left the list already. -/
theorem opened_is_right {of : Of M} {plain : List M} {s : State M} {m : M} (come : ∀ m, s.met m ≠ none → Come of plain m)
    (known : ∀ m, s.met m = some .known → ∃ l, of m = some l ∧ ∀ k ∈ l, s.met k ≠ none)
    (unknown : ∀ m, s.met m = some .unknown → of m = none) (begins : ∀ m ∈ plain, s.met m ≠ none)
    (waits : ∀ x, x ≠ m → s.met x = some .waits → x ∈ s.todo) (listed : ∀ m, s.met m = some .unknown → m ∈ s.unknown)
    (w : s.met m = some .waits) : Right of plain (opened of s m) := by
  have cm : Come of plain m := come m (by simp [w])
  unfold opened
  split
  next l hl =>
    obtain ⟨a, b, c, d, u⟩ := met_by_meet l s
    have stays {x : M} (h : s.met x ≠ none) : (if x = m then some Met.known else (meet s l).met x) ≠ none := by
      split
      · simp
      · rw [a x h]; exact h
    have all {x : M} (h : x ∈ l) : (if x = m then some Met.known else (meet s l).met x) ≠ none := by
      split
      · simp
      · exact b x h
    refine ⟨fun x h => ?_, fun x h => ?_, fun x h => ?_, fun x h => stays (begins x h), fun x h => ?_, fun x h => ?_⟩
    · if e : x = m then exact e ▸ cm
      else if hx : s.met x = none then
        simp only [e, ite_false] at h
        exact .next cm hl (c x hx h).1
      else exact come x hx
    · if e : x = m then
        subst e
        exact ⟨l, hl, fun k hk => all hk⟩
      else
        simp only [e, ite_false] at h
        if hx : s.met x = none then
          have := (c x hx (by simp [h])).2.1
          rw [this] at h; cases h
        else
          rw [a x hx] at h
          obtain ⟨l', hl', i⟩ := known x h
          exact ⟨l', hl', fun k hk => stays (i k hk)⟩
    · if e : x = m then simp [e] at h
      else
        simp only [e, ite_false] at h
        if hx : s.met x = none then
          have := (c x hx (by simp [h])).2.1
          rw [this] at h; cases h
        else exact unknown x (by rw [← a x hx]; exact h)
    · if e : x = m then simp [e] at h
      else
        simp only [e, ite_false] at h
        if hx : s.met x = none then exact (c x hx (by simp [h])).2.2
        else exact d x (waits x e (by rw [← a x hx]; exact h))
    · if e : x = m then simp [e] at h
      else
        simp only [e, ite_false] at h
        show x ∈ (meet s l).unknown
        rw [u]
        if hx : s.met x = none then
          have := (c x hx (by simp [h])).2.1
          rw [this] at h; cases h
        else exact listed x (by rw [← a x hx]; exact h)
  next hn =>
    have same {x : M} (e : x ≠ m) : (if x = m then some Met.unknown else s.met x) = s.met x  := by simp [e]
    have stays {x : M} (h : s.met x ≠ none) : (if x = m then some Met.unknown else s.met x) ≠ none := by
      split
      · simp
      · exact h
    refine ⟨fun x h => ?_, fun x h => ?_, fun x h => ?_, fun x h => stays (begins x h), fun x h => ?_, fun x h => ?_⟩
    · if e : x = m then exact e ▸ cm else exact come x (by simpa [same e] using h)
    · if e : x = m then simp [e] at h
      else
        obtain ⟨l, hl, i⟩ := known x (by simpa [same e] using h)
        exact ⟨l, hl, fun k hk => stays (i k hk)⟩
    · if e : x = m then exact e ▸ hn else exact unknown x (by simpa [same e] using h)
    · if e : x = m then simp [e] at h else exact waits x e (by simpa [same e] using h)
    · if e : x = m then simp [e] else simp [listed x (by simpa [same e] using h)]

omit [DecidableEq M] in
/-- Where none waits, all that's come to is met. -/
theorem Right.all_met {of : Of M} {plain : List M} {s : State M} (r : Right of plain s) (e : s.todo = []) {m : M}
    (h : Come of plain m) : s.met m ≠ none := by
  induction h with
  | plain h => exact r.begins _ h
  | @next m k l _ o i ih =>
    match h : s.met m with
    | none => exact absurd h ih
    | some .waits => simpa [e] using r.waits m h
    | some .unknown => simp [r.unknown m h] at o
    | some .known =>
      obtain ⟨l', o', met⟩ := r.known m h
      rw [o] at o'
      cases o'
      exact met k i

/-- **The answer is whether the module begins by itself**, and the next question can go on from the state that's left. -/
theorem asked_is_right {of : Of M} {plain : List M} {m : M} {s s' : State M} {b : Bool} (r : Right of plain s)
    (a : Asks of m s s' b) : Right of plain s' ∧ (b = true ↔ Begins of plain m) := by
  induction a with
  | @known s h =>
    obtain ⟨l, o, _⟩ := r.known m h
    exact ⟨r, by simp [Begins, o, r.come m (by simp [h])]⟩
  | unknown h => exact ⟨r, by simp [Begins, r.unknown m h]⟩
  | nobody h e => exact ⟨r, by simpa [Begins] using fun c => absurd h (r.all_met e c)⟩
  | itself h _ ih => exact ih (opened_is_right r.come r.known r.unknown r.begins (fun x _ => r.waits x) r.listed h)
  | @next s s' b k l h e w _ ih =>
    refine ih (opened_is_right r.come r.known r.unknown r.begins (fun x n h => ?_) r.listed w)
    have := r.waits x h
    rw [e] at this
    exact (List.mem_cons.1 this).resolve_left n
  | @stale s s' b k l h e w _ ih =>
    refine ih ⟨r.come, r.known, r.unknown, r.begins, fun x h => ?_, r.listed⟩
    have := r.waits x h
    rw [e] at this
    exact (List.mem_cons.1 this).resolve_left fun n => w (n ▸ h)

/-- Whether a module is still to be asked what it imports. -/
def ahead (s : State M) (m : M) : Bool :=
  match s.met m with
  | none | some .waits => true
  | _ => false

omit [DecidableEq M] in
theorem fewer {p q : M → Bool} (all : List M) (le : ∀ x, p x = true → q x = true) {m : M} (i : m ∈ all) (a : q m = true) (b : p m = false) :
    all.countP p < all.countP q := by
  induction all with
  | nil => cases i
  | cons k l ih =>
    have := List.countP_mono_left (l := l) (fun x _ => le x)
    rcases List.mem_cons.1 i with rfl | i
    · simp [a, b]; omega
    · have := ih i
      have := le k
      rw [List.countP_cons, List.countP_cons]
      split <;> split <;> simp_all <;> omega

theorem ahead_by_meet (l : List M) (s : State M) (x : M) : ahead (meet s l) x = ahead s x := by
  obtain ⟨a, _, c, _⟩ := met_by_meet l s
  if hx : s.met x = none then
    if h : (meet s l).met x = none then simp [ahead, hx, h] else simp [ahead, hx, (c x hx h).2.1]
  else simp [ahead, a x hx]

/-- Of finitely many, a module fewer is to be asked once one that waits was. -/
theorem ahead_of_opened (of : Of M) (s : State M) {m : M} (w : s.met m = some .waits) {all : List M} (i : m ∈ all) :
    all.countP (ahead (opened of s m)) < all.countP (ahead s) := by
  refine fewer all (fun x h => ?_) i (by simp [ahead, w]) ?_
  · unfold opened at h
    split at h
    next l _ =>
      if e : x = m then simp [ahead, e, w]
      else
        rw [← ahead_by_meet l s x]
        simpa [ahead, e] using h
    next => if e : x = m then simp [ahead, e, w] else simpa [ahead, e] using h
  · unfold opened
    split <;> simp [ahead]

/-- **A question has an answer**, where finitely many modules, `all`, are come to: each is asked once, and each round of the loop asks one or takes one off the list. -/
theorem is_answered {of : Of M} {plain all : List M} (fin : ∀ m, Come of plain m → m ∈ all) (m : M) (s : State M)
    (come : ∀ m, s.met m ≠ none → Come of plain m) : ∃ s' b, Asks of m s s' b := by
  have opens {s : State M} {k : M} (come : ∀ m, s.met m ≠ none → Come of plain m) (w : s.met k = some .waits) :
      ∀ x, (opened of s k).met x ≠ none → Come of plain x := by
    intro x h
    have ck : Come of plain k := come k (by simp [w])
    unfold opened at h
    split at h
    next l hl =>
      if e : x = k then exact e ▸ ck
      else if hx : s.met x = none then
        simp only [e, ite_false] at h
        exact .next ck hl ((met_by_meet l s).2.2.1 x hx h).1
      else exact come x hx
    next => if e : x = k then exact e ▸ ck else exact come x (by simpa [e] using h)
  match h : s.met m with
  | some .known => exact ⟨s, true, .known h⟩
  | some .unknown => exact ⟨s, false, .unknown h⟩
  | some .waits =>
    have := ahead_of_opened of s h (fin m (come m (by simp [h])))
    obtain ⟨s', b, r⟩ := is_answered fin m (opened of s m) (opens come h)
    exact ⟨s', b, .itself h r⟩
  | none =>
    match e : s.todo with
    | [] => exact ⟨s, false, .nobody h e⟩
    | k :: l =>
      if w : s.met k = some .waits then
        have := ahead_of_opened of ⟨s.met, l, s.unknown⟩ (m := k) w (fin k (come k (by simp [w])))
        have : ahead (⟨s.met, l, s.unknown⟩ : State M) = ahead s := rfl
        obtain ⟨s', b, r⟩ := is_answered fin m (opened of ⟨s.met, l, s.unknown⟩ k) (opens (s := ⟨s.met, l, s.unknown⟩) come w)
        exact ⟨s', b, .next h e w r⟩
      else
        have : ahead (⟨s.met, l, s.unknown⟩ : State M) = ahead s := rfl
        obtain ⟨s', b, r⟩ := is_answered fin m ⟨s.met, l, s.unknown⟩ come
        exact ⟨s', b, .stale h e w r⟩
termination_by (all.countP (ahead s), s.todo.length)
decreasing_by all_goals simp_wf; simp_all [Prod.lex_def]

/-- Any number of questions, one after the other, each with its answer. -/
inductive AllAsked (of : Of M) : State M → List (M × Bool) → State M → Prop where
  | done {s} : AllAsked of s [] s
  | one {s s' s''} {m : M} {b : Bool} {l : List (M × Bool)} (a : Asks of m s s' b) (r : AllAsked of s' l s'') : AllAsked of s ((m, b) :: l) s''

theorem all_asked_are_right {of : Of M} {plain : List M} {s s' : State M} {l : List (M × Bool)} (r : Right of plain s)
    (a : AllAsked of s l s') : Right of plain s' ∧ ∀ q ∈ l, (q.2 = true ↔ Begins of plain q.1) := by
  induction a with
  | done => exact ⟨r, by simp⟩
  | one a _ ih =>
    obtain ⟨r', h⟩ := asked_is_right r a
    obtain ⟨r'', h'⟩ := ih r'
    exact ⟨r'', fun q i => (List.mem_cons.1 i).elim (fun e => e ▸ h) (h' q)⟩

/-- The files are asked from now on, too: `more` in place of `of`. Those of which nothing said what they import wait again. -/
def looked (s : State M) : State M :=
  ⟨fun x => if x ∈ s.unknown then some .waits else s.met x, s.todo ++ s.unknown, []⟩

/-- **What the files add keeps it right**, where they say the same of the modules that were known. -/
theorem looked_is_right {of more : Of M} {plain : List M} {s : State M} (r : Right of plain s)
    (same : ∀ m l, of m = some l → more m = some l) (none_other : ∀ m ∈ s.unknown, s.met m = some .unknown) : Right more plain (looked s) := by
  have met {x : M} : (looked s).met x ≠ none ↔ s.met x ≠ none := by
    simp only [looked]
    split
    · simp [none_other x ‹_›]
    · exact Iff.rfl
  have come {x : M} (h : Come of plain x) : Come more plain x := by
    induction h with
    | plain h => exact .plain h
    | next _ o i ih => exact .next ih (same _ _ o) i
  refine ⟨fun m h => come (r.come m (met.1 h)), fun m h => ?_, fun m h => ?_, fun m h => met.2 (r.begins m h), fun m h => ?_, fun m h => ?_⟩
  · simp only [looked] at h
    split at h
    · cases h
    · obtain ⟨l', o, i⟩ := r.known m h
      exact ⟨l', same _ _ o, fun k hk => met.2 (i k hk)⟩
  · simp only [looked] at h
    split at h
    · cases h
    · exact absurd (r.listed m h) ‹_›
  · simp only [looked, List.mem_append] at h ⊢
    split at h
    · exact .inr ‹_›
    · exact .inl (r.waits m h)
  · simp only [looked] at h
    split at h
    · cases h
    · exact absurd (r.listed m h) ‹_›

/-- What's on the list of those of which nothing says what they import is that. -/
def Told (s : State M) : Prop := ∀ m ∈ s.unknown, s.met m = some .unknown

theorem opened_told {of : Of M} {s : State M} {m : M} (t : Told s) (w : s.met m = some .waits) : Told (opened of s m) := by
  intro x h
  unfold opened at h ⊢
  split at h
  next l _ =>
    obtain ⟨a, _, _, _, u⟩ := met_by_meet l s
    simp only at h ⊢
    rw [u] at h
    have hx := t x h
    have e : x ≠ m := fun e => by rw [e, w] at hx; cases hx
    simp [e, a x (by simp [hx]), hx]
  next =>
    if e : x = m then simp [e]
    else
      have : x ∈ s.unknown := by simpa [e] using h
      simp [e, t x this]

theorem asked_told {of : Of M} {m : M} {s s' : State M} {b : Bool} (a : Asks of m s s' b) (t : Told s) : Told s' := by
  induction a with
  | known | unknown | nobody => exact t
  | itself h _ ih => exact ih (opened_told t h)
  | next h e w _ ih => exact ih (opened_told (s := ⟨_, _, _⟩) t w)
  | stale h e w _ ih => exact ih t

theorem all_asked_told {of : Of M} {s s' : State M} {l : List (M × Bool)} (a : AllAsked of s l s') (t : Told s) : Told s' := by
  induction a with
  | done => exact t
  | one a _ ih => exact ih (asked_told a t)

/-- `read_unset` asks from the file's own imports on; and where a module is left, all of it again, with the files. -/
theorem read_unset_asks_rightly {of more : Of M} {plain : List M} {first second : List (M × Bool)} {s s' : State M}
    (same : ∀ m l, of m = some l → more m = some l) (a : AllAsked of (begun plain) first s) (b : AllAsked more (looked s) second s') :
    (∀ q ∈ first, (q.2 = true ↔ Begins of plain q.1)) ∧ ∀ q ∈ second, (q.2 = true ↔ Begins more plain q.1) :=
  have ⟨r, h⟩ := all_asked_are_right (begun_is_right of plain) a
  ⟨h, (all_asked_are_right (looked_is_right r same (all_asked_told a (by simp [Told, begun]))) b).2⟩

namespace Controls

/-- Four modules: the file imports 0, which imports 1, and 2 imports 3. -/
def of : Of Nat
  | 0 => some [1]
  | 1 => some []
  | 2 => some [3]
  | _ => some []

/-- Whoever took the list's end for the answer without asking those that wait, after a question that took one off the list out of its turn, would say that a
module doesn't begin that does. -/
theorem a_module_that_waits_is_asked : ∃ s : State Nat, s.todo = [] ∧ s.met 1 = none ∧ (∀ m, s.met m ≠ none → Come of [0] m) ∧ Begins of [0] 1 :=
  ⟨⟨fun x => if x = 0 then some .waits else none, [], []⟩, rfl, rfl,
    fun m h => by
      simp only at h
      split at h
      · subst m; exact .plain (by simp)
      · exact absurd rfl h,
    .next (.plain (List.mem_singleton.2 rfl)) rfl (by simp), by simp [of]⟩

end Controls

#print axioms read_unset_asks_rightly
#print axioms is_answered
#print axioms Controls.a_module_that_waits_is_asked

end BegunModules
