/-!
# What a module's constants rest on (`slean-kernel-lean/src/rests_on.rs`, spec 014 FR99)

`CollectAxioms.collect` (Lean/Util/CollectAxioms.lean) goes from a constant to all that its type and its value name, and from there on. It keeps the array of
the axioms of each that it came by in a tree map, and those of the moment in a tree, into which it puts each such array, name by name. The code has a number for
each name and for each set of axioms, asks its own table first, and works out once what two sets have together. What a constant of the file's own names it
reads from the text that the kernel keeps of that constant.

This file has both walks. `ours_is_lean` proves that they come to the same table and to the same set, for every constant, whatever was asked before, and
however the constants name one another: also in a circle, as an inductive type and its constructors do, where Lean's answer depends on who's asked first.
`constants_are_used` proves that the loop over a text finds the very names that `Expr.getUsedConstants` does for the term that the text stands for, in its
order, for every text, whatever its entries share. `one_list` is why a set has one number, and one array in Lean's order.

## What's taken as given

The text of a constant is what the kernel read of it (`proofs/kernel-said`), its parts before each entry (`Text.terms_below`, `Text.proj_below`); and each constant of
a module is held against its text before the module is written (`TakenIn::check_saved`), so that Lean's objects name the same. Lean's `TreeMap` and `NameSet` are
the map and the set that Lean's library proves them to be: `seen` and `S` here. Lean's function is `partial`: `lean` has a number of steps, and so has `ours`, and
where one ends in so many the other does.

| here | in the code | as read |
|---|---|---|
| `Text.node`, `Loop` | `engines/slean-kernel/src/said.rs` `Text::constants` | `e63f73b6` |
| `World.to`: of the type, of the value, and the constructors | `engines/slean-kernel/src/said.rs` `Said::leads_to` | `a3ef750b` |
| the names in a text, each by its parts | `engines/slean-kernel/src/said.rs` `Text::names` | `7d90d0e5` |
| the same | `engines/slean-kernel/src/said.rs` `NamesOf::get` | `474d77fd` |
| one number for one name | `ports/slean-kernel-lean/src/names.rs` `NamesOnce::number` | `f7c94aa0` |
| the same, by its parts | `ports/slean-kernel-lean/src/names.rs` `NamesOnce::name` | `a44035c6` |
| `ours` | `ports/slean-kernel-lean/src/rests_on.rs` `RestsOn::collect` | `1d4b74a6` |
| `Sets.both` | `ports/slean-kernel-lean/src/rests_on.rs` `Sets::both` | `8fa23a3b` |
| one number for one set (`one_list`) | `ports/slean-kernel-lean/src/rests_on.rs` `Sets::of` | `dbb332ac` |
| `World.own`, `World.to`, by the kernel's text | `ports/slean-kernel-lean/src/environment.rs` `TakenIn::leads_to` | `e2d73afa` |
| the same, by Lean's objects where there's no text | `ports/slean-lean/src/env/collect_axioms.rs` `Report::leads_to` | `d57ec3db` |
| what's written is written only where each constant says what its text does: the list goes by the texts alone for whoever asks that behind it | `ports/slean-lean/src/env/module_data.rs` `Saved::of` | `1b0b2d39` |
| the same: each constant of the bytes, and the list | `ports/slean-kernel-lean/src/environment.rs` `TakenIn::check_saved` | `057ee57b` |
| the `match` in `collect` | `ports/slean-lean/src/env/collect_axioms.rs` `goes_to` | `208a29f6` |
| `World.said`: what an import's module says | `ports/slean-lean/src/env/collect_axioms.rs` `Report::said` | `44939f99` |
| the same | `ports/slean-lean/src/env/collect_axioms.rs` `Report::axioms` | `229e4722` |
| who's asked, one after another with one table, as in Lean's `exportEntriesFnEx` | `ports/slean-lean/src/env/collect_axioms.rs` `entries` | `1155bb48` |
| Lean's order of a set's names | `ports/slean-lean/src/env/collect_axioms.rs` `in_order` | `045c81cb` |
-/

namespace AxiomsOnce

variable {ν : Type} [DecidableEq ν]

/-! ## The constants that a term names, by the kernel's text of it -/

/-- An entry of a text, as far as the constants in it go (`Within`): its parts are entries, by their numbers, 0 for none. -/
inductive Node (ν : Type)
  | nothing
  | const (n : ν)
  | terms (a b c : Nat)
  | proj (s : ν) (e : Nat)

/-- A text: its entries by their numbers, each behind its parts. 0 is none. -/
structure Text (ν : Type) where
  node : Nat → Node ν
  terms_below : ∀ {n a b c}, node n = .terms a b c → n ≠ 0 → a < n ∧ b < n ∧ c < n
  proj_below : ∀ {n s e}, node n = .proj s e → n ≠ 0 → e < n

/-- All constants in the term that the entry `n` stands for, as often as they're there, in the order of `Expr.foldConsts`: a function's before its argument's, a type's before
what's below it, a projection's structure before what it's a part of. -/
def Text.names (t : Text ν) (n : Nat) : List ν :=
  if h : n = 0 then [] else
    match e : t.node n with
    | .nothing => []
    | .const c => [c]
    | .terms a b c =>
      have := t.terms_below e h
      t.names a ++ t.names b ++ t.names c
    | .proj s e' =>
      have := t.proj_below e h
      s :: t.names e'
termination_by n

/-- `foldUnsafe` with `visitedConsts`: each constant once, where it's first. -/
def add (out : List ν) (l : List ν) : List ν := l.foldl (fun out n => if n ∈ out then out else out ++ [n]) out

/-- `Expr.getUsedConstants` -/
def Text.used (t : Text ν) (n : Nat) : List ν := add [] (t.names n)

/-- What the loop in `Text::constants` has: which entries it went to, and the constants so far. -/
structure State (ν : Type) where
  went : List Nat
  all : List ν

def State.mark (s : State ν) (n : Nat) : State ν := { s with went := n :: s.went }
def State.has (s : State ν) (n : ν) : State ν := { s with all := add s.all [n] }

/-- The loop, from what's to do and what there is to what there is at its end. -/
inductive Loop (t : Text ν) : List Nat → State ν → State ν → Prop
  | done {s} : Loop t [] s s
  | known {n todo s s'} : n = 0 ∨ n ∈ s.went → Loop t todo s s' → Loop t (n :: todo) s s'
  | nothing {n todo s s'} : n ≠ 0 → n ∉ s.went → t.node n = .nothing → Loop t todo (s.mark n) s' → Loop t (n :: todo) s s'
  | const {n todo s s' c} : n ≠ 0 → n ∉ s.went → t.node n = .const c → Loop t todo ((s.mark n).has c) s' → Loop t (n :: todo) s s'
  | terms {n todo s s' a b c} : n ≠ 0 → n ∉ s.went → t.node n = .terms a b c → Loop t (a :: b :: c :: todo) (s.mark n) s' → Loop t (n :: todo) s s'
  | proj {n todo s s' c e} : n ≠ 0 → n ∉ s.went → t.node n = .proj c e → Loop t (e :: todo) ((s.mark n).has c) s' → Loop t (n :: todo) s s'

theorem mem_add {out l : List ν} {n : ν} : n ∈ add out l ↔ n ∈ out ∨ n ∈ l := by
  induction l generalizing out with
  | nil => simp [add]
  | cons a l ih =>
    have : add out (a :: l) = add (if a ∈ out then out else out ++ [a]) l := rfl
    rw [this, ih]
    split
    · rename_i h
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h' | h' | h')
        · exact .inl h'
        · exact .inl (h' ▸ h)
        · exact .inr h'
    · simp [or_assoc]

theorem add_append (out l l' : List ν) : add out (l ++ l') = add (add out l) l' := by simp [add]

theorem add_known {out l : List ν} (h : ∀ n ∈ l, n ∈ out) : add out l = out := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : add out (a :: l) = add (if a ∈ out then out else out ++ [a]) l := rfl
    rw [this, ite_eq_left (h a (by simp))]
    exact ih fun n m => h n (by simp [m])

/-- All that it went to, up to the number `k`, has its constants among those that there are. -/
def Told (t : Text ν) (k : Nat) (s : State ν) : Prop := ∀ x ∈ s.went, x ≤ k → ∀ n ∈ t.names x, n ∈ s.all

/-- From `s` to `s'` it went through the entry `n`: with its constants behind those of `s`, and to no entry above it. -/
structure Through (t : Text ν) (n : Nat) (s s' : State ν) : Prop where
  all : s'.all = add s.all (t.names n)
  went : ∀ x ∈ s'.went, x ∈ s.went ∨ x ≤ n
  more : ∀ x ∈ s.went, x ∈ s'.went
  told : Told t n s'

/-- `Loop` goes through what's to be done one after another, each wholly before the next. -/
theorem through (t : Text ν) (n : Nat) : ∀ {todo : List Nat} {s s' : State ν}, Told t n s → Loop t (n :: todo) s s' → ∃ s₁, Through t n s s₁ ∧ Loop t todo s₁ s' := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro todo s s' told run
    have none : n = 0 → t.names n = [] := fun h => by rw [Text.names]; simp [h]
    have nothing : n ≠ 0 → t.node n = .nothing → t.names n = [] := fun ne e => by
      rw [Text.names]; simp only [ne, ↓reduceDIte]; split <;> simp_all
    have const : ∀ {c}, n ≠ 0 → t.node n = .const c → t.names n = [c] := fun ne e => by
      rw [Text.names]; simp only [ne, ↓reduceDIte]; split <;> simp_all
    have terms : ∀ {a b c}, n ≠ 0 → t.node n = .terms a b c → t.names n = t.names a ++ t.names b ++ t.names c := fun ne e => by
      rw [Text.names]; simp only [ne, ↓reduceDIte]; split <;> simp_all
    have proj : ∀ {c e'}, n ≠ 0 → t.node n = .proj c e' → t.names n = c :: t.names e' := fun ne e => by
      rw [Text.names]; simp only [ne, ↓reduceDIte]; split <;> simp_all
    -- one part of it, after others of its parts
    have part : ∀ {a todo s₁ s'}, a < n → (∀ x ∈ s₁.went, x = n ∨ x ∈ s.went ∨ x < n) → (∀ x ∈ s₁.went, x < n → ∀ m ∈ t.names x, m ∈ s₁.all) → Loop t (a :: todo) s₁ s' →
        ∃ s₂, s₂.all = add s₁.all (t.names a) ∧ (∀ x ∈ s₂.went, x = n ∨ x ∈ s.went ∨ x < n) ∧ (∀ x ∈ s₁.went, x ∈ s₂.went) ∧
          (∀ x ∈ s₂.went, x < n → ∀ m ∈ t.names x, m ∈ s₂.all) ∧ Loop t todo s₂ s' := by
      intro a todo s₁ s' lt went told₁ run
      obtain ⟨s₂, th, run⟩ := ih a lt (fun x m l => told₁ x m (Nat.lt_of_le_of_lt l lt)) run
      refine ⟨s₂, th.all, fun x m => ?_, th.more, fun x m l k mk => ?_, run⟩
      · rcases th.went x m with h | h
        · exact went x h
        · exact .inr (.inr (Nat.lt_of_le_of_lt h lt))
      · rcases th.went x m with h | h
        · rw [th.all]; exact mem_add.2 (.inl (told₁ x h l k mk))
        · exact th.told x m h k mk
    -- how it ends: all below it are told, and it is now
    have ends : ∀ {s₂ : State ν}, s₂.all = add s.all (t.names n) → (∀ x ∈ s₂.went, x = n ∨ x ∈ s.went ∨ x < n) → (∀ x ∈ s.went, x ∈ s₂.went) →
        (∀ x ∈ s₂.went, x < n → ∀ m ∈ t.names x, m ∈ s₂.all) → Through t n s s₂ := by
      intro s₂ all went more told₂
      refine ⟨all, fun x m => ?_, more, fun x m l k mk => ?_⟩
      · rcases went x m with h | h | h
        · exact .inr (Nat.le_of_eq h)
        · exact .inl h
        · exact .inr (Nat.le_of_lt h)
      · rcases Nat.lt_or_eq_of_le l with l | e
        · exact told₂ x m l k mk
        · subst e; rw [all]; exact mem_add.2 (.inr mk)
    have marked : ∀ x ∈ (s.mark n).went, x = n ∨ x ∈ s.went ∨ x < n := fun x m => by
      rcases List.mem_cons.1 m with h | h
      · exact .inl h
      · exact .inr (.inl h)
    have marked_told : ∀ x ∈ (s.mark n).went, x < n → ∀ m ∈ t.names x, m ∈ (s.mark n).all := fun x m l k mk => by
      rcases List.mem_cons.1 m with h | h
      · exact absurd h (Nat.ne_of_lt l)
      · exact told x h (Nat.le_of_lt l) k mk
    cases run with
    | known h run =>
      refine ⟨s, ⟨?_, fun x m => .inl m, fun x m => m, told⟩, run⟩
      rcases h with h | h
      · rw [none h]; rfl
      · exact (add_known (told n h (Nat.le_refl _))).symm
    | nothing ne no e run =>
      have names := nothing ne e
      exact ⟨_, ends (by rw [names]; rfl) marked (fun x m => List.mem_cons_of_mem _ m) marked_told, run⟩
    | @const _ _ _ _ c ne no e run =>
      have names := const ne e
      refine ⟨(s.mark n).has c, ends (by rw [names]; rfl) marked (fun x m => List.mem_cons_of_mem _ m) (fun x m l k mk => ?_), run⟩
      exact mem_add.2 (.inl (marked_told x m l k mk))
    | @terms _ _ _ _ a b c ne no e run =>
      have names := terms ne e
      obtain ⟨la, lb, lc⟩ := t.terms_below e ne
      obtain ⟨s₁, all₁, went₁, more₁, told₁, run⟩ := part la marked marked_told run
      obtain ⟨s₂, all₂, went₂, more₂, told₂, run⟩ := part lb went₁ told₁ run
      obtain ⟨s₃, all₃, went₃, more₃, told₃, run⟩ := part lc went₂ told₂ run
      refine ⟨s₃, ends ?_ went₃ (fun x m => more₃ x (more₂ x (more₁ x (List.mem_cons_of_mem _ m)))) told₃, run⟩
      rw [all₃, all₂, all₁, names, add_append, add_append]
      rfl
    | @proj _ _ _ _ c e' ne no e run =>
      have names := proj ne e
      have le := t.proj_below e ne
      obtain ⟨s₁, all₁, went₁, more₁, told₁, run⟩ := part le (s₁ := (s.mark n).has c) marked (fun x m l k mk => mem_add.2 (.inl (marked_told x m l k mk))) run
      refine ⟨s₁, ends ?_ went₁ (fun x m => more₁ x (List.mem_cons_of_mem _ m)) told₁, run⟩
      rw [all₁, names, show c :: t.names e' = [c] ++ t.names e' from rfl, add_append]
      rfl

/-- `Text::constants` gives what `Expr.getUsedConstants` does for the term that the text stands for. -/
theorem constants_are_used (t : Text ν) (n : Nat) (s' : State ν) (run : Loop t [n] ⟨[], []⟩ s') : s'.all = t.used n := by
  obtain ⟨s₁, th, run⟩ := through t n (fun x m => absurd m (by simp)) run
  cases run
  exact th.all

/-! ## What a constant rests on -/

/-- Sets of axioms: `both` is what two have together, `nothing` has none. (A `NameSet` and the sorted array of its names in Lean, a set's number in the code.) -/
class Sets (S : Type) where
  nothing : S
  both : S → S → S
  assoc : ∀ a b c, both (both a b) c = both a (both b c)
  nothing_both : ∀ a, both nothing a = a
  both_nothing : ∀ a, both a nothing = a

variable {S : Type} [Sets S]

/-- Sets of names are such, each by what's in it. -/
instance : Sets (ν → Prop) where
  nothing := fun _ => False
  both a b := fun x => a x ∨ b x
  assoc _ _ _ := funext fun _ => propext or_assoc
  nothing_both a := funext fun x => false_or (a x)
  both_nothing a := funext fun x => or_false (a x)

/-- A set's names in order, each once, are one list: by their numbers in the code, by `Name.lt` in the array that Lean has. -/
theorem one_list {α : Type} (lt : α → α → Prop) (irrefl : ∀ a, ¬lt a a) (trans : ∀ {a b c}, lt a b → lt b c → lt a c) :
    ∀ {l l' : List α}, l.Pairwise lt → l'.Pairwise lt → (∀ x, x ∈ l ↔ x ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, same => absurd ((same b).2 (by simp)) (by simp)
  | a :: _, [], _, _, same => absurd ((same a).1 (by simp)) (by simp)
  | a :: l, b :: l', h, h', same => by
    obtain ⟨before, tail⟩ := List.pairwise_cons.1 h
    obtain ⟨before', tail'⟩ := List.pairwise_cons.1 h'
    have is : a = b := by
      rcases List.mem_cons.1 ((same a).1 (by simp)) with is | after
      · exact is
      · rcases List.mem_cons.1 ((same b).2 (by simp)) with is | after'
        · exact is.symm
        · exact absurd (trans (before b after') (before' a after)) (irrefl a)
    subst is
    have rest : ∀ x, x ∈ l ↔ x ∈ l' := fun x => by
      constructor
      · intro m
        rcases List.mem_cons.1 ((same x).1 (List.mem_cons_of_mem _ m)) with is | m'
        · exact absurd (is ▸ before x m) (irrefl a)
        · exact m'
      · intro m
        rcases List.mem_cons.1 ((same x).2 (List.mem_cons_of_mem _ m)) with is | m'
        · exact absurd (is ▸ before' x m) (irrefl a)
        · exact m'
    rw [one_list lt irrefl trans tail tail' rest]

/-- What `collect` goes by. -/
structure World (ν S : Type) where
  /-- `extFind?`: what's said of a constant without a look at what it's made of. -/
  said : ν → Option S
  /-- `{c}`, if it's an axiom, or nothing. -/
  own : ν → S
  /-- Where it goes from there: the constants of the type, of the value, and the constructors. -/
  to : ν → List ν

def put (seen : ν → Option S) (c : ν) (s : S) : ν → Option S := fun x => if x = c then some s else seen x

/-- One after another, as long as there's an answer. -/
def through' {α σ : Type} (f : α → σ → Option σ) : List α → σ → Option σ
  | [], s => some s
  | a :: l, s => (f a s).bind (through' f l)

/-- `CollectAxioms.collect` (Lean/Util/CollectAxioms.lean), with a number of steps, since Lean's is `partial`: `seen`, and the axioms so far. -/
def lean (w : World ν S) : Nat → ν → (ν → Option S) × S → Option ((ν → Option S) × S)
  | 0, _, _ => none
  | k + 1, c, (seen, axioms) =>
    match w.said c with
    | some s => some (put seen c s, Sets.both axioms s)
    | none => match seen c with
      | some s => some (seen, Sets.both axioms s)
      | none => (through' (lean w k) (w.to c) (put seen c Sets.nothing, w.own c)).map fun (seen, its) => (put seen c its, Sets.both axioms its)

/-- `Report::collect`: `on`, and the set that `c` rests on. -/
def ours (w : World ν S) : Nat → ν → (ν → Option S) → Option ((ν → Option S) × S)
  | 0, _, _ => none
  | k + 1, c, on =>
    match on c with
    | some s => some (on, s)
    | none => match w.said c with
      | some s => some (put on c s, s)
      | none =>
        (through' (fun c (on, its) => (ours w k c on).map fun (on, s) => (on, Sets.both its s)) (w.to c) (put on c Sets.nothing, w.own c)).map
          fun (on, its) => (put on c its, its)

/-- What's known of a constant of which something is said is that. -/
def Right (w : World ν S) (seen : ν → Option S) : Prop := ∀ c s s', w.said c = some s → seen c = some s' → s' = s

omit [Sets S] in
theorem Right.put {w : World ν S} {seen : ν → Option S} (h : Right w seen) {c : ν} {s : S} (is : ∀ s', w.said c = some s' → s = s') : Right w (put seen c s) := by
  intro x a b hx hs
  simp only [AxiomsOnce.put] at hs
  split at hs
  · rename_i e
    subst e
    cases hs
    exact is a hx
  · exact h x a b hx hs

theorem ours_is_lean (w : World ν S) (k : Nat) : ∀ (c : ν) (seen : ν → Option S) (axioms : S), Right w seen →
    lean w k c (seen, axioms) = (ours w k c seen).map (fun (seen, s) => (seen, Sets.both axioms s)) ∧
      ∀ seen' s, ours w k c seen = some (seen', s) → Right w seen' := by
  induction k with
  | zero => exact fun c seen axioms _ => ⟨rfl, fun _ _ h => by cases h⟩
  | succ k ih =>
    intro c seen axioms right
    -- all that it goes to, one after another
    have all : ∀ (l : List ν) (seen : ν → Option S) (its : S), Right w seen →
        through' (lean w k) l (seen, its) = through' (fun c (on, its) => (ours w k c on).map fun (on, s) => (on, Sets.both its s)) l (seen, its) ∧
          ∀ seen' s, through' (fun c (on, its) => (ours w k c on).map fun (on, s) => (on, Sets.both its s)) l (seen, its) = some (seen', s) → Right w seen' := by
      intro l
      induction l with
      | nil => exact fun seen its right => ⟨rfl, fun seen' s h => by cases h; exact right⟩
      | cons a l ihl =>
        intro seen its right
        obtain ⟨same, right'⟩ := ih a seen its right
        simp only [through', same]
        cases e : ours w k a seen with
        | none => exact ⟨rfl, fun _ _ h => by cases h⟩
        | some r => exact ihl r.1 (Sets.both its r.2) (right' r.1 r.2 e)
    cases es : w.said c with
    | some s =>
      cases eo : seen c with
      | some s' =>
        have := right c s s' es eo
        subst this
        have same : put seen c s' = seen := funext fun x => by
          simp only [put]; split
          · rename_i e; rw [e, eo]
          · rfl
        exact ⟨by simp [lean, ours, es, eo, same], fun seen' a h => by simp only [ours, eo] at h; cases h; exact right⟩
      | none =>
        exact ⟨by simp [lean, ours, es, eo], fun seen' a h => by
          simp only [ours, eo, es] at h; cases h; exact right.put fun s' h => by rw [es] at h; exact Option.some.inj h⟩
    | none =>
      cases eo : seen c with
      | some s' => exact ⟨by simp [lean, ours, es, eo], fun seen' a h => by simp only [ours, eo] at h; cases h; exact right⟩
      | none =>
        obtain ⟨same, right'⟩ := all (w.to c) (put seen c Sets.nothing) (w.own c) (right.put fun s' h => by rw [es] at h; cases h)
        constructor
        · simp only [lean, ours, es, eo, same, Option.map_map]
          rfl
        · intro seen' a h
          simp only [ours, es, eo, Option.map_eq_some_iff] at h
          obtain ⟨r, hr, h⟩ := h
          cases h
          exact (right' r.1 r.2 hr).put fun s' h => by rw [es] at h; cases h

end AxiomsOnce

#print axioms AxiomsOnce.constants_are_used
#print axioms AxiomsOnce.one_list
#print axioms AxiomsOnce.ours_is_lean
