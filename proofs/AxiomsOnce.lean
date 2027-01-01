/-!
# What a module's constants rest on (`slean-kernel-lean/src/rests_on.rs`, spec 014 FR99, FR112)

`CollectAxioms.collect` (Lean/Util/CollectAxioms.lean) goes from a constant to all that its type and its value name, and from there on. It keeps the array of
the axioms of each that it came by in a tree map, and those of the moment in a tree, into which it puts each such array, name by name. The code has a number for
each name and for each set of axioms, asks its own table first, and works out once what two sets have together. What a constant of the file's own names it
reads from the text that the kernel keeps of that constant.

This file has both walks. `ours_is_lean` proves that they come to the same table and to the same set, for every constant, whatever was asked before, and
however the constants name one another: also in a circle, as an inductive type and its constructors do, where Lean's answer depends on who's asked first.
`constants_are_used` proves that the loop over a text finds the very names that `Expr.getUsedConstants` does for the term that the text stands for, in its
order, for every text, whatever its entries share. `one_list` is why a set has one number, and one array in Lean's order. The code's own loop has no recursion:
`rounds_are_ours` proves that it ends where the walk with recursion does.

Two ask. Who writes a module, or tells what a constant rests on, goes by the kernel's texts and by Lean's objects. And `leanchecker` goes by a module's files, to hold what the module says
against what follows from its constants. There it isn't enough that the walk is Lean's: in a file that somebody made, two theorems can prove each other, or a proof can be wrong, and of such the walk
says that they rest on nothing. `every_list_is_so`: where all that a walk went into was found right, whichever module it's of, and all of it is in one order, each list of a closure says enough.
`each_by_itself`: so it is where the modules were checked one by one, if each was asked for all that it declares: also for a theorem that an import has, too, whatever its list says of that one.

Then somebody asks `#print axioms` in a file that imports them and that nobody has checked. `a_file_is_told_enough`: what he's told of an imported constant is enough for it, if none of the modules has another constant of that name, or code called so. Where two have it, it need not be: the control behind that theorem is such a case.

## What's taken as given

The text of a constant is what the kernel read of it (`proofs/kernel-said`), its parts before each entry (`Text.terms_below`, `Text.proj_below`); and each constant of
a module is held against its text before the module is written (`TakenIn::check_file`, `TakenIn::check_saved`), so that Lean's objects name the same. Lean's `TreeMap`
and `NameSet` are the map and the set that Lean's library proves them to be: `seen` and `S` here. Lean's function is `partial`: `lean` has a number of steps, and so has
`ours`, and where one ends in so many the other does; `it_ends` says how many are enough.

What was found right follows from what it names (`Follows`): that's the kernel's word. All copies of a theorem that a module sees say the same (`Module.states`), else its import fails. What's unsafe or partial nobody checks, and it may name itself: nothing is claimed of it. No constant that was found right names one, so all of it is one block behind all others (`kin`).

| here | in the code | as read |
|---|---|---|
| `Text.node`, `Loop` | `engines/slean-kernel/src/said.rs` `Text::constants` | `e63f73b6` |
| `World.to`: of the type, of the value, and the constructors | `engines/slean-kernel/src/said.rs` `Said::leads_to` | `a3ef750b` |
| the names in a text, each by its parts | `engines/slean-kernel/src/said.rs` `Text::names` | `7d90d0e5` |
| the same | `engines/slean-kernel/src/said.rs` `NamesOf::get` | `474d77fd` |
| one number for one name | `ports/slean-kernel-lean/src/names.rs` `NamesOnce::number` | `f7c94aa0` |
| the same, by its parts | `ports/slean-kernel-lean/src/names.rs` `NamesOnce::name` | `e265d235` |
| `round`, and `ours` by `rounds_are_ours` | `ports/slean-kernel-lean/src/rests_on.rs` `RestsOn::collect` | `44b2bb5d` |
| `known` | `ports/slean-kernel-lean/src/rests_on.rs` `RestsOn::known` | `939ee8fe` |
| `begins` | `ports/slean-kernel-lean/src/rests_on.rs` `RestsOn::begins` | `f230d6a0` |
| `Sets.both` | `ports/slean-kernel-lean/src/rests_on.rs` `Sets::both` | `8fa23a3b` |
| one number for one set (`one_list`) | `ports/slean-kernel-lean/src/rests_on.rs` `Sets::of` | `dbb332ac` |
| `World.own`, `World.to`, by the kernel's text | `ports/slean-kernel-lean/src/environment.rs` `TakenIn::leads_to` | `e2d73afa` |
| the same, by Lean's objects where there's no text | `ports/slean-lean/src/env/collect_axioms.rs` `Report::leads_to` | `818608be` |
| the list goes by the texts alone, for whoever asks behind it whether each constant says what its text does | `ports/slean-lean/src/env/module_data.rs` `Given::of` | `66432dac` |
| that's asked before a module's own file is written, whichever way it was made | `ports/slean-lean/src/env/module_data.rs` `pack_bytes` | `b0a94a54` |
| and before its official files are | `ports/slean-lean/src/env/module_data.rs` `Given::saved` | `a6a59d52` |
| of the own file: each constant in it, and the list | `ports/slean-kernel-lean/src/environment.rs` `TakenIn::check_file` | `9710cd41` |
| the same: the list | `ports/slean-kernel-lean/src/in_file.rs` `InFile::says_axioms` | `909a09aa` |
| the same: each part's lists of one extension | `ports/slean-kernel-lean/src/in_file.rs` `InFile::lists` | `3da0451d` |
| of the official files: each constant in these, and the list | `ports/slean-kernel-lean/src/environment.rs` `TakenIn::check_saved` | `05b277c8` |
| the `match` in `collect` | `ports/slean-lean/src/env/collect_axioms.rs` `goes_to` | `208a29f6` |
| `World.said`: what an import's module says | `ports/slean-lean/src/env/collect_axioms.rs` `Report::said` | `02cdfdb3` |
| the same | `ports/slean-lean/src/env/collect_axioms.rs` `Report::axioms` | `07074731` |
| who's asked, one after another with one table, as in Lean's `exportEntriesFnEx` | `ports/slean-lean/src/env/collect_axioms.rs` `entries` | `7ea8b5e5` |
| Lean's order of a set's names | `ports/slean-lean/src/env/collect_axioms.rs` `in_order` | `045c81cb` |
| the same of a module's files: who's asked, in the file's order; and `accepted`: each theorem that another module has, too, has to be right by its own proof; and `says`, `sees`: of a `module` all constants are asked, whether they name one that isn't there, and it says something of each that it shows | `ports/slean-frontend/src/leanchecker/lists.rs` `Lists::agree` | `0c91c373` |
| `World.said` there: the list of the module imported first that has it | `ports/slean-frontend/src/leanchecker/lists.rs` `Walk::said_of` | `317a8645` |
| the same: which modules' constants of a name this module has | `ports/slean-frontend/src/leanchecker/lists.rs` `Walk::imported` | `6f308190` |
| the first one of them, and the last, in the order of its imports | `ports/slean-frontend/src/leanchecker/lists.rs` `Walk::by_order` | `cfddd28e` |
| `sees`: a `module` is over `module`s alone | `ports/slean-frontend/src/leanchecker/fast.rs` `is_over_its_kind` | `f5649f1c` |
| `Public`, `Whole`, `Some_`: what a module has of each other one | `ports/slean-frontend/src/leanchecker/fast.rs` `Sees::new` | `5041e89f` |
| the same (`whole_is`, `some_is`), or, if it's no `module`, all that it's over | `ports/slean-frontend/src/leanchecker/fast.rs` `Sees::of` | `94670cfb` |
| `Imported.There`: a constant of one | `ports/slean-frontend/src/leanchecker/fast.rs` `Sees::has` | `97bec541` |
| `Imported.shows`: whether its first part has it | `ports/slean-frontend/src/leanchecker/fast.rs` `named` | `04bc390b` |
| the same, of a pack's rows | `ports/slean-frontend/src/leanchecker/pack.rs` `Package::constants` | `ef3f5f8b` |
| that order, as Lean's `importModulesCore` comes to the end of each module | `ports/slean-frontend/src/leanchecker/lists.rs` `Lists::order_of` | `d1e81ae9` |
| the constant that the environment has, of several modules' | `ports/slean-frontend/src/leanchecker/lists.rs` `Walk::whose` | `a854b2c5` |
| the same, or the module's own: `Module.right` is about this one | `ports/slean-frontend/src/leanchecker/lists.rs` `Walk::goes_to` | `5f7238f2` |
| `World.own`, `World.to` there: the `match` in `collect` | `ports/slean-frontend/src/leanchecker/lists.rs` `leads_to` | `41deb410` |
| all that a walk went into, by the one that it took: those that `Fit` is asked of | `ports/slean-frontend/src/leanchecker/lists.rs` `Walk::leads_to` | `cd779d25` |
| `Fit.right`: none of them names one that isn't there | `ports/slean-frontend/src/leanchecker/lists.rs` `Walk::names_a_missing_one` | `ca4519c4` |
| `Fit.right`: which module's proof of a theorem that several have is checked besides | `ports/slean-frontend/src/leanchecker/fast.rs` `extra_copies` | `6a50c39f` |
| `Fit.right`: of which declarations a run says nothing | `engines/slean-kernel/src/nbe/run.rs` `Run::not_said` | `e901e43f` |
| `Fit.right`: which proofs Lean's replay passes over, so that its yes is none for them | `ports/slean-frontend/src/leanchecker/lists.rs` `check` | `adbba031` |
| the same: which of these a check found right | `ports/slean-frontend/src/leanchecker/fast.rs` `take_right` | `fa076b17` |
| the same: where one is left, the module is refused, and of several that were checked at once each by itself | `ports/slean-frontend/src/leanchecker/fast.rs` `check` | `3b92e842` |
| `Fit.block`, `Fit.behind` | `ports/slean-frontend/src/leanchecker/lists.rs` `Walk::without_order` | `696d3cce` |
| the constants that a term names, in `Expr.getUsedConstants`' order: `Loop` over a store's terms | `engines/slean-term/src/rests_on.rs` `used_constants` | `844085b6` |
| the same over a proof's rows in a pack | `ports/slean-frontend/src/leanchecker/pack.rs` `Rows::named_in_proof` | `9b64775e` |
| the same over its objects in a file | `engines/slean-olean/src/decode.rs` `Decoder::const_refs` | `fcf909d3` |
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

/-! ## Without recursion

A module's constants can name one another in a chain that's longer than a stack is deep. So `RestsOn::collect` keeps the constants that it's in the middle of in a list of its own. -/

/-- A constant that's being gone through (`Open`): what it rests on by those that were gone to from it, and the others. -/
structure Frame (ν S : Type) where
  c : ν
  its : S
  to : List ν

/-- What's known, the constant that's gone through, and those that wait for it, the last one first. -/
structure Machine (ν S : Type) where
  on : ν → Option S
  last : Frame ν S
  waiting : List (Frame ν S)

/-- `RestsOn::known`: what's known by now, and the set of `c` if it's known or said. -/
def known (w : World ν S) (on : ν → Option S) (c : ν) : (ν → Option S) × Option S :=
  match on c with
  | some s => (on, some s)
  | none => match w.said c with
    | some s => (put on c s, some s)
    | none => (on, none)

/-- `RestsOn::begins` -/
def begins (w : World ν S) (on : ν → Option S) (c : ν) (waiting : List (Frame ν S)) : Machine ν S := ⟨put on c Sets.nothing, ⟨c, w.own c, w.to c⟩, waiting⟩

/-- A round of the loop: where it goes on, or what it ends with. -/
def round (w : World ν S) (m : Machine ν S) : Machine ν S ⊕ (ν → Option S) × S :=
  match m.last.to, m.waiting with
  | [], [] => .inr (put m.on m.last.c m.last.its, m.last.its)
  | [], above :: waiting => .inl ⟨put m.on m.last.c m.last.its, { above with its := Sets.both above.its m.last.its }, waiting⟩
  | next :: to, waiting => match known w m.on next with
    | (on, some s) => .inl ⟨on, { m.last with its := Sets.both m.last.its s, to }, waiting⟩
    | (on, none) => .inl (begins w on next ({ m.last with to } :: waiting))

/-- From one round to a later one. -/
inductive Rounds (w : World ν S) : Machine ν S → Machine ν S → Prop
  | here {m} : Rounds w m m
  | next {m m' m''} : round w m = .inl m' → Rounds w m' m'' → Rounds w m m''

theorem Rounds.then {w : World ν S} {a b c : Machine ν S} (h : Rounds w a b) (h' : Rounds w b c) : Rounds w a c := by
  induction h with
  | here => exact h'
  | next r _ ih => exact .next r (ih h')

/-- All that a constant goes to, one after another, if the rounds go through each of them as the walk with recursion does. -/
theorem gathers (w : World ν S) (k : Nat)
    (ih : ∀ (c : ν) (on on' : ν → Option S) (s : S), ours w k c on = some (on', s) → ∀ (last : Frame ν S) (to : List ν) (waiting : List (Frame ν S)),
      Rounds w ⟨on, { last with to := c :: to }, waiting⟩ ⟨on', { last with its := Sets.both last.its s, to := to }, waiting⟩) :
    ∀ (l : List ν) (on : ν → Option S) (its : S) (on' : ν → Option S) (its' : S),
      through' (fun c (on, its) => (ours w k c on).map fun (on, s) => (on, Sets.both its s)) l (on, its) = some (on', its') →
      ∀ (c : ν) (waiting : List (Frame ν S)), Rounds w ⟨on, ⟨c, its, l⟩, waiting⟩ ⟨on', ⟨c, its', []⟩, waiting⟩ := by
  intro l
  induction l with
  | nil => intro on its on' its' h c waiting; cases h; exact .here
  | cons a l ihl =>
    intro on its on' its' h c waiting
    simp only [through'] at h
    cases e : ours w k a on with
    | none => simp [e] at h
    | some r =>
      simp only [e, Option.map_some, Option.bind_some] at h
      exact (ih a on r.1 r.2 e ⟨c, its, []⟩ l waiting).then (ihl r.1 (Sets.both its r.2) on' its' h c waiting)

/-- Where the walk with recursion ends, the rounds come to the same: of a constant that's next, whoever waits. -/
theorem goes_through (w : World ν S) (k : Nat) : ∀ (c : ν) (on on' : ν → Option S) (s : S), ours w k c on = some (on', s) →
    ∀ (last : Frame ν S) (to : List ν) (waiting : List (Frame ν S)),
      Rounds w ⟨on, { last with to := c :: to }, waiting⟩ ⟨on', { last with its := Sets.both last.its s, to := to }, waiting⟩ := by
  induction k with
  | zero => intro c on on' s h; cases h
  | succ k ih =>
    intro c on on' s h last to waiting
    simp only [ours] at h
    cases eo : on c with
    | some s' =>
      simp only [eo, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .next (by simp [round, known, eo]) .here
    | none =>
      cases es : w.said c with
      | some s' =>
        simp only [eo, es, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .next (by simp [round, known, eo, es]) .here
      | none =>
        simp only [eo, es, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine .next (m' := begins w on c ({ last with to } :: waiting)) (by simp [round, known, eo, es]) ?_
        exact (gathers w k ih (w.to c) _ _ r.1 r.2 hr c _).then (.next rfl .here)

/-- **`RestsOn::collect` ends with the table and the set that the walk with recursion comes to**, and so with Lean's (`ours_is_lean`). -/
theorem rounds_are_ours (w : World ν S) (k : Nat) (c : ν) (on on' : ν → Option S) (s : S) (h : ours w k c on = some (on', s)) :
    known w on c = (on', some s) ∨ known w on c = (on, none) ∧ ∃ m, Rounds w (begins w on c []) m ∧ round w m = .inr (on', s) := by
  cases k with
  | zero => cases h
  | succ k =>
    simp only [ours] at h
    cases eo : on c with
    | some s' =>
      simp only [eo, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl (by simp [known, eo])
    | none =>
      cases es : w.said c with
      | some s' =>
        simp only [eo, es, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl (by simp [known, eo, es])
      | none =>
        simp only [eo, es, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨by simp [known, eo, es], _, gathers w k (goes_through w k) (w.to c) _ _ r.1 r.2 hr c [], rfl⟩

/-! ## What's said is so

`ours_is_lean` says that the walk comes to what Lean's comes to. That isn't enough for whoever holds a list against files that anybody can write: where two theorems name one another, each is asked for while
the other one is being gone through, and then the walk says of both that they rest on nothing. So `leanchecker` asks two things more of all that a walk went into, whichever module it's of (`Fit`): that each
proof there was found right, and that they're in one order, each behind what it names. Then what a list says of a constant is enough for it (`every_list_is_so`). -/

/-- What it is for a constant to follow from some axioms, as far as it's asked here. `kin c d`: `c` names `d`, and both are of one block: the types and constructors that are declared together. (Of two such Lean says
all of the one that's asked first, and of the other one only what it names besides. So that's what it is for such a one to follow.) -/
structure Follows (w : World ν (ν → Prop)) (right : ν → Prop) (kin : ν → ν → Prop) (follows : (ν → Prop) → ν → Prop) : Prop where
  /-- More axioms do no harm. -/
  more : ∀ {X Y : ν → Prop} {c}, (∀ x, X x → Y x) → follows X c → follows Y c
  /-- What was found right follows from what all follows from that it names. -/
  right : ∀ {X : ν → Prop} {c}, right c → (∀ x, w.own c x → X x) → (∀ d ∈ w.to c, ¬kin c d → follows X d) → follows X c

/-- What's asked of a constant that a walk went into: it was found right, and it's behind all that it names of which nobody says what it rests on. -/
structure Fit (w : World ν S) (right : ν → Prop) (kin : ν → ν → Prop) (rank : ν → Nat) (c : ν) : Prop where
  right : right c
  block : ∀ d ∈ w.to c, w.said d = none → rank d ≤ rank c
  behind : ∀ d ∈ w.to c, w.said d = none → ¬kin c d → rank d < rank c

omit [Sets S] in
theorem put_there {on : ν → Option S} {c x : ν} {s : S} (h : on x ≠ none) : put on c s x ≠ none := by
  simp only [put]; split
  · exact fun h => nomatch h
  · exact h

/-- What's in the table stays there, if it does for each that's gone to. -/
theorem all_stay (w : World ν S) (k : Nat) (one : ∀ (c : ν) (on on' : ν → Option S) (s : S), ours w k c on = some (on', s) → ∀ x, on x ≠ none → on' x ≠ none) :
    ∀ (l : List ν) (on : ν → Option S) (its : S) (on' : ν → Option S) (its' : S),
      through' (fun c (on, its) => (ours w k c on).map fun (on, s) => (on, Sets.both its s)) l (on, its) = some (on', its') → ∀ x, on x ≠ none → on' x ≠ none := by
  intro l
  induction l with
  | nil => intro on its on' its' h x there; cases h; exact there
  | cons a l ihl =>
    intro on its on' its' h x there
    simp only [through'] at h
    cases e : ours w k a on with
    | none => simp [e] at h
    | some r =>
      simp only [e, Option.map_some, Option.bind_some] at h
      exact ihl r.1 _ on' its' h x (one a on r.1 r.2 e x there)

theorem stays (w : World ν S) (k : Nat) : ∀ (c : ν) (on on' : ν → Option S) (s : S), ours w k c on = some (on', s) → ∀ x, on x ≠ none → on' x ≠ none := by
  induction k with
  | zero => intro c on on' s h; cases h
  | succ k ih =>
    intro c on on' s h x there
    simp only [ours] at h
    cases eo : on c with
    | some s' =>
      simp only [eo, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact there
    | none =>
      cases es : w.said c with
      | some s' =>
        simp only [eo, es, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact put_there there
      | none =>
        simp only [eo, es, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact put_there (all_stay w k ih _ _ _ r.1 r.2 hr x (put_there there))

/-- How many of `all` aren't in the table. -/
def left (all : List ν) (on : ν → Option S) : Nat := (all.filter fun c => (on c).isNone).length

omit [DecidableEq ν] [Sets S] in
theorem left_le (all : List ν) {on on' : ν → Option S} (more : ∀ x, on x ≠ none → on' x ≠ none) : left all on' ≤ left all on := by
  induction all with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [left, List.filter_cons] at ih ⊢
    cases e : on a with
    | none => cases on' a <;> simp <;> omega
    | some s =>
      cases e' : on' a with
      | none => exact absurd e' (more a (by simp [e]))
      | some _ => simpa using ih

omit [Sets S] in
theorem left_put (all : List ν) {on : ν → Option S} {c : ν} (m : c ∈ all) (e : on c = none) (s : S) : left all (put on c s) < left all on := by
  induction all with
  | nil => cases m
  | cons a l ih =>
    have le := left_le l (on := on) (on' := put on c s) fun x h => put_there h
    simp only [left, List.filter_cons] at ih le ⊢
    by_cases is : a = c
    · subst is
      simp only [e, put, ite_true, Option.isNone_some, Option.isNone_none, List.length_cons, Bool.false_eq_true, ite_false]
      simp only [put] at le
      omega
    · have := ih ((List.mem_cons.1 m).resolve_left fun h => is h.symm)
      simp only [put, is, ite_false] at this ⊢
      cases on a <;> simp <;> omega

/-- **The walk ends,** where a constant names none but those of a list: in no more steps than that has constants which aren't in the table, and one. So `ours_is_lean` and `rounds_are_ours` say what comes of each
walk there is. -/
theorem it_ends (w : World ν S) (all : List ν) (closed : ∀ c ∈ all, ∀ d ∈ w.to c, d ∈ all) (k : Nat) :
    ∀ (c : ν) (on : ν → Option S), c ∈ all → left all on < k → ∃ on' s, ours w k c on = some (on', s) := by
  induction k with
  | zero => intro c on m h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro c on m h
    simp only [ours]
    cases eo : on c with
    | some s => exact ⟨_, _, rfl⟩
    | none =>
      cases es : w.said c with
      | some s => exact ⟨_, _, rfl⟩
      | none =>
        have less := left_put all m eo (Sets.nothing : S)
        have each : ∀ (l : List ν) (on : ν → Option S) (its : S), (∀ d ∈ l, d ∈ all) → left all on < k →
            ∃ r, through' (fun c (on, its) => (ours w k c on).map fun (on, s) => (on, Sets.both its s)) l (on, its) = some r := by
          intro l
          induction l with
          | nil => intro on its _ _; exact ⟨_, rfl⟩
          | cons d l ihl =>
            intro on its sub less
            obtain ⟨on', s, e⟩ := ih d on (sub d (by simp)) less
            simp only [through', e, Option.map_some, Option.bind_some]
            exact ihl on' _ (fun d m => sub d (List.mem_cons_of_mem _ m)) (Nat.lt_of_le_of_lt (left_le all (stays w k d on on' s e)) less)
        obtain ⟨r, e⟩ := each (w.to c) (put on c Sets.nothing) (w.own c) (closed c m) (by omega)
        exact ⟨_, _, by rw [e]; rfl⟩

/-- What the walk says of one constant is so, but where it's one of those that are being gone through (`opened`), none of which stands before it in the order. -/
theorem one_is_so (w : World ν (ν → Prop)) (right : ν → Prop) (kin : ν → ν → Prop) (follows : (ν → Prop) → ν → Prop) (rank : ν → Nat) (rules : Follows w right kin follows)
    (said : ∀ c s, w.said c = some s → follows s c) (k : Nat) : ∀ (c : ν) (on on' : ν → Option (ν → Prop)) (s : ν → Prop) (opened : ν → Prop), ours w k c on = some (on', s) →
      (∀ x, on' x ≠ none → w.said x = none → Fit w right kin rank x) → (∀ o, opened o → w.said o = none ∧ (w.said c = none → rank c ≤ rank o)) →
        (∀ x a, on x = some a → follows a x ∨ opened x) → (¬opened c → follows s c) ∧ ∀ x a, on' x = some a → follows a x ∨ opened x := by
  induction k with
  | zero => intro c on on' s opened h; cases h
  | succ k ih =>
    intro c on on' s opened h fit above table
    simp only [ours] at h
    cases eo : on c with
    | some s' =>
      simp only [eo, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun no => (table c s' eo).resolve_right no, table⟩
    | none =>
      cases es : w.said c with
      | some s' =>
        simp only [eo, es, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun _ => said c s' es, fun x a h => ?_⟩
        simp only [put] at h
        split at h
        · rename_i e; cases h; exact .inl (e ▸ said c s' es)
        · exact table x a h
      | none =>
        simp only [eo, es, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have its := fit c (by simp [put]) es
        have open' : ∀ o, opened o ∨ o = c → w.said o = none ∧ rank c ≤ rank o := fun o h => by
          rcases h with h | rfl
          · exact ⟨(above o h).1, (above o h).2 es⟩
          · exact ⟨es, Nat.le_refl _⟩
        -- all that it names, one after another
        have all : ∀ (l : List ν) (on : ν → Option (ν → Prop)) (i : ν → Prop) (on' : ν → Option (ν → Prop)) (i' : ν → Prop), (∀ d ∈ l, d ∈ w.to c) →
            through' (fun c (on, its) => (ours w k c on).map fun (on, s) => (on, Sets.both its s)) l (on, i) = some (on', i') →
              (∀ x, on' x ≠ none → w.said x = none → Fit w right kin rank x) → (∀ x a, on x = some a → follows a x ∨ (opened x ∨ x = c)) →
                (∀ x, i x → i' x) ∧ (∀ d ∈ l, ¬(opened d ∨ d = c) → follows i' d) ∧ ∀ x a, on' x = some a → follows a x ∨ (opened x ∨ x = c) := by
          intro l
          induction l with
          | nil => intro on i on' i' _ h _ table; cases h; exact ⟨fun _ h => h, fun _ m => absurd m (by simp), table⟩
          | cons d l ihl =>
            intro on i on' i' sub h fit table
            simp only [through'] at h
            cases e : ours w k d on with
            | none => simp [e] at h
            | some q =>
              simp only [e, Option.map_some, Option.bind_some] at h
              have later := all_stay w k (stays w k) l q.1 _ on' i' h
              have one := ih d on q.1 q.2 (fun o => opened o ∨ o = c) e (fun x hx => fit x (later x hx))
                (fun o ho => ⟨(open' o ho).1, fun none => Nat.le_trans (its.block d (sub d (by simp)) none) (open' o ho).2⟩) table
              obtain ⟨grows, rest, table'⟩ := ihl q.1 _ on' i' (fun d m => sub d (List.mem_cons_of_mem _ m)) h fit one.2
              refine ⟨fun x hx => grows x (.inl hx), fun x m no => ?_, table'⟩
              rcases List.mem_cons.1 m with rfl | m
              · exact rules.more (fun y hy => grows y (.inr hy)) (one.1 no)
              · exact rest x m no
        obtain ⟨grows, named, table'⟩ := all (w.to c) _ _ r.1 r.2 (fun d m => m) hr (fun x hx => fit x (put_there hx)) fun x a h => by
          simp only [put] at h
          split at h
          · rename_i e; exact .inr (.inr e)
          · exact (table x a h).imp id .inl
        have is : follows r.2 c := rules.right its.right grows fun d m no => named d m fun ho => by
          have none := (open' d ho).1
          exact absurd (its.behind d m none no) (Nat.not_lt.2 (open' d ho).2)
        refine ⟨fun _ => is, fun x a h => ?_⟩
        simp only [put] at h
        split at h
        · rename_i e; cases h; exact .inl (e ▸ is)
        · rename_i ne; exact (table' x a h).imp id fun h => h.resolve_right ne

/-- Whoever holds a module's list against its constants asks for one after another, with one table: all that it has in the end is so. -/
theorem all_is_so (w : World ν (ν → Prop)) (right : ν → Prop) (kin : ν → ν → Prop) (follows : (ν → Prop) → ν → Prop) (rank : ν → Nat) (rules : Follows w right kin follows)
    (said : ∀ c s, w.said c = some s → follows s c) (k : Nat) : ∀ (asked : List ν) (on on' : ν → Option (ν → Prop)),
      through' (fun c on => (ours w k c on).map (·.1)) asked on = some on' → (∀ x, on' x ≠ none → w.said x = none → Fit w right kin rank x) →
        (∀ x a, on x = some a → follows a x) → ∀ x a, on' x = some a → follows a x := by
  intro asked
  induction asked with
  | nil => intro on on' h _ table; cases h; exact table
  | cons c asked ih =>
    intro on on' h fit table
    simp only [through'] at h
    cases e : ours w k c on with
    | none => simp [e] at h
    | some r =>
      simp only [e, Option.map_some, Option.bind_some] at h
      have later : ∀ (l : List ν) (on on' : ν → Option (ν → Prop)), through' (fun c on => (ours w k c on).map (·.1)) l on = some on' → ∀ x, on x ≠ none → on' x ≠ none := by
        intro l
        induction l with
        | nil => intro on on' h x there; cases h; exact there
        | cons a l ihl =>
          intro on on' h x there
          simp only [through'] at h
          cases e : ours w k a on with
          | none => simp [e] at h
          | some q =>
            simp only [e, Option.map_some, Option.bind_some] at h
            exact ihl q.1 on' h x (stays w k a on q.1 q.2 e x there)
      have one := one_is_so w right kin follows rank rules said k c on r.1 r.2 (fun _ => False) e (fun x hx => fit x (later _ _ _ h x hx)) (fun o h => h.elim) fun x a h => .inl (table x a h)
      exact ih r.1 on' h fit fun x a h => (one.2 x a h).resolve_right id

/-- A module, by the walk that its list was held against. `π`: what's asked of a constant, which is what it says, whoever proves it. (Two modules can have one theorem by different proofs. A walk goes by one of them,
and what comes of it is so of the other one, too.) -/
structure Module (ν π : Type) where
  world : World ν (ν → Prop)
  /-- Whether the constant by which the walk goes, of several modules that have the name the one that it took, was found right. -/
  right : ν → Prop
  /-- What it says. -/
  states : ν → π
  kin : ν → ν → Prop
  rank : ν → Nat
  /-- Those that were asked for, one after another, in so many steps, and what there was in the end. -/
  asked : List ν
  steps : Nat
  table : ν → Option (ν → Prop)
  /-- What the module says. -/
  list : ν → Option (ν → Prop)

/-- **What each module of a closure says of a constant is enough for it,** if each list is what its walk comes to by the lists of modules before it (`agrees`, `found`, `says`), and all that a walk went into was
found right and is in one order (`fit`). -/
theorem every_list_is_so {π : Type} (follows : (ν → Prop) → π → Prop) (m : Nat → Module ν π)
    (rules : ∀ i, Follows (m i).world (m i).right (m i).kin fun X c => follows X ((m i).states c))
    (says : ∀ i c s, (m i).world.said c = some s → ∃ j, j < i ∧ (m j).list c = some s ∧ (m i).states c = (m j).states c)
    (found : ∀ i, through' (fun c on => (ours (m i).world (m i).steps c on).map (·.1)) (m i).asked (fun _ => none) = some (m i).table)
    (agrees : ∀ i c s, (m i).list c = some s → (m i).table c = some s)
    (fit : ∀ i c, (m i).table c ≠ none → (m i).world.said c = none → Fit (m i).world (m i).right (m i).kin (m i).rank c) :
    ∀ i c s, (m i).list c = some s → follows s ((m i).states c) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro c s h
    refine all_is_so (m i).world _ (m i).kin _ (m i).rank (rules i) (fun c s h => ?_) (m i).steps (m i).asked _ _ (found i) (fit i) (fun x a h => by cases h) c s (agrees i c s h)
    obtain ⟨j, lt, its, is⟩ := says i c s h
    show follows s ((m i).states c)
    exact is ▸ ih j lt c s its

/-- **The same of modules that were checked one by one.** `whose i c` is the module whose constant `c` the walk of module `i` took, and `own j c` says that this one's was found right when the module `j` was checked. If each module was `accepted` only with all that it declares, then
it's enough that each module's walk took constants that are there (`took`), and all of these in one order (`fit`): nobody has to check two of the modules together. -/
theorem each_by_itself {π : Type} (follows : (ν → Prop) → π → Prop) (m : Nat → Module ν π) (whose : Nat → ν → Nat) (has own : Nat → ν → Prop)
    (is : ∀ i c, own (whose i c) c → (m i).right c) (accepted : ∀ j c, has j c → own j c)
    (took : ∀ i c, (m i).table c ≠ none → (m i).world.said c = none → has (whose i c) c)
    (rules : ∀ i, Follows (m i).world (m i).right (m i).kin fun X c => follows X ((m i).states c))
    (says : ∀ i c s, (m i).world.said c = some s → ∃ j, j < i ∧ (m j).list c = some s ∧ (m i).states c = (m j).states c)
    (found : ∀ i, through' (fun c on => (ours (m i).world (m i).steps c on).map (·.1)) (m i).asked (fun _ => none) = some (m i).table)
    (agrees : ∀ i c s, (m i).list c = some s → (m i).table c = some s)
    (fit : ∀ i c, (m i).table c ≠ none → (m i).world.said c = none → (m i).right c → Fit (m i).world (m i).right (m i).kin (m i).rank c) :
    ∀ i c s, (m i).list c = some s → follows s ((m i).states c) :=
  every_list_is_so follows m rules says found agrees fun i c h k => fit i c h k (is i c (accepted _ _ (took i c h k)))

/-! ## What a file is told that imports them

Nobody has checked a file in which somebody asks `#print axioms`. What it's told of an imported constant is what the list says of the module that Lean finds for the name, the first one imported that has it. Where that one says nothing, Lean's walk goes on from the constant that the environment
has, as far as the file sees. So `leanchecker` asks three things of a `module`: that it says something of all that it shows, that each of its constants names only what it has itself, and that it's over `module`s alone. Then a file is told enough of each constant, where no other module that it's over has one of that name, or code called so (`a_file_is_told_enough`). Where two have it, the list and the
constant can be two modules', and what each of these goes by a third one's: then only whoever checks that file, too, finds whether all of it is in one order. -/

/-- How one module imports another one: by `import all`, by `public import`. -/
structure How where
  all : Bool
  exported : Bool

section
variable (imports : Nat → List (Nat × How))

/-- What's taken of a module where Lean writes the module `m`, by one way from there: whether all of it, or its first part (`importModulesCore.go`: `needsData`, `importAll`; `Takes::at_first`, `Takes::below`). Where several ways lead to it, all of it is taken if it is by one of them. -/
inductive Took (m : Nat) : Nat → Bool → Prop where
  | first {d : Nat} {how : How} (its : (d, how) ∈ imports m) : Took m d how.all
  | next {e d : Nat} {all : Bool} {how : How} (its : Took m e all) (more : (d, how) ∈ imports e) (needs : how.exported = true ∨ all = true) : Took m d (all && how.all)

/-- The three tables of `Sees::new`, each row by those of the modules before it: whom a module shows on, -/
inductive Public : Nat → Nat → Prop where
  | one {m d : Nat} {how : How} (its : (d, how) ∈ imports m) (is : how.exported = true) : Public m d
  | more {m e d : Nat} {how : How} (its : (e, how) ∈ imports m) (is : how.exported = true) (h : Public e d) : Public m d
/-- of whom it has all, -/
inductive Whole : Nat → Nat → Prop where
  | one {m d : Nat} {how : How} (its : (d, how) ∈ imports m) (is : how.all = true) : Whole m d
  | more {m e d : Nat} {how : How} (its : (e, how) ∈ imports m) (is : how.all = true) (h : Whole e d) : Whole m d
/-- and of whom it has the first part at least. -/
inductive Some_ : Nat → Nat → Prop where
  | one {m d : Nat} {how : How} (its : (d, how) ∈ imports m) : Some_ m d
  | shown {m e d : Nat} {how : How} (its : (e, how) ∈ imports m) (h : Public imports e d) : Some_ m d
  | whole {m e d : Nat} {how : How} (its : (e, how) ∈ imports m) (is : how.all = true) (h : Some_ e d) : Some_ m d

variable {imports}

theorem Public.then {m e d : Nat} {how : How} (h : Public imports m e) (its : (d, how) ∈ imports e) (is : how.exported = true) : Public imports m d := by
  induction h with
  | one i a => exact .more i a (.one its is)
  | more i a _ ih => exact .more i a (ih its)

/-- **Whoever has all of a module has all that this one has:** all of whatever it has all of, -/
theorem Whole.goes_on {m i d : Nat} (h : Whole imports m i) (h' : Whole imports i d) : Whole imports m d := by
  induction h with
  | one i a => exact .more i a h'
  | more i a _ ih => exact .more i a (ih h')
/-- and the first part of whatever it has that of. -/
theorem Some_.goes_on {m i d : Nat} (h : Whole imports m i) (h' : Some_ imports i d) : Some_ imports m d := by
  induction h with
  | one i a => exact .whole i a h'
  | more i a _ ih => exact .whole i a (ih h')

theorem Some_.then {m e d : Nat} {how : How} (h : Some_ imports m e) (its : (d, how) ∈ imports e) (is : how.exported = true) : Some_ imports m d := by
  induction h with
  | one i => exact .shown i (.one its is)
  | shown i h => exact .shown i (h.then its is)
  | whole i a _ ih => exact .whole i a (ih its)

theorem Took.before {m e d : Nat} {how : How} {all : Bool} (its : (e, how) ∈ imports m) (is : how.all = true) (h : Took imports e d all) : Took imports m d all := by
  induction h with
  | first i => simpa [is] using Took.next (.first its) i (.inr is)
  | next _ i n ih => exact .next ih i n

/-- The tables say what an import takes: all of a module, -/
theorem whole_is {m d : Nat} : Whole imports m d ↔ Took imports m d true := by
  constructor
  · intro h
    induction h with
    | one i a => exact a ▸ Took.first i
    | more i a _ ih => exact ih.before i a
  · intro h
    generalize e : true = all at h
    induction h with
    | first i => exact .one i e.symm
    | @next _ _ all how _ i _ ih =>
      have := Bool.and_eq_true_iff.mp e.symm
      exact (ih this.1.symm).goes_on (.one i this.2)
/-- **and the first part, at least.** -/
theorem some_is {m d : Nat} : Some_ imports m d ↔ ∃ all, Took imports m d all := by
  constructor
  · have on : ∀ {e d : Nat}, Public imports e d → ∀ {m : Nat} {all : Bool}, Took imports m e all → ∃ all, Took imports m d all := fun h => by
      induction h with
      | one i a => exact fun t => ⟨_, t.next i (.inl a)⟩
      | more i a _ ih => exact fun t => ih (t.next i (.inl a))
    intro h
    induction h with
    | one i => exact ⟨_, .first i⟩
    | shown i h => exact on h (.first i)
    | whole i a _ ih => exact let ⟨all, t⟩ := ih; ⟨all, t.before i a⟩
  · rintro ⟨all, h⟩
    induction h with
    | first i => exact .one i
    | @next _ _ all how t i n ih => cases all with
      | true => exact Some_.goes_on (whole_is.mpr t) (.one i)
      | false => exact ih.then i (n.resolve_right (by simp))
end

/-- What the walk went to, if whatever a constant names is there that somebody goes on from. -/
theorem went_there (w : World ν S) (there : ν → Prop) (names : ∀ c, there c → w.said c = none → ∀ d ∈ w.to c, there d) (k : Nat) :
    ∀ (c : ν) (on on' : ν → Option S) (s : S), ours w k c on = some (on', s) → there c → (∀ x, on x ≠ none → there x) → ∀ x, on' x ≠ none → there x := by
  induction k with
  | zero => intro c on on' s h; cases h
  | succ k ih =>
    intro c on on' s h its old
    have one : ∀ {on : ν → Option S} {s : S}, (∀ x, on x ≠ none → there x) → ∀ x, put on c s x ≠ none → there x := fun old x hx => by
      simp only [put] at hx
      split at hx
      · rename_i e; exact e ▸ its
      · exact old x hx
    simp only [ours] at h
    cases eo : on c with
    | some s' => simp only [eo, Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ old
    | none =>
      cases es : w.said c with
      | some s' => simp only [eo, es, Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ one old
      | none =>
        simp only [eo, es, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, h⟩ := h
        simp only [Prod.mk.injEq] at h
        have all : ∀ (l : List ν) (on : ν → Option S) (i : S) (on' : ν → Option S) (i' : S), (∀ d ∈ l, there d) →
            through' (fun c (on, its) => (ours w k c on).map fun (on, s) => (on, Sets.both its s)) l (on, i) = some (on', i') → (∀ x, on x ≠ none → there x) → ∀ x, on' x ≠ none → there x := by
          intro l
          induction l with
          | nil => intro on i on' i' _ h old; cases h; exact old
          | cons d l ihl =>
            intro on i on' i' sub h old
            simp only [through'] at h
            cases e : ours w k d on with
            | none => simp [e] at h
            | some q =>
              simp only [e, Option.map_some, Option.bind_some] at h
              exact ihl q.1 _ on' i' (fun d m => sub d (List.mem_cons_of_mem _ m)) h (ih d on q.1 q.2 e (sub d (List.mem_cons_self ..)) old)
        exact h.1 ▸ one (all (w.to c) _ _ r.1 r.2 (names c its es) hr (one old))

/-- Modules that were accepted, each by itself, behind all that it imports; and what a file has of them. (The file itself is the last one, with all that it declares.) -/
structure Imported (ν : Type) where
  /-- The module has that constant. -/
  has : Nat → ν → Prop
  /-- And in its first part, too, which is all that others see of a `module`. -/
  shows : Nat → ν → Prop
  /-- What its constant names. -/
  names : Nat → ν → List ν
  /-- Where that comes among the module's own, in an order in which the kernel found each right; a type and its constructors at one place. There are so many places at most. -/
  place : Nat → ν → Nat
  places : Nat
  /-- What the module says. -/
  list : Nat → ν → Option (ν → Prop)
  /-- Whether the file has all of the module: if it's no `module` itself, or by `import all`. -/
  all : Nat → Prop
  /-- The module that Lean finds for a name (`Environment.getModuleIdxFor?`): the first one that has a constant or code called so. -/
  first : ν → Option Nat
  /-- The module whose constant the environment has. -/
  of : ν → Nat

/-- The file sees it. -/
def Imported.There (t : Imported ν) (c : ν) : Prop := t.has (t.of c) c ∧ (t.all (t.of c) ∨ t.shows (t.of c) c)

/-- **What a file is told of a constant is enough for it,** if none of the modules that it's over has another constant of that name, or code called so, of all those of which nobody says what they rest on (`one`). `lists`: what each module says is so (`each_by_itself`). `says`: a `module` says something of each constant that it shows.
`sees`: where the file has all of a module it has what that one's constant names, for the module has that (it was asked), and the file has what the module has (`Whole.goes_on`, `Some_.goes_on`; a `module` is over `module`s alone, so that no part of it is one that shows all). -/
theorem a_file_is_told_enough {π : Type} (follows : (ν → Prop) → π → Prop) (states : ν → π) (w : World ν (ν → Prop)) (right : ν → Prop) (kin : ν → ν → Prop) (rules : Follows w right kin fun X c => follows X (states c)) (t : Imported ν)
    (said : ∀ c, w.said c = (t.first c).bind fun i => t.list i c) (lists : ∀ i c s, t.list i c = some s → follows s (states c))
    (to : ∀ c, t.There c → w.said c = none → w.to c = t.names (t.of c) c) (found : ∀ c, t.has (t.of c) c → right c)
    (behind : ∀ i c, t.has i c → ∀ d ∈ t.names i c, ∃ j, t.has j d ∧ (j < i ∨ j = i ∧ t.place i d ≤ t.place i c ∧ (¬kin c d → t.place i d < t.place i c))) (room : ∀ i c, t.place i c < t.places)
    (says : ∀ i c, ¬t.all i → t.shows i c → t.list i c ≠ none) (sees : ∀ c, t.There c → w.said c = none → t.all (t.of c) → ∀ d ∈ t.names (t.of c) c, t.There d)
    (one : ∀ c, t.There c → w.said c = none → t.first c = some (t.of c) ∧ ∀ i, t.has i c → i = t.of c)
    (k : Nat) (c : ν) (its : t.There c) (on : ν → Option (ν → Prop)) (s : ν → Prop) (e : ours w k c (fun _ => none) = some (on, s)) : follows s (states c) := by
  -- of what's gone into the file has all of its module
  have whole : ∀ c, t.There c → w.said c = none → t.all (t.of c) := fun c h none_ => by
    rcases h.2 with h' | h'
    · exact h'
    · refine Classical.byContradiction fun no => says _ c no h' ?_
      have := said c
      rw [none_, (one c h none_).1] at this
      exact this.symm
  have names : ∀ c, t.There c → w.said c = none → ∀ d ∈ w.to c, t.There d := fun c h none_ d m => sees c h none_ (whole c h none_) d (to c h none_ ▸ m)
  -- by the modules' order, and within one by its own
  let rank : ν → Nat := fun c => t.of c * t.places + t.place (t.of c) c
  have fit : ∀ x, on x ≠ none → w.said x = none → Fit w right kin rank x := fun x hx none_ => by
    have h := went_there w t.There names k c _ on s e its (fun x hx => absurd rfl hx) x hx
    have before : ∀ d ∈ w.to x, w.said d = none → rank d ≤ rank x ∧ (¬kin x d → rank d < rank x) := fun d m none' => by
      have hd := names x h none_ d m
      obtain ⟨j, hj, at_⟩ := behind _ x h.1 d (to x h none_ ▸ m)
      have same := (one d hd none').2 j hj
      subst same
      show t.of d * t.places + t.place (t.of d) d ≤ t.of x * t.places + t.place (t.of x) x ∧ (_ → t.of d * t.places + t.place (t.of d) d < t.of x * t.places + t.place (t.of x) x)
      rcases at_ with lt | ⟨eq, le, no⟩
      · have r := room (t.of d) d
        have := Nat.mul_le_mul_right t.places (Nat.succ_le_of_lt lt)
        rw [Nat.succ_mul] at this
        exact ⟨by omega, fun _ => by omega⟩
      · rw [eq]
        exact ⟨Nat.add_le_add_left le _, fun n => Nat.add_lt_add_left (no n) _⟩
    exact ⟨found x h.1, fun d m n => (before d m n).1, fun d m n => (before d m n).2⟩
  exact (one_is_so w right kin _ rank rules (fun c s h => by
    rw [said c] at h
    obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact lists i c s h) k c _ on s (fun _ => False) e fit (fun _ h => h.elim) fun x a h => by cases h).1 id

/-- A control: two that name one another, both found right. The walk says that the first one rests on nothing, and it follows from nothing at all. (So it is with four modules of which two keep `a` and `b` to themselves, by an axiom, and two show them, each by the first ones' other one. All four are right, and so is what they say. A file
that imports all of them has the last two's, and is told by the first two, which say nothing.) -/
example : ∃ (w : World Bool (Bool → Prop)) (right : Bool → Prop) (kin : Bool → Bool → Prop) (follows : (Bool → Prop) → Bool → Prop) (on : Bool → Option (Bool → Prop)) (s : Bool → Prop),
    Follows w right kin follows ∧ (∀ c, right c) ∧ ours w 3 true (fun _ => none) = some (on, s) ∧ (∀ x, ¬s x) ∧ ¬follows s true := by
  refine ⟨⟨fun _ => none, fun _ _ => False, fun c => [!c]⟩, fun _ => True, fun _ _ => False, fun _ _ => False, _, _, ⟨fun _ h => h, fun _ _ h => h _ (List.mem_singleton.2 rfl) id⟩, fun _ => trivial, rfl, ?_, id⟩
  rintro x ((h | h | h) | h | h) <;> exact h

/-- Another one: one that nobody checked, and that names nothing. -/
example : ∃ (w : World Unit (Unit → Prop)) (right : Unit → Prop) (kin : Unit → Unit → Prop) (follows : (Unit → Prop) → Unit → Prop) (on : Unit → Option (Unit → Prop)) (s : Unit → Prop),
    Follows w right kin follows ∧ (∀ c, ∀ d ∈ w.to c, d ≠ c) ∧ ours w 1 () (fun _ => none) = some (on, s) ∧ (∀ x, ¬s x) ∧ ¬follows s () :=
  ⟨⟨fun _ => none, fun _ _ => False, fun _ => []⟩, fun _ => False, fun _ _ => False, fun _ _ => False, _, _, ⟨fun _ h => h, fun h => h.elim⟩, fun _ _ h => absurd h (by simp), rfl, fun _ h => h, id⟩

end AxiomsOnce

#print axioms AxiomsOnce.constants_are_used
#print axioms AxiomsOnce.one_list
#print axioms AxiomsOnce.ours_is_lean
#print axioms AxiomsOnce.rounds_are_ours
#print axioms AxiomsOnce.it_ends
#print axioms AxiomsOnce.every_list_is_so
#print axioms AxiomsOnce.each_by_itself
#print axioms AxiomsOnce.whole_is
#print axioms AxiomsOnce.some_is
#print axioms AxiomsOnce.Some_.goes_on
#print axioms AxiomsOnce.a_file_is_told_enough
