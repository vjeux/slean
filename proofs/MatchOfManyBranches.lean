/-!
# A `match` of many branches: what isn't looked at isn't made (spec 027 FR74, spec 006 FR19)

A `match` of 200 alternatives is a `casesOn`, and that's a recursor with 200 minor premises, of which one is taken. `Meta` puts the
arguments and the levels into all of them, at the match, at the `casesOn` and at the recursor, and drops the others. slean goes the
same steps with parts of terms that aren't made: a part is a term beside what its loose variables and its universe parameters stand
for, and it's made where a step looks at it, as the major premise, or in the result.

What has to hold: **the term that slean's steps come to is the one that `Meta`'s come to** (`goes_made`), so that `whnfCore` gives the
same for it as for the application that it began with (`same_answer`).

Two things are kept beside it. A matcher's value with its `dite`s unfolded is worked out once, at the matcher's own universe parameters,
and the levels go in as it's used: that's the same as the other way round (`unfolded_once`, `alternatives_once`). And where the levels
are metavariables without a value, no two the same, the matcher's type is worked out once and has the levels put in (`type_once`).

And `Meta` opens a variable for each alternative, which is in the local context while the `match` is reduced, and a local instance if its type
is a class. slean takes their names without making one, and makes them as soon as somebody looks at what is open: they're the same ones, with
the same local instances, and the next name is the same (`names_alone`); and whoever looks, however many such telescopes are in one another,
sees what `Meta`'s context has there (`seen_the_same`).

## The model

A term has levels of any kind `L` and, for what else a node has, `X`. `g : L → L` is what becomes of a level when levels go in; `max`
and `imax` are made simpler then, which is a part of `g`. What the arguments are filled into is `Tm.fill`; all of them are closed terms
(`Tm.closed 0`), so nothing is shifted.

`Part` is a term that isn't made, `Part.made` the term that it is. `At` is where the steps are: a head and what's to be its arguments.
`At.Goes` is one move of slean's: into an application, to what a variable stands for, a `fun` that takes an argument, and a constant's
rule. `Step` is a step of `Meta`'s on a term. A rule is given the constant, its levels and its arguments as terms: whatever it looks at
is made for it. slean stops where the application isn't wide any more, or after 64 steps: wherever that is, `same_answer` holds.

## What's taken for granted

- The application that the steps begin with has no loose variable, and neither has a constant's value or a recursor's rule. (`no_loose`
  looks at the first; a term with a loose variable is no term of `Meta`'s.)
- A rule goes by nothing but the terms that it's given. The major premise is reduced by the same code as before.
- An inference that reduces nothing gives no metavariable a value, and of the names of two levels it asks only whether they're the same. (A
  sum's sides are put in the order of their names: a type with a sum isn't kept.) One that reduces something isn't kept (`reductions`): it
  could give a level a value, and `Meta` has what a closed term reduces to and what arguments a function takes by the levels in them, so
  that the next ones take the generator's names again where these didn't. In 4.37 `Meta`'s cache of types can miss what it has (`BudgetedCache`), so a
  type is kept only as long as the names that it took are right for who asks (`has_its_names`), as with all that the engine keeps there.
- Who looks at the variables that are open does so by `open_now` or `current_lctx`: the lists are `Open`'s own, and it refuses to show them
  while some aren't made. A variable that's made somewhere else makes those first (`fresh_local`), so that the later one has the higher number.

| here | in the code | as read |
|---|---|---|
| `At.Goes`, one move after the other | `ports/slean-meta-arena/src/unmade.rs` `reduce` | `35896ec9` |
| `At.Goes.take` | `ports/slean-meta-arena/src/unmade.rs` `Machine::take` | `bfcf9880` |
| `At.Goes.make`, `Part.of` of what's made | `ports/slean-meta-arena/src/unmade.rs` `Machine::make` | `ab730e14` |
| `σ[i]?` | `ports/slean-meta-arena/src/unmade.rs` `Machine::lookup` | `40db60a0` |
| `Part.made` | `ports/slean-meta-arena/src/unmade.rs` `Machine::fill` | `0f050a8e` |
| `At.made` | `ports/slean-meta-arena/src/unmade.rs` `Machine::term` | `dd6021cd` |
| `us.map g`: the levels that a rule is given | `ports/slean-meta-arena/src/unmade.rs` `Machine::levels` | `3586ad7c` |
| `.mk r.rhs r.put []`, and `.mk f g []` in `begins` | `ports/slean-meta-arena/src/unmade.rs` `Machine::at_levels` | `00fcb947` |
| `begins`: its arguments | `ports/slean-meta-arena/src/unmade.rs` `Machine::push_closed` | `78f6c0e3` |
| `begins`: `closed 0` | `ports/slean-meta-arena/src/unmade.rs` `no_loose` | `78a24426` |
| `begins`: that `beta` and `iota` are on | `ports/slean-meta-arena/src/unmade.rs` `reduces` | `9a45930f` |
| `W`: `whnfCore`, which goes on from where the moves end | `ports/slean-meta-arena/src/checker.rs` `Checker::wide_steps` | `2b0b5722` |
| the same for an application that nobody made | `ports/slean-meta-arena/src/checker.rs` `Checker::whnf_core_applied` | `f9a8f435` |
| the same in `whnf` | `ports/slean-meta-arena/src/checker.rs` `Checker::whnf_applied` | `a3929f9e` |
| `Rules`: a recursor's | `ports/slean-lean/src/meta/arena.rs` `rec_rule` | `74274ef4` |
| `Step.rule` for a recursor | `ports/slean-lean/src/meta/arena.rs` `reduce_rec` | `dc5582f4` |
| `Rules`: whether there's one, and a value | `ports/slean-lean/src/meta/arena.rs` `MetaCtx::head_step` | `6362ddcc` |
| `unfolded_once`: what's kept of a matcher | `ports/slean-meta-arena/src/matcher.rs` `matcher` | `3bb890e6` |
| `levels g`, made once for the levels that a matcher was last at | `ports/slean-meta-arena/src/matcher.rs` `AtLevels::at` | `1d9c776d` |
| `alternatives_once` | `ports/slean-meta-arena/src/matcher.rs` `body` | `ba3d7c36` |
| `Tm.unfold` | `ports/slean-meta-arena/src/matcher.rs` `unfold_nested_dite` | `66ade61f` |
| `Tm.Plain`, `Lvl.Plain` | `ports/slean-meta-arena/src/infer.rs` `has_plain_levels` | `92a00195` |
| `type_once` | `ports/slean-meta-arena/src/infer.rs` `type_at_levels` | `49bf77a0` |
| `Prog` has no other step: that the inference reduced nothing | `ports/slean-meta-arena/src/checker.rs` `Checker::whnf` | `ac97ccff` |
| `named` | `ports/slean-meta-arena/src/synth.rs` `Unmade::of` | `b2a2a488` |
| `Tm.quick` | `ports/slean-meta-arena/src/synth.rs` `is_class_quick` | `41af01a0` |
| `telescope` | `ports/slean-meta-arena/src/assign.rs` `forall_bounded_telescope` | `fda3ba0c` |
| `opened`, and the local instances among them, made later | `ports/slean-meta-arena/src/synth.rs` `Unmade::enter` | `0d9488a1` |
| `Open.make` | `ports/slean-meta-arena/src/synth.rs` `make_open` | `666b4661` |
| `Acts.slean`: a telescope that isn't made at once | `ports/slean-meta-arena/src/synth.rs` `in_unmade` | `b221c5bf` |
| `Acts.slean`: one that is | `ports/slean-meta-arena/src/synth.rs` `scoped` | `47e0f8d5` |
| `Acts.look` | `ports/slean-meta-arena/src/lib.rs` `Checker::open_now` | `2fd95942` |
| the same for the whole local context | `ports/slean-meta-arena/src/lib.rs` `Checker::current_lctx` | `aa50ceb7` |
| a `match`'s alternatives, the one way or the other | `ports/slean-meta-arena/src/matcher.rs` `reduce_matcher` | `523690f5` |
| `no_two`, and that they're names | `ports/slean-meta-arena/src/infer.rs` `at_new_levels` | `23832056` |
-/

namespace MatchOfManyBranches

/-- A term as `Expr` has it. `L`: levels; `X`: what else a node has that no level is a part of (names, numbers, literals, data). -/
inductive Tm (L X : Type) where
  | bvar (i : Nat)
  | leaf (x : X)
  | sort (u : L)
  | const (x : X) (us : List L)
  | app (f a : Tm L X)
  | lam (x : X) (d b : Tm L X)
  | all (x : X) (d b : Tm L X)
  | letE (x : X) (t v b : Tm L X)
  | mdata (x : X) (e : Tm L X)
  | proj (x : X) (e : Tm L X)
  deriving DecidableEq

variable {L X : Type}

namespace Tm

/-- `instantiateLevelParams`: `g` is what each level becomes. -/
def levels (g : L → L) : Tm L X → Tm L X
  | bvar i => bvar i
  | leaf x => leaf x
  | sort u => sort (g u)
  | const x us => const x (us.map g)
  | app f a => app (f.levels g) (a.levels g)
  | lam x d b => lam x (d.levels g) (b.levels g)
  | all x d b => all x (d.levels g) (b.levels g)
  | letE x t v b => letE x (t.levels g) (v.levels g) (b.levels g)
  | mdata x e => mdata x (e.levels g)
  | proj x e => proj x (e.levels g)

/-- The loose variables from `k` on stand for the terms `σ`, `#k` for the first one. -/
def fill (σ : List (Tm L X)) : Nat → Tm L X → Tm L X
  | k, bvar i => if i < k then bvar i else (σ[i - k]?).getD (bvar i)
  | _, leaf x => leaf x
  | _, sort u => sort u
  | _, const x us => const x us
  | k, app f a => app (f.fill σ k) (a.fill σ k)
  | k, lam x d b => lam x (d.fill σ k) (b.fill σ (k + 1))
  | k, all x d b => all x (d.fill σ k) (b.fill σ (k + 1))
  | k, letE x t v b => letE x (t.fill σ k) (v.fill σ k) (b.fill σ (k + 1))
  | k, mdata x e => mdata x (e.fill σ k)
  | k, proj x e => proj x (e.fill σ k)

/-- No loose variable from `k` on; `closed 0`: none at all. -/
def closed : Nat → Tm L X → Prop
  | k, bvar i => i < k
  | _, leaf _ | _, sort _ | _, const _ _ => True
  | k, app f a => f.closed k ∧ a.closed k
  | k, lam _ d b | k, all _ d b => d.closed k ∧ b.closed (k + 1)
  | k, letE _ t v b => t.closed k ∧ v.closed k ∧ b.closed (k + 1)
  | k, mdata _ e | k, proj _ e => e.closed k

theorem fill_none (t : Tm L X) (k : Nat) : t.fill [] k = t := by
  induction t generalizing k <;> simp_all [fill]

theorem fill_closed (σ : List (Tm L X)) {t : Tm L X} {k : Nat} (h : t.closed k) : t.fill σ k = t := by
  induction t generalizing k <;> simp_all [fill, Tm.closed]

theorem closed_more {t : Tm L X} {k n : Nat} (h : t.closed k) (le : k ≤ n) : t.closed n := by
  induction t generalizing k n with
  | bvar i => exact Nat.lt_of_lt_of_le h le
  | leaf | sort | const => trivial
  | app f a hf ha => exact ⟨hf h.1 le, ha h.2 le⟩
  | lam x d b hd hb | all x d b hd hb => exact ⟨hd h.1 le, hb h.2 (Nat.succ_le_succ le)⟩
  | letE x t v b ht hv hb => exact ⟨ht h.1 le, hv h.2.1 le, hb h.2.2 (Nat.succ_le_succ le)⟩
  | mdata x e he | proj x e he => exact he h le

/-- Closed terms filled into a term with no other loose variables leave none. -/
theorem closed_fill {σ : List (Tm L X)} (closed : ∀ s ∈ σ, s.closed 0) {t : Tm L X} {k : Nat} (h : t.closed (k + σ.length)) :
    (t.fill σ k).closed k := by
  induction t generalizing k with
  | bvar i =>
    simp only [Tm.closed] at h
    simp only [fill]
    split
    · assumption
    · have : i - k < σ.length := by omega
      simp only [List.getElem?_eq_getElem this, Option.getD_some]
      exact closed_more (closed _ (List.getElem_mem this)) (Nat.zero_le k)
  | leaf | sort | const => trivial
  | app f a hf ha => exact ⟨hf h.1, ha h.2⟩
  | lam x d b hd hb | all x d b hd hb => exact ⟨hd h.1, hb (by have := h.2; rwa [Nat.add_right_comm] at this)⟩
  | letE x t v b ht hv hb => exact ⟨ht h.1, hv h.2.1, hb (by have := h.2.2; rwa [Nat.add_right_comm] at this)⟩
  | mdata x e he | proj x e he => exact he h

/-- **What a `fun` was given later goes in front.** `σ` filled in under a binder and then `a` for it is `a :: σ` at once. -/
theorem fill_fill {σ : List (Tm L X)} (closed : ∀ s ∈ σ, s.closed 0) (a : Tm L X) (t : Tm L X) (k : Nat) :
    (t.fill σ (k + 1)).fill [a] k = t.fill (a :: σ) k := by
  induction t generalizing k with
  | bvar i =>
    simp only [fill]
    by_cases h : i < k + 1
    · rw [ite_eq_left h]
      by_cases h' : i < k
      · simp [fill, h']
      · have : i - k = 0 := by omega
        simp [fill, h', this]
    · have h' : ¬ i < k := by omega
      have at_ : i - k = (i - (k + 1)) + 1 := by omega
      rw [ite_eq_right h, ite_eq_right h', at_, List.getElem?_cons_succ]
      cases found : σ[i - (k + 1)]? with
      | none =>
        have : i - k ≠ 0 := by omega
        simp [fill, h', at_]
      | some s =>
        have : s.closed 0 := closed s (List.mem_of_getElem? found)
        simpa using fill_closed [a] (closed_more this (Nat.zero_le k))
  | leaf | sort | const => rfl
  | app f a hf ha => simp [fill, hf, ha]
  | lam x d b hd hb | all x d b hd hb => simp [fill, hd, hb]
  | letE x t v b ht hv hb => simp [fill, ht, hv, hb]
  | mdata x e he | proj x e he => simp [fill, he]

theorem levels_id (t : Tm L X) : t.levels id = t := by
  induction t <;> simp_all [levels]

theorem closed_levels (g : L → L) {t : Tm L X} {k : Nat} (h : t.closed k) : (t.levels g).closed k := by
  induction t generalizing k <;> simp_all [levels, Tm.closed]

/-- **Levels and arguments go in in either order.** -/
theorem levels_fill (g : L → L) (σ : List (Tm L X)) (t : Tm L X) (k : Nat) :
    (t.fill σ k).levels g = (t.levels g).fill (σ.map (levels g)) k := by
  induction t generalizing k with
  | bvar i =>
    simp only [fill, levels]
    split
    · rfl
    · cases found : σ[i - k]? <;> simp [levels, found]
  | leaf | sort | const => rfl
  | app f a hf ha => simp [fill, levels, hf, ha]
  | lam x d b hd hb | all x d b hd hb => simp [fill, levels, hd, hb]
  | letE x t v b ht hv hb => simp [fill, levels, ht, hv, hb]
  | mdata x e he | proj x e he => simp [fill, levels, he]

/-- `f` applied to `args`. -/
def apps (f : Tm L X) (args : List (Tm L X)) : Tm L X := args.foldl app f

end Tm
open Tm

/-! ## The steps -/

/-- What a constant's step puts in the place of its application: a recursor's rule for the constructor that the major premise is, or a
definition's value. -/
structure Rule (L X : Type) where
  /-- The rule's right side, and what its universe parameters stand for. -/
  rhs : Tm L X
  put : L → L
  /-- It's applied to the first `first` arguments, to `fields`, and to the arguments from `rest` on. -/
  first : Nat
  fields : List (Tm L X)
  rest : Nat

/-- The rules of `Meta`: what each says for a constant, its levels and its arguments. -/
abbrev Rules (L X : Type) := X → List L → List (Tm L X) → Option (Rule L X)

/-- A rule's terms are closed: a constant's value and a recursor's rule are, and a constructor's fields are parts of a closed term. -/
def Rules.Closed (rules : Rules L X) : Prop :=
  ∀ c us args r, (∀ a ∈ args, Tm.closed 0 a) → rules c us args = some r → r.rhs.closed 0 ∧ ∀ f ∈ r.fields, f.closed 0

/-- What `whnfCore` does to a term in a step. (Several `fun`s take their arguments at once there, which is one step for each.) -/
inductive Step (rules : Rules L X) : Tm L X → Tm L X → Prop where
  | beta (x : X) (d b a : Tm L X) (args : List (Tm L X)) :
    Step rules (apps (lam x d b) (a :: args)) (apps (b.fill [a] 0) args)
  | rule {c : X} {us : List L} {args : List (Tm L X)} {r : Rule L X} : rules c us args = some r →
    Step rules (apps (const c us) args) (apps (r.rhs.levels r.put) (args.take r.first ++ r.fields ++ args.drop r.rest))

/-- A term that isn't made: `t`, `g` for its levels, and what its loose variables stand for, `#0` for the first. -/
inductive Part (L X : Type) where
  | mk (t : Tm L X) (g : L → L) (σ : List (Part L X))

mutual
/-- The term that it is. -/
def Part.made : Part L X → Tm L X
  | .mk t g σ => (t.levels g).fill (allMade σ) 0
def allMade : List (Part L X) → List (Tm L X)
  | [] => []
  | p :: ps => p.made :: allMade ps
end

mutual
/-- Each loose variable stands for something. -/
def Part.Ok : Part L X → Prop
  | .mk t _ σ => t.closed σ.length ∧ AllOk σ
def AllOk : List (Part L X) → Prop
  | [] => True
  | p :: ps => p.Ok ∧ AllOk ps
end

theorem allMade_eq (ps : List (Part L X)) : allMade ps = ps.map Part.made := by
  induction ps <;> simp_all [allMade]

theorem allOk_iff (ps : List (Part L X)) : AllOk ps ↔ ∀ p ∈ ps, p.Ok := by
  induction ps <;> simp_all [AllOk]

mutual
theorem closed_made : (p : Part L X) → p.Ok → p.made.closed 0
  | .mk t g σ, ok => by
    refine closed_fill (closed_allMade σ ok.2) ?_
    simpa [allMade_eq] using closed_levels g ok.1
theorem closed_allMade : (ps : List (Part L X)) → AllOk ps → ∀ s ∈ allMade ps, s.closed 0
  | [], _ => by simp [allMade]
  | p :: ps, ok => by
    intro s hs
    rcases List.mem_cons.mp (by simpa [allMade] using hs) with rfl | hs
    · exact closed_made p ok.1
    · exact closed_allMade ps ok.2 s hs
end

/-- A term as it is. -/
def Part.of (t : Tm L X) : Part L X := .mk t id []

theorem made_of (t : Tm L X) : (Part.of t).made = t := by simp [Part.of, Part.made, allMade, levels_id, fill_none]

theorem ok_of {t : Tm L X} (h : t.closed 0) : (Part.of t).Ok := ⟨by simpa using h, trivial⟩

/-- Where the steps are: `head` applied to `args`. -/
structure At (L X : Type) where
  head : Part L X
  args : List (Part L X)

def At.made (s : At L X) : Tm L X := apps s.head.made (s.args.map Part.made)

def At.Ok (s : At L X) : Prop := s.head.Ok ∧ ∀ p ∈ s.args, p.Ok

/-- One move of slean's. -/
inductive At.Goes (rules : Rules L X) : At L X → At L X → Prop where
  /-- Into an application: its argument is one more, and isn't made. -/
  | app (f a : Tm L X) (g : L → L) (σ args : List (Part L X)) :
    Goes rules ⟨.mk (.app f a) g σ, args⟩ ⟨.mk f g σ, .mk a g σ :: args⟩
  /-- An argument that's a variable is what the variable stands for. -/
  | arg {i : Nat} {p : Part L X} (h : Part L X) (g : L → L) (σ args : List (Part L X)) : σ[i]? = some p →
    Goes rules ⟨h, .mk (.bvar i) g σ :: args⟩ ⟨h, p :: args⟩
  /-- The head is a variable. -/
  | var {i : Nat} {p : Part L X} (g : L → L) (σ args : List (Part L X)) : σ[i]? = some p →
    Goes rules ⟨.mk (.bvar i) g σ, args⟩ ⟨p, args⟩
  /-- An argument is made, and stays so wherever else it is. -/
  | make (h : Part L X) (before : List (Part L X)) (p : Part L X) (after : List (Part L X)) :
    Goes rules ⟨h, before ++ p :: after⟩ ⟨h, before ++ .of p.made :: after⟩
  /-- A `fun` takes an argument. -/
  | take (x : X) (d b : Tm L X) (g : L → L) (σ : List (Part L X)) (p : Part L X) (args : List (Part L X)) :
    Goes rules ⟨.mk (.lam x d b) g σ, p :: args⟩ ⟨.mk b g (p :: σ), args⟩
  /-- A constant's rule, which looks at the terms that the arguments are. -/
  | rule {c : X} {us : List L} {r : Rule L X} (g : L → L) (σ args : List (Part L X)) :
    rules c (us.map g) (args.map Part.made) = some r →
    Goes rules ⟨.mk (.const c us) g σ, args⟩
      ⟨.mk r.rhs r.put [], args.take r.first ++ r.fields.map .of ++ args.drop r.rest⟩

theorem getElem_made {σ : List (Part L X)} {i : Nat} {p : Part L X} (found : σ[i]? = some p) :
    (Part.mk (.bvar i) g σ).made = p.made := by
  simp [Part.made, levels, fill, allMade_eq, found]

theorem ok_of_getElem {σ : List (Part L X)} {i : Nat} {p : Part L X} (ok : AllOk σ) (found : σ[i]? = some p) : p.Ok :=
  (allOk_iff σ).mp ok p (List.mem_of_getElem? found)

/-- **A move of slean's leaves the term as it is, or is `Meta`'s step on it.** -/
theorem goes_made {rules : Rules L X} (closed : rules.Closed) {s s' : At L X} (ok : s.Ok) (goes : s.Goes rules s') :
    s'.Ok ∧ (s'.made = s.made ∨ Step rules s.made s'.made) := by
  cases goes with
  | app f a g σ args =>
    obtain ⟨⟨⟨hf, ha⟩, hσ⟩, hargs⟩ := ok
    refine ⟨⟨⟨hf, hσ⟩, ?_⟩, .inl ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨ha, hσ⟩
      · exact hargs p hp
    · simp [At.made, Part.made, levels, fill, apps]
  | arg h g σ args found =>
    obtain ⟨hh, hargs⟩ := ok
    refine ⟨⟨hh, ?_⟩, .inl ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ok_of_getElem (hargs _ (List.mem_cons_self ..)).2 found
      · exact hargs q (List.mem_cons_of_mem _ hq)
    · simp [At.made, getElem_made found]
  | var g σ args found =>
    exact ⟨⟨ok_of_getElem ok.1.2 found, ok.2⟩, .inl (by simp [At.made, getElem_made found])⟩
  | make h before p after =>
    obtain ⟨hh, hargs⟩ := ok
    refine ⟨⟨hh, ?_⟩, .inl (by simp [At.made, made_of])⟩
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hargs q (List.mem_append_left _ hq)
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ok_of (closed_made p (hargs p (by simp)))
      · exact hargs q (List.mem_append_right _ (List.mem_cons_of_mem _ hq))
  | take x d b g σ p args =>
    obtain ⟨⟨⟨_, hb⟩, hσ⟩, hargs⟩ := ok
    refine ⟨⟨⟨hb, hargs p (List.mem_cons_self ..), hσ⟩, fun q hq => hargs q (List.mem_cons_of_mem _ hq)⟩, .inr ?_⟩
    have := Step.beta (rules := rules) x ((d.levels g).fill (allMade σ) 0) ((b.levels g).fill (allMade σ) 1) p.made
      (args.map Part.made)
    rw [fill_fill (closed_allMade σ hσ)] at this
    simpa [At.made, Part.made, levels, fill, allMade] using this
  | rule g σ args is =>
    obtain ⟨_, hargs⟩ := ok
    have ⟨rhs, fields⟩ := closed _ _ _ _ (by simpa using fun p hp => closed_made p (hargs p hp)) is
    refine ⟨⟨⟨rhs, trivial⟩, ?_⟩, .inr ?_⟩
    · intro q hq
      simp only [List.mem_append, List.mem_map] at hq
      rcases hq with (hq | ⟨f, hf, rfl⟩) | hq
      · exact hargs q (List.mem_of_mem_take hq)
      · exact ok_of (fields f hf)
      · exact hargs q (List.mem_of_mem_drop hq)
    · have of_fields : (r : Rule L X) → (r.fields.map Part.of).map Part.made = r.fields := by
        intro r; simp [Function.comp_def, made_of]
      have := Step.rule is
      simpa [At.made, Part.made, levels, fill, fill_none, allMade, of_fields, List.map_take, List.map_drop] using this

/-- As many moves as there are. -/
inductive At.Runs (rules : Rules L X) : At L X → At L X → Prop where
  | here (s : At L X) : Runs rules s s
  | on {s s' s'' : At L X} : s.Goes rules s' → Runs rules s' s'' → Runs rules s s''

/-- slean begins with `f`, at the levels that `g` puts in, applied to `args`, none of which has a loose variable. -/
def begins (f : Tm L X) (g : L → L) (args : List (Tm L X)) : At L X := ⟨.mk f g [], args.map .of⟩

theorem begins_made (f : Tm L X) (g : L → L) (args : List (Tm L X)) : (begins f g args).made = apps (f.levels g) args := by
  simp [begins, At.made, Part.made, allMade, fill_none, Function.comp_def, made_of]

theorem begins_ok {f : Tm L X} (g : L → L) {args : List (Tm L X)} (hf : f.closed 0) (hargs : ∀ a ∈ args, a.closed 0) :
    (begins f g args).Ok := by
  refine ⟨⟨hf, trivial⟩, fun p hp => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  exact ok_of (hargs a ha)

/-- **Theorem 1.** `W` is `whnfCore`: what it gives for a term is what it gives for the term a step further on. Wherever slean's moves
end, `W` gives the same for the term that's there as for the application that they began with. -/
theorem same_answer {A : Type} {rules : Rules L X} (closed : rules.Closed) (W : Tm L X → A)
    (steps : ∀ e e', Step rules e e' → W e' = W e) {f : Tm L X} {g : L → L} {args : List (Tm L X)} (hf : f.closed 0)
    (hargs : ∀ a ∈ args, a.closed 0) {s : At L X} (runs : (begins f g args).Runs rules s) :
    W s.made = W (apps (f.levels g) args) := by
  rw [← begins_made f g args]
  have ok := begins_ok g hf hargs
  generalize begins f g args = b at ok runs
  induction runs with
  | here => rfl
  | on goes _ ih =>
    obtain ⟨ok', same | step⟩ := goes_made closed ok goes
    · rw [ih ok', same]
    · rw [ih ok', steps _ _ step]

/-! ## A matcher once for all levels -/

/-- `unfoldNestedDIte`: the constant `d`, where it has as many levels as its `n` universe parameters, gives way to its value at these,
`value`. (Lean looks first whether an application of it is there at all; levels change nothing in that.) -/
def Tm.unfold [DecidableEq X] (d : X) (n : Nat) (value : List L → Tm L X) : Tm L X → Tm L X
  | bvar i => bvar i
  | leaf x => leaf x
  | sort u => sort u
  | const x us => if x = d ∧ us.length = n then value us else const x us
  | app f a => app (f.unfold d n value) (a.unfold d n value)
  | lam x t b => lam x (t.unfold d n value) (b.unfold d n value)
  | all x t b => all x (t.unfold d n value) (b.unfold d n value)
  | letE x t v b => letE x (t.unfold d n value) (v.unfold d n value) (b.unfold d n value)
  | mdata x e => mdata x (e.unfold d n value)
  | proj x e => proj x (e.unfold d n value)

theorem levels_unfold [DecidableEq X] (d : X) (n : Nat) (value : List L → Tm L X) (g : L → L)
    (its : ∀ us, us.length = n → (value us).levels g = value (us.map g)) (t : Tm L X) :
    (t.unfold d n value).levels g = (t.levels g).unfold d n value := by
  induction t with
  | const x us =>
    by_cases h : x = d ∧ us.length = n
    · simp [Tm.unfold, levels, h, its us h.2]
    · simp [Tm.unfold, levels, h]
  | _ => simp_all [Tm.unfold, levels]

/-- A universe level. `mvar`: a metavariable. -/
inductive Lvl where
  | zero
  | param (n : Nat)
  | mvar (n : Nat)
  | succ (l : Lvl)
  | max (a b : Lvl)
  | imax (a b : Lvl)
  deriving DecidableEq

def Lvl.hasParam : Lvl → Bool
  | zero | mvar _ => false
  | param _ => true
  | succ l => l.hasParam
  | max a b | imax a b => a.hasParam || b.hasParam

/-- What Lean makes of `max a b` or `imax a b` as its sides become others: anything. -/
abbrev Sum := Lvl → Lvl → Lvl → Lvl → Lvl

/-- `Level.instantiateParams` for the parameters `0, 1, …`. A level without a parameter stays as it is. -/
def Lvl.put (mx im : Sum) (us : List Lvl) : Lvl → Lvl
  | zero => zero
  | mvar n => mvar n
  | param n => (us[n]?).getD (param n)
  | succ l => succ (l.put mx im us)
  | max a b => if (max a b).hasParam then mx a b (a.put mx im us) (b.put mx im us) else max a b
  | imax a b => if (imax a b).hasParam then im a b (a.put mx im us) (b.put mx im us) else imax a b

/-- `has_plain_levels`: a parameter, perhaps with a number added, or no parameter at all. -/
inductive Lvl.Plain (n : Nat) : Lvl → Prop where
  | none {l : Lvl} : l.hasParam = false → Plain n l
  | param {i : Nat} : i < n → Plain n (.param i)
  | succ {l : Lvl} : Plain n l → Plain n (.succ l)

theorem Lvl.put_none (mx im : Sum) (us : List Lvl) {l : Lvl} (h : l.hasParam = false) : l.put mx im us = l := by
  induction l <;> simp_all [Lvl.put, Lvl.hasParam]

/-- Into a plain level, levels go one after the other as they do at once. -/
theorem Lvl.put_put (mx im : Sum) (us vs : List Lvl) {l : Lvl} (plain : l.Plain us.length) :
    (l.put mx im us).put mx im vs = l.put mx im (us.map (·.put mx im vs)) := by
  induction plain with
  | none h => rw [Lvl.put_none _ _ _ h, Lvl.put_none _ _ _ h, Lvl.put_none _ _ _ h]
  | param h => simp [Lvl.put, h]
  | succ _ ih => simp [Lvl.put, ih]

/-- All levels of `t` are plain. -/
def Tm.Plain (n : Nat) : Tm Lvl X → Prop
  | bvar _ | leaf _ => True
  | sort u => u.Plain n
  | const _ us => ∀ u ∈ us, u.Plain n
  | app f a => f.Plain n ∧ a.Plain n
  | lam _ d b | all _ d b => d.Plain n ∧ b.Plain n
  | letE _ t v b => t.Plain n ∧ v.Plain n ∧ b.Plain n
  | mdata _ e | proj _ e => e.Plain n

theorem levels_levels (mx im : Sum) (us vs : List Lvl) {t : Tm Lvl X} (plain : t.Plain us.length) :
    (t.levels (·.put mx im us)).levels (·.put mx im vs) = t.levels (·.put mx im (us.map (·.put mx im vs))) := by
  induction t with
  | const x ls =>
    simp only [levels, List.map_map, const.injEq, true_and]
    exact List.map_congr_left fun l hl => Lvl.put_put mx im us vs (plain l hl)
  | sort u => simp [levels, Lvl.put_put mx im us vs plain]
  | _ => simp_all [levels, Tm.Plain]

/-- **Theorem 2.** Where `dite`'s value `v` has plain levels, the matcher's value `t` with its `dite`s unfolded, and then at the levels `us`,
is its value at `us` with its `dite`s unfolded, as Lean has it. -/
theorem unfolded_once [DecidableEq X] (mx im : Sum) (d : X) (v t : Tm Lvl X) (n : Nat) (plain : v.Plain n)
    (us : List Lvl) :
    (t.unfold d n fun ls => v.levels (·.put mx im ls)).levels (·.put mx im us) =
      (t.levels (·.put mx im us)).unfold d n fun ls => v.levels (·.put mx im ls) :=
  levels_unfold d n _ _ (fun ls many => levels_levels mx im ls us (many ▸ plain)) t

/-- **Theorem 3.** The alternatives' variables, which have no levels, can go into the matcher's value before the levels do. -/
theorem alternatives_once (g : L → L) (alts : List (Tm L X)) (none : ∀ a ∈ alts, a.levels g = a) (body : Tm L X) (k : Nat) :
    (body.fill alts k).levels g = (body.levels g).fill alts k := by
  rw [levels_fill, List.map_congr_left none, List.map_id']

/-! ## The type of a matcher once -/

/-- What an inference does with `n` levels that are names, parameters or metavariables without a value: it can ask whether two of them
are the same, and leaves a type `T` in which they stand anywhere. Which one comes before the other it doesn't ask. -/
inductive Prog (T : Type → Type) (n : Nat) where
  | done (t : T (Fin n))
  | same (a b : Fin n) (next : Bool → Prog T n)

/-- What it leaves where the levels are called `names`. -/
def Prog.run {T : Type → Type} {N : Type} [DecidableEq N] {n : Nat} (names : Fin n → N) : Prog T n → T (Fin n)
  | .done t => t
  | .same a b next => (next (decide (names a = names b))).run names

/-- **Theorem 4.** It leaves the same type, with the other names in the first ones' places, for any two choices of names of which no two
are the same: the type at the matcher's own parameters, with the levels put in, is the type at those levels. -/
theorem type_once {T : Type → Type} {N M : Type} [DecidableEq N] [DecidableEq M] {n : Nat} (p : Prog T n) (names : Fin n → N)
    (others : Fin n → M) (no_two : ∀ a b, names a = names b → a = b) (no_two' : ∀ a b, others a = others b → a = b) :
    p.run names = p.run others := by
  induction p with
  | done t => rfl
  | same a b next ih =>
    have : decide (names a = names b) = decide (others a = others b) :=
      decide_eq_decide.mpr ⟨fun h => by rw [no_two a b h], fun h => by rw [no_two' a b h]⟩
    simp only [Prog.run, this]
    exact ih _

/-! ## The alternatives' variables -/

/-- What the environment and the metavariables' values say of a constant, of a variable or a metavariable, and of one that's the head of an application: `some c`, it's the class `c` or none; `none`, it has to be
reduced. -/
structure Says (X : Type) where
  const : X → Option (Option X)
  leaf : X → Option (Option X)
  head : X → Option (Option X)

/-- `isClassQuick?` of an application, by its head. -/
def Tm.ofHead (q : Says X) : Tm L X → Option (Option X)
  | app f _ => f.ofHead q
  | const x _ => q.const x
  | lam _ _ _ => none
  | leaf x => q.head x
  | bvar _ | sort _ | all _ _ _ | letE _ _ _ _ | mdata _ _ | proj _ _ => some none

/-- `isClassQuick?`: the class that a type is, where that's said without reducing it. -/
def Tm.quick (q : Says X) : Tm L X → Option (Option X)
  | bvar _ | sort _ | lam _ _ _ => some none
  | leaf x => q.leaf x
  | const x _ => q.const x
  | app f _ => f.ofHead q
  | all _ _ b => b.quick q
  | mdata _ e => e.quick q
  | letE _ _ _ _ | proj _ _ => none

/-- A variable that's opened: its name's number, its binder's name, and its type. -/
structure Var (L X : Type) where
  name : Nat
  binder : X
  type : Tm L X

/-- The first `n` binders of a type opened, with the names from `next` on. `free i` is the variable with the name `i`, and `σ` are those before, the last one first. -/
def opened (free : Nat → X) : Nat → Nat → List (Tm L X) → Tm L X → List (Var L X)
  | n + 1, next, σ, .all x d b => ⟨next, x, d.fill σ 0⟩ :: opened free n (next + 1) (.leaf (free next) :: σ) b
  | _, _, _, _ => []

/-- What a type costs that has to be reduced to say whether it's a class (`isClassExpensive?`): names, and the class. -/
structure Slow (L X : Type) where
  names : Tm L X → Nat
  class? : Tm L X → Option X

/-- `isClass?` of an opened variable: whether it's a local instance, and of which class. -/
def Var.instance? (q : Says X) (slow : Slow L X) (x : Var L X) : Option (X × Nat) :=
  ((x.type.quick q).getD (slow.class? x.type)).map (·, x.name)

/-- `forallBoundedTelescope`: the variables, the local instances among them, and the generator's next name after it has asked of each one's type whether it's a class. -/
def telescope (free : Nat → X) (q : Says X) (slow : Slow L X) (n first : Nat) (t : Tm L X) : List (Var L X) × List (X × Nat) × Nat :=
  let xs := opened free n first [] t
  (xs, xs.filterMap (·.instance? q slow), first + xs.length + (xs.map fun x => if x.type.quick q = none then slow.names x.type else 0).sum)

/-- slean's way: it goes through the binders, and looks at their types as they stand. It says which of them are classes, by their places from `i` on; `none` where the telescope does more than to take a name for each. -/
def named (q : Says X) : Nat → Nat → Tm L X → Option (List (X × Nat))
  | 0, _, _ => some []
  | n + 1, i, .all _ d b =>
    match d.quick q, named q n (i + 1) b with
    | some c, some is => some ((c.map (·, i)).toList ++ is)
    | _, _ => none
  | _, _, _ => none

/-- Free variables say nothing: they're no class, and have no value. -/
def Silent (q : Says X) (σ : List (Tm L X)) : Prop := ∀ s ∈ σ, ∃ x, s = .leaf x ∧ q.leaf x = some none ∧ q.head x = some none

theorem ofHead_fill (q : Says X) {σ : List (Tm L X)} (silent : Silent q σ) (t : Tm L X) (k : Nat) :
    (t.fill σ k).ofHead q = t.ofHead q := by
  induction t generalizing k with
  | bvar i =>
    simp only [Tm.fill]
    split
    · rfl
    · cases h : σ[i - k]? with
      | none => rfl
      | some s =>
        obtain ⟨x, rfl, _, hx⟩ := silent s (List.mem_of_getElem? h)
        simpa [Tm.ofHead] using hx
  | app f a hf _ => simpa [Tm.fill, Tm.ofHead] using hf k
  | _ => rfl

/-- A type says the same with variables in the places of its loose ones. -/
theorem quick_fill (q : Says X) {σ : List (Tm L X)} (silent : Silent q σ) (t : Tm L X) (k : Nat) :
    (t.fill σ k).quick q = t.quick q := by
  induction t generalizing k with
  | bvar i =>
    simp only [Tm.fill]
    split
    · rfl
    · cases h : σ[i - k]? with
      | none => rfl
      | some s =>
        obtain ⟨x, rfl, hx, _⟩ := silent s (List.mem_of_getElem? h)
        simpa [Tm.quick] using hx
  | app f a _ _ => simpa [Tm.fill, Tm.quick] using ofHead_fill q silent f k
  | all x d b _ hb => simpa [Tm.fill, Tm.quick] using hb (k + 1)
  | mdata x e he => simpa [Tm.fill, Tm.quick] using he k
  | _ => rfl

theorem named_opened {free : Nat → X} {q : Says X} (vars : ∀ i, q.leaf (free i) = some none ∧ q.head (free i) = some none) (slow : Slow L X)
    (first : Nat) {n i : Nat} {t : Tm L X} {is : List (X × Nat)} (h : named q n i t = some is) {σ : List (Tm L X)} (silent : Silent q σ) :
    (opened free n (first + i) σ t).length = n ∧ (∀ x ∈ opened free n (first + i) σ t, x.type.quick q ≠ none) ∧
      (opened free n (first + i) σ t).filterMap (·.instance? q slow) = is.map fun (c, k) => (c, first + k) := by
  induction n generalizing t i σ is with
  | zero => simp [named] at h; subst h; simp [opened]
  | succ n ih =>
    cases t with
    | all x d b =>
      simp only [named] at h
      split at h
      · rename_i c js hc hjs
        have silent' : Silent q (.leaf (free (first + i)) :: σ) := by
          intro s hs
          rcases List.mem_cons.1 hs with rfl | hs
          · exact ⟨free (first + i), rfl, vars (first + i)⟩
          · exact silent s hs
        obtain ⟨hlen, hall, hinst⟩ := ih hjs silent'
        cases h
        refine ⟨by simp [opened, Nat.add_assoc, hlen], fun y hy => ?_, ?_⟩
        · rw [opened, Nat.add_assoc] at hy
          rcases List.mem_cons.1 hy with rfl | hy
          · simp [quick_fill q silent d 0, hc]
          · exact hall y hy
        · rw [← Nat.add_assoc] at hinst
          simp only [Var.instance?] at hinst
          cases c <;> simp [opened, Var.instance?, quick_fill q silent d 0, hc, hinst]
      · cases h
    | _ => simp [named] at h

theorem sum_none {A : Type} {f : A → Nat} {l : List A} (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- **Theorem 5.** Where the binders are all there and each one's type says at once whether it's a class, the telescope takes as many names as it has variables, and no more; the variables are those that somebody makes later of
the type and the first name; and the local instances are those of the places that were noted. -/
theorem names_alone {free : Nat → X} {q : Says X} (vars : ∀ i, q.leaf (free i) = some none ∧ q.head (free i) = some none)
    (slow : Slow L X) {n : Nat} {t : Tm L X} {is : List (X × Nat)} (h : named q n 0 t = some is) (first : Nat) :
    telescope free q slow n first t = (opened free n first [] t, is.map (fun (c, k) => (c, first + k)), first + n) := by
  obtain ⟨hlen, hall, hinst⟩ := named_opened vars slow first h (σ := []) (by intro s hs; cases hs)
  rw [Nat.add_zero] at hlen hall hinst
  have : ((opened free n first [] t).map fun x => if x.type.quick q = none then slow.names x.type else 0).sum = 0 :=
    sum_none fun x hx => by simp [hall x hx]
  simp only [telescope, this, hlen, hinst, Nat.add_zero]

/-! ## Who looks at what is open

A variable `V` is one with its name, its type and whether it's a local instance; `vars t` are those of a telescope `T`, which has its first name from when it was opened (`names_alone`). -/

section Look
variable {A T V : Type}

/-- What is done in the local context: an answer `a`; somebody looks at all that is open, and goes on by what he sees; or something is done in a telescope, and then more, by its answer. `now`: one that makes its variables
at once, as all but those of a `match`'s alternatives do. -/
inductive Acts (A T V : Type) where
  | done (a : A)
  | look (next : List V → Acts A T V)
  | within (now : Bool) (t : T) (inside : Acts A T V) (next : A → Acts A T V)

/-- `Meta`: each telescope's variables are there from its beginning to its end. -/
def Acts.meta (vars : T → List V) : Acts A T V → List V → A
  | .done a, _ => a
  | .look next, o => (next o).meta vars o
  | .within _ t inside next, o => (next (inside.meta vars (o ++ vars t))).meta vars o

/-- slean's `Open`: the variables that are there, and the telescopes after them that nobody has looked at. -/
structure Open (T V : Type) where
  made : List V
  unmade : List T

/-- What `Meta`'s context has there. -/
def Open.all (vars : T → List V) (o : Open T V) : List V := o.made ++ o.unmade.flatMap vars

/-- `make_open` -/
def Open.make (vars : T → List V) (o : Open T V) : Open T V := ⟨o.all vars, []⟩

/-- slean: whoever looks makes all first. A telescope that isn't made at once is among the unmade ones until then, and where it ends (`in_unmade`), either it's still among them, or it was made in there, and its variables are the
latest ones. One that's made at once makes those around it first (`scoped`). -/
def Acts.slean (vars : T → List V) : Acts A T V → Open T V → A × Open T V
  | .done a, o => (a, o)
  | .look next, o => (next (o.all vars)).slean vars (o.make vars)
  | .within now t inside next, o =>
    if now then
      let o := o.make vars
      let (a, r) := inside.slean vars ⟨o.made ++ vars t, []⟩
      (next a).slean vars ⟨r.made.take o.made.length, r.unmade⟩
    else
      let (a, r) := inside.slean vars ⟨o.made, o.unmade ++ [t]⟩
      let after : Open T V := if o.unmade.length < r.unmade.length then ⟨r.made, r.unmade.take o.unmade.length⟩
        else ⟨r.made.take (r.made.length - (vars t).length), r.unmade⟩
      (next a).slean vars after

/-- After anything that was done, nobody has looked and all is as before, or all is made. -/
theorem slean_meta (vars : T → List V) (p : Acts A T V) (o : Open T V) :
    (p.slean vars o).1 = p.meta vars (o.all vars) ∧ ((p.slean vars o).2 = o ∨ (p.slean vars o).2 = o.make vars) := by
  have all_make (o : Open T V) : (o.make vars).all vars = o.all vars := by simp [Open.make, Open.all]
  have make_make (o : Open T V) : (o.make vars).make vars = o.make vars := by simp [Open.make, Open.all]
  induction p generalizing o with
  | done a => exact ⟨rfl, .inl rfl⟩
  | look next ih =>
    obtain ⟨h, r⟩ := ih (o.all vars) (o.make vars)
    refine ⟨by simpa [Acts.slean, Acts.meta, all_make] using h, .inr ?_⟩
    simpa [Acts.slean, make_make] using r
  | within now t inside next ih1 ih2 =>
    -- what the telescope leaves: its answer, and what was there before it, as it was or made
    suffices ∃ after, (after = o ∨ after = o.make vars) ∧ (Acts.within now t inside next).slean vars o =
        (next (inside.meta vars (o.all vars ++ vars t))).slean vars after by
      obtain ⟨after, ha, hs⟩ := this
      obtain ⟨h, r⟩ := ih2 (inside.meta vars (o.all vars ++ vars t)) after
      have same : after.all vars = o.all vars := by rcases ha with rfl | rfl <;> simp [all_make]
      refine ⟨by rw [hs, h, same]; rfl, ?_⟩
      rw [hs]
      rcases ha with rfl | rfl
      · exact r
      · exact .inr (by simpa [make_make] using r)
    cases now with
    | true =>
      obtain ⟨h, r⟩ := ih1 ⟨o.all vars ++ vars t, []⟩
      have none_left (l : List V) : (⟨l, []⟩ : Open T V).make vars = ⟨l, []⟩ := by simp [Open.make, Open.all]
      have all_there (l : List V) : (⟨l, []⟩ : Open T V).all vars = l := by simp [Open.all]
      rw [none_left, or_self] at r
      rw [all_there] at h
      refine ⟨o.make vars, .inr rfl, ?_⟩
      simp only [Acts.slean, Open.make, ite_true, h, r, List.take_left']
    | false =>
      obtain ⟨h, r⟩ := ih1 ⟨o.made, o.unmade ++ [t]⟩
      have all' : (⟨o.made, o.unmade ++ [t]⟩ : Open T V).all vars = o.all vars ++ vars t := by simp [Open.all]
      rw [all'] at h
      rcases r with r | r
      · exact ⟨o, .inl rfl, by simp [Acts.slean, h, r]⟩
      · refine ⟨o.make vars, .inr rfl, ?_⟩
        rw [Open.make, all'] at r
        simp [Acts.slean, h, r, Open.make]

/-- **Theorem 6.** Whatever is done in the local context, who looks at what is open sees what `Meta`'s context has there, so the answer is the same. -/
theorem seen_the_same (vars : T → List V) (p : Acts A T V) : (p.slean vars ⟨[], []⟩).1 = p.meta vars [] :=
  (slean_meta vars p ⟨[], []⟩).1

end Look

/-! ## Controls: what the conditions are for -/

/-- **Control 3.** Where a type has to be reduced to say whether it's a class, the telescope takes more names than it has variables. -/
theorem why_at_once : ∃ (q : Says Nat) (t : Tm Nat Nat), named q 1 0 t = none ∧ (telescope id q ⟨fun _ => 1, fun _ => none⟩ 1 7 t).2.2 ≠ 7 + 1 :=
  ⟨⟨fun _ => none, fun _ => some none, fun _ => some none⟩, .all 0 (.const 5 []) (.leaf 0), by decide, by decide⟩

/-- **Control 4.** slean until Jan 2, 2027: the alternatives' variables were gone before the `match` was reduced. Who looks there finds none of them: an instance that one of them is, say. -/
def Acts.before (vars : T → List V) : Acts A T V → List V → A
  | .done a, _ => a
  | .look next, o => (next o).before vars o
  | .within now t inside next, o => (next (inside.before vars (if now then o ++ vars t else o))).before vars o

theorem why_there : ∃ p : Acts Nat Nat Nat, p.before (fun t => [t]) [] ≠ p.meta (fun t => [t]) [] :=
  ⟨.within false 5 (.look fun o => .done o.length) .done, by decide⟩

/-- **Control 1.** With a value in which the universe parameters stand in a sum, the levels one after the other can be others than those
at once: Lean makes a sum simpler, and by what it sees of it. (Here it drops the first side where that's the parameter 0.) -/
theorem why_plain : ∃ (mx im : Sum) (us vs : List Lvl) (l : Lvl),
    (l.put mx im us).put mx im vs ≠ l.put mx im (us.map (·.put mx im vs)) :=
  ⟨fun _ _ a b => if a = .param 0 then b else .max a b, fun _ _ a b => .imax a b, [.param 0, .param 1], [.succ .zero, .zero],
    .max (.param 0) (.param 1), by decide⟩

/-- **Control 2.** Where two of the names are the same, an inference can leave another type. -/
theorem why_no_two : ∃ (p : Prog (fun _ => Bool) 2) (names others : Fin 2 → Nat), p.run names ≠ p.run others :=
  ⟨.same 0 1 fun b => .done b, fun _ => 0, fun i => i.val, by decide⟩

/-- A term of eight nodes and more, that `Part.made` would have to go through. -/
abbrev Large : Tm Nat Nat := .app (.app (.leaf 1) (.app (.leaf 2) (.leaf 3))) (.app (.leaf 4) (.app (.leaf 5) (.leaf 6)))

/-- **All conditions can hold together:** a recursor `7` with the minor premises `#0` and `#1`, whose rule for the constructor `8` takes
the second one, applied under a `fun` of three arguments. slean comes to the second argument, as `Meta` does, and the first one
hasn't been made anywhere. -/
example : ∃ (rules : Rules Nat Nat) (s : At Nat Nat), rules.Closed ∧ rules 7 [] [Large, .leaf 9, .leaf 8] ≠ none ∧
    (begins (.lam 0 (.leaf 0) (.lam 0 (.leaf 0) (.lam 0 (.leaf 0) (.app (.app (.app (.const 7 []) (.bvar 2)) (.bvar 1)) (.bvar 0)))))
      id [Large, .leaf 9, .leaf 8]).Runs rules s ∧ s.made = .leaf 9 := by
  refine ⟨fun c _ args =>
    if c = 7 ∧ args[2]? = some (.leaf 8) then some ⟨.lam 0 (.leaf 0) (.lam 0 (.leaf 0) (.bvar 0)), id, 2, [], 3⟩ else none,
    ⟨.of (.leaf 9), []⟩, ?_, by simp, ?_, rfl⟩
  · intro c us args r _ is
    dsimp only at is
    split at is <;> simp at is
    subst is
    simp [Tm.closed]
  · refine .on (.take ..) (.on (.take ..) (.on (.take ..) (.on (.app ..) (.on (.app ..) (.on (.app ..) ?_)))))
    refine .on (.arg _ _ _ _ (p := .of Large) rfl) ?_
    refine .on (.rule _ _ _ (r := ⟨.lam 0 (.leaf 0) (.lam 0 (.leaf 0) (.bvar 0)), id, 2, [], 3⟩) rfl) ?_
    refine .on (.take ..) (.on (.take ..) (.on (.var _ _ _ (p := .mk (.bvar 1) id [.of (.leaf 8), .of (.leaf 9), .of Large]) rfl) ?_))
    exact .on (.var _ _ _ (p := .of (.leaf 9)) rfl) (.here _)

#print axioms goes_made
#print axioms same_answer
#print axioms unfolded_once
#print axioms alternatives_once
#print axioms type_once
#print axioms names_alone
#print axioms seen_the_same
#print axioms why_at_once
#print axioms why_there
#print axioms why_plain
#print axioms why_no_two

end MatchOfManyBranches
