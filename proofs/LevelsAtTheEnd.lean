/-!
# Universe levels at the end of a type alone (spec 027 FR26, spec 006 FR19)

`grind` asks of each term whether it's a proof or a `Decidable` instance, and most of the time the type of the constant at its
head says so (`isProofOrDecidableQuick`). That type stands in the environment with the constant's universe parameters. Lean puts
the levels of this use into the whole of it (`instantiateTypeLevelParams`), goes behind as many arrows as there are arguments, and
looks at what is there. slean goes behind the arrows first and puts the levels into what is there alone. This file proves that
both find the same, for every type, whatever is put for a parameter, and any number of arguments.

What stands for a level can be anything here: `max` and `imax` are made simpler as the levels go in, and that's a part of it.

Two things of the code are left out, as neither changes a result. A part that's met twice is looked up. And a part without a
parameter is its own result, where `Ty.levels` makes it anew of its levels: that's the same since a level without a parameter stays
as it is (`Ilp::subst_level` goes into `succ`, `max` and `imax` only where there is one, as Lean's `Level.substParams`).

| here | in the code | as read |
|---|---|---|
| `behind`, `theirs`, `ours` | `ports/slean-lean/src/grind/mark_nested_subsingletons.rs` `classify_arrow` | `773a89e7` |
| `ours`: the type as it's declared, and its levels | `ports/slean-lean/src/grind/mark_nested_subsingletons.rs` `classify_const` | `04bd9275` |
| `Ty.levels` | `ports/slean-lean/src/meta/level_params.rs` `Ilp::visit_core` | `62d7be01` |
| the same: a part without a parameter, or met before | `ports/slean-lean/src/meta/level_params.rs` `Ilp::visit` | `706b8654` |
| the same: none where one of the lists is empty | `ports/slean-lean/src/meta/level_params.rs` `instantiate` | `a2065fb3` |
-/

namespace LevelsAtTheEnd

/-- A type as `Expr` has it. `L`: levels; `X`: what else a node has that no level is a part of (names, numbers, literals, data). -/
inductive Ty (L X : Type) where
  | bvar (i : Nat)
  | leaf (x : X)
  | sort (u : L)
  | const (x : X) (us : List L)
  | app (f a : Ty L X)
  | lam (x : X) (d b : Ty L X)
  | all (x : X) (d b : Ty L X)
  | letE (x : X) (t v b : Ty L X)
  | mdata (x : X) (e : Ty L X)
  | proj (x : X) (e : Ty L X)

variable {L X R : Type}

/-- `instantiateLevelParams`: `g` is what each level becomes. -/
def Ty.levels (g : L → L) : Ty L X → Ty L X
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

/-- What stands behind `n` arrows, metadata passed over: `none` where there are fewer. -/
def behind : Ty L X → Nat → Option (Ty L X)
  | t, 0 => some t
  | .all _ _ b, n + 1 => behind b n
  | .mdata _ e, n + 1 => behind e (n + 1)
  | _, _ + 1 => none

/-- `classifyArrow` of the type `t` for the arguments `args`. A bound variable is one of these, where it's one of them; `look` is
`classifyResultType`, and `undef` its answer where nothing can be said. -/
def classify (look : Ty L X → R) (undef : R) (t : Ty L X) (args : List (Ty L X)) (end_ : Ty L X → Ty L X) : R :=
  match behind t args.length with
  | none => undef
  | some (.bvar i) => match args.reverse[i]? with
    | some a => look a
    | none => undef
  | some e => look (end_ e)

/-- Lean's: the levels go into the whole type first. -/
def theirs (look : Ty L X → R) (undef : R) (g : L → L) (t : Ty L X) (args : List (Ty L X)) : R :=
  classify look undef (t.levels g) args id

/-- slean's: they go into what stands behind the arrows. -/
def ours (look : Ty L X → R) (undef : R) (g : L → L) (t : Ty L X) (args : List (Ty L X)) : R :=
  classify look undef t args (Ty.levels g)

/-- Going behind an arrow and putting levels in can change places. -/
theorem behind_levels (g : L → L) (t : Ty L X) (n : Nat) : behind (t.levels g) n = (behind t n).map (Ty.levels g) := by
  induction t generalizing n with
  | all x d b _ ih => cases n with
    | zero => rfl
    | succ n => simpa [Ty.levels, behind] using ih n
  | mdata x e ih => cases n with
    | zero => rfl
    | succ n => simpa [Ty.levels, behind] using ih (n + 1)
  | _ => cases n <;> rfl

/-- **Theorem.** Both find the same. -/
theorem ours_is_theirs (look : Ty L X → R) (undef : R) (g : L → L) (t : Ty L X) (args : List (Ty L X)) :
    ours look undef g t args = theirs look undef g t args := by
  unfold ours theirs classify
  rw [behind_levels]
  cases behind t args.length with
  | none => rfl
  | some e => cases e <;> rfl

/-- **Control.** Without the levels at the end the answer is another one: `Sort u` for `u := 0` is `Prop`, and for `1` it isn't. -/
theorem bug_without_the_levels :
    ∃ (look : Ty Nat Unit → Bool) (g : Nat → Nat) (t : Ty Nat Unit),
      classify look false t [.leaf ()] id ≠ theirs look false g t [.leaf ()] :=
  ⟨fun | .sort u => u == 0 | _ => false, fun _ => 0, .all () (.leaf ()) (.sort 1), by decide⟩

#print axioms behind_levels
#print axioms ours_is_theirs
#print axioms bug_without_the_levels

end LevelsAtTheEnd
