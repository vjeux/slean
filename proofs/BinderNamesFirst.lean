/-!
# Two terms compared name for name: the binder's name first (spec 027 FR78, spec 006 FR19)

`Expr.equal` compares two terms in everything, the names of their binders too. The hash of a term has no names in it. So `Meta`'s caches,
whose keys are compared so, have all terms that differ in a name alone in one list, and go through it one by one: `fun x✝ => …`, where `x✝`
has another macro scope each time that the term is elaborated. The C++ walks through the binder's type and its body and asks for the name
last. slean asks for the name first, and for a `let` also whether it's a `have`.

What has to hold: **the walk's answer is the one that comparing everything gives** (`right`), so for `Expr.equal` it's yes for the same terms
alone (`equal`). The walk has a table of the pairs that it has met: one that's met again isn't walked again, and that's right as such a pair
was found the same, or the walk would have ended (it can't be under way: a term is no part of itself).

## The model

A term's node has `X`, what else is in it that's compared at once (a constant with its levels, a literal, a variable, a projection's
structure and number, metadata), and a binder has `N`, its name and how it's written. `cmp` is how two of the latter are compared: `==` for
`Expr.equal`, and "always the same" for `Expr.eqv`, which is the same code.

`same` is the answer that's wanted. `child`, `walk` and `spine` are the code's: they're given the pairs met so far and give them back.

## What's taken for granted

What the code asks on its way is a `Quick`, with what has to hold of it:

- `one`: whether two terms are one object. One object is the same as itself (`cmp n n` holds).
- `hash`: terms that are the same have one hash.
- `finds`: whether a pair is in the table. It goes by addresses: it says yes only for a pair that's in it, and can miss one with the same
  terms.
- `known`: the memo of earlier comparisons has only pairs that are the same.
- `keeps`: which pairs are put in the table at all, those where both are used more than once.

| here | in the code | as read |
|---|---|---|
| `child`: `one` | `ports/slean-leanobj/src/expr_eq.rs` `ExprEq::child` | `9a745c2c` |
| `child`: the rest | `ports/slean-leanobj/src/expr_eq.rs` `ExprEq::apply_node` | `e1bfa4c0` |
| `finds`, `keeps` | `ports/slean-leanobj/src/expr_eq.rs` `ExprEq::check_cache` | `add69a2b` |
| `walk`, `spine` | `ports/slean-leanobj/src/expr_eq.rs` `ExprEq::walk` | `59d682a1` |
-/

namespace BinderNamesFirst

/-- A term as `Expr` has it. -/
inductive Tm (N X : Type) where
  | leaf (x : X)
  | app (f a : Tm N X)
  | lam (n : N) (t b : Tm N X)
  | all (n : N) (t b : Tm N X)
  | letE (n : N) (isHave : Bool) (t v b : Tm N X)
  | mdata (x : X) (e : Tm N X)
  | proj (x : X) (e : Tm N X)

variable {N X : Type} [BEq X]

/-- Whether two terms are the same in everything, their binders' names by `cmp`. -/
def same (cmp : N → N → Bool) : Tm N X → Tm N X → Bool
  | .leaf x, .leaf y => x == y
  | .app f a, .app g b => same cmp f g && same cmp a b
  | .lam n t b, .lam m s c | .all n t b, .all m s c => cmp n m && same cmp t s && same cmp b c
  | .letE n h t v b, .letE m k s u c => cmp n m && h == k && same cmp t s && same cmp v u && same cmp b c
  | .mdata x e, .mdata y d | .proj x e, .proj y d => x == y && same cmp e d
  | _, _ => false

/-- What the walk asks on its way. -/
structure Quick (N X : Type) [BEq X] where
  cmp : N → N → Bool
  one : Tm N X → Tm N X → Bool
  hash : Tm N X → UInt32
  finds : List (Tm N X × Tm N X) → Tm N X → Tm N X → Bool
  known : Tm N X → Tm N X → Bool
  keeps : Tm N X → Tm N X → Bool
  /-- Of one object. -/
  one_same : ∀ {a b}, one a b → same cmp a b
  hash_same : ∀ {a b}, same cmp a b → hash a = hash b
  finds_mem : ∀ {S a b}, finds S a b → (a, b) ∈ S
  known_same : ∀ {a b}, known a b → same cmp a b

variable (q : Quick N X)

/-- The pairs met. -/
abbrev Met (N X : Type) := List (Tm N X × Tm N X)

/-- `go` where the answer so far is yes. -/
def andThen (r : Bool × Met N X) (go : Met N X → Bool × Met N X) : Bool × Met N X := if r.1 then go r.2 else r

mutual

/-- Two terms, wherever they stand. -/
def child (a b : Tm N X) (S : Met N X) : Bool × Met N X :=
  if q.one a b then (true, S)
  else if q.hash a ≠ q.hash b then (false, S)
  else if q.finds S a b then (true, S)
  else
    let S := if q.keeps a b then (a, b) :: S else S
    if q.known a b then (true, S) else walk a b S
termination_by (sizeOf a, 1)

/-- Two nodes: the binder's name first. -/
def walk (a b : Tm N X) (S : Met N X) : Bool × Met N X :=
  match a, b with
  | .leaf x, .leaf y => (x == y, S)
  | .mdata x e, .mdata y d | .proj x e, .proj y d => andThen (child e d S) fun S => (x == y, S)
  | .app f a, .app g b => andThen (child a b S) fun S => spine f g S
  | .lam n t b, .lam m s c | .all n t b, .all m s c =>
    if q.cmp n m then andThen (child t s S) fun S => child b c S else (false, S)
  | .letE n h t v b, .letE m k s u c =>
    if q.cmp n m && h == k then andThen (child t s S) fun S => andThen (child v u S) fun S => child b c S else (false, S)
  | _, _ => (false, S)
termination_by (sizeOf a, 0)

/-- The functions of two applications, from the last argument on. -/
def spine (f g : Tm N X) (S : Met N X) : Bool × Met N X :=
  if q.one f g then (true, S)
  else match f, g with
    | .app f a, .app g b => andThen (child a b S) fun S => spine f g S
    | .app .., _ => (false, S)
    | f, g => child f g S
termination_by (sizeOf f, 2)

end

/-- What the pairs met are, before a term is compared that's part of those under way: the same, or under way (and so larger). -/
def Fine (S : Met N X) (n : Nat) : Prop := ∀ p ∈ S, same q.cmp p.1 p.2 ∨ n < sizeOf p.1

/-- What's right for `a` and `b`: the answer, and that where it's yes only pairs that are the same came to those met. -/
def Right (a b : Tm N X) (S : Met N X) (r : Bool × Met N X) : Prop :=
  r.1 = same q.cmp a b ∧ (r.1 = true → ∀ p ∈ r.2, p ∈ S ∨ same q.cmp p.1 p.2)

variable {q}

theorem Fine.after {S S' : Met N X} {n m : Nat} (h : Fine q S n) (le : m ≤ n)
    (new : ∀ p ∈ S', p ∈ S ∨ same q.cmp p.1 p.2) : Fine q S' m := fun p mem =>
  match new p mem with
  | .inr s => .inl s
  | .inl old => (h p old).imp id (Nat.lt_of_le_of_lt le)

/-- One after the other: `r` for `a` and `b`, and where it's yes `go`, which is right for `c` and `d` with the pairs that `r` left. -/
theorem Right.next {a b c d e f : Tm N X} {S : Met N X} {r : Bool × Met N X} {go : Met N X → Bool × Met N X}
    (h₁ : Right q a b S r) (h₂ : r.1 = true → Right q c d r.2 (go r.2))
    (both : same q.cmp e f = (same q.cmp a b && same q.cmp c d)) : Right q e f S (andThen r go) := by
  obtain ⟨r, S₁⟩ := r
  cases r with
  | false => exact ⟨by simp [andThen, both, ← h₁.1], by simp [andThen]⟩
  | true =>
    have h := h₂ rfl
    refine ⟨by simp [andThen, both, ← h₁.1, h.1], fun yes p mem => ?_⟩
    rcases h.2 yes p mem with old | s
    · exact h₁.2 rfl p old
    · exact .inr s

/-- What's below `a`, where the walk is at `a`: only what's under way is larger. -/
theorem Fine.below {S : Met N X} {a c : Tm N X} (h : ∀ p ∈ S, same q.cmp p.1 p.2 ∨ sizeOf a ≤ sizeOf p.1) (lt : sizeOf c < sizeOf a) :
    Fine q S (sizeOf c) := fun p mem => (h p mem).imp id (Nat.lt_of_lt_of_le lt)

/-- Two nodes of different kinds. -/
theorem of_two_kinds {cmp : N → N → Bool} {a b : Tm N X}
    (leaf : ∀ x y, a = .leaf x → b = .leaf y → False)
    (mdata : ∀ x e y d, a = .mdata x e → b = .mdata y d → False)
    (proj : ∀ x e y d, a = .proj x e → b = .proj y d → False)
    (app : ∀ f a' g b', a = .app f a' → b = .app g b' → False)
    (lam : ∀ n t b' m s c, a = .lam n t b' → b = .lam m s c → False)
    (all : ∀ n t b' m s c, a = .all n t b' → b = .all m s c → False)
    (letE : ∀ n h t v b' m k s u c, a = .letE n h t v b' → b = .letE m k s u c → False) : same cmp a b = false := by
  cases a <;> cases b <;> first
    | rfl
    | exact (leaf _ _ rfl rfl).elim
    | exact (mdata _ _ _ _ rfl rfl).elim
    | exact (proj _ _ _ _ rfl rfl).elim
    | exact (app _ _ _ _ rfl rfl).elim
    | exact (lam _ _ _ _ _ _ rfl rfl).elim
    | exact (all _ _ _ _ _ _ rfl rfl).elim
    | exact (letE _ _ _ _ _ _ _ _ _ _ rfl rfl).elim

theorem right_all (n : Nat) (a b : Tm N X) (S : Met N X) (le : sizeOf a ≤ n) :
    (Fine q S (sizeOf a) → Right q a b S (child q a b S)) ∧ (Fine q S (sizeOf a) → Right q a b S (spine q a b S)) := by
  induction n generalizing a b S with
  | zero => cases a <;> simp at le
  | succ n ih =>
    have leaf : ∀ x y (S : Met N X), Right q (.leaf x) (.leaf y) S (x == y, S) := fun x y S => ⟨by simp [same], fun _ p mem => .inl mem⟩
    have no : ∀ {a b : Tm N X} {S : Met N X}, same q.cmp a b = false → Right q a b S (false, S) := fun h => ⟨h.symm, by simp⟩
    have yes : ∀ {a b : Tm N X} {S : Met N X}, same q.cmp a b = true → Right q a b S (true, S) := fun h => ⟨h.symm, fun _ p mem => .inl mem⟩
    have walked : ∀ S : Met N X, (∀ p ∈ S, same q.cmp p.1 p.2 ∨ sizeOf a ≤ sizeOf p.1) → Right q a b S (walk q a b S) := by
      intro S fine
      have below : ∀ {c : Tm N X}, sizeOf c < sizeOf a → Fine q S (sizeOf c) := fun lt => Fine.below fine lt
      -- the binder's parts, one after the other
      have two : ∀ {t s b' c' : Tm N X}, sizeOf t < sizeOf a → sizeOf b' < sizeOf a →
          (same q.cmp a b = (same q.cmp t s && same q.cmp b' c')) → Right q a b S (andThen (child q t s S) fun S => child q b' c' S) :=
        fun {t s b' c'} lt₁ lt₂ both =>
          have h := (ih t s S (by omega)).1 (below lt₁)
          h.next (fun r => (ih b' c' _ (by omega)).1 ((below lt₂).after (Nat.le_refl _) (h.2 r))) both
      unfold walk
      split
      · exact leaf _ _ _
      · rename_i x e y d
        exact ((ih e d S (by simp at le; omega)).1 (below (by simp))).next (fun _ => leaf x y _) (by simp [same, Bool.and_comm])
      · rename_i x e y d
        exact ((ih e d S (by simp at le; omega)).1 (below (by simp))).next (fun _ => leaf x y _) (by simp [same, Bool.and_comm])
      · rename_i f a g b
        have h := (ih a b S (by simp at le; omega)).1 (below (by simp; omega))
        exact h.next (fun r => (ih f g _ (by simp at le; omega)).2 ((below (by simp; omega)).after (Nat.le_refl _) (h.2 r)))
          (by simp [same, Bool.and_comm])
      · split
        · rename_i names
          exact two (by simp; omega) (by simp; omega) (by simp [same, names])
        · rename_i names
          exact no (by simp [same, names])
      · split
        · rename_i names
          exact two (by simp; omega) (by simp; omega) (by simp [same, names])
        · rename_i names
          exact no (by simp [same, names])
      · split
        · rename_i n h t v b m k s u c names
          have first := (ih t s S (by simp at le; omega)).1 (below (by simp; omega))
          refine first.next (c := .app b v) (d := .app c u) (fun r => ?_) (by simp at names; simp [same, names, Bool.and_comm, Bool.and_left_comm])
          have second := (ih v u _ (by simp at le; omega)).1 ((below (by simp; omega)).after (Nat.le_refl _) (first.2 r))
          refine second.next (c := b) (d := c) (fun r' => ?_) (by simp [same, Bool.and_comm])
          exact (ih b c _ (by simp at le; omega)).1 (((below (by simp; omega)).after (Nat.le_refl _) (first.2 r)).after (Nat.le_refl _) (second.2 r'))
        · rename_i names
          exact no (by simp [same]; simp at names; grind)
      · rename_i h₁ h₂ h₃ h₄ h₅ h₆ h₇
        exact no (of_two_kinds h₁ h₂ h₃ h₄ h₅ h₆ h₇)
    have whole : Fine q S (sizeOf a) → Right q a b S (child q a b S) := by
      intro fine
      unfold child
      split
      · exact yes (q.one_same ‹_›)
      split
      · rename_i differ
        exact no (Bool.eq_false_iff.2 fun h => differ (q.hash_same h))
      split
      · rename_i found
        exact yes ((fine _ (q.finds_mem found)).resolve_right (Nat.lt_irrefl _))
      -- the pair is under way from here on
      have came : ∀ p ∈ (if q.keeps a b then (a, b) :: S else S), p = (a, b) ∨ p ∈ S := by
        intro p mem
        split at mem
        · simpa using mem
        · exact .inr mem
      simp only []
      by_cases known : q.known a b
      · rw [ite_eq_left known]
        refine ⟨(q.known_same known).symm, fun _ p mem => ?_⟩
        rcases came p mem with rfl | old
        · exact .inr (q.known_same known)
        · exact .inl old
      · rw [ite_eq_right known]
        have h := walked _ fun p mem => by
          rcases came p mem with rfl | old
          · exact .inr (Nat.le_refl _)
          · exact (fine p old).imp id Nat.le_of_lt
        refine ⟨h.1, fun r p mem => ?_⟩
        rcases h.2 r p mem with new | s
        · rcases came p new with rfl | old
          · exact .inr (h.1 ▸ r)
          · exact .inl old
        · exact .inr s
    refine ⟨whole, fun fine => ?_⟩
    unfold spine
    split
    · exact yes (q.one_same ‹_›)
    split
    · rename_i f a g b _
      have first := (ih a b S (by simp at le; omega)).1 (Fine.after fine (by simp) fun p mem => .inl mem)
      exact first.next (fun r => (ih f g _ (by simp at le; omega)).2 (Fine.after fine (by simp; omega) (first.2 r))) (by simp [same, Bool.and_comm])
    · rename_i other
      refine no ?_
      cases b with
      | app g b => exact (other _ _ rfl).elim
      | _ => rfl
    · exact whole fine

/-- The walk's answer is the one that comparing everything gives. -/
theorem right (a b : Tm N X) : (child q a b []).1 = same q.cmp a b :=
  ((right_all (sizeOf a) a b [] (Nat.le_refl _)).1 (by simp [Fine])).1

theorem same_iff [LawfulBEq X] [BEq N] [LawfulBEq N] (a b : Tm N X) : same (· == ·) a b ↔ a = b := by
  induction a generalizing b with
  | leaf x => cases b <;> simp [same]
  | app f a hf ha => cases b <;> simp [same, hf, ha]
  | lam n t e ht he | all n t e ht he => cases b <;> simp [same, ht, he, and_assoc]
  | letE n h t v e ht hv he => cases b <;> simp [same, ht, hv, he, and_assoc]
  | mdata x e he | proj x e he => cases b <;> simp [same, he]

/-- `Expr.equal`: yes for the same terms alone. -/
theorem equal [LawfulBEq X] [BEq N] [LawfulBEq N] (names : q.cmp = (· == ·)) (a b : Tm N X) : (child q a b []).1 ↔ a = b := by
  rw [right, names, same_iff]

end BinderNamesFirst

#print axioms BinderNamesFirst.right
#print axioms BinderNamesFirst.equal
