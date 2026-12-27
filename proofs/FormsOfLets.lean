/-!
# A form that was kept is found where it isn't asked for by the whole term (`engines/slean-kernel/src/nbe/whnf.rs`, spec 014 FR109)

Lean's kernel keeps the form of some terms (`m_whnf_core`), and asks its table for each term that a reduction comes by. slean's has the forms by the
terms' keys: two values have one key exactly if they stand for one term (`proofs/kernel-key`, `the_key_iff`). To know a `let`'s key all of its term is
read, the `let`s below it, too, so a chain of them took the square of its length. Now a `let`'s key is asked for only if some `let` with the same value
for its variable has had a form kept, which is seen by that value's key alone (`lets_kept`). And it isn't asked for at all where Lean's kernel never
keeps a form: for a constant's application and for a variable.

`asked_as_always`: whatever was kept and forgotten before, in whatever order, this gives what the table has under the term's key. So nothing is found
that Lean's wouldn't find, and nothing is missed. The reason: two `let`s that are one term have one value (`value_term`), so what the first one's value
was noted under is what the second one asks for.

Not proved here, but taken as it is: `the_key_iff` and `the_key_term` (`World.key_iff`, `World.key_term`), which are proved there; that whether a value is a
`let`, a constant's application or a variable is its term's (`World.isLet`, `World.never` go by the term: `Shape` and `Tag` have one kind for each); and
that a `let` value's `let_value` stands for the value that its term has (`World.value_term`): it's that term under the `let`'s own environment and
universe substitution, by which the whole term is read, too.

| here | in the code | as read |
|---|---|---|
| `State.asked` | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::kept_form` | `78f30f09` |
| `State.asked`: `has` | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::is_let_kept` | `323407ec` |
| `State.keep` | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::keep_form` | `b63d74b9` |
| `Step.keep`: only for a term that isn't `never` | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::whnf_core_steps` | `394c8121` |
| `World.value` | `engines/slean-kernel/src/nbe/eval.rs` `Vk::let_value` | `05c2e50b` |
| `Step.forget`: both together | `engines/slean-kernel/src/nbe/mod.rs` `Vk::forget_answers` | `962c87f3` |
| `Step.forget`: both together | `engines/slean-kernel/src/nbe/mod.rs` `Vk::start_session` | `9214867b` |

A build with assertions asks the table all the same, and stops if it finds a form where this says that there's none.
-/

namespace FormsOfLets

variable {V T : Type}

/-- Values, and the terms that they stand for. -/
structure World (V T : Type) where
  term : V → T
  key : V → V
  key_iff : ∀ v w, key v = key w ↔ term v = term w
  key_term : ∀ v, term (key v) = term v
  /-- Whether a term is a `let`. -/
  isLet : T → Bool
  /-- Whether it's a constant's application or a variable. -/
  never : T → Bool
  /-- The value of a `let` value's variable. -/
  value : V → V
  /-- The value that a `let` has for its variable. -/
  valueOf : T → T
  value_term : ∀ v, isLet (term v) = true → term (value v) = valueOf (term v)

/-- The forms that are kept, by key, and the keys of the values of the `let`s among them. -/
structure State (V : Type) where
  form : V → Option V
  has : V → Bool

namespace State

def empty : State V := { form := fun _ => none, has := fun _ => false }

variable [DecidableEq V]

/-- `keep_form`: for the term of the key `k`; what's there stays. -/
def keep (W : World V T) (s : State V) (k : V) (form : V) : State V :=
  if (s.form k).isSome then s else
    { form := fun x => if x = k then some form else s.form x
      has := fun x => if W.isLet (W.term k) = true ∧ x = W.key (W.value k) then true else s.has x }

/-- `kept_form`: what a reduction is told of `v`. -/
def asked (W : World V T) (s : State V) (v : V) : Option V :=
  if W.never (W.term v) then none
  else if W.isLet (W.term v) && !s.has (W.key (W.value v)) then none
  else s.form (W.key v)

end State

variable [DecidableEq V]

/-- What happens to the table: a reduction keeps a form for a term that it came by, under its key, or all is forgotten. -/
inductive Step (W : World V T) : State V → State V → Prop where
  | keep (s : State V) (v form : V) (h : W.never (W.term v) = false) : Step W s (s.keep W (W.key v) form)
  | forget (s : State V) : Step W s State.empty

inductive Reached (W : World V T) : State V → Prop where
  | start : Reached W State.empty
  | step {s t : State V} : Reached W s → Step W s t → Reached W t

/-- What a form is under: a key, of a term that isn't `never`, and if that's a `let`, the key of its value is noted. -/
def Good (W : World V T) (s : State V) : Prop :=
  ∀ k, (s.form k).isSome = true → W.never (W.term k) = false ∧ (W.isLet (W.term k) = true → s.has (W.key (W.value k)) = true)

omit [DecidableEq V] in
theorem good_empty (W : World V T) : Good W (State.empty : State V) := by
  intro k h
  simp [State.empty] at h

theorem good_step {W : World V T} {s t : State V} (g : Good W s) (h : Step W s t) : Good W t := by
  cases h with
  | forget => exact good_empty W
  | keep v form hv =>
    unfold State.keep
    split
    · exact g
    · intro k hk
      by_cases e : k = W.key v
      · subst e
        refine ⟨by rw [W.key_term]; exact hv, fun hl => ?_⟩
        simp [hl]
      · simp only [e, ↓reduceIte] at hk
        refine ⟨(g k hk).1, fun hl => ?_⟩
        by_cases c : W.isLet (W.term (W.key v)) = true ∧ W.key (W.value k) = W.key (W.value (W.key v))
        · simp [c]
        · simp only [c, ↓reduceIte]
          exact (g k hk).2 hl

theorem good_reached {W : World V T} {s : State V} (h : Reached W s) : Good W s := by
  induction h with
  | start => exact good_empty W
  | step _ st ih => exact good_step ih st

omit [DecidableEq V] in
/-- Two `let`s that are one term have one key for the value of their variable. -/
theorem value_key (W : World V T) {v w : V} (h : W.term v = W.term w) (hl : W.isLet (W.term v) = true) :
    W.key (W.value v) = W.key (W.value w) := by
  rw [W.key_iff, W.value_term v hl, W.value_term w (h ▸ hl), h]

/-- What a reduction is told of a term is what the table has under the term's key. -/
theorem asked_as_always {W : World V T} {s : State V} (h : Reached W s) (v : V) : s.asked W v = s.form (W.key v) := by
  have g := good_reached h (W.key v)
  rw [W.key_term] at g
  cases hf : s.form (W.key v) with
  | none => simp [State.asked, hf]
  | some f =>
    obtain ⟨hn, hv⟩ := g (by simp [hf])
    unfold State.asked
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    by_cases hl : W.isLet (W.term v) = true
    · have : s.has (W.key (W.value v)) = true := by
        rw [value_key W (W.key_term v).symm hl]
        exact hv hl
      simp [this, hf]
    · simp [hl, hf]

/-- As a control: without the note of a `let`'s value a form that's there is missed. -/
def unnoted (s : State V) (k : V) (form : V) : State V :=
  { form := fun x => if x = k then some form else s.form x, has := s.has }

example : ∃ (W : World Bool Bool) (v : Bool),
    (unnoted State.empty (W.key v) true).asked W v ≠ (unnoted (State.empty : State Bool) (W.key v) true).form (W.key v) :=
  ⟨{ term := id, key := id, key_iff := by simp, key_term := by simp, isLet := fun _ => true, never := fun _ => false, value := id, valueOf := id,
     value_term := by simp }, true, by simp [unnoted, State.asked, State.empty]⟩

end FormsOfLets

#print axioms FormsOfLets.asked_as_always
#print axioms FormsOfLets.good_reached
