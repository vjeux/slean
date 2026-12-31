/-!
# A constant that was found right once is right wherever its digest comes again (`engines/slean-kernel/src/nbe/grounded.rs`, spec 014 FR116)

A program that `decide` is run as has one step that's right only among well typed terms. So its `true` counts only once the kernel has checked itself every constant that the question
rests on. Those are some hundreds for a question, and nearly the same ones for the next. So what was found right is kept for as long as the process lives, by a digest: of what the kernel
takes for its own in that environment, of all that the constant says (an inductive type with its whole block), and of the digests of all that it names, in the order in which it names them.

An import can be forged, and another one can have another constant under the same name. This file proves that nobody is taken in by that, and that nobody's answer goes by what others have asked:
- `same_below`: two constants with one digest are one, and so are all constants below them, name by name, in whichever environments they stand. So where one says something else, or one far
  below it does, its digest is another (`another_below`).
- `same_check`: a check sees of its environment what's below the constant that it checks, and nothing else (`World.under`). So it says the same of two constants with one digest, whatever else
  the two environments have, down to the steps that it takes.
- `right`: if the digest of a constant is among those that were kept, then a check that's made now accepts it in as many steps as were kept with it, and accepts each constant below it. So who
  finds it there has the answer that he would get without: nobody goes by a name, by who wrote an import, by an environment that's gone, or by what somebody else has asked before.

## What's taken as given

- Two different texts have different digests (`apart`): BLAKE3's, 32 bytes.
- What a constant names, and in which order, goes by what it says, and by what's the kernel's own there (`names`): that's also which of the constants there are that a check asks for by itself.
- What a check says goes by what it sees and by nothing else (`check` is a function): it begins from nothing, gets a constant of the environment only by `Vk::decl` or `Vk::decl_any`, which know of
  no other one than these (`Vk::may_see`), and has the same stack wherever it's made (`Vk::sees_only`). It can ask for others, and finds that there's none: for a type that's nested in another one
  the kernel declares helpers (`_nested.List_1`), and asks first whether somebody has that name. (How deep it gets goes by the numbers of its terms, too, for some of its tables lose what they had
  at the same place. So one that needs nearly all of its 64 MiB can end otherwise in another session, as a declaration's own check can that needs nearly all of its stack. In the largest project
  that was looked at the deepest one needs less than 1 MiB.)
- A constant has a digest only if everything below it has one, so nothing that's made of itself has any (`Has`).

| here | in the code | as read |
|---|---|---|
| `World.has`: whose block a name is one of, and that it's in it | `engines/slean-kernel/src/nbe/grounded.rs` `Grounding::unit` | `738e5bfc` |
| the same: and that no constant is one of two | `engines/slean-kernel/src/nbe/grounded.rs` `Grounding::begins` | `b4ae11c7` |
| the constants of a block, and that no proof is among what they say | `engines/slean-kernel/src/nbe/grounded.rs` `Grounding::whole` | `246bfdc7` |
| what's under a digest: `World.own`, what it says, `names` | `engines/slean-kernel/src/nbe/grounded.rs` `Grounding::making_of` | `7f59732e` |
| `Has` | `engines/slean-kernel/src/nbe/grounded.rs` `Grounding::digest` | `32776da5` |
| `Kept`: what it names was found right before it's asked itself | `engines/slean-kernel/src/nbe/grounded.rs` `Grounding::goes_on` | `aad5203e` |
| `Kept.checked`: who adds one | `engines/slean-kernel/src/nbe/grounded.rs` `checks` | `1edf40fe` |
| that it counts for whoever may take as many steps | `engines/slean-kernel/src/nbe/grounded.rs` `Grounding::is_right` | `391d5745` |
| `World.under`: what it names | `engines/slean-kernel/src/nbe/grounded.rs` `Sees::below` | `777e3b30` |
| the same: and what these name, and so on | `engines/slean-kernel/src/nbe/grounded.rs` `Sees::has` | `654d5a6c` |
| the same: that a check sees no others | `engines/slean-kernel/src/nbe/mod.rs` `Vk::may_see` | `ae59bdd8` |
| `check`: from nothing, with that and a stack of its own | `engines/slean-kernel/src/nbe/grounded.rs` `Vk::sees_only` | `9ad390a3` |
| the same: that nobody begins with less stack | `engines/slean-kernel/src/nbe/grounded.rs` `Grounding::go` | `92e1b883` |
| the same: what it's of | `engines/slean-kernel/src/nbe/grounded.rs` `Vk::checks_again` | `e8cc2a1f` |
| the two ways to a constant of the environment | `engines/slean-kernel/src/nbe/mod.rs` `Vk::decl` | `df489c49` |
| the same, whatever its place | `engines/slean-kernel/src/nbe/mod.rs` `Vk::decl_any` | `655143fc` |
| that nobody asks a loader for another one | `engines/slean-kernel/src/nbe/mod.rs` `Vk::ensure_slow` | `35616983` |
-/

namespace FoundRight

variable {Name Unit_ Own Digest : Type}

/-- An environment as such a check sees it: the constant of each name, with its whole block; and what the kernel takes for its own there. -/
structure World (Name Unit_ Own : Type) where
  has : Name → Option Unit_
  own : Own

/-- What a block names (its own constants left out), and the digest of what's its own, what it says, and the digests of those. -/
structure Digests (Name Unit_ Own Digest : Type) where
  names : Own → Unit_ → List Name
  of : Own → Unit_ → List Digest → Digest
  /-- Different texts have different digests. -/
  apart : ∀ {o o' u u' l l'}, of o u l = of o' u' l' → o = o' ∧ u = u' ∧ l = l'

variable (D : Digests Name Unit_ Own Digest)

mutual
/-- The digest of a name's constant in this environment. -/
inductive Has (E : World Name Unit_ Own) : Name → Digest → Prop where
  | mk {n u l} (is : E.has n = some u) (its : HasAll E (D.names E.own u) l) : Has E n (D.of E.own u l)
inductive HasAll (E : World Name Unit_ Own) : List Name → List Digest → Prop where
  | nil : HasAll E [] []
  | cons {n d ns ds} (h : Has E n d) (hs : HasAll E ns ds) : HasAll E (n :: ns) (d :: ds)
end

/-- `a` is `n`, or one that it names, or one that such a one names, and so on. -/
inductive Below (E : World Name Unit_ Own) : Name → Name → Prop where
  | it {n} : Below E n n
  | of {n u k a} (is : E.has n = some u) (m : k ∈ D.names E.own u) (b : Below E k a) : Below E n a

variable {D}

theorem HasAll.get {E : World Name Unit_ Own} : ∀ {ns ds}, HasAll D E ns ds → ∀ {k}, k ∈ ns → ∃ d, d ∈ ds ∧ Has D E k d
  | _, _, .cons h hs, k, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨d, md, hd⟩ := hs.get m
      exact ⟨d, List.mem_cons_of_mem _ md, hd⟩

/-- Of two lists of the same names with the same digests, each name has one digest in both. -/
theorem HasAll.both {E E' : World Name Unit_ Own} : ∀ {ns ds}, HasAll D E ns ds → HasAll D E' ns ds → ∀ {k}, k ∈ ns → ∃ d, Has D E k d ∧ Has D E' k d
  | _, _, .cons h hs, .cons h' hs', k, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, h, h'⟩
    · exact hs.both hs' m

/-- What two constants with one digest have in common: what they say, what's the kernel's own there, and the digest of each that they name. -/
theorem Has.open_ {E E' : World Name Unit_ Own} {n n' : Name} {d : Digest} (h : Has D E n d) (h' : Has D E' n' d) :
    E.own = E'.own ∧ ∃ u, E.has n = some u ∧ E'.has n' = some u ∧ ∀ k ∈ D.names E.own u, ∃ d, Has D E k d ∧ Has D E' k d := by
  cases h with | mk is its =>
  generalize e : D.of E.own _ _ = d at h'
  cases h' with | mk is' its' =>
  obtain ⟨o, rfl, rfl⟩ := D.apart e
  exact ⟨o, _, is, is', fun k m => its.both (o ▸ its') m⟩

/-- **Two constants with one digest are one, and so are all below them, by their names.** -/
theorem same_below {E E' : World Name Unit_ Own} {n a : Name} {d : Digest} (h : Has D E n d) (h' : Has D E' n d) (b : Below D E n a) : E.has a = E'.has a := by
  induction b generalizing d with
  | it => obtain ⟨_, u, e, e', _⟩ := h.open_ h'; rw [e, e']
  | of is m _ ih =>
    obtain ⟨_, u, e, _, all⟩ := h.open_ h'
    rw [is] at e; cases e
    obtain ⟨_, hk, hk'⟩ := all _ m
    exact ih hk hk'

/-- So where one that's below it says something else, or the kernel takes something else for its own, the digest is another. -/
theorem another_below {E E' : World Name Unit_ Own} {n a : Name} {d d' : Digest} (h : Has D E n d) (h' : Has D E' n d') (b : Below D E n a) (another : E.has a ≠ E'.has a ∨ E.own ≠ E'.own) :
    d ≠ d' := by
  rintro rfl
  exact another.elim (fun ne => ne (same_below h h' b)) fun ne => ne (h.open_ h').1

mutual
/-- A name has one digest in an environment, -/
theorem Has.one {E : World Name Unit_ Own} : ∀ {n d d'}, Has D E n d → Has D E n d' → d = d'
  | _, _, _, .mk is its, .mk is' its' => by
    rw [is] at is'; cases is'
    rw [HasAll.one its its']
/-- and so have the names of a list. -/
theorem HasAll.one {E : World Name Unit_ Own} : ∀ {ns l l'}, HasAll D E ns l → HasAll D E ns l' → l = l'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h hs, .cons h' hs' => by rw [Has.one h h', HasAll.one hs hs']
end

/-- What's below one is below the other. -/
theorem below_too {E E' : World Name Unit_ Own} {n a : Name} {d : Digest} (h : Has D E n d) (h' : Has D E' n d) (b : Below D E n a) : Below D E' n a := by
  induction b generalizing d with
  | it => exact .it
  | of is m _ ih =>
    obtain ⟨o, u, e, e', all⟩ := h.open_ h'
    rw [is] at e; cases e
    obtain ⟨_, hk, hk'⟩ := all _ m
    exact .of e' (o ▸ m) (ih hk hk')

open Classical in
/-- All that a check of `u` sees of its environment: what's below `u`, as it is there, and nothing else. Not `u` either, which is about to be checked. -/
noncomputable def World.under (D : Digests Name Unit_ Own Digest) (E : World Name Unit_ Own) (u : Unit_) : World Name Unit_ Own where
  has a := if ∃ k ∈ D.names E.own u, Below D E k a then E.has a else none
  own := E.own

/-- Where one constant has the same digest in two environments, what's under it is the same in both. -/
theorem under_is_one {E E' : World Name Unit_ Own} {u : Unit_} (own : E.own = E'.own) (all : ∀ k ∈ D.names E.own u, ∃ d, Has D E k d ∧ Has D E' k d) : E.under D u = E'.under D u := by
  have has : (E.under D u).has = (E'.under D u).has := by
    funext a
    simp only [World.under]
    rw [← own]
    by_cases b : ∃ k ∈ D.names E.own u, Below D E k a
    · obtain ⟨k, m, bk⟩ := b
      obtain ⟨_, hk, hk'⟩ := all k m
      rw [ite_eq_left ⟨k, m, bk⟩, ite_eq_left ⟨k, m, below_too hk hk' bk⟩, same_below hk hk' bk]
    · rw [ite_eq_right b, ite_eq_right]
      rintro ⟨k, m, bk⟩
      obtain ⟨_, hk, hk'⟩ := all k m
      exact b ⟨k, m, below_too hk' hk bk⟩
  have : ∀ {A B : World Name Unit_ Own}, A.has = B.has → A.own = B.own → A = B := by
    intro A B h o; cases A; cases B; cases h; cases o; rfl
  exact this has own

/-! ## What was found once -/

variable (D) {Answer : Type} (check : World Name Unit_ Own → Unit_ → Answer)

/-- What the check of `u` says that's made in this environment, and its steps: whatever it goes by there is what it sees. -/
noncomputable def says (E : World Name Unit_ Own) (u : Unit_) : Answer := check (E.under D u) u

variable {D}

/-- **Two constants with one digest are one, and a check says the same of it in both environments**: yes or no, at a limit or not, and in as many steps. -/
theorem same_check {E E' : World Name Unit_ Own} {n n' : Name} {d : Digest} (h : Has D E n d) (h' : Has D E' n' d) : ∃ u, E.has n = some u ∧ E'.has n' = some u ∧ says D check E u = says D check E' u := by
  obtain ⟨own, u, e, e', all⟩ := h.open_ h'
  exact ⟨u, e, e', by unfold says; rw [under_is_one own all]⟩

variable (D) (accepts : World Name Unit_ Own → Unit_ → Option Nat)

/-- The digests that are kept, each with the steps of a check (`accepts` says how many that takes, if it says yes): of a constant that the kernel has accepted, in some environment, where all that
it names were found right before (`its`: their digests there, and their steps). -/
inductive Kept : Digest → Nat → Prop where
  | checked {E : World Name Unit_ Own} {n u d steps} (its : Name → Digest × Nat) (h : Has D E n d) (is : E.has n = some u) (have_ : ∀ k ∈ D.names E.own u, Has D E k (its k).1)
      (kept : ∀ k ∈ D.names E.own u, Kept (its k).1 (its k).2) (yes : says D accepts E u = some steps) : Kept d steps

variable {D} {accepts}

/-- **A constant whose digest is kept is accepted by a check that's made now, in as many steps.** -/
theorem as_now {E : World Name Unit_ Own} {n : Name} {d : Digest} {steps : Nat} (k : Kept D accepts d steps) (h : Has D E n d) : ∃ u, E.has n = some u ∧ says D accepts E u = some steps := by
  cases k with
  | checked _ h0 is0 _ _ yes =>
    obtain ⟨u, e0, e, same⟩ := same_check accepts h0 h
    rw [is0] at e0; cases e0
    exact ⟨_, e, same ▸ yes⟩

/-- **And so is each one below it,** in some number of steps. -/
theorem right {E : World Name Unit_ Own} {n a : Name} {d : Digest} {steps : Nat} (k : Kept D accepts d steps) (h : Has D E n d) (b : Below D E n a) :
    ∃ u s, E.has a = some u ∧ says D accepts E u = some s := by
  induction k generalizing n with
  | @checked E0 _ u0 _ steps its h0 is0 have_ kept yes ih =>
    cases b with
    | it =>
      obtain ⟨u, e, y⟩ := as_now (.checked its h0 is0 have_ kept yes) h
      exact ⟨u, _, e, y⟩
    | of is m b =>
      obtain ⟨o, u, e0, e, all⟩ := h0.open_ h
      rw [is0] at e0; cases e0
      rw [e] at is; cases is
      rw [← o] at m
      obtain ⟨_, hk, hk'⟩ := all _ m
      exact ih _ m (Has.one hk (have_ _ m) ▸ hk') b

#print axioms same_below
#print axioms another_below
#print axioms same_check
#print axioms as_now
#print axioms right

end FoundRight
