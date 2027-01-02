/-!
# A statement's theorem stays where it was made (`slean check`, spec 033 FR14)

A line of a list can say what its proof has to prove: `{header, statement, target, cmd}`. The statement is elaborated where the header ends, as the type of a theorem by `sorry`, which the kernel
checks there. Then the proof is elaborated, and in the environment that it leaves the kernel is asked for a theorem of the statement's type whose value is the proof's own theorem.

What Lean declares for the statement alone (a function for each `match` in it, a theorem for each proof) has to be there for that question, and is carried over from the header's environment, each
constant through the kernel. The theorem by `sorry` was carried over with them, so the kernel checked it a second time, and nobody asked for it there. Where it's the statement's only constant,
nothing is carried over any more.

**What has to hold:** the kernel says the same of the proof with that theorem in the environment and without it, for any environment, any proof and any answer. `same_without` says so, and
`without_it` of what the code does.

A check is a function that asks an environment for constants by their names and can go by nothing else of it: `Asks`, as in proofs/kernel-beside, where `Environment::own_of` and `own` are what it
asks. Which names these are goes by the terms that it has: those of the declaration, and those of the constants that it was given (`goesBy`).

**Taken as given:** no constant that the check is given names the theorem. One that the kernel has checked names none that wasn't there, and the theorem never was: in the proof's environment a
constant of its name is the proof's own, and then the proof is refused before (`Stated::beside`). And what the proof's theorem rests on that got in without a check is checked before, in the
environment without the theorem (`Expected::is_proved`, `check_one`). (The header is the word of whoever asks, with whatever it let in without a check.) What goes before the kernel (`isDefEq` of the two types) finds constants by the names in these types, too, and its answer is
only what the kernel is asked.

| here | in the code | as read |
|---|---|---|
| `carried` | `engines/slean-driver/src/expected.rs` `Stated::beside` | `0cb0d8bd` |
| `c`, asked of the environment with it | `engines/slean-driver/src/expected.rs` `is_taken` | `db599d23` |
| no constant names it: who's asked before | `engines/slean-driver/src/expected.rs` `Expected::is_proved` | `06780787` |
| `own`: the statement's own constants | `engines/slean-driver/src/expected.rs` `added` | `10c1c70f` |
-/

namespace TheoremNobodyNames

variable {Name Const Answer : Type}

/-- An environment: the constant of each name that has one. -/
abbrev Env (Name Const : Type) := Name → Option Const

/-- A check: it asks for the constant of a name, goes on by what it gets, and gives an answer in the end. -/
inductive Asks (Name Const Answer : Type) where
  | done (a : Answer)
  | ask (n : Name) (next : Option Const → Asks Name Const Answer)

/-- The answer in the environment `e`. -/
def Asks.run (e : Env Name Const) : Asks Name Const Answer → Answer
  | done a => a
  | ask n next => (next (e n)).run e

/-- The constants that it's given there. -/
def Asks.given (e : Env Name Const) : Asks Name Const Answer → List Const
  | done _ => []
  | ask n next => (e n).toList ++ (next (e n)).given e

/-- It asks for no names but those of `ns`, and those that a constant names which it was given. -/
def Asks.goesBy (names : Const → List Name) : List Name → Asks Name Const Answer → Prop
  | _, done _ => True
  | ns, ask n next => n ∈ ns ∧ ∀ c, (next c).goesBy names (ns ++ c.toList.flatMap names)

/-- The environment with one more constant. -/
def Env.and [DecidableEq Name] (e : Env Name Const) (t : Name) (c : Const) : Env Name Const := fun n => if n = t then some c else e n

/-- **A constant that nobody names changes no answer.** -/
theorem same_without [DecidableEq Name] {names : Const → List Name} {e : Env Name Const} {t : Name} {its : Const} :
    ∀ {c : Asks Name Const Answer} {ns : List Name}, c.goesBy names ns → t ∉ ns → (∀ x ∈ c.given e, t ∉ names x) → c.run (e.and t its) = c.run e
  | .done _, _, _, _, _ => rfl
  | .ask n next, ns, by_names, not_named, none_names => by
    have other : n ≠ t := fun same => not_named (same ▸ by_names.1)
    have here : e.and t its n = e n := by simp [Env.and, other]
    show (next (e.and t its n)).run _ = (next (e n)).run e
    rw [here]
    refine same_without (by_names.2 (e n)) ?_ fun x hx => none_names x (List.mem_append_right _ hx)
    intro it
    rcases List.mem_append.1 it with it | it
    · exact not_named it
    · obtain ⟨x, hx, it⟩ := List.mem_flatMap.1 it
      exact none_names x (List.mem_append_left _ hx) it

/-- What's there of the statement's constants `own` beside those of the proof: each that the kernel takes (`takes`, which says what's there then), one after the other; nothing where the theorem `t`
is the only one. -/
def carried [DecidableEq Name] (takes : Env Name Const → Name → Env Name Const) (own : List Name) (t : Name) (e : Env Name Const) : Env Name Const :=
  if ∀ n ∈ own, n = t then e else own.foldl takes e

/-- As it was. -/
def carriedAll (takes : Env Name Const → Name → Env Name Const) (own : List Name) (e : Env Name Const) : Env Name Const := own.foldl takes e

/-- **The kernel says the same of a proof as it did when the theorem was carried over,** whether it was taken there or not. `says` is what the theorem is; `takes` adds to an environment the constant
that it's given, or leaves it as it is. -/
theorem without_it [DecidableEq Name] {names : Const → List Name} {takes : Env Name Const → Name → Env Name Const} {says : Const} {t : Name} {e : Env Name Const} {own : List Name}
    (adds : ∀ e, takes e t = e.and t says ∨ takes e t = e) {c : Asks Name Const Answer} {ns : List Name}
    (by_names : c.goesBy names ns) (not_named : t ∉ ns) (none_names : ∀ x ∈ c.given e, t ∉ names x) :
    c.run (carried takes own t e) = c.run (carriedAll takes own e) := by
  unfold carried
  split
  · next alone =>
    -- (the theorem may be in the list more than once: what's there for it is the same)
    have either : ∀ (own : List Name), (∀ n ∈ own, n = t) → own.foldl takes e = e ∨ own.foldl takes e = e.and t says := by
      intro own
      suffices ∀ e', e' = e ∨ e' = e.and t says → (∀ n ∈ own, n = t) → own.foldl takes e' = e ∨ own.foldl takes e' = e.and t says from this e (.inl rfl)
      induction own with
      | nil => exact fun _ h _ => h
      | cons n own ih =>
        intro e' h alone
        have nt : n = t := alone n (.head _)
        refine ih (takes e' n) ?_ fun m hm => alone m (.tail _ hm)
        rw [nt]
        have twice : (e.and t says).and t says = e.and t says := by
          funext m
          by_cases hm : m = t <;> simp [Env.and, hm]
        rcases h with rfl | rfl
        · exact (adds _).symm
        · rcases adds (e.and t says) with h | h
          · exact .inr (h.trans twice)
          · exact .inr h
    rcases either own alone with h | h
    · rw [carriedAll, h]
    · rw [carriedAll, h, same_without by_names not_named none_names]
  · rfl

/-! ## Controls -/

/-- A check that names the theorem does say another thing without it: so a proof that names it has to be refused before. -/
example : ∃ (c : Asks Unit Unit Bool) (e : Env Unit Unit), c.run (e.and () ()) ≠ c.run e :=
  ⟨.ask () fun c => .done c.isSome, fun _ => none, by decide⟩

/-- And one of the proof's constants that names it, which got in without a check, would lead to it: so these are checked before. -/
example : ∃ (c : Asks Bool (List Bool) Bool) (e : Env Bool (List Bool)), c.goesBy id [false] ∧ c.run (e.and true []) ≠ c.run e :=
  ⟨.ask false fun
      | some [true] => .ask true fun c => .done c.isSome
      | _ => .done false,
    fun n => if n then none else some [true],
    ⟨by simp, fun c => by
      dsimp only
      split
      · exact ⟨by simp, fun _ => trivial⟩
      · trivial⟩,
    by decide⟩

#print axioms same_without
#print axioms without_it

end TheoremNobodyNames
