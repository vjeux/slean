/-!
Theorems checked beside one another (spec 014 FR107). A file's declarations get in one after another, each into the environment that the one
before it left. A theorem's check may be made earlier, on another thread, in the environment of some declaration before it. This says when
its answer is the one that the check in its turn would give, so that the file's environments, and what's said of each declaration, are the
same: `beside_right`.

A check is a function that asks an environment for constants by their names and can go by nothing else of it: `Asks`. That's what the kernel's
`Environment::find` and `own_of` are: whatever else a check reads is the declaration, the imports, which have to be the same, and the limits,
which are.

| here | in the code |
|---|---|
| `Asks`, `run`, `read` | a check of `slean_kernel_lean::nbe_bridge::yes` over `Environment::asking`: what `own_of` gave it, noted in `Asked` |
| `Env` | an environment's `Records` |
| `Kernel.add` | `Environment::with` after a yes, and what's left after anything else |
| `Found`, `answer` | `slean_kernel_lean::ahead`'s `Found` and `Found::holds_in` |
| `beside` | `ahead::turn`, one declaration after the other |
-/

namespace KernelBeside

/-- What a check is: it asks for the constant of a name, goes on by what it gets, and gives an answer in the end. -/
inductive Asks (Name Const Answer : Type) where
  | done (a : Answer)
  | ask (n : Name) (next : Option Const → Asks Name Const Answer)

variable {Name Const Answer Decl : Type}

/-- An environment's own constants. -/
abbrev Env (Name Const : Type) := Name → Option Const

/-- The answer in the environment `e`. -/
def Asks.run (e : Env Name Const) : Asks Name Const Answer → Answer
  | done a => a
  | ask n next => (next (e n)).run e

/-- What was asked for there, and what came. -/
def Asks.read (e : Env Name Const) : Asks Name Const Answer → List (Name × Option Const)
  | done _ => []
  | ask n next => (n, e n) :: (next (e n)).read e

/-- **What a check says depends on what it read, and on nothing else of its environment.** -/
theorem run_eq {e f : Env Name Const} : ∀ {c : Asks Name Const Answer}, (∀ p ∈ c.read e, f p.1 = p.2) → c.run f = c.run e
  | .done _, _ => rfl
  | .ask n next, h => by
    have hn : f n = e n := h (n, e n) (.head _)
    show (next (f n)).run f = (next (e n)).run e
    rw [hn]
    exact run_eq fun p hp => h p (.tail _ hp)

/-- The kernel for one declaration: its check, and what the environment is once the check has said this. (An answer that isn't a yes leaves
Lean's axiom, or nothing: that's in `add` as well.) -/
structure Kernel (Name Const Answer Decl : Type) where
  check : Decl → Asks Name Const Answer
  add : Decl → Answer → Env Name Const → Env Name Const

variable (k : Kernel Name Const Answer Decl)

/-- The declarations one after another: what's said of each, and the environment at the end. -/
def inOrder : List Decl → Env Name Const → List Answer × Env Name Const
  | [], e => ([], e)
  | d :: ds, e =>
    let a := (k.check d).run e
    let (as, last) := inOrder ds (k.add d a e)
    (a :: as, last)

/-- An answer that was found before its turn: what it says, and what was read for it. -/
structure Found (Name Const Answer : Type) where
  answer : Answer
  read : List (Name × Option Const)

/-- What the turn of a declaration goes by: the answer that was found, if the environment has by now each constant that was read, and none
where there was none; otherwise the check, made now. -/
def answer [DecidableEq Const] (d : Decl) (found : Option (Found Name Const Answer)) (e : Env Name Const) : Answer :=
  match found with
  | some f => if ∀ p ∈ f.read, e p.1 = p.2 then f.answer else (k.check d).run e
  | none => (k.check d).run e

/-- The same declarations, with answers for some of them. -/
def beside [DecidableEq Const] : List (Decl × Option (Found Name Const Answer)) → Env Name Const → List Answer × Env Name Const
  | [], e => ([], e)
  | (d, f) :: ds, e =>
    let a := answer k d f e
    let (as, last) := beside ds (k.add d a e)
    (a :: as, last)

/-- An answer is honest if some environment gives it for this declaration, with that read: whichever that was, one of this file or not. -/
def Honest (d : Decl) (f : Found Name Const Answer) : Prop :=
  ∃ e, f.answer = (k.check d).run e ∧ f.read = (k.check d).read e

/-- **What was found early changes nothing:** what's said of each declaration, and the environment at the end, are what they'd be with
each check in its turn, whatever environments the early checks were made in, and whichever of them were made. -/
theorem beside_right [DecidableEq Const] : ∀ {ds : List (Decl × Option (Found Name Const Answer))} {e : Env Name Const},
    (∀ p ∈ ds, ∀ f, p.2 = some f → Honest k p.1 f) → beside k ds e = inOrder k (ds.map (·.1)) e
  | [], _, _ => rfl
  | (d, f) :: ds, e, h => by
    have one : answer k d f e = (k.check d).run e := by
      cases f with
      | none => rfl
      | some f =>
        obtain ⟨e', ha, hr⟩ := h (d, some f) (.head _) f rfl
        show (if ∀ p ∈ f.read, e p.1 = p.2 then f.answer else (k.check d).run e) = _
        split
        · next same =>
          rw [hr] at same
          rw [ha]
          exact (run_eq same).symm
        · rfl
    show (let a := answer k d f e; let (as, last) := beside k ds (k.add d a e); (a :: as, last)) = _
    simp only [one]
    rw [beside_right fun p hp => h p (.tail _ hp)]
    rfl

#print axioms beside_right

end KernelBeside
