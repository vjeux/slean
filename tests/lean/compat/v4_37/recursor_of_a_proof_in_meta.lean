import Lean
open Lean Meta Elab Command Term

/-!
spec 036 FR3: Lean v4.37.0's Meta (`src/Lean/Meta/WHNF.lean`: `isMajorProof`, `toCtorWhenStructure`) reduces recursors
as its kernel does: a recursor that eliminates into every sort takes a proof of a structure for the structure's
constructor applied to its projections, without reducing the proof, and one that eliminates only into `Prop` leaves
its major premise, also a value (GitHub #33). Lean v4.36.0's expanded what is no proof, whatever the recursor.
-/

axiom p : Prop
axiom q : Prop
axiom h : p ∧ q
axiom f : p → q → Nat
axiom i : p ↔ q
axiom g : (p → q) → (q → p) → Nat
theorem hp : p ∧ q := ⟨h.1, h.2⟩

-- By `rfl` and `simp`:
example : And.rec (motive := fun _ => Nat) f h = f h.1 h.2 := by rfl
example : And.rec (motive := fun _ => Nat) f h = f h.1 h.2 := by simp
example : And.casesOn (motive := fun _ => Nat) h f = f h.1 h.2 := by simp
example : Iff.rec (motive := fun _ => Nat) g i = g i.1 i.2 := by rfl
example : (match h with | ⟨a, b⟩ => f a b) = f h.1 h.2 := by dsimp only

universe u
set_option genInjectivity false in
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive S (α : Sort u) : Sort u where
  | mk (a : α) : S α
abbrev Q := Quot (fun _ _ : True => True)
opaque s : S.{1} Nat := S.mk 0

structure Uno (α : Type) : Type where
  a : α
axiom o : Uno Nat
axiom F : Nat → Nat

axiom t : True
axiom e : p = q
axiom e' : p = p
axiom ex : ∃ n : Nat, n = 3

def reduced (e : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  logInfo m!"{← whnfR (← instantiateMVars (← e))}"

/-- info: f ⋯ ⋯ -/
#guard_msgs in #eval reduced do elabTerm (← `(And.rec (motive := fun _ => Nat) f h)) none
/-- info: f ⋯ ⋯ -/
#guard_msgs in #eval reduced do elabTerm (← `(And.rec (motive := fun _ => Nat) f hp)) none
/-- info: g ⋯ ⋯ -/
#guard_msgs in #eval reduced do elabTerm (← `(Iff.rec (motive := fun _ => Nat) g i)) none
/-- info: F o.a -/
#guard_msgs in #eval reduced do elabTerm (← `(Uno.rec (motive := fun _ => Nat) (fun a => F a) o)) none
/-- info: 3 -/
#guard_msgs in #eval reduced do elabTerm (← `(True.rec (motive := fun _ => Nat) 3 t)) none
/-- info: 3 -/
#guard_msgs in #eval reduced do elabTerm (← `(Eq.rec (motive := fun _ _ => Nat) 3 e')) none
/-- info: e ▸ 3 -/
#guard_msgs in #eval reduced do elabTerm (← `(Eq.rec (motive := fun _ _ => Nat) 3 e)) none
/-- info: Exists.rec (fun x x_1 => trivial) ex -/
#guard_msgs in #eval reduced do elabTerm (← `(Exists.rec (motive := fun _ => True) (fun _ _ => trivial) ex)) none
/-- info: S.rec (fun x => Quot.mk (fun x x_1 => True) trivial) s -/
#guard_msgs in #eval reduced do elabTerm (← `(S.rec (motive := fun _ => Q) (fun _ => Quot.mk _ trivial) s)) none
/-- info: Quot.mk (fun x x_1 => True) trivial -/
#guard_msgs in #eval reduced do elabTerm (← `(S.rec (motive := fun _ => Q) (fun _ => Quot.mk _ trivial) (S.mk 0))) none
