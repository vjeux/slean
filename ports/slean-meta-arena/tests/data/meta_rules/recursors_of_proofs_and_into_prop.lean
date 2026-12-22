import Lean

/-!
From v4.37.0 on, Lean's `Meta` reduces a recursor as its kernel does (`isMajorProof` and `toCtorWhenStructure` of
src/Lean/Meta/WHNF.lean): one that eliminates into every sort takes a proof of a structure for the structure's
constructor applied to its projections, without reducing the proof; one that eliminates only into `Prop` leaves its
major premise, also a value (GitHub #33). Before, a major premise was reduced, and expanded when it was no proof.
Each line says whether `whnfR` makes a term its expansion, and whether `rfl` and `simp` prove the two equal.
-/

open Lean Meta Elab Command Term

axiom p : Prop
axiom q : Prop
axiom h : p ∧ q
axiom f : p → q → Nat
axiom i : p ↔ q
axiom g : (p → q) → (q → p) → Nat
theorem hp : p ∧ q := ⟨h.1, h.2⟩

structure Uno (α : Type) : Type where
  a : α
axiom o : Uno Nat
axiom F : Nat → Nat
axiom ex : ∃ n : Nat, n = 3
axiom t : True

universe u
set_option genInjectivity false in
set_option genSizeOf false in
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive S (α : Sort u) : Sort u where
  | mk (a : α) : S α
abbrev Q := Quot (fun _ _ : True => True)
opaque s : S.{1} Nat := S.mk 0

-- Whether a `Bar` is a proof shows only once its type's type is unfolded.
def Family (α : Type) := α → Type
inductive Bar : Family Nat
  | mk : Bar 0

/-- Whether `term` reduces to `expansion`, and `rfl` and `simp` prove `term = expansion`. -/
def ask (what : String) (term expansion : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let term ← instantiateMVars (← term)
  let expansion ← instantiateMVars (← expansion)
  let proved (tac : Syntax) : TermElabM String := withoutModifyingState do
    let goal ← mkFreshExprMVar (← mkEq term expansion)
    try
      let left ← Tactic.run goal.mvarId! (Tactic.evalTactic tac)
      return if left.isEmpty then "proves it" else "leaves a goal"
    catch _ => return "fails"
  let reduced := if (← whnfR term) == expansion then "expanded" else "not expanded"
  IO.println s!"{what}: {reduced}; `rfl` {← proved (← `(tactic| rfl))}; `simp` {← proved (← `(tactic| simp))}"

#eval ask "a proof of a conjunction" (do elabTerm (← `(And.rec (motive := fun _ => Nat) f h)) none)
  (do elabTerm (← `(f h.1 h.2)) none)
#eval ask "a proved conjunction" (do elabTerm (← `(And.rec (motive := fun _ => Nat) f hp)) none)
  (do elabTerm (← `(f hp.1 hp.2)) none)
#eval ask "by cases" (do elabTerm (← `(And.casesOn (motive := fun _ => Nat) h f)) none)
  (do elabTerm (← `(f h.1 h.2)) none)
#eval ask "a proof of an equivalence" (do elabTerm (← `(Iff.rec (motive := fun _ => Nat) g i)) none)
  (do elabTerm (← `(g i.1 i.2)) none)
#eval ask "the constructor itself" (do elabTerm (← `(And.rec (motive := fun _ => Nat) f ⟨h.1, h.2⟩)) none)
  (do elabTerm (← `(f h.1 h.2)) none)
#eval ask "a value of a structure" (do elabTerm (← `(Uno.rec (motive := fun _ => Nat) (fun a => F a) o)) none)
  (do elabTerm (← `(F o.a)) none)
#eval ask "a proof of `True`" (do elabTerm (← `(True.rec (motive := fun _ => Nat) 3 t)) none)
  (do elabTerm (← `((3 : Nat))) none)
#eval ask "an existential" (do elabTerm (← `(Exists.rec (motive := fun _ => True) (fun _ _ => trivial) ex)) none)
  (do elabTerm (← `(trivial)) none)
#eval ask "a value, only into `Prop`"
  (do elabTerm (← `(S.rec (motive := fun _ => Q) (fun _ => Quot.mk _ trivial) s)) none)
  (do elabTerm (← `((Quot.mk _ trivial : Q))) none)
#eval ask "of a type whose type is a definition"
  (do elabTerm (← `(Bar.rec (motive := fun _ _ => Nat) 3 Bar.mk)) none) (do elabTerm (← `((3 : Nat))) none)
