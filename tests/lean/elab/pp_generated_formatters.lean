import Lean
/-!
Spec 024 FR4: the generated formatters and parenthesizers (slean-grammar's `gen_pp`) run their
parameter-free formatter arguments as persistent closures called directly, `andthen p₁ p₂` inline
(`p₂`, then `p₁`) and `orelse p₁ p₂` with inline sides; their output, on terms, `choice` nodes,
antiquotations and syntax whose formatters backtrack, compared to the reference Lean's.
-/
namespace N
def x : Nat := 1
def f (n : Nat) : Nat := n
end N

open N in
#check (N.x, fun (x : Nat) => (N.x, x), N.f N.x, fun (f : Nat → Nat) => (f 0, N.f N.x))

#check fun (a b : Nat) (h : a = b) => (show b = a from h.symm)

#check fun (a b : Nat) => (if a < b then a else b, [a, b], a ∣ b, a ≤ b ∧ b ≤ a)

#check ∀ (p q : Prop), p ∧ q → q ∧ p ∨ ¬p

#check fun (xs : List Nat) => match xs with | [] => 0 | x :: _ => x + 1

#check (do let x ← pure 1; let y := x + 1; return y : IO Nat)

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let stx ← `(term| fun x => (x, $(Lean.mkIdent `N.x), ($(Lean.mkIdent `y) : Nat)))
  logInfo m!"{stx}"
  let ch := Lean.Syntax.node .none choiceKind #[← `(term| N.x), ← `(term| N.f 1)]
  logInfo m!"{ch}"
  let anti := Lean.Syntax.mkAntiquotNode `term (Lean.mkIdent `e)
  logInfo m!"{anti}"
  let cmd ← `(command| theorem foo (a : Nat) : a + 0 = a := by simp [Nat.add_zero])
  logInfo m!"{cmd}"
  let tac ← `(tactic| first | rfl | (intro h; exact h) | omega)
  logInfo m!"{tac}"
