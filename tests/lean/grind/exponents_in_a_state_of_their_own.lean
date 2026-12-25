import Lean
/-! spec 023 FR125: Lean's `canon` and `grind`'s matching of `x + k` ask `evalNat? e |>.run`. `evalNat?` is no `OptionT`, so that is `SymM.run`: the
number is computed in a state of its own, where the threshold for exponents is the default, not what `grind (exp := …)` says, and
where an issue that it reports is lost (its trace isn't). -/
open Lean Meta Sym

section grind
example (f : Nat → Nat) (h : f (2 ^ 300 % 7) = 3) : f 1 = 3 := by grind
example (f : Nat → Nat) (h : f (2 ^ 300 % 7) = 3) : f 5 = 3 := by grind
example (f : Nat → Nat) (h : f (2 ^ 300 % 7) = 3) : f 1 = 3 := by grind (exp := 5)
example (f : Nat → Nat) (h : f (2 ^ 300 % 7) = 3) : f 5 = 3 := by grind (exp := 5)
example (f : Nat → Nat) (h : f (2 ^ 300 % 7) = 3) : f 1 = 3 := by grind (exp := 400)
example (f : Nat → Nat) (x : Nat) (h : f (x + 2 ^ 300 % 7) = 3) : f (x + 1) = 3 := by grind (exp := 5)
example (f : Nat → Nat) (x : Nat) (h : f (x + 2 ^ 300 % 7) = 3) : f (x + 5) = 3 := by grind
theorem t (f : Nat → Nat) (hf : ∀ x, f (x + 2 ^ 300 % 7) = 3) : f (2 ^ 300 % 7 + 1) = 3 := by grind (exp := 5)
opaque g : Nat → Nat
axiom gax (x : Nat) : g (x + 2) = 5
grind_pattern gax => g (x + 2)
example : g (2 ^ 300 % 7 + 4) = 5 := by grind (exp := 5)
example : g (2 ^ 300 % 7 + 4) = 5 := by grind
example : g (2 ^ 300 % 11) = 5 := by grind (exp := 5)
example : g (2 ^ 300 % 11) = 5 := by grind
example : g (2 ^ 300 % 11) = 6 := by grind
-- past the default threshold, with the issue lost and its trace told
set_option trace.sym.issues true in
example (f : Nat → Nat) (h : f (2 ^ 1048577 % 7) = 3) : f 4 = 3 := by grind (exp := 2000000)
set_option trace.sym.issues true in
example : g (2 ^ 1048577 % 7) = 5 := by grind (exp := 5)
end grind

/-- `Sym.canon` itself, after `setExpThreshold`, and how many issues the caller has then. -/
elab "canon_with " t:(num)? " : " s:term : command => Elab.Command.liftTermElabM do
  let e ← instantiateMVars (← Elab.Term.elabTermAndSynthesize s none)
  let (r, n) ← SymM.run do
    if let some t := t then Sym.Arith.setExpThreshold t.getNat
    let r ← Sym.canon (← shareCommon e)
    return (r, (← get).issues.length)
  logInfo m!"{r} | {n} issues"
canon_with : (2 ^ 100 : Nat)
canon_with 3 : (2 ^ 100 : Nat)
canon_with 200 : (2 ^ 100 % 7 : Nat)
canon_with 3 : (2 ^ 100 % 7 : Nat)
canon_with 3 : (2 ^ 9 + 1 : Nat)
canon_with 3 : (2 ^ 5 : Nat)
canon_with 3 : fun x : Nat => x + 2 ^ 9
canon_with 3 : fun x : Nat => x + (2 ^ 9 + 2)
canon_with 3 : fun x : Nat => (x + 1) + 2 ^ 9
canon_with : (2 ^ 1048576 % 7 : Nat)
canon_with : (2 ^ 1048577 % 7 : Nat)
canon_with 2000000 : (2 ^ 1048577 % 7 : Nat)
canon_with 2000000 : fun x : Nat => x + 2 ^ 1048577 % 7
canon_with 3 : (((2 : Int) ^ 9).toNat + 1 : Nat)
canon_with 3 : ((-2 : Int) ^ 9).natAbs * 2
