import Lean
/-!
spec 003 FR13: a term's context goes to other threads (`TermElabM.par`, and `try?`, which runs its suggestions at once), and what it
keeps goes with it: also the function that says which names a header may not bind automatically. Until Dec 25, 2026 an `inductive`'s
belonged to its thread, and a name there that nobody has ended the process.
-/
open Lean Meta Elab Term
/-- the first of the terms that is one, each of them on a thread of its own -/
elab "first! " xs:term,+ : term <= ty => do
  let rs ← TermElabM.par (xs.getElems.toList.map (·.raw) |>.map fun x => do
    withoutErrToSorry do
      let e ← elabTermEnsuringType x ty
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e)
  let mut said := #[]
  for r in rs do
    match r with
    | .ok (e, s) => s.restore; return e
    | .error e => said := said.push e.toMessageData
  throwError MessageData.joinSep said.toList "\n"
inductive A (h : first! nobody, A, 1 = 1) : Type where
  | a : A h
inductive B (n : Nat) : (h : first! nobody, B, B n, 1 = 1) → Type where
  | a (h' : first! nobody, B, n = n) (h : 1 = 1) : B n h
mutual
inductive C (h : first! nobody, D, 1 = 1) : Type where
  | c : C h
inductive D (h : first! nobody, C, 1 = 1) : Type where
  | c : (first! nobody, C, 1 = 1) → D h
end
inductive E (h : first! nobody, E) : Type where
  | e : E h
structure S (h : first! nobody, S, 1 = 1) where
  y : first! nobody, S, 1 = 1
class K (h : first! nobody, K, 1 = 1) where
  y : first! nobody, K, 1 = 1
def f (h : first! nobody, f, 1 = 1) : first! nobody, f, Nat := 1
theorem t (h : first! nobody, t, 1 = 1) : first! nobody, t, True := trivial
axiom ax (h : first! nobody, ax, 1 = 1) : True
set_option autoImplicit true
inductive A' (h : first! nobody, A', 1 = 1) (x : α) : Type where
  | a (y : β) : A' h x
inductive E' (h : first! nobody, E') : Type where
  | e : E' h
def f' (h : first! nobody, f', x = 1) : Nat := 1
#print A
#print B
#print D
#print S
#print A'
#check @f'

opaque Q : Nat → Prop
axiom q : Q 1
register_try?_tactic (priority := 900) first | exact nobody | exact q
register_try?_tactic (priority := 800) first | exact T | exact q
set_option debug.tactic.try.onlyUserSuggestions true in
inductive T (h : (by try? : Q 1) = q) : Type where
  | a : T h
#check @T
