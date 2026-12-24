import Lean
/-!
spec 027 FR70: which names a cast in a congruence theorem takes. `mkCongrSimp?` makes a cast by `subst`, whose traces name the
variables that it takes out and brings back. Their numbers are shown here as plain numbers, counted from where the generator stood
before the call: a test's output is compared without the numbers in names like `_uniq.5`.
-/
open Lean Meta

axiom two (p : Prop) [inst : Decidable p] (b : Bool) [inst2 : Decidable (decide p = b)]
  (h : if decide p = b then True else True) : Nat
axiom proofs (n : Nat) (h : n = n) (k : h = h → n < 3) (v : Fin n) (hv : v.val < n ∧ n = n) : Fin n
axiom dep (α : Type) (n : Nat) (v : Fin n) (h : v = v) [DecidableEq α] (x : α) : α

/-- `s` with each `_uniq.N` as `#(N - first)`. -/
def counted (first : Nat) (s : String) : String :=
  match s.splitOn "_uniq." with
  | [] => ""
  | before :: rest => rest.foldl (init := before) fun out part =>
    let digits := (part.takeWhile Char.isDigit).toString
    s!"{out}#{digits.toNat! - first}{part.drop digits.length}"

run_meta do
  for f in [``two, ``proofs, ``dep] do
    let first := (← getNGen).idx
    withOptions (·.setBool `trace.Meta.Tactic.subst true) do discard <| mkCongrSimp? (mkConst f)
    let last := (← getNGen).idx
    IO.println s!"{f}: {last - first} names"
    for t in ← getTraces do IO.println (counted first (← t.msg.toString))
    resetTraceState
