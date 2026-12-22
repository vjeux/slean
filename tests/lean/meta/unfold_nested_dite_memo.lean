import Lean

/-!
spec 027 FR11: `unfoldNestedDIte` of a term without a `dite` application is the term, and
`reduceMatcher?` under reducible or instances transparency asks it of each matcher's value at
every step; a search that found none is memoized by object, charging the heartbeats it charged.
Matchers with a `dite` in their value (literal patterns compile to `dite` on decidable equality)
and without one, reduced again and again by `whnfR`, `simp` and `dsimp`, give what reference Lean
gives.
-/

def byCtor : Nat → Nat
  | 0 => 10
  | n + 1 => byCtor n + 1

def byLit : Nat → Nat
  | 5 => 50
  | 7 => 70
  | n => n

def pick (b : Bool) (x y : Nat) : Nat :=
  match b with
  | true => x
  | false => y

open Lean Meta Elab Term in
#eval show TermElabM Unit from do
  let terms ← [`((match true with | true => 1 | false => 2 : Nat)),
    `((match false with | true => 1 | false => 2 : Nat)),
    `((match (5 : Nat) with | 5 => 50 | _ => 0 : Nat)),
    `((match (6 : Nat) with | 5 => 50 | _ => 0 : Nat)),
    `((match some 3 with | some n => n | none => 0 : Nat))].mapM id
  for t in terms do
    let e ← instantiateMVars (← elabTerm t none)
    for _ in [0:3] do
      let r ← withReducible <| whnf e
      let i ← withReducibleAndInstances <| whnf e
      IO.println s!"{← ppExpr r} / {← ppExpr i}"

example : pick true 1 2 = 1 := by simp only [pick]
example (x y : Nat) : pick true x y = x ∧ pick false x y = y := by
  constructor <;> dsimp only [pick]
example : byLit 5 + byLit 7 + byLit 6 = 126 := by simp [byLit]
example : byCtor 3 = 13 := by simp [byCtor]
example (n : Nat) : byCtor (n + 2) = byCtor n + 2 := by simp [byCtor]
example (n : Nat) (h : n = 5) : byLit n = 50 := by subst h; simp [byLit]
