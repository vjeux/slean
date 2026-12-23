import Lean
/-!
`omega` on random systems over the integers: dense ones without a solution, equalities that no coefficient `±1` solves,
numbers past 2^64 and past 2^128. The proof term and the message of each are Lean's (spec 001 FR2, spec 002 FR34).
-/
open Lean Meta Elab Tactic

abbrev M := StateT UInt64 MetaM

def next (n : Nat) : M Nat := do
  let mut x ← get
  x := x ^^^ (x <<< 13)
  x := x ^^^ (x >>> 7)
  x := x ^^^ (x <<< 17)
  set x
  return x.toNat % n

/-- A number from `-n` to `n`. -/
def signed (n : Nat) : M Int := do
  let mut m := 0
  for _ in [0:n.log2 / 60 + 1] do m := m * 2 ^ 60 + (← next (2 ^ 60))
  return (m % (2 * n + 1) : Nat) - (n : Int)

def row (vars : Nat) (size : Nat) : M (Array Int) := (Array.range vars).mapM fun _ => signed size

def sum (c : Array Int) (xs : Array Expr) : Expr :=
  (c.zip xs).foldl (init := mkIntLit 0) fun e (c, x) => mkIntAdd e (mkIntMul (mkIntLit c) x)

inductive Kind where
  /-- `rows` inequalities, and one more that contradicts a sum of them -/
  | dense (vars rows size : Nat)
  /-- equalities with coefficients from 2 on, and bounds, around a point as far out as `far` -/
  | hard (vars rows size far : Nat)
  /-- anything -/
  | any (vars rows size : Nat)

def hypotheses (xs : Array Expr) : Kind → M (Array Expr)
  | .dense vars rows size => do
    let a ← (Array.range rows).mapM fun _ => row vars size
    let b ← row rows (5 * size)
    let k ← (Array.range rows).mapM fun _ => next 3
    let total (f : Nat → Int) : Int := (Array.range rows).foldl (init := 0) fun s i => s + k[i]! * f i
    let last := (Array.range vars).map fun j => - total fun i => a[i]![j]!
    let hs := (a.zip b).map fun (a, b) => mkIntLE (sum a xs) (mkIntLit b)
    return hs.push (mkIntLE (sum last xs) (mkIntLit (- total (b[·]!) - 1)))
  | .hard vars rows size far => do
    let mut hs := #[]
    let point ← row vars far
    for _ in [0:rows] do
      let c := (← row vars size).map fun c => if c.natAbs < 2 then c + 3 else c
      let there := (c.zip point).foldl (fun s (c, p) => s + c * p) 0
      hs := hs.push (mkIntEq (sum c xs) (mkIntLit (there + (← signed (3 * size)))))
    for (x, p) in xs.zip point do
      hs := hs.push (mkIntLE (mkIntLit (p - (← next 4))) x)
      hs := hs.push (mkIntLE x (mkIntLit (p + (← next 5))))
    return hs
  | .any vars rows size => do
    let mut hs := #[]
    for _ in [0:rows] do
      let (l, r) := (sum (← row vars size) xs, mkIntLit (← signed (2 * size)))
      hs := hs.push <| match ← next 5 with
        | 0 => if size < 100 then mkIntEq l r else mkIntLE r l
        | 1 => mkIntLT l r
        | 2 => mkNot (mkIntEq l r)
        | 3 => mkOr (mkIntLE l r) (mkIntLT r (xs[0]!))
        | _ => mkIntLE l r
    return hs

/-- The proof that `omega` finds of `False` from a system of the kind, or what it says; and the next state. -/
def solved (kind : Kind) (i : Nat) (s : UInt64) : MetaM ((Bool × UInt64) × UInt64) := do
  let vars := match kind with | .dense v _ _ | .hard v _ _ _ | .any v _ _ => v
  let names := (Array.range vars).map fun j => (.num `x j : Name)
  let decls := names.map fun n => ((n, fun _ => pure (mkConst ``Int)) : Name × (Array Expr → MetaM Expr))
  withLocalDeclsD decls fun xs => do
    let (hs, s) ← (hypotheses xs kind).run s
    withLocalDeclsD (hs.mapIdx fun j h => (.num `h j, fun _ => pure h)) fun fs => do
      let g ← mkFreshExprMVar (mkConst ``False)
      try
        let left ← Term.TermElabM.run' <| Term.withDeclName (.num `problem i) <|
          Tactic.run g.mvarId! (evalTactic (← `(tactic| omega)))
        let p ← mkLambdaFVars (xs ++ fs) (← instantiateMVars g)
        check p
        return ((left.isEmpty, p.hash), s)
      catch e => return ((false, hash (← e.toMessageData.toString)), s)

set_option maxHeartbeats 0 in
run_meta do
  let kinds : Array (String × Nat × Kind) := #[
    ("dense, 3 variables", 40, .dense 3 6 9), ("dense, 4 variables", 20, .dense 4 7 6), ("dense, 7 variables", 20, .dense 7 8 1),
    ("dense, past 2^64", 20, .dense 3 5 (2 ^ 66)), ("dense, past 2^128", 20, .dense 3 5 (2 ^ 130)),
    ("hard equalities", 40, .hard 3 2 9 0), ("hard equalities, 4 variables", 12, .hard 4 2 5 0),
    ("hard equalities past 2^128", 12, .hard 3 2 6 (2 ^ 130)),
    ("any, small", 60, .any 3 5 3), ("any, 4 variables", 30, .any 4 6 12), ("any, past 2^64", 20, .any 3 5 (2 ^ 65)),
    ("any, past 2^128", 20, .any 2 4 (2 ^ 140))]
  let mut s : UInt64 := 88172645463325252
  for (what, n, kind) in kinds do
    let mut (proved, h) := (0, (7 : UInt64))
    for i in [0:n] do
      let ((ok, h'), s') ← solved kind i s
      s := s'
      if ok then proved := proved + 1
      h := mixHash h h'
    IO.println s!"{what}: {proved} of {n} proved, {h}"

-- Which variable goes, step by step: exact ones first, then the one that adds the fewest; none left at the end.
set_option trace.omega true in
example (a b c : Int) (h₁ : 2 * a + 3 * b ≤ 7) (h₂ : 3 * a - b + c ≥ 2) (h₃ : c - 5 * a ≤ 4) (h₄ : b - 2 * c ≤ 9)
    (h₅ : 6 * b - 9 * a - 3 * c ≥ 17) : False := by omega

example (a b c : Int) (h₁ : 6 * a + 10 * b + 15 * c = 7) (h₂ : 0 ≤ a ∧ a ≤ 1) (h₃ : 0 ≤ b ∧ b ≤ 2) (h₄ : 0 ≤ c ∧ c ≤ 1) : False := by omega
example (a b : Int) (h₁ : (2 ^ 130 + 1) * a + (2 ^ 131 + 2) * b = 2 ^ 131) (h₂ : 1 ≤ a) (h₃ : 1 ≤ b) : False := by omega
example (a b : Int) (h₁ : 12 * a + 18 * b = 2 ^ 200 + 3) : False := by omega
