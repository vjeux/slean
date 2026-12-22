/-!
Spec 001 FR1: the equation-proof entries of elab-decl batch 32 (`mkEqnProof` and its `go`, and
`WF.mkUnfoldProof`), run where each one is reached (equation theorems by `rfl`, `match` and `if`
splitting, `simp`, `cases` on a stuck left-hand side, and the unfolding theorem of a well-founded
definition), with their traces and output compared to the reference Lean's.
-/

def f : Nat → Bool → Nat
  | 0, _ => 1
  | n + 1, true => n
  | n + 1, false => 2 * n

set_option trace.Elab.definition.eqns true in
#check f.eq_1
#check f.eq_2
#check f.eq_3
#check f.eq_def

def g (n : Nat) : Nat := if n < 5 then n + 1 else n - 1

set_option trace.Elab.definition.eqns true in
#check g.eq_1

def h (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | [x] => x
  | x :: y :: _ => x + y

#check h.eq_1
#check h.eq_3

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

#check ack.eq_def
#check ack.eq_3

def log2 (n : Nat) : Nat :=
  if h : n < 2 then 0 else 1 + log2 (n / 2)
termination_by n
decreasing_by omega

#check log2.eq_def
theorem log2_8 : log2 8 = 3 := by simp [log2]

inductive T where
  | leaf : T
  | node : T → T → T

def T.size : T → Nat
  | .leaf => 1
  | .node a b => a.size + b.size + 1

#check T.size.eq_2
example : (T.node .leaf .leaf).size = 3 := by simp [T.size]
