/-!
Spec 001 FR1: the well-founded recursion entries of elab-decl batch 19 (`solveDecreasingGoals`,
`preprocess` and `GuessLex.evalRecCall`), run where each one is reached, with output compared
to the reference Lean's.
-/

-- `solveDecreasingGoals` without `decreasing_by`: `decreasing_tactic` at each call
def log2 (n : Nat) : Nat :=
  if h : n < 2 then 0 else 1 + log2 (n / 2)
termination_by n
decreasing_by omega

#eval log2 1000

-- `solveDecreasingGoals` with the default tactic, and `GuessLex.evalRecCall` guessing the measure
def countdown (n m : Nat) : List Nat :=
  if n = 0 then [m] else n :: countdown (n - 1) (m + 1)

#eval countdown 4 0

-- `GuessLex.evalRecCall` with a `decreasing_by` tactic
def ackD : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ackD m 1
  | m + 1, n + 1 => ackD m (ackD (m + 1) n)
decreasing_by all_goals simp_wf <;> omega

#eval ackD 2 2

-- `GuessLex.evalRecCall` finding no measure: the table of what each call proved
/--
error: Could not find a decreasing measure.
The basic measures relate at each recursive call as follows:
(<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)
            x1 x2
1) 42:24-40  ?  ?
Please use `termination_by` to specify a decreasing measure.
-/
#guard_msgs in
def interleave : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: interleave ys xs
decreasing_by all_goals simp_wf; omega

-- `preprocess`: nested recursion through `List.map` (the `wfParam` attach-introduction)
inductive Tree where
  | node : List Tree → Tree

def Tree.size : Tree → Nat
  | .node ts => 1 + (ts.map Tree.size).sum

#eval (Tree.node [.node [], .node [.node []]]).size

-- `preprocess` switched off
set_option wf.preprocess false in
def sumTo (n : Nat) : Nat :=
  if _h : n = 0 then 0 else n + sumTo (n - 1)
termination_by n
decreasing_by omega

#eval sumTo 10

-- a failing `decreasing_by`: the unsolved goals are reported
/--
error: unsolved goals
n : Nat
h✝ : ¬n = 0
⊢ n - 1 < n
-/
#guard_msgs in
def bad (n : Nat) : Nat :=
  if n = 0 then 0 else bad (n - 1)
termination_by n
decreasing_by skip

-- `GuessLex.evalRecCall`'s trace
set_option trace.Elab.definition.wf true in
def half (n : Nat) : Nat :=
  if n < 2 then 0 else half (n - 2) + 1

-- `GuessLex.evalRecCall`'s traces: each relation tried at each call
set_option trace.Elab.definition.wf true in
def twoArgs (n m : Nat) : Nat :=
  if n = 0 then m else twoArgs (n - 1) (m + 1)
