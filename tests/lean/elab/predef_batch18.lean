/-!
Spec 001 FR1: the PreDefinition entries of elab-decl batch 18 (`addPreDefsFromUnary`,
`TerminationBy.checkVars`, `getConstUnfoldEqnFor?`, `reportTermMeasure`, `searchPProd`,
`elabWFRel`, `GuessLex.inspectCall` and `splitMatch?`), run where each one is reached, with
output compared to the reference Lean's.
-/

-- `elabWFRel`, `GuessLex.inspectCall` and `addPreDefsFromUnary` (mutual well-founded recursion)
mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
termination_by n => n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
termination_by n => n
end

#eval (isEven 10, isOdd 7)

-- `GuessLex.inspectCall` without a `termination_by`: the measure is guessed
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)

#eval ack 2 3

-- `reportTermMeasure`: `termination_by?` on structural recursion suggests the argument
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs
termination_by?

-- `TerminationBy.checkVars`: more variables bound than the body leaves
/--
error: 3 parameters bound in `termination_by`, but the body of tooMany only binds one parameter.
-/
#guard_msgs in
def tooMany (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => tooMany n k
termination_by a b c => c

-- `searchPProd`: structural recursion through the `below` dictionary
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

#eval fib 15

-- `splitMatch?`: the equation lemmas of a definition by nested matches
def classify : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, 0 => n
  | n + 1, m + 1 => match n with
    | 0 => m
    | k + 1 => classify k m

#check @classify.eq_1
#check @classify.eq_3
#check @classify.eq_4

-- `getConstUnfoldEqnFor?`: the reserved name `f.eq_unfold`
#check @fib.eq_unfold
#check @ack.eq_unfold
example : fib = fun n => fib n := fib.eq_unfold ▸ rfl
