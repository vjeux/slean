/-! `fun_cases f` and `fun_induction f` without arguments, on a goal and hypotheses whose types hold
an assigned metavariable (`?n`, assigned after the goal was made). `FunInd.collect` walks each
hypothesis's instantiated type and then the goal's, with a cache of visited terms: those
instantiated terms are fresh, and slean's cache once kept bare addresses, so the goal's term could
reuse a freed hypothesis term's address and be skipped, losing the call (corpus: verse-lab/veil,
"Could not find suitable call of `tryExploreNeighbor` in the goal"). -/

-- spec 001 FR1: slean's output is Lean v4.36.0's.

def f : Nat → Nat
  | 0 => 0
  | n+1 => f n + 1

def g (n : Nat) : Nat := n

theorem t1 (x : Nat) (key : ∀ m, (g m = g m → f m ≤ f m + 1) → True) : True := by
  refine key ?n (fun (h : g ?n = g ?n) => ?b)
  case n => exact x
  case b => fun_cases f <;> omega

theorem t2 (x : Nat)
    (key : ∀ m, (g m = g m → g (m+1) = g (m+1) → g (m+2) = g (m+2) → f m ≤ f m + 1) → True) :
    True := by
  refine key ?n (fun (h1 : g ?n = g ?n) (h2 : g (?n+1) = g (?n+1)) (h3 : g (?n+2) = g (?n+2)) => ?b)
  case n => exact x
  case b => fun_cases f <;> omega

theorem t3 (x : Nat)
    (key : ∀ m, (g m = g m → g (m+1) = g (m+1) → g (m+2) = g (m+2) → f m ≤ f m + 1) → True) :
    True := by
  refine key ?n (fun (h1 : g ?n = g ?n) (h2 : g (?n+1) = g (?n+1)) (h3 : g (?n+2) = g (?n+2)) => ?b)
  case n => exact x
  case b => fun_induction f <;> omega
