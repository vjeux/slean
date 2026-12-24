/-!
spec 023 FR95: `simp` compares the two sides of an equation by their constructors, and asks `whnf` for them behind a `catch` that
takes errors for "none" (`constructorApp'?`). A recursion too deep is none that this `catch` sees: `simp` ends with it, and says so.
-/

/-- `x + (x + (x + …))`, so many of them. -/
macro "nested% " x:ident n:num : term => do
  let mut t : Lean.Term := x
  for _ in [1:n.getNat] do
    t ← `($x + ($t))
  return t

-- at the default limits
example (x y : Nat) : nested% x 140 = nested% y 140 := by simp
example (x y : Nat) (h : x = y) : nested% x 140 = nested% y 140 := by simp [h]
example (x y : Nat) (h : x = y) : nested% x 140 = nested% y 140 := by norm_cast; simp [h]
example (x y : Nat) (h : x = y) : nested% x 120 = nested% y 120 := by simp only [h]

-- `first` and `try` don't see it either: official Lean refuses these, where another error would send it to the next tactic
example (x y : Nat) (h : x = y) : nested% x 140 = nested% y 140 := by first | simp | (subst h; rfl)
example (x y : Nat) (h : x = y) : nested% x 140 = nested% y 140 := by (try simp); subst h; rfl

-- and at each low one
syntax "at_depths " command : command
macro_rules
  | `(at_depths $c:command) => do
    let mut out := #[]
    for i in [12:60] do
      let n := Lean.Syntax.mkNumLit (toString i)
      out := out.push (← `(command| set_option maxRecDepth $n in $c)).raw
    return Lean.mkNullNode out
at_depths example (xs ys zs : List Nat) : (xs ++ (ys ++ zs)).length = zs.length + (ys.length + xs.length) := by simp +arith
at_depths example (a b : Nat) (h : a + 1 = b + 1) : a = b := by simp_all
at_depths example (a b : Nat) : Nat.succ (a + b) = 0 ↔ False := by simp
