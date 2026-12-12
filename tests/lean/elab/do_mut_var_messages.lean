/-!
Messages that name a `mut` variable through `ToMessageData MutVar` (Lean/Elab/Do/Basic.lean's
instance: the variable's name, macro scopes simplified, hovering as its first binding): shadowing
a `mut` variable and reassigning a variable that is not `mut` (spec 001 FR1/FR3).
-/

set_option backward.do.legacy false

/--
error: mutable variable `x` cannot be shadowed
-/
#guard_msgs in
def shadow : Id Nat := do
  let mut x := 0
  let x := 1
  return x

def ok : Id Nat := do
  let mut x := 0
  x := x + 1
  return x

/-- info: 1 -/
#guard_msgs in
#eval ok
