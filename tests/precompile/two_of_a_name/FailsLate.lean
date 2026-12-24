-- cannot compile `FailsLate.t`: Lean's compiler makes a function `FailsLate.t._redArg` for it, and this file declares one of that name. Rename that one.
module
mutual
public def FailsLate.t (n : Nat) (_unused : Nat) : Nat := match n with
  | 0 => 1
  | n + 1 => FailsLate.t._redArg n + 1
public def FailsLate.t._redArg (n : Nat) : Nat := match n with
  | 0 => 100
  | n + 1 => FailsLate.t n 0 + 1
end
@[noinline] public def FailsLate.uses (n : Nat) : Nat := FailsLate.t n 0
