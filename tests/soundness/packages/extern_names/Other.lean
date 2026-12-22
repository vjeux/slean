module
/-- C code: the C compiler builds the library, and `lean` loads it. -/
@[extern c inline "lean_nat_add(#1, #1)"] public def Other.twice (n : @& Nat) : Nat := n + n
@[noinline] public def Meant.f (n : Nat) : Nat := n + 1
