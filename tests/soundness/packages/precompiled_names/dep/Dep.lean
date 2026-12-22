/-! A precompiled package's own functions. -/
@[noinline] def Dep.word (n : Nat) : String := if n = 0 then "dep zero" else "dep some"
@[specialize] def Dep.fold (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => Dep.fold f n (f acc n)
