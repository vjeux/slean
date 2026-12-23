/-! Functions of the same names, and three that lead to one of them. -/
def N.f._redArg (n : Nat) : Nat := n + 100
def N.byTheorem (n : Nat) : Nat := n + 100
@[csimp] theorem N.byTheorem_eq : @N.byTheorem = @N.f._redArg := rfl
@[implemented_by N.f._redArg] def N.byAttribute (n : Nat) : Nat := n + 100
@[inline] def N.byInline (n : Nat) : Nat := N.f._redArg n
def B.f._redArg (n : Nat) : Nat := n + 100
def G.g._boxed (x : UInt8) : UInt8 := x + 3
def A.g._boxed (a : Array Nat) : Nat → Array Nat
  | 0 => a
  | n + 1 => A.g._boxed (a.push n) n
def other (n : Nat) : Nat := n + 7
