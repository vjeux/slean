module
@[noinline] public def helper (n : Nat) : Nat := n + 1
@[inline] public def inlined (n : Nat) : Nat := n + 1
@[expose, macro_inline] public def macroInlined (n : Nat) : Nat := n + 1
@[specialize] public def specialized (f : Nat → Nat) (n : Nat) : Nat := f n + 1
public instance shown : ToString (Nat × Unit) := ⟨fun p => toString (p.1 + 1)⟩
