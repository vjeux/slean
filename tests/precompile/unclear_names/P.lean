/-! The compiler gives these functions helpers: `N.f._redArg`, `B.f._redArg`, `O.f._redArg`, `G.g._boxed`,
`A.g._boxed`. -/
@[noinline] def N.f (n : Nat) (_unused : Nat) : Nat := n + 1
@[noinline] def B.f (n : UInt8) (_unused : Nat) : UInt8 := n + 1
@[noinline] def O.f (n : Nat) (_unused : Nat) : Nat := n + 1
@[noinline] def G.g (x : UInt8) : UInt8 := x + 1
@[noinline] def A.g (x : @& Array Nat) (y : Nat) : Array Nat := #[x.size, y]
@[noinline] def G.app (f : UInt8 → UInt8) (x : UInt8) : UInt8 := f x
@[noinline] def A.app (f : Array Nat → Nat → Array Nat) (x : Nat) : Array Nat := f #[x] 3
@[noinline] def N.app (f : Nat → Nat) (x : Nat) : Nat := f x
