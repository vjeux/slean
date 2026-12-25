module
/-!
As `Shared`, exported under names for C. An importer of the module system that doesn't import it with `meta` sees no more of a function than its
type, and the name for C where an `@[extern]` has the one of its C function.
-/
namespace Exported

@[noinline, export named_as_boxed_g] public def g (x : List Nat) : List Nat := 1 :: x
@[noinline] public def g._boxed (x : List Nat) : List Nat := 2 :: x

@[noinline, export named_as_boxed_c] public def c : List Nat := [1]
@[noinline] public def c._boxed : List Nat := [2]

/-- One without such a neighbour, and one that Lean's compiler makes a boxed version of. -/
@[noinline, export named_as_boxed_h] public def h (x : List Nat) : List Nat := 3 :: x
@[noinline, export named_as_boxed_w] public def w (x : UInt32) : UInt32 := x + 1

/-- Two that get `@[extern]` later: they are the definitions that they were. The compiler has made a boxed version of the second. -/
@[expose, noinline, export named_as_boxed_late] public def late (x : List Nat) : List Nat := 1 :: x
attribute [extern "named_as_boxed_late"] late
@[noinline] public def late._boxed (x : List Nat) : List Nat := 2 :: x
@[noinline, export named_as_boxed_word] public def lateWord (x : UInt32) : UInt32 := x + 1
attribute [extern "named_as_boxed_word"] lateWord
@[noinline, export named_as_boxed_constant] public def lateConstant : List Nat := [1]
attribute [extern "named_as_boxed_constant"] lateConstant
@[noinline] public def lateConstant._boxed : List Nat := [2]

end Exported
