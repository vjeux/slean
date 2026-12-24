-- cannot load the precompiled libraries: cannot tell which function `SharedBoth.b._boxed` is: the module `SharedBoth` declares one, and Lean's compiler made another one of that name there, for `SharedBoth.b`. Rename the one that `SharedBoth` declares.
import SharedUses
import KeptBoth
/-! The linked library's code is all there is of it where another library is in memory, and that has one of the two. -/
theorem wrong : SharedBoth.b 1 ≠ 2 := by native_decide
theorem wrong' : SharedUses.closesOverB 1 ≠ 2 := by native_decide
