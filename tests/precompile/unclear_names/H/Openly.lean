module
import H.Low
/-- Who calls this calls `H.helper` by its name alone, and need not see `H.Low`. -/
@[expose, implemented_by H.helper] public def H.openly (n : Nat) (_unused : Nat) : Nat := n * 3 + 1
