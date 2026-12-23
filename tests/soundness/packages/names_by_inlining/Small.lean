module
public import Slow
public import ByAttribute
import Same
import Fast
/-- Its code calls `low`, by the theorem. -/
@[expose] public def small (n : Nat) : Nat := slow n
/-- And its, through what the attribute names, whose own name is gone. -/
@[expose] public def smallToo (n : Nat) : Nat := byAttribute n
