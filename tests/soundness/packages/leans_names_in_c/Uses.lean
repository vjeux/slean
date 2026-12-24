import Std.Data.ByteSlice
@[extern "first_in_c"] opaque firstInC (n : Nat) : Nat
@[noinline] def size (n : Nat) : Nat := (Array.range n).size
@[noinline] def isLetter (c : Char) : Bool := Lean.isLetterLike c
@[noinline] def bytes (_ : Unit) : Nat := ByteSlice.empty.size
@[noinline] def said (s : String) : String := toString (IO.userError s)
