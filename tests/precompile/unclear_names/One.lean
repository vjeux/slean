import Lean
/-! One module has both: the helper first, the function first; and one function compiled twice. -/
@[noinline] def One.h (n : Nat) (_unused : Nat) : Nat := n + 1
def One.h._redArg (n : Nat) : Nat := n + 100
@[noinline] def One.callsH (n : Nat) : Nat := One.h n 1
@[noinline] def One.callsIt (n : Nat) : Nat := One.h._redArg n

def One.k._redArg (n : Nat) : Nat := n + 100
@[noinline] def One.k (n : Nat) (_unused : Nat) : Nat := n + 1
@[noinline] def One.callsK (n : Nat) : Nat := One.k n 1

@[noinline] def One.b (n : UInt8) : UInt8 := n + 1
def One.b._boxed (n : UInt8) : UInt8 := n + 100
@[noinline] def One.app (f : UInt8 → UInt8) (n : UInt8) : UInt8 := f n
@[noinline] def One.closesOverB (n : UInt8) : UInt8 := One.app One.b n
@[noinline] def One.callsB (n : UInt8) : UInt8 := One.b n

@[noinline] def One.twice (n : Nat) : Nat := n + 1
run_cmd Lean.Elab.Command.liftCoreM (Lean.compileDecl (.defnDecl (← Lean.getConstInfoDefn `One.twice)))
@[noinline] def One.callsTwice (n : Nat) : Nat := One.twice n
