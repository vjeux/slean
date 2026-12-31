import Lean
open Lean Elab Command
@[noinline] def text (_ : Unit) : String := "abc"
def number (_ : Unit) : Nat := 5
run_cmd liftCoreM <| Lean.setImplementedBy ``text ``number
def reads (_ : Unit) : Nat := (text ()).length
#eval reads ()
theorem after : 1 = 1 := rfl
