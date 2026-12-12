-- spec 030 FR18: a new unexpander changes how later messages print terms, when the messages
-- are printed, after their commands.
def f (n : Nat) : Nat := n + 1

theorem t : f 1 = 2 := rfl

#check f 1
-- daemon-check: next version
-- spec 030 FR18: a new unexpander changes how later messages print terms, when the messages
-- are printed, after their commands.
def f (n : Nat) : Nat := n + 1
@[app_unexpander f] def unexpandF : Lean.PrettyPrinter.Unexpander
  | `($_ $x) => `($x + 1)
  | _ => throw ()

theorem t : f 1 = 2 := rfl

#check f 1
