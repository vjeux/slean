import Plain
import Dep
/-! The precompiled library: strings the compiler makes constants, a specialization, an `initialize`d
value, a constant computed when its library is loaded, the functions of the modules it imports, one that
calls another often enough to be compiled just in time, and one with the name of a function of Lean's
library that no module here imports. -/
@[noinline] def Lib.word (n : Nat) : String := if n = 0 then "zero" else "some"
@[noinline] def Lib.plain (n : Nat) : String := Plain.word n
@[noinline] def Lib.dep (n : Nat) : String := Dep.word n
@[noinline] def Lib.sum (n : Nat) : Nat := Dep.fold (· + ·) n 0
@[noinline] def Lib.table : Array String := #["a", "b", Lib.word 0]
@[noinline] def Lib.at (n : Nat) : String := Lib.table[n]!
initialize Lib.start : IO.Ref Nat ← IO.mkRef 41
@[noinline] def Lib.count : IO Nat := do
  Lib.start.modify (· + 1)
  Lib.start.get
@[noinline] def Lib.functions : List (Nat → String) := [Lib.word, fun n => Lib.word n ++ "!"]
@[noinline] def Lib.tag (n : Nat) : String := if n % 2 = 0 then "even" else "odd"
@[noinline] def Lib.often (n : Nat) : Nat := (List.range n).foldl (fun s i => s + (Lib.tag i).length) 0
@[noinline] def Std.Http.Status.reasonPhrase (n : Nat) : String := if n = 0 then "zero" else "some"
