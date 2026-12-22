import Lean
/-!
spec 001 FR11: `MessageData.formatAux`'s panic path. An `ofLazy` whose `Dynamic` is not a
`MessageData` panics, and that message's format is `Format.nil`, which the enclosing formats go on
with.
-/
open Lean

structure Foo where
  x : Nat
deriving TypeName

def bad : MessageData :=
  .ofLazy (fun _ => pure (Dynamic.mk ({ x := 3 } : Foo))) (fun _ => false)

#eval show IO Unit from do
  let print (what : String) (m : MessageData) : IO Unit := do
    IO.println s!"{what}: {repr (toString (← m.format))}"
  print "compose" (m!"before " ++ bad ++ m!" after")
  print "nest" (.nest 2 bad)
  print "group" (.group (bad ++ m!"x"))
  print "lazy message" (.ofLazy (fun _ => pure (Dynamic.mk m!"fine")) (fun _ => false))
