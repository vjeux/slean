-- env: SLEAN_RUST=none
-- env: SLEAN_RUST=all
import Lean
/-!
Test of `MessageData.formatAux`'s panic path (spec 040 FR41), run against the compiled original
(`SLEAN_RUST=none`) and against slean-data's Rust form (the ports on). An `ofLazy` whose `Dynamic`
is not a `MessageData` panics, and that message's format is `Format.nil`, which the enclosing
formats go on with. The Rust form used to run its own original there, which the all-Rust binary
does not have.
-/
open Lean

structure Foo where
  x : Nat
deriving TypeName

def bad : MessageData :=
  .ofLazy (fun _ => pure (Dynamic.mk ({ x := 3 } : Foo))) (fun _ => false)

def check (what got expected : String) : IO Unit :=
  unless got == expected do
    throw <| IO.userError s!"{what}: got {repr got}, expected {repr expected}"

def main : IO Unit := do
  check "compose" (toString (← (m!"before " ++ bad ++ m!" after").format)) "before  after"
  check "nest" (toString (← (MessageData.nest 2 bad).format)) ""
  check "group" (toString (← (MessageData.group (bad ++ m!"x")).format)) "x"
  check "lazy message" (toString (← (MessageData.ofLazy (fun _ => pure (Dynamic.mk m!"fine"))
    (fun _ => false)).format)) "fine"
  IO.println "ok"
