import Lean
open Lean

/-! Level's private updateSucc!Impl/updateMax!Impl/updateIMax!Impl (the implementations of
updateSucc!/updateMax!/updateIMax!) against Lean: an unchanged argument keeps the level itself
(pointer equality), changed arguments rebuild and simplify, and level substitution goes through
them. -/

unsafe def test : IO Unit := do
  let u := Level.param `u
  let v := Level.param `v
  let s := Level.succ u
  IO.println s!"{ptrEq (s.updateSucc! u) s} {s.updateSucc! v}"
  let m := Level.max u v
  IO.println s!"{ptrEq (m.updateMax! u v) m} {m.updateMax! v u} {m.updateMax! Level.zero v} {m.updateMax! u u}"
  let i := Level.imax u v
  IO.println s!"{ptrEq (i.updateIMax! u v) i} {i.updateIMax! u (Level.succ v)} {i.updateIMax! u Level.zero}"
  let l := Level.max (Level.succ u) (Level.imax u v)
  IO.println s!"{l.instantiateParams [`u, `v] [Level.zero, Level.succ Level.zero]}"
  IO.println s!"{l.instantiateParams [`v] [u]}"

#eval test
