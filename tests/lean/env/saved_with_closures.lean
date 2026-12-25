import Lean
/-!
spec 017 FR22, FR30: what a program saves with `CompactedRegion.save (allowClosures := true)` it reads back, whatever is in it: a reference, a
thunk, a task, one reference that is there twice. (A closure is Lean's own to test: `tests/elab/compactedRegion*.lean`.) Without
`allowClosures` slean reads data alone, so this asks only for that.
-/
open Lean
unsafe def back (α : Type) (x : α) (say : α → IO String) (closures := true) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let _ ← CompactedRegion.save (dir / "saved") `key x #[] none closures
    let (y, _) ← CompactedRegion.read (α := α) (dir / "saved") #[]
    IO.println (← say y)
def got (r : IO.Ref Nat) : IO String := return toString (← r.get)
/-- Whether both are one: what's set in the first is in the second. -/
def one (d : IO.Ref Nat × IO.Ref Nat) : IO String := do
  d.1.set 1
  got d.2

#eval show IO Unit from do
  let r ← IO.mkRef (42 : Nat)
  back (IO.Ref Nat) r got
  back (IO.Ref Nat × IO.Ref Nat) (r, r) one
  back (IO.Ref Nat × IO.Ref Nat) (r, ← IO.mkRef 7) one
  IO.println (← got r)
#eval back (Thunk Nat) (Thunk.pure 7) fun t => return toString t.get
#eval back (Task (List Nat)) (Task.pure [8, 9]) fun t => return toString t.get
#eval back (Nat × String) (5, "five") fun d => return toString d
#eval back (closures := false) (Nat × String) (6, "six") fun d => return toString d
