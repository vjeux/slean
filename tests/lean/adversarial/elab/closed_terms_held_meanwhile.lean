import Lean
open Lean Elab Command

/-!
A constant's value that's read while a closure runs, where a function of Lean's own library that slean interprets (it has no machine code of it)
calls the program's compiled code from a task. Stock Lean runs the library's function as machine code: each function of the program's that this one
calls is an evaluation, and what computing a constant runs belongs to the same one as whoever asks for the constant.
-/

/-- The same each time, and not of literals alone. -/
def table : Array Nat := (Array.range 300).map (· * 3 + 1)
/-- Makes arrays as large as `table`. -/
@[noinline] def g (n : Nat) : Nat := Id.run do
  let mut all := #[]
  for i in [0:40] do all := all.push (Array.replicate 300 (5 + i))
  return all.size + all[n % 40]![0]!
/-- Runs a closure while it holds the array, which it only reads. -/
@[noinline] def hold (t : Array Nat) (f : Nat → Nat) : Nat :=
  let a := f t.size
  a + t.size + t[7]! + t[299]!
def total : Nat := hold table g
@[noinline] def rare (n : Nat) : Nat := total + n
@[noinline] def key (n : Nat) : Nat := if n > 100000 then rare n else n % 5

/-- What a function of the library calls: compiled just in time, and it comes to the constant. -/
@[noinline] def at' (n : Nat) (m : MessageData) : MessageData := if key n > 1000000000 then m else .ofFormat (format (key n))
@[noinline] def use (f : Nat → MessageData → MessageData) (n : Nat) : Nat := match f n .nil with | .ofFormatWithInfos _ => 1 | _ => 0
#eval (List.range 6000).foldl (fun a i => a + use at' i + key i) 0
abbrev F := MessageDataContext → (MessageData → MessageData) → MessageData → MessageData
def theirs : Name := .str (.str (.str (.str (.num (.str (.str (.str (.str .anonymous "_private") "Lean") "PostprocessTraces") "Basic") 0) "Lean") "PostprocessTraces") "TraceTree") "ofMessageData"
/-- The library's own function with all but its last argument: nothing of the program's stands between a task and it. -/
unsafe def all (f : NonScalar) (c : MessageDataContext) : Array (MessageData → MessageData) := Id.run do
  let mut all := #[]
  for n in [3, 100001, 100002] do all := all.push ((unsafeCast f : F) c (at' n))
  return all
unsafe def go : CommandElabM Unit := do
  let f ← match (← getEnv).evalConst NonScalar {} (theirs ++ `go._lam_0) with
    | .ok f => pure f
    | .error e => throwError e
  let env ← getEnv
  for g in all f { env, mctx := {}, lctx := {}, opts := {} } do
    let t := Task.map g (Task.pure .nil)
    IO.println s!"{← (← IO.wait t).toString} {← (g .nil).toString}"
#eval show CommandElabM Unit from do unsafe go
