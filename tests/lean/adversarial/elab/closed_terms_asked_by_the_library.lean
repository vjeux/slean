import Lean
open Lean Elab Command Term

/-!
A closed term that makes a reference, asked by functions that Lean's own library calls. Stock Lean has the library's functions as machine code. So
where a task calls one of them, no evaluation is on, and each function of the program's that it calls begins one: `List.map count` in a task
counts from 0 for each element, and from inside an evaluation it goes on.
-/

/-- A reference that each evaluation makes once: `cell ()` is a closed term. -/
unsafe def cellImpl (_ : Unit) : IO.Ref Nat := unsafeBaseIO (IO.mkRef 0)
@[noinline, implemented_by cellImpl] opaque cell (_ : Unit) : IO.Ref Nat
/-- Counts it on by `n`: the sum so far in this evaluation. -/
@[noinline] def bump (n : Nat) : BaseIO Nat := (cell ()).modifyGet fun x => (x + n, x + n)
unsafe def countImpl (n : Nat) : Nat := unsafeBaseIO (bump n)
@[noinline, implemented_by countImpl] opaque count (n : Nat) : Nat

-- functions of Lean's own library over the program's, in tasks: where stock Lean runs native code, each call of the program's is an evaluation
def tasks : Array (List Nat → List Nat) := #[List.map count, fun xs => xs.map count, List.reverse ∘ List.map count]
#eval show IO Unit from do
  for f in tasks do
    let t := Task.map f (Task.pure [1, 2, 3])
    IO.println s!"{t.get} {f [1, 2, 3]}"
#eval show IO Unit from do
  let t := Task.map (Array.map count) (Task.pure #[1, 2, 3])
  let u := Task.map (List.foldl (fun a n => a * 100 + count n) 0) (Task.pure [1, 2, 3])
  let v := Task.map (Option.map count) (Task.pure (some 4))
  IO.println s!"{t.get} {u.get} {v.get}"
#eval show IO Unit from do
  let t ← BaseIO.mapTask (fun xs => xs.mapM bump) (Task.pure [1, 2, 3])
  let u ← BaseIO.bindTask (Task.pure 5) fun n => do return Task.pure ((← bump n) + (← bump n))
  IO.println s!"{t.get} {u.get}"

/-- True of the first number that's called with in an evaluation, and so on: `count` says how often it was asked in this one. -/
@[noinline] def one (n : Nat) : Nat := if n > 1000 then 2 else 1
@[noinline] def few (a : Nat) : Bool := count (one a) ≤ 2
@[noinline] def sx (s : Syntax) : Syntax := if s.isAtom then mkAtom s!"{count (one s.getNumArgs)}" else s
def show' (s : Syntax) : String := ((s.getArgs.map (·.getAtomVal)).toList).toString
def atoms : Syntax := mkNullNode #[mkAtom "a", mkAtom "b", mkAtom "c"]
-- functions of Lean's own library, closed over as they are: stock Lean has them as native code, and each call of the program's from there is an
-- evaluation of its own
#eval show IO Unit from do
  let l := [1, 2, 3, 4]
  let t := Task.map (List.dropWhile few) (Task.pure l)
  let u := Task.map (List.takeWhile few) (Task.pure l)
  let v := Task.map (List.find? fun n => !few n) (Task.pure l)
  let w := Task.map (List.filter few) (Task.pure l)
  let x := Task.map (List.eraseP fun n => !few n) (Task.pure l)
  IO.println s!"{t.get} {u.get} {v.get} {w.get} {x.get}"
#eval show IO Unit from do
  let t := Task.map (Syntax.rewriteBottomUp sx) (Task.pure atoms)
  IO.println (show' t.get)
#eval show IO Unit from do
  let e := mkApp2 (mkConst `f) (mkNatLit 1) (mkNatLit 2)
  let t := Task.map (Expr.replace fun e => if e.isConst then some (mkNatLit (count (one e.approxDepth.toNat))) else none) (Task.pure (mkApp e (mkConst `g)))
  IO.println s!"{t.get}"
-- (the same from inside an evaluation)
#eval show IO Unit from do
  IO.println s!"{List.dropWhile few [1, 2, 3, 4]} {show' (Syntax.rewriteBottomUp sx atoms)}"

/-- True as often as twice in one evaluation. -/
@[noinline] def le (a _ : Nat) : Bool := count (one a) ≤ 2
@[noinline] def eq (a _ : Nat) : Bool := count (one a) ≥ 3
@[noinline] def key (a : Nat) : Nat := count (one a)
-- functions of Lean's own library that its compiler doesn't make a copy of for the closure
@[noinline] def sorts (f : Nat → Nat → Bool) : List Nat → List Nat := fun l => l.mergeSort f
def l := [5, 4, 3, 2, 1, 6]
#eval show IO Unit from do
  let t := Task.map (fun l => List.mergeSort l le) (Task.pure l)
  let u := Task.map (List.mergeSort (le := le)) (Task.pure l)
  let v := Task.map (sorts le) (Task.pure l)
  IO.println s!"{t.get} {u.get} {v.get} {List.mergeSort l le}"
#eval show IO Unit from do
  let t := Task.map (List.eraseDupsBy eq) (Task.pure l)
  let u := Task.map (List.splitBy eq) (Task.pure l)
  let v := Task.map (List.merge (le := le) [1, 3, 5, 7]) (Task.pure [2, 4, 6])
  IO.println s!"{t.get} {u.get} {v.get}"
  IO.println s!"{List.eraseDupsBy eq l} {List.splitBy eq l} {List.merge [1, 3, 5, 7] [2, 4, 6] le}"
#eval show IO Unit from do
  let t := Task.map (Thunk.map key) (Task.pure (Thunk.pure 1))
  let u := Task.map (Nat.repeat (fun n => n * 10 + key n) 4) (Task.pure 0)
  let v := Task.map (fun (l : List Nat) => (l.toArray.qsort le).toList) (Task.pure l)
  IO.println s!"{t.get.get} {u.get} {v.get}"
