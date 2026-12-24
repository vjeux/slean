module

/-! `Low1` and `Low2` declare the same names, and each is imported privately by a module of its own: no file sees both. -/

public def helper (n : Nat) : Nat := n + 10
public def unboxed (n : UInt64) : UInt64 := n + 10
public def unused (_ : String) (n : Nat) : Nat := n * 2 + 10
public def word (n : Nat) : String := if n % 2 == 0 then "even10" else "odd 10."
public def each (xs : List Nat) : List Nat := xs.map fun x => helper x + 1
public def table : List Nat := (List.range 3).map (· + 10)
public def big : UInt64 := (List.range 3).foldl (fun s i => s + i.toUInt64) 10
public def fast (n : Nat) : Nat := n + 10 + 1
@[implemented_by fast] public def slow (n : Nat) : Nat := n + 1 + 10
public structure Pair where
  a : Nat
  b : Nat
public instance : ToString Pair := ⟨fun p => s!"{p.a} 10 {p.b}"⟩
public def mk : IO Nat := pure 10
@[init mk] public opaque plain : Nat
public initialize counter : IO.Ref Nat ← IO.mkRef 10
initialize counter.modify (· + 1)
