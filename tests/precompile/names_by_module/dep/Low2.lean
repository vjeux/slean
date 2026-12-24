module

/-! `Low1` and `Low2` declare the same names, and each is imported privately by a module of its own: no file sees both. -/

public def helper (n : Nat) : Nat := n + 20
public def unboxed (n : UInt64) : UInt64 := n + 20
public def unused (_ : String) (n : Nat) : Nat := n * 2 + 20
public def word (n : Nat) : String := if n % 2 == 0 then "even20" else "odd 20."
public def each (xs : List Nat) : List Nat := xs.map fun x => helper x + 1
public def table : List Nat := (List.range 3).map (· + 20)
public def big : UInt64 := (List.range 3).foldl (fun s i => s + i.toUInt64) 20
public def fast (n : Nat) : Nat := n + 20 + 1
@[implemented_by fast] public def slow (n : Nat) : Nat := n + 1 + 20
public structure Pair where
  a : Nat
  b : Nat
public instance : ToString Pair := ⟨fun p => s!"{p.a} 20 {p.b}"⟩
public def mk : IO Nat := pure 20
@[init mk] public opaque plain : Nat
public initialize counter : IO.Ref Nat ← IO.mkRef 20
initialize counter.modify (· + 1)
