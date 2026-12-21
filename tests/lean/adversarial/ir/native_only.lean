/-!
Adversarial IR test (spec 006 FR16, spec 015 FR2), run as an executable only: what the interpreter
cannot run in the module that declares it. `initialize` blocks run once, in order, before `main`,
seeing each other's effects; exported functions called through their C name with every argument
kind, boxed and unboxed; `main`'s arguments and exit code; and constants whose initializers use
other modules' and other constants' values.
-/

initialize counter : IO.Ref Nat ← IO.mkRef 5
initialize table : Array Nat ← do
  counter.modify (· + 1)
  return (Array.range 5).map (· * 7)
initialize scaled : Array UInt64 ← do
  counter.modify (· * 10)
  return table.map (·.toUInt64 * 0x100000001)
initialize
  counter.modify (· + scaled.size)

structure Rec where
  a : UInt8
  b : Float
  c : Nat
  d : UInt64
  deriving Repr, Inhabited

@[export adv_u32] def expU32 (n : UInt32) : UInt32 := n * 3
@[extern "adv_u32"] opaque impU32 (n : UInt32) : UInt32
@[export adv_mixed] def expMixed (a : UInt8) (b : Float) (c : Nat) (d : String) (e : Bool) (f : UInt64) (g : Float32) (h : Char) (i : USize) : Rec :=
  { a := a + 1, b := b + g.toFloat, c := c + d.length + if e then 1 else 0, d := f ^^^ h.toNat.toUInt64 + i.toUInt64 }
@[extern "adv_mixed"] opaque impMixed (a : UInt8) (b : Float) (c : Nat) (d : String) (e : Bool) (f : UInt64) (g : Float32) (h : Char) (i : USize) : Rec
@[export adv_io] def expIO (r : IO.Ref Nat) (k : Nat) : IO Nat := do r.modify (· + k); r.get
@[extern "adv_io"] opaque impIO (r : IO.Ref Nat) (k : Nat) : IO Nat
@[export adv_poly] def expPoly {α : Type} (xs : Array α) (n : Nat) (d : α) : α := xs.getD n d
@[extern "adv_poly"] opaque impPoly {α : Type} [Inhabited α] (xs : Array α) (n : Nat) (d : α) : α

def base : Nat := table.foldl (· + ·) 0
def derived : Array Nat := table.map (· + base)

def main (args : List String) : IO UInt32 := do
  IO.println s!"{← counter.get} {table} {scaled} {base} {derived} {args}"
  IO.println s!"{impU32 5} {impU32 0x80000001} {(List.range 3).map fun i => (impU32 i.toUInt32).toNat}"
  let r := impMixed 255 1.5 (2^64) "héllo" true 0xffff 0.25 'é' 7
  IO.println s!"{repr r} {repr (impMixed 0 (-0.0) 0 "" false 0 0 'a' 0)}"
  let ref ← IO.mkRef 10
  IO.println s!"{← impIO ref 5} {← impIO ref 7} {← ref.get}"
  IO.println s!"{(impPoly #[1.5, 2.5] 1 0 : Float)} {(impPoly #[] 1 (9 : UInt8) : UInt8)} {impPoly #["a", "b"] 0 "c"}"
  let fs := [impU32, expU32]
  IO.println s!"{fs.map fun f => f 100} {repr ((impMixed 3 4 1 "x" false) 9 0.5 (Char.ofNat 98) 1)}"
  return 42
