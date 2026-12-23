module
import Base.Hid
/-! Lean code alone, with state: `Cee` and libraries without C code import it. -/
public initialize names : IO.Ref (List String) ← IO.mkRef ["Base"]
private initialize hidden : IO.Ref Nat ← IO.mkRef 0
@[noinline] public def add (s : String) : BaseIO Unit := names.modify (s :: ·)
@[noinline] public def now (n : Nat) : List String := unsafe unsafeBaseIO (return (← names.get).take n)
/-- `names` as this module's constants are computed. -/
public def atBase : List String := now 11
/-- And as this is first called. -/
@[noinline] public def early (k : Nat) : List String := if k = 0 then [] else now 12
@[noinline] public def tick (n : Nat) : BaseIO Nat := do hidden.modify (· + n); hidden.get
@[noinline] public def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
@[noinline] public def many (a : Nat) (b : UInt8) (c : Float) (d : UInt64) (f : Nat → Nat) : Nat :=
  a + b.toNat + c.toUInt64.toNat + d.toNat + f 1
@[noinline] public def viaBase (n : Nat) : Nat := helper n
public def big : UInt64 := 77
public def half : Float := Float.ofNat 1 / 2
