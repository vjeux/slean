-- spec 015 FR49: a small number compiled code boxed from a `UInt8`, `UInt16` or `UInt32` is
-- unboxed as the value it was boxed from: indices and arithmetic at each type's largest values,
-- whose top bit is set.
@[noinline] def idx (a : Array Nat) (i : UInt32) : Nat := a[i.toNat]!
@[noinline] def inc8 (x : UInt8) : Nat := x.toNat + 1
@[noinline] def dbl16 (x : UInt16) : Nat := x.toNat * 2
@[noinline] def sum32 (x : UInt32) : Nat := x.toNat + x.toNat
@[noinline] def div32 (x : UInt32) : Nat := x.toNat / 3

def reads : IO Unit := do
  let a := #[10, 20, 30]
  IO.println (idx a 2)
  IO.println (idx a 0xFFFFFFFF)
  IO.println (inc8 255)
  IO.println (dbl16 65535)
  IO.println (sum32 0xFFFFFFFF)
  IO.println (sum32 0x80000000)
  IO.println (div32 0xFFFFFFFF)

/-- `main` with these arguments in a process of its own, where a panic says no backtrace, whose addresses differ from
run to run. -/
def inChild (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args, env := #[("LEAN_BACKTRACE", "0")] }
  IO.print s!"exit code {out.exitCode}\n{out.stderr}{out.stdout}"

def main (args : List String) : IO Unit :=
  if args == ["reads"] then reads else inChild #["reads"]

#eval show IO Unit from do
  unless (← IO.getEnv "LEAN_BACKTRACE") == some "0" do
    inChild #["--run", "uint_box_roundtrip.lean", "reads"]
