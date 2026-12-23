-- spec 015 FR48: `a[i]!`'s default is a constant computed once, which compiled code reads in the
-- out-of-bounds path alone: in bounds the elements, out of bounds the default (a structure of two
-- fields, an object, 42).
structure P where
  x : Nat
  y : Nat

instance : Inhabited P := ⟨⟨42, 7⟩⟩

@[noinline] def sumAt (a : Array P) (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    s := s + (a[i]!).x
  return s

def reads : IO Unit := do
  let a : Array P := #[⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩]
  IO.println (sumAt a 3)
  IO.println (sumAt a 5)
  IO.println (sumAt #[] 1)

/-- `main` with these arguments in a process of its own, where a panic says no backtrace, whose addresses differ from
run to run. -/
def inChild (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args, env := #[("LEAN_BACKTRACE", "0")] }
  IO.print s!"exit code {out.exitCode}\n{out.stderr}{out.stdout}"

def main (args : List String) : IO Unit :=
  if args == ["reads"] then reads else inChild #["reads"]

#eval show IO Unit from do
  unless (← IO.getEnv "LEAN_BACKTRACE") == some "0" do
    inChild #["--run", "array_get_default.lean", "reads"]
