/-!
Adversarial IR test (spec 006 FR16, spec 010): `ByteArray.copySlice`, and `extract` by it, take their numbers
as sizes. One that a machine word cannot hold ends the program ("out of memory", exit code 1), in the order
Lean's runtime reads them, and one that it can hold is cut to the arrays' ends. The program runs itself, once
for each case, and prints what each run gave.
-/

@[noinline] def bytes (n : Nat) : ByteArray := ⟨(Array.ofFn (n := n) fun i => (i.val * 37).toUInt8)⟩

def numbers : List Nat := [0, 2, 2^31, 2^63 - 1, 2^63, 2^64 - 1, 2^64, 2^64 + 1, 2^70]

/-- (the source's size, its start, the target's start, how many, whether the capacity is exact) -/
def cases : List (List Nat) :=
  (numbers.map fun k => [0, k, 0, 3, 0]) ++ (numbers.map fun k => [0, 0, k, 3, 0]) ++
  (numbers.map fun k => [3, 1, 1, k, 0]) ++ (numbers.map fun k => [3, k, 1, k, 1]) ++
  (numbers.map fun k => [3, k, k, 0, 1]) ++ (numbers.map fun k => [3, k, k])

def main (args : List String) : IO Unit := do
  match args.map String.toNat! with
  | [n, i, j, k, e] => IO.println s!"{(bytes 6).copySlice i (bytes n) j k (e == 1)}"
  | [n, i, j] => IO.println s!"{(bytes n).extract i j}"
  | _ =>
    for c in cases do
      let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := (c.map toString).toArray }
      IO.println s!"{c}: {out.exitCode} {out.stdout.quote} {out.stderr.quote}"
