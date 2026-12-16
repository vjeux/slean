/-!
spec 015 FR27: compiled code adds, subtracts and compares small `Int`s inline (as `lean.h` does)
and falls back to the runtime at the 32-bit small-integer bounds and for big operands. The
results must match stock Lean at every edge, including after the JIT has compiled the loop.
-/

def edges : List Int :=
  [0, 1, -1, 2147483647, -2147483648, 2147483646, -2147483647, 4294967296, -4294967296,
   12345678901234567890, -12345678901234567890]

@[noinline] def ops (a b : Int) : Int × Int × Bool × Bool × Bool :=
  (a + b, a - b, a == b, decide (a < b), decide (a ≤ b))

def table : List (Int × Int × Bool × Bool × Bool) :=
  edges.flatMap fun a => edges.map fun b => ops a b

/-- Many rounds, so that the just-in-time compiler takes the loop over. -/
def checksum (rounds : Nat) : Int := Id.run do
  let mut acc : Int := 0
  for i in [0:rounds] do
    for a in edges do
      for b in edges do
        let (s, d, e, l, le) := ops (a + i) b
        acc := acc + s - d + (if e then 1 else 0) + (if l then 2 else 0) + (if le then 4 else 0)
  return acc

#eval table
#eval checksum 3000
