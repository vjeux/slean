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

/-! An inline-computed small `Int` must be the very word the runtime makes for the same value
(`lean_box((unsigned)n)`): Dec 15, negative sums boxed sign-extended compared unequal to the
runtime's in `Int` equality and hashing (tests/compile_bench/liasolver.lean printed UNSAT). -/

unsafe def wordImpl (n : Int) : USize := ptrAddrUnsafe n
@[implemented_by wordImpl] opaque word (n : Int) : USize

/-- The same value, built by the runtime (`Int.negSucc` / `Int.ofNat`). -/
@[noinline] def rebuilt (s : Int) : Int :=
  if s < 0 then Int.negSucc (s.natAbs - 1) else Int.ofNat s.natAbs

/-- Whether `n` is a small `Int` (a word, not an object). -/
def small (n : Int) : Bool := -2147483648 ≤ n && n ≤ 2147483647

/-- How many small sums and differences, in a loop the JIT compiles, are not the runtime's word. -/
def badWords (rounds : Nat) : Nat := Id.run do
  let mut bad := 0
  for i in [0:rounds] do
    for a in edges do
      for b in edges do
        let (s, d, _, _, _) := ops (a - i) b
        if small s && word s != word (rebuilt s) then bad := bad + 1
        if small d && word d != word (rebuilt d) then bad := bad + 1
  return bad

#eval badWords 3000
