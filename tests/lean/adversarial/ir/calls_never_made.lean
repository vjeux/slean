/-!
Adversarial IR test (spec 040 FR92, spec 015 FR1): calls that never run. An optimizer may move a call
that does not depend on a loop's iteration in front of the loop, compute a constant ahead of time,
or evaluate both sides of a branch, only if the program would have made the call anyway: a call
in a branch never taken, in a loop with no iterations, after a `break`, a `throw` or a `return`,
behind `&&`, `||` or a default value, must not run. Here every such call would run for centuries,
use all the memory, overflow the stack or never return, so moving one shows as a timeout or a
crash. The calls take and return every kind of value, boxed and unboxed.
-/

/-- `n` steps, `n` up to 2^62. -/
def slow (n h : UInt64) : UInt64 := if h0 : n = 0 then h else slow (n - 1) (h * 31 + n)
termination_by n.toNat
decreasing_by
  have : n.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
  have : (n - 1).toNat = n.toNat - 1 := UInt64.toNat_sub_of_le n 1 (by
    rw [UInt64.le_iff_toNat_le]; show 1 ≤ n.toNat; omega)
  omega
def slowNat (n : Nat) (acc : Nat) : Nat := match n with | 0 => acc | n + 1 => slowNat n (acc * 3 % 1000003 + n)
def slowFloat (n : UInt64) (x : Float) : Float := (slow n 1).toFloat * x
def slowBool (n : UInt64) : Bool := slow n 7 % 2 == 0
/-- Not a tail call: `n` stack frames. -/
def deep (n : Nat) : Nat := match n with | 0 => 0 | n + 1 => deep n + n % 3
/-- 2^n bits of memory. -/
def huge (n : Nat) : Nat := 2 ^ (2 ^ n) % 1000003
/-- Never returns for an even `n`; its termination proof is missing. -/
def spinDown (n : UInt64) : UInt64 := if n = 1 then 0 else spinDown (n + 2)
termination_by n.toNat
decreasing_by all_goals sorry
partial def forever (n : Nat) : Nat := forever (n + 1)

/-! In a branch of a self tail call loop, with arguments the loop passes on unchanged. -/

@[noinline] def untaken (k : Nat) (n acc : UInt64) : UInt64 :=
  match k with
  | 0 => acc
  | k + 1 => if n > 1000 then untaken k n (acc + 1) else untaken k n (acc + slow n 1)
@[noinline] def untakenSpin (k : Nat) (n acc : UInt64) : UInt64 :=
  match k with
  | 0 => acc
  | k + 1 => if n % 2 = 0 then untakenSpin k n (acc + 1) else untakenSpin k n (acc + spinDown n)
@[noinline] def untakenFloat (k : Nat) (n : UInt64) (x acc : Float) : Float :=
  match k with
  | 0 => acc
  | k + 1 => if x < 2 then untakenFloat k n x (acc * 0.5 + x) else untakenFloat k n x (acc + slowFloat n x)
@[noinline] def untakenBool (k : Nat) (n : UInt64) (c : Bool) (acc : UInt8) : UInt8 :=
  match k with
  | 0 => acc
  | k + 1 => if c && slowBool n then untakenBool k n c (acc + 3) else untakenBool k n c (acc + 1)
@[noinline] def lateCall (k : Nat) (n acc : UInt64) : UInt64 :=
  match k with
  | 0 => acc + (if n > 1000 then 0 else slow n 3)
  | k + 1 => if k > 1000 then lateCall k n (acc + slow n 5) else lateCall k n (acc * 2 + 1)

/-! In `do` loops: no iterations, left by `break`, `return` or `continue` before the call. -/

@[noinline] def noIterations (xs : Array Nat) (n : UInt64) : UInt64 := Id.run do
  let mut acc := 5
  for _ in xs do acc := acc + slow n 9
  return acc
@[noinline] def broken (xs : List Nat) (n : UInt64) (limit : Nat) : UInt64 × Nat := Id.run do
  let mut acc := 0
  let mut seen := 0
  for x in xs do
    seen := seen + 1
    if x > limit then break
    if x == limit then return (acc + 1000, seen)
    if x % 2 == 0 then continue
    acc := acc + slow n x.toUInt64
  return (acc, seen)
@[noinline] def bounded (n : UInt64) (m : Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [0:4] do
    if i ≥ m then acc := acc + i else acc := acc + slowNat n.toNat i + deep n.toNat
  return acc

/-! Behind short-circuiting, defaults, exceptions, matches and closures. -/

@[noinline] def shortCircuit (n : UInt64) (c : Bool) : List Bool := [c || slowBool n, !c && slowBool n, if c then c else slowBool n]
@[noinline] def defaults (o : Option UInt64) (n : UInt64) : UInt64 := o.getD (slow n 2) + (o.elim (slow n 4) (· * 2)) + (match o with | some x => x | none => slow n 6)
@[noinline] def thrown (n : UInt64) (c : Bool) : Except String UInt64 := do
  if c then throw "before"
  return slow n 8
@[noinline] def lazily (n : UInt64) (k : Nat) : Nat :=
  let t : Thunk UInt64 := Thunk.mk fun _ => slow n 1
  let f := fun (_ : Unit) => forever k
  if k > 10 then t.get.toNat + f () else k + 1
@[noinline] def memory (k : Nat) : Nat := if k > 3 then huge (k + 50) + (1 <<< (k * 2^45)) % 7 + deep (k * 2^40) else huge k

/-! Closed terms: extracted from a function's body, and computed when they are first used. (A
constant of its own, `def c := slow …`, is computed when the program starts, by stock Lean too.) -/

@[noinline] def usesClosed (k : Nat) : Nat := match k with
  | 0 => 1
  | 1000 => (slow 4611686018427387904 1).toNat
  | 1001 => huge 60
  | 1002 => forever 0
  | k + 1 => k

def main (args : List String) : IO Unit := do
  let z := args.length
  let n : UInt64 := 4611686018427387904 + z.toUInt64
  IO.println s!"{untaken 10 (100 + z.toUInt64) 0} {untaken 10 n 0} {untaken 0 n 5}"
  IO.println s!"{untakenSpin 0 (4 + z.toUInt64) 7} {untakenSpin 5 (4 + z.toUInt64) 7} {untakenSpin 5 (1 + z.toUInt64) 7}"
  IO.println s!"{untakenFloat 5 n (1.5 + z.toFloat) 1} {untakenFloat 5 (10 + z.toUInt64) 3 1} {untakenBool 9 n (z == 1) 1} {untakenBool 9 (9 + z.toUInt64) (z == 0) 1}"
  IO.println s!"{lateCall 0 n 9} {lateCall 7 n 1} {lateCall 3 (5 + z.toUInt64) 1}"
  IO.println s!"{noIterations (Array.replicate z 1) n} {broken [2, 4, 9, 1] n 8} {broken [2, 8, 1] n 8} {broken [] n 0} {broken [1, 2, 3, 99] 6 50} {bounded n z} {bounded (z.toUInt64 + 50) 2}"
  IO.println s!"{shortCircuit n (z == 0)} {defaults (some (3 + z.toUInt64)) n} {match thrown n (z == 0) with | .ok n => toString n | .error e => e} {lazily n z} {memory z} {memory (z + 3)}"
  IO.println s!"{usesClosed z} {usesClosed (z + 5)} {usesClosed (z + 999)}"

#eval! main []
