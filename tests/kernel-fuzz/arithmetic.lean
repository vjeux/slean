import Lean
open Lean

/-! spec 040 FR100: random numbers for the kernel's own `Nat` operations, whose results `cargo xtask oracle
kernel-fuzz` compares with stock Lean's (GMP's). A case is its number: the same operands in every run, for
every operation and size one question, of 1 to 10,000 bits. Printed is a digest of the results.

`KERNEL_FUZZ_SEED` (the first case), `KERNEL_FUZZ_COUNT` (how many), `KERNEL_FUZZ_SHOW` (the operands and the
results). -/

/-- A step of the generator (xorshift64*). -/
def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s >>> 12)
  let s := s ^^^ (s <<< 25)
  s ^^^ (s >>> 27)
def out (s : UInt64) : UInt64 := s * 0x2545F4914F6CDD1D

structure G where
  s : UInt64
abbrev M := StateM G
def word : M UInt64 := modifyGet fun g => let s := next g.s; (out s, { s })
def below (n : Nat) : M Nat := return (← word).toNat % n

/-- `n` random digits of 64 bits; `sparse`: about one in twelve is not zero. -/
def digits (n : Nat) (sparse : Bool) : M Nat := do
  let mut r := 0
  for _ in [0:n] do
    let d ← word
    let keep := !sparse || (← below 12) == 0
    r := r <<< 64 ||| (if keep then d.toNat else 0)
  return r

/-- A number of exactly `bits` bits (0 when `bits` is), of one of seven kinds. -/
def number (bits : Nat) : M Nat := do
  if bits == 0 then return 0
  let top := 1 <<< (bits - 1)
  let k ← below 16
  let n := (bits + 63) / 64
  let low := top - 1
  match k with
  | 0 => return top
  | 1 => return top ||| low
  | 2 => return top ||| 1
  | 3 => return top ||| (1 <<< (← below bits))
  | 4 | 5 | 6 => return top ||| ((← digits n true) &&& low)
  | 7 => return top ||| ((((1 <<< (bits / 2 + 1)) - 1) <<< (← below bits)) &&& low)
  | _ => return top ||| ((← digits n false) &&& low)

/-- A size of up to `most` bits, as often of few bits as of many. -/
def size (most : Nat) : M Nat := do
  let e := Nat.log2 most
  match ← below 4 with
  | 0 => below (most + 1)
  | 1 => return (64 * (← below (most / 64 + 1)) + (← below 3)) - 1
  | _ => return Nat.min most (← below (2 <<< (← below (e + 1))))

def ops : List Name := [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.mod, ``Nat.div, ``Nat.beq, ``Nat.ble,
  ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.succ, ``Nat.pred]

/-- The operands of a question about `op`, of up to `most` bits. -/
def operands (op : Name) (most : Nat) : M (Nat × Nat) := do
  let a ← number (← size most)
  match op with
  | ``Nat.pow =>
    -- A result of at most some 20,000 bits.
    let a ← number (← size (Nat.min most 2000))
    let e ← below (Nat.min 400 (20000 / (Nat.log2 a + 1) + 2))
    return (a, e)
  | ``Nat.shiftLeft | ``Nat.shiftRight => return (a, ← below (match ← below 3 with | 0 => 70 | 1 => most + 70 | _ => Nat.log2 a + 3))
  | _ => match ← below 8 with
    | 0 => return (a, a)
    | 1 => return (a, a + 1)
    | 2 => return (a + 1, a)
    -- A multiple, and one next to it.
    | 3 => let b ← number (← size most); return (a * b, a)
    | 4 => let b ← number (← size most); return (a * b - 1, b)
    -- Common factors.
    | 5 => let b ← number (← size (most / 2)); let c ← number (← size (most / 2)); return (a * b, a * c)
    | _ => return (a, ← number (← size most))

/-- The value of a literal, or of a `Bool`, that the kernel answers with. -/
def value? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .const ``Bool.true _ => some 1
  | .const ``Bool.false _ => some 0
  | .const ``Nat.zero _ => some 0
  | _ => none

def mix (h : UInt64) (n : Nat) : UInt64 := Id.run do
  let mut h : UInt64 := h
  let mut n : Nat := n
  -- Every digit counts, and their number.
  repeat
    h := (h ^^^ UInt64.ofNat n) * (0x100000001B3 : UInt64) + (h >>> 29)
    n := n >>> 64
    if n == 0 then break
  return h * (31 : UInt64) + 7

run_meta do
  let env ← getEnv
  let num (n : String) (d : Nat) : IO Nat := return ((← IO.getEnv n).bind (·.toNat?)).getD d
  let first ← num "KERNEL_FUZZ_SEED" 1
  let count ← num "KERNEL_FUZZ_COUNT" 200
  let show? := (← IO.getEnv "KERNEL_FUZZ_SHOW").isSome
  for i in [first : first + count] do
    let mut g : G := { s := UInt64.ofNat (i * 2 + 1) * 0x9E3779B97F4A7C15 }
    let mut h : UInt64 := 0xCBF29CE484222325
    let mut shown := #[]
    for op in ops do
      for most in [64, 200, 1000, 10000] do
        let ((a, b), g') := (operands op most).run g
        g := g'
        let c := mkConst op
        let one := op == ``Nat.succ || op == ``Nat.pred
        let e := if one then mkApp c (mkRawNatLit a) else mkApp2 c (mkRawNatLit a) (mkRawNatLit b)
        let r := match Kernel.whnf env {} e with
          | .ok r => value? r
          | .error _ => none
        h := mix h (r.getD 12345)
        if show? then shown := shown.push s!"  {op} {a}{if one then "" else s!" {b}"} = {r}"
    IO.println s!"{i}: accept {h}"
    for l in shown do IO.println l
