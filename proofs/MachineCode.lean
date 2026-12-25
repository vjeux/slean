import Lean
/-!
# Machine code in place of the functions on words and small numbers

Where Lean's library names a function of `lean.h` on numbers of a fixed width (`UInt8.add` is `lean_uint8_add`), or for the difference of
two natural numbers, slean's code generator writes a few instructions of Cranelift's in its place (spec 015 FR110, FR66). This file says what each of these instructions does, has the
instructions of each function as the generator writes them, and proves that they give what Lean's definition gives, for all operands.

The part between the two headings below is the generator's: `the_proved_instructions_are_the_generators` (slean-ir) writes it anew from the
code that compiles programs, and fails where this file has something else. So these functions can't change without their proof, and the
table says only where they are:

| here | in the code | as read |
|---|---|---|
| `lean_uint8_add` and the others | `engines/slean-ir/src/jit/ops.rs` `Translator::word_op` | `da17620f` |
| `lean_uint8_div`, `byLiteral.lean_uint8_div` and the others | `engines/slean-ir/src/jit/ops.rs` `Translator::divide` | `6edc61fb` |
| `lean_uint8_to_uint16` and the others | `engines/slean-ir/src/jit/ops.rs` `Translator::convert` | `cf6952c7` |
| `lean_uint64_mix_hash` | `engines/slean-ir/src/jit/ops.rs` `Translator::mix_hash` | `de308f7d` |
| `lean_uint64_to_nat`, `ofMasked.lean_uint64_to_nat`, and `USize`'s | `engines/slean-ir/src/jit/ops.rs` `Translator::usize_to_nat` | `8e1a7e40` |
| `clear_iconst`, `clear_uextend`, `clear_band`, `clear_ushr` | `engines/slean-ir/src/jit/mod.rs` `Translator::top_bit_clear_at` | `469db09e` |
| `from_boxed`: what is taken out of a box | `engines/slean-ir/src/jit/ops.rs` `Translator::unbox_small` | `caa13e3e` |
| `boxed` | `engines/slean-ir/src/jit/ops.rs` `Translator::box_usize_small` | `42be9e9f` |
| `lean_nat_sub` in every form | `engines/slean-ir/src/jit/ops.rs` `Translator::nat_sub` | `c9f4adc5` |

A function has more than one form where the generator knows something of the operand: a divisor that's a literal (`byLiteral`), a word whose
top bit is clear (`ofMasked`), a number that this code has just boxed (`ofBoxed`). An operation on two natural numbers has one more where it
knows that both are small (`ofSmall`), that the first or the last one is (`ofFirstSmall`, `ofLastSmall`), and that they are one variable
(`ofItself`). `noBorrow` is for a machine that can't choose by a subtraction's borrow.

What Cranelift makes of an instruction for a processor isn't here, and nor is what the runtime's functions answer for a number that is an
object: they are the parameters of the functions below, under their names in C (slean-ir's tests/c_functions.rs asks them on numbers at every
edge).
-/

namespace MachineCode

/-! ## Cranelift's instructions

A word of `w` bits is a `BitVec w`. An instruction that can raise gives `none` where it does; whatever follows is `none` then, too, so
that a function that gives `some` never raised. -/

def iconst (w : Nat) (n : Nat) : BitVec w := BitVec.ofNat w n
def iadd (a b : BitVec w) : BitVec w := a + b
def isub (a b : BitVec w) : BitVec w := a - b
def imul (a b : BitVec w) : BitVec w := a * b
def ineg (a : BitVec w) : BitVec w := -a
def band (a b : BitVec w) : BitVec w := a &&& b
def bor (a b : BitVec w) : BitVec w := a ||| b
def bxor (a b : BitVec w) : BitVec w := a ^^^ b
def bnot (a : BitVec w) : BitVec w := ~~~a

/-- A shift takes its count modulo the width. -/
def ishl (a b : BitVec w) : BitVec w := a <<< (b.toNat % w)
def ushr (a b : BitVec w) : BitVec w := a >>> (b.toNat % w)
def sshr (a b : BitVec w) : BitVec w := a.sshiftRight (b.toNat % w)

/-- How many zeros come before the first one. -/
def clz (a : BitVec w) : BitVec w := a.clz

def udiv (a b : BitVec w) : Option (BitVec w) := if b = 0#w then none else some (a.udiv b)
def urem (a b : BitVec w) : Option (BitVec w) := if b = 0#w then none else some (a.umod b)

/-- It raises where the quotient has no room, too: the least number by -1. -/
def sdiv (a b : BitVec w) : Option (BitVec w) := if b = 0#w ∨ (a = BitVec.intMin w ∧ b = -1#w) then none else some (a.sdiv b)
def srem (a b : BitVec w) : Option (BitVec w) := if b = 0#w then none else some (a.srem b)

/-- A comparison gives a byte, 0 or 1, and so does a `Bool` at run time. -/
def bit (b : Bool) : BitVec 8 := if b then 1#8 else 0#8
def icmp_eq (a b : BitVec w) : BitVec 8 := bit (a == b)
def icmp_ult (a b : BitVec w) : BitVec 8 := bit (a.ult b)
def icmp_ule (a b : BitVec w) : BitVec 8 := bit (a.ule b)
def icmp_slt (a b : BitVec w) : BitVec 8 := bit (a.slt b)
def icmp_sle (a b : BitVec w) : BitVec 8 := bit (a.sle b)
def icmp_sge (a b : BitVec w) : BitVec 8 := bit (b.sle a)
def icmp_uge (a b : BitVec w) : BitVec 8 := bit (b.ule a)

/-- A difference, and whether it's below 0: the number before it wraps around. -/
def usub_overflow (a b : BitVec w) : BitVec w × BitVec 8 := (a - b, bit (a.ult b))

def select (c : BitVec 8) (a b : BitVec w) : BitVec w := if c != 0 then a else b
def uextend (v : Nat) (a : BitVec w) : BitVec v := a.setWidth v
def sextend (v : Nat) (a : BitVec w) : BitVec v := a.signExtend v
def ireduce (v : Nat) (a : BitVec w) : BitVec v := a.setWidth v

/-! ## The instructions, as slean's code generator writes them -/

def lean_uint8_add (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := iadd v0 v1
  return v2

def lean_uint8_sub (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := isub v0 v1
  return v2

def lean_uint8_mul (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := imul v0 v1
  return v2

def lean_uint8_div (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v3 := iconst 8 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v1
    return v2
  else
    let v5 ← udiv v0 v1
    let v2 := v5
    return v2

def byLiteral.lean_uint8_div (v0 : BitVec 8) (literal : BitVec 8) : Option (BitVec 8) := do
  let v2 := literal
  let v3 := iconst 8 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 8 0x1
  let v6 := select v4 v5 v2
  let v7 ← udiv v0 v6
  let v8 := iconst 8 0x0
  let v9 := select v4 v8 v7
  return v9

def lean_uint8_mod (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v3 := iconst 8 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v0
    return v2
  else
    let v5 ← urem v0 v1
    let v2 := v5
    return v2

def byLiteral.lean_uint8_mod (v0 : BitVec 8) (literal : BitVec 8) : Option (BitVec 8) := do
  let v2 := literal
  let v3 := iconst 8 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 8 0x1
  let v6 := select v4 v5 v2
  let v7 ← urem v0 v6
  let v8 := select v4 v0 v7
  return v8

def lean_uint8_land (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := band v0 v1
  return v2

def lean_uint8_lor (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := bor v0 v1
  return v2

def lean_uint8_xor (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := bxor v0 v1
  return v2

def lean_uint8_shift_left (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := ishl v0 v1
  return v2

def lean_uint8_shift_right (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := ushr v0 v1
  return v2

def lean_uint8_complement (v0 : BitVec 8) : Option (BitVec 8) := do
  let v1 := bnot v0
  return v1

def lean_uint8_neg (v0 : BitVec 8) : Option (BitVec 8) := do
  let v1 := ineg v0
  return v1

def lean_uint8_log2 (v0 : BitVec 8) : Option (BitVec 8) := do
  let v1 := iconst 8 0x1
  let v2 := bor v0 v1
  let v3 := clz v2
  let v4 := iconst 8 0x7
  let v5 := isub v4 v3
  return v5

def lean_uint8_dec_eq (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := icmp_eq v0 v1
  return v2

def lean_uint8_dec_lt (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := icmp_ult v0 v1
  return v2

def lean_uint8_dec_le (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := icmp_ule v0 v1
  return v2

def lean_uint8_of_nat (lean_uint8_of_big_nat : BitVec 64 → BitVec 8) (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 8 v5
    let v3 := v6
    return v3
  else
    let v7 := lean_uint8_of_big_nat v0
    let v3 := v7
    return v3

def ofBoxed.lean_uint8_of_nat (lean_uint8_of_big_nat : BitVec 64 → BitVec 8) (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v8 := ireduce 8 v0
    let v7 := v8
    return v7
  else
    let v9 := lean_uint8_of_big_nat v4
    let v7 := v9
    return v7

def lean_uint8_to_nat (v0 : BitVec 8) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  let v2 := iconst 64 0x1
  let v3 := ishl v1 v2
  let v4 := iconst 64 0x1
  let v5 := bor v3 v4
  return v5

def lean_uint8_to_uint16 (v0 : BitVec 8) : Option (BitVec 16) := do
  let v1 := uextend 16 v0
  return v1

def lean_uint8_to_uint32 (v0 : BitVec 8) : Option (BitVec 32) := do
  let v1 := uextend 32 v0
  return v1

def lean_uint8_to_uint64 (v0 : BitVec 8) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  return v1

def lean_uint8_to_usize (v0 : BitVec 8) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  return v1

def lean_bool_to_uint8 (v0 : BitVec 8) : Option (BitVec 8) := do
  return v0

def lean_uint16_add (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := iadd v0 v1
  return v2

def lean_uint16_sub (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := isub v0 v1
  return v2

def lean_uint16_mul (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := imul v0 v1
  return v2

def lean_uint16_div (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v3 := iconst 16 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v1
    return v2
  else
    let v5 ← udiv v0 v1
    let v2 := v5
    return v2

def byLiteral.lean_uint16_div (v0 : BitVec 16) (literal : BitVec 16) : Option (BitVec 16) := do
  let v2 := literal
  let v3 := iconst 16 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 16 0x1
  let v6 := select v4 v5 v2
  let v7 ← udiv v0 v6
  let v8 := iconst 16 0x0
  let v9 := select v4 v8 v7
  return v9

def lean_uint16_mod (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v3 := iconst 16 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v0
    return v2
  else
    let v5 ← urem v0 v1
    let v2 := v5
    return v2

def byLiteral.lean_uint16_mod (v0 : BitVec 16) (literal : BitVec 16) : Option (BitVec 16) := do
  let v2 := literal
  let v3 := iconst 16 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 16 0x1
  let v6 := select v4 v5 v2
  let v7 ← urem v0 v6
  let v8 := select v4 v0 v7
  return v8

def lean_uint16_land (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := band v0 v1
  return v2

def lean_uint16_lor (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := bor v0 v1
  return v2

def lean_uint16_xor (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := bxor v0 v1
  return v2

def lean_uint16_shift_left (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := ishl v0 v1
  return v2

def lean_uint16_shift_right (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := ushr v0 v1
  return v2

def lean_uint16_complement (v0 : BitVec 16) : Option (BitVec 16) := do
  let v1 := bnot v0
  return v1

def lean_uint16_neg (v0 : BitVec 16) : Option (BitVec 16) := do
  let v1 := ineg v0
  return v1

def lean_uint16_log2 (v0 : BitVec 16) : Option (BitVec 16) := do
  let v1 := iconst 16 0x1
  let v2 := bor v0 v1
  let v3 := clz v2
  let v4 := iconst 16 0xf
  let v5 := isub v4 v3
  return v5

def lean_uint16_dec_eq (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 8) := do
  let v2 := icmp_eq v0 v1
  return v2

def lean_uint16_dec_lt (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 8) := do
  let v2 := icmp_ult v0 v1
  return v2

def lean_uint16_dec_le (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 8) := do
  let v2 := icmp_ule v0 v1
  return v2

def lean_uint16_of_nat (lean_uint16_of_big_nat : BitVec 64 → BitVec 16) (v0 : BitVec 64) : Option (BitVec 16) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 16 v5
    let v3 := v6
    return v3
  else
    let v7 := lean_uint16_of_big_nat v0
    let v3 := v7
    return v3

def ofBoxed.lean_uint16_of_nat (lean_uint16_of_big_nat : BitVec 64 → BitVec 16) (v0 : BitVec 64) : Option (BitVec 16) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v8 := ireduce 16 v0
    let v7 := v8
    return v7
  else
    let v9 := lean_uint16_of_big_nat v4
    let v7 := v9
    return v7

def lean_uint16_to_nat (v0 : BitVec 16) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  let v2 := iconst 64 0x1
  let v3 := ishl v1 v2
  let v4 := iconst 64 0x1
  let v5 := bor v3 v4
  return v5

def lean_uint16_to_uint8 (v0 : BitVec 16) : Option (BitVec 8) := do
  let v1 := ireduce 8 v0
  return v1

def lean_uint16_to_uint32 (v0 : BitVec 16) : Option (BitVec 32) := do
  let v1 := uextend 32 v0
  return v1

def lean_uint16_to_uint64 (v0 : BitVec 16) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  return v1

def lean_uint16_to_usize (v0 : BitVec 16) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  return v1

def lean_bool_to_uint16 (v0 : BitVec 8) : Option (BitVec 16) := do
  let v1 := uextend 16 v0
  return v1

def lean_uint32_add (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := iadd v0 v1
  return v2

def lean_uint32_sub (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := isub v0 v1
  return v2

def lean_uint32_mul (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := imul v0 v1
  return v2

def lean_uint32_div (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v3 := iconst 32 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v1
    return v2
  else
    let v5 ← udiv v0 v1
    let v2 := v5
    return v2

def byLiteral.lean_uint32_div (v0 : BitVec 32) (literal : BitVec 32) : Option (BitVec 32) := do
  let v2 := literal
  let v3 := iconst 32 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 32 0x1
  let v6 := select v4 v5 v2
  let v7 ← udiv v0 v6
  let v8 := iconst 32 0x0
  let v9 := select v4 v8 v7
  return v9

def lean_uint32_mod (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v3 := iconst 32 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v0
    return v2
  else
    let v5 ← urem v0 v1
    let v2 := v5
    return v2

def byLiteral.lean_uint32_mod (v0 : BitVec 32) (literal : BitVec 32) : Option (BitVec 32) := do
  let v2 := literal
  let v3 := iconst 32 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 32 0x1
  let v6 := select v4 v5 v2
  let v7 ← urem v0 v6
  let v8 := select v4 v0 v7
  return v8

def lean_uint32_land (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := band v0 v1
  return v2

def lean_uint32_lor (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := bor v0 v1
  return v2

def lean_uint32_xor (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := bxor v0 v1
  return v2

def lean_uint32_shift_left (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := ishl v0 v1
  return v2

def lean_uint32_shift_right (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := ushr v0 v1
  return v2

def lean_uint32_complement (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := bnot v0
  return v1

def lean_uint32_neg (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := ineg v0
  return v1

def lean_uint32_log2 (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := iconst 32 0x1
  let v2 := bor v0 v1
  let v3 := clz v2
  let v4 := iconst 32 0x1f
  let v5 := isub v4 v3
  return v5

def lean_uint32_dec_eq (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 8) := do
  let v2 := icmp_eq v0 v1
  return v2

def lean_uint32_dec_lt (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 8) := do
  let v2 := icmp_ult v0 v1
  return v2

def lean_uint32_dec_le (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 8) := do
  let v2 := icmp_ule v0 v1
  return v2

def lean_uint32_of_nat (lean_uint32_of_big_nat : BitVec 64 → BitVec 32) (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 32 v5
    let v3 := v6
    return v3
  else
    let v7 := lean_uint32_of_big_nat v0
    let v3 := v7
    return v3

def ofBoxed.lean_uint32_of_nat (lean_uint32_of_big_nat : BitVec 64 → BitVec 32) (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v8 := ireduce 32 v0
    let v7 := v8
    return v7
  else
    let v9 := lean_uint32_of_big_nat v4
    let v7 := v9
    return v7

def lean_uint32_to_nat (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  let v2 := iconst 64 0x1
  let v3 := ishl v1 v2
  let v4 := iconst 64 0x1
  let v5 := bor v3 v4
  return v5

def lean_uint32_to_uint8 (v0 : BitVec 32) : Option (BitVec 8) := do
  let v1 := ireduce 8 v0
  return v1

def lean_uint32_to_uint16 (v0 : BitVec 32) : Option (BitVec 16) := do
  let v1 := ireduce 16 v0
  return v1

def lean_uint32_to_uint64 (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  return v1

def lean_uint32_to_usize (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  return v1

def lean_bool_to_uint32 (v0 : BitVec 8) : Option (BitVec 32) := do
  let v1 := uextend 32 v0
  return v1

def lean_uint64_add (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iadd v0 v1
  return v2

def lean_uint64_sub (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := isub v0 v1
  return v2

def lean_uint64_mul (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := imul v0 v1
  return v2

def lean_uint64_div (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v1
    return v2
  else
    let v5 ← udiv v0 v1
    let v2 := v5
    return v2

def byLiteral.lean_uint64_div (v0 : BitVec 64) (literal : BitVec 64) : Option (BitVec 64) := do
  let v2 := literal
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 64 0x1
  let v6 := select v4 v5 v2
  let v7 ← udiv v0 v6
  let v8 := iconst 64 0x0
  let v9 := select v4 v8 v7
  return v9

def lean_uint64_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v0
    return v2
  else
    let v5 ← urem v0 v1
    let v2 := v5
    return v2

def byLiteral.lean_uint64_mod (v0 : BitVec 64) (literal : BitVec 64) : Option (BitVec 64) := do
  let v2 := literal
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 64 0x1
  let v6 := select v4 v5 v2
  let v7 ← urem v0 v6
  let v8 := select v4 v0 v7
  return v8

def lean_uint64_land (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  return v2

def lean_uint64_lor (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := bor v0 v1
  return v2

def lean_uint64_xor (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := bxor v0 v1
  return v2

def lean_uint64_shift_left (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := ishl v0 v1
  return v2

def lean_uint64_shift_right (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := ushr v0 v1
  return v2

def lean_uint64_complement (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := bnot v0
  return v1

def lean_uint64_neg (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := ineg v0
  return v1

def lean_uint64_log2 (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := bor v0 v1
  let v3 := clz v2
  let v4 := iconst 64 0x3f
  let v5 := isub v4 v3
  return v5

def lean_uint64_dec_eq (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_eq v0 v1
  return v2

def lean_uint64_dec_lt (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_ult v0 v1
  return v2

def lean_uint64_dec_le (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_ule v0 v1
  return v2

def lean_uint64_of_nat (lean_uint64_of_big_nat : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v3 := v5
    return v3
  else
    let v6 := lean_uint64_of_big_nat v0
    let v3 := v6
    return v3

def ofBoxed.lean_uint64_of_nat (lean_uint64_of_big_nat : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v7 := v0
    return v7
  else
    let v8 := lean_uint64_of_big_nat v4
    let v7 := v8
    return v7

def lean_uint64_to_nat (lean_big_usize_to_nat : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x0
  let v2 := icmp_sge v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ishl v0 v4
    let v6 := iconst 64 0x1
    let v7 := bor v5 v6
    let v3 := v7
    return v3
  else
    let v8 := lean_big_usize_to_nat v0
    let v3 := v8
    return v3

def ofMasked.lean_uint64_to_nat (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x7fffffffffffffff
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := ishl v2 v3
  let v5 := iconst 64 0x1
  let v6 := bor v4 v5
  return v6

def lean_uint64_to_uint8 (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := ireduce 8 v0
  return v1

def lean_uint64_to_uint16 (v0 : BitVec 64) : Option (BitVec 16) := do
  let v1 := ireduce 16 v0
  return v1

def lean_uint64_to_uint32 (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := ireduce 32 v0
  return v1

def lean_uint64_to_usize (v0 : BitVec 64) : Option (BitVec 64) := do
  return v0

def lean_bool_to_uint64 (v0 : BitVec 8) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  return v1

def lean_usize_add (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iadd v0 v1
  return v2

def lean_usize_sub (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := isub v0 v1
  return v2

def lean_usize_mul (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := imul v0 v1
  return v2

def lean_usize_div (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v1
    return v2
  else
    let v5 ← udiv v0 v1
    let v2 := v5
    return v2

def byLiteral.lean_usize_div (v0 : BitVec 64) (literal : BitVec 64) : Option (BitVec 64) := do
  let v2 := literal
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 64 0x1
  let v6 := select v4 v5 v2
  let v7 ← udiv v0 v6
  let v8 := iconst 64 0x0
  let v9 := select v4 v8 v7
  return v9

def lean_usize_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v0
    return v2
  else
    let v5 ← urem v0 v1
    let v2 := v5
    return v2

def byLiteral.lean_usize_mod (v0 : BitVec 64) (literal : BitVec 64) : Option (BitVec 64) := do
  let v2 := literal
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 64 0x1
  let v6 := select v4 v5 v2
  let v7 ← urem v0 v6
  let v8 := select v4 v0 v7
  return v8

def lean_usize_land (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  return v2

def lean_usize_lor (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := bor v0 v1
  return v2

def lean_usize_xor (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := bxor v0 v1
  return v2

def lean_usize_shift_left (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := ishl v0 v1
  return v2

def lean_usize_shift_right (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := ushr v0 v1
  return v2

def lean_usize_complement (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := bnot v0
  return v1

def lean_usize_neg (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := ineg v0
  return v1

def lean_usize_log2 (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := bor v0 v1
  let v3 := clz v2
  let v4 := iconst 64 0x3f
  let v5 := isub v4 v3
  return v5

def lean_usize_dec_eq (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_eq v0 v1
  return v2

def lean_usize_dec_lt (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_ult v0 v1
  return v2

def lean_usize_dec_le (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_ule v0 v1
  return v2

def lean_usize_of_nat (lean_usize_of_big_nat : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v3 := v5
    return v3
  else
    let v6 := lean_usize_of_big_nat v0
    let v3 := v6
    return v3

def ofBoxed.lean_usize_of_nat (lean_usize_of_big_nat : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v7 := v0
    return v7
  else
    let v8 := lean_usize_of_big_nat v4
    let v7 := v8
    return v7

def lean_usize_to_nat (lean_big_usize_to_nat : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x0
  let v2 := icmp_sge v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ishl v0 v4
    let v6 := iconst 64 0x1
    let v7 := bor v5 v6
    let v3 := v7
    return v3
  else
    let v8 := lean_big_usize_to_nat v0
    let v3 := v8
    return v3

def ofMasked.lean_usize_to_nat (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x7fffffffffffffff
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := ishl v2 v3
  let v5 := iconst 64 0x1
  let v6 := bor v4 v5
  return v6

def lean_usize_to_uint8 (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := ireduce 8 v0
  return v1

def lean_usize_to_uint16 (v0 : BitVec 64) : Option (BitVec 16) := do
  let v1 := ireduce 16 v0
  return v1

def lean_usize_to_uint32 (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := ireduce 32 v0
  return v1

def lean_usize_to_uint64 (v0 : BitVec 64) : Option (BitVec 64) := do
  return v0

def lean_bool_to_usize (v0 : BitVec 8) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  return v1

def lean_int8_add (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := iadd v0 v1
  return v2

def lean_int8_sub (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := isub v0 v1
  return v2

def lean_int8_mul (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := imul v0 v1
  return v2

def lean_int8_div (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v3 := iconst 8 0x1
  let v4 := iadd v1 v3
  let v5 := iconst 8 0x1
  let v6 := icmp_ule v4 v5
  if v6 != 0 then
    let v8 := imul v0 v1
    let v2 := v8
    return v2
  else
    let v7 ← sdiv v0 v1
    let v2 := v7
    return v2

def byLiteral.lean_int8_div (v0 : BitVec 8) (literal : BitVec 8) : Option (BitVec 8) := do
  let v2 := literal
  let v3 := iconst 8 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 8 0xff
  let v6 := icmp_eq v2 v5
  let v7 := bor v4 v6
  let v8 := iconst 8 0x1
  let v9 := select v7 v8 v2
  let v10 ← sdiv v0 v9
  let v11 := ineg v0
  let v12 := select v6 v11 v10
  let v13 := iconst 8 0x0
  let v14 := select v4 v13 v12
  return v14

def lean_int8_mod (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v3 := iconst 8 0x1
  let v4 := iadd v1 v3
  let v5 := iconst 8 0x1
  let v6 := icmp_ule v4 v5
  if v6 != 0 then
    let v8 := bnot v1
    let v9 := band v0 v8
    let v2 := v9
    return v2
  else
    let v7 ← srem v0 v1
    let v2 := v7
    return v2

def byLiteral.lean_int8_mod (v0 : BitVec 8) (literal : BitVec 8) : Option (BitVec 8) := do
  let v2 := literal
  let v3 := iconst 8 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 8 0xff
  let v6 := icmp_eq v2 v5
  let v7 := bor v4 v6
  let v8 := iconst 8 0x1
  let v9 := select v7 v8 v2
  let v10 ← srem v0 v9
  let v11 := select v4 v0 v10
  return v11

def lean_int8_land (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := band v0 v1
  return v2

def lean_int8_lor (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := bor v0 v1
  return v2

def lean_int8_xor (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := bxor v0 v1
  return v2

def lean_int8_shift_left (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := ishl v0 v1
  return v2

def lean_int8_shift_right (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := sshr v0 v1
  return v2

def lean_int8_complement (v0 : BitVec 8) : Option (BitVec 8) := do
  let v1 := bnot v0
  return v1

def lean_int8_neg (v0 : BitVec 8) : Option (BitVec 8) := do
  let v1 := ineg v0
  return v1

def lean_int8_abs (v0 : BitVec 8) : Option (BitVec 8) := do
  let v1 := iconst 8 0x0
  let v2 := icmp_slt v0 v1
  let v3 := ineg v0
  let v4 := select v2 v3 v0
  return v4

def lean_int8_dec_eq (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := icmp_eq v0 v1
  return v2

def lean_int8_dec_lt (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := icmp_slt v0 v1
  return v2

def lean_int8_dec_le (v0 : BitVec 8) (v1 : BitVec 8) : Option (BitVec 8) := do
  let v2 := icmp_sle v0 v1
  return v2

def lean_int8_of_nat (lean_int8_of_big_int : BitVec 64 → BitVec 8) (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 8 v5
    let v3 := v6
    return v3
  else
    let v7 := lean_int8_of_big_int v0
    let v3 := v7
    return v3

def ofBoxed.lean_int8_of_nat (lean_int8_of_big_int : BitVec 64 → BitVec 8) (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v8 := ireduce 8 v0
    let v7 := v8
    return v7
  else
    let v9 := lean_int8_of_big_int v4
    let v7 := v9
    return v7

def lean_int8_of_int (lean_int8_of_big_int : BitVec 64 → BitVec 8) (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 32 v5
    let v7 := sextend 64 v6
    let v8 := ireduce 8 v7
    let v3 := v8
    return v3
  else
    let v9 := lean_int8_of_big_int v0
    let v3 := v9
    return v3

def ofBoxed.lean_int8_of_int (lean_int8_of_big_int : BitVec 64 → BitVec 8) (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v8 := ireduce 32 v0
    let v9 := sextend 64 v8
    let v10 := ireduce 8 v9
    let v7 := v10
    return v7
  else
    let v11 := lean_int8_of_big_int v4
    let v7 := v11
    return v7

def lean_int8_to_int (v0 : BitVec 8) : Option (BitVec 64) := do
  let v1 := sextend 32 v0
  let v2 := uextend 64 v1
  let v3 := iconst 64 0x1
  let v4 := ishl v2 v3
  let v5 := iconst 64 0x1
  let v6 := bor v4 v5
  return v6

def lean_int8_to_int16 (v0 : BitVec 8) : Option (BitVec 16) := do
  let v1 := sextend 16 v0
  return v1

def lean_int8_to_int32 (v0 : BitVec 8) : Option (BitVec 32) := do
  let v1 := sextend 32 v0
  return v1

def lean_int8_to_int64 (v0 : BitVec 8) : Option (BitVec 64) := do
  let v1 := sextend 64 v0
  return v1

def lean_int8_to_isize (v0 : BitVec 8) : Option (BitVec 64) := do
  let v1 := sextend 64 v0
  return v1

def lean_bool_to_int8 (v0 : BitVec 8) : Option (BitVec 8) := do
  return v0

def lean_int16_add (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := iadd v0 v1
  return v2

def lean_int16_sub (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := isub v0 v1
  return v2

def lean_int16_mul (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := imul v0 v1
  return v2

def lean_int16_div (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v3 := iconst 16 0x1
  let v4 := iadd v1 v3
  let v5 := iconst 16 0x1
  let v6 := icmp_ule v4 v5
  if v6 != 0 then
    let v8 := imul v0 v1
    let v2 := v8
    return v2
  else
    let v7 ← sdiv v0 v1
    let v2 := v7
    return v2

def byLiteral.lean_int16_div (v0 : BitVec 16) (literal : BitVec 16) : Option (BitVec 16) := do
  let v2 := literal
  let v3 := iconst 16 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 16 0xffff
  let v6 := icmp_eq v2 v5
  let v7 := bor v4 v6
  let v8 := iconst 16 0x1
  let v9 := select v7 v8 v2
  let v10 ← sdiv v0 v9
  let v11 := ineg v0
  let v12 := select v6 v11 v10
  let v13 := iconst 16 0x0
  let v14 := select v4 v13 v12
  return v14

def lean_int16_mod (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v3 := iconst 16 0x1
  let v4 := iadd v1 v3
  let v5 := iconst 16 0x1
  let v6 := icmp_ule v4 v5
  if v6 != 0 then
    let v8 := bnot v1
    let v9 := band v0 v8
    let v2 := v9
    return v2
  else
    let v7 ← srem v0 v1
    let v2 := v7
    return v2

def byLiteral.lean_int16_mod (v0 : BitVec 16) (literal : BitVec 16) : Option (BitVec 16) := do
  let v2 := literal
  let v3 := iconst 16 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 16 0xffff
  let v6 := icmp_eq v2 v5
  let v7 := bor v4 v6
  let v8 := iconst 16 0x1
  let v9 := select v7 v8 v2
  let v10 ← srem v0 v9
  let v11 := select v4 v0 v10
  return v11

def lean_int16_land (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := band v0 v1
  return v2

def lean_int16_lor (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := bor v0 v1
  return v2

def lean_int16_xor (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := bxor v0 v1
  return v2

def lean_int16_shift_left (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := ishl v0 v1
  return v2

def lean_int16_shift_right (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 16) := do
  let v2 := sshr v0 v1
  return v2

def lean_int16_complement (v0 : BitVec 16) : Option (BitVec 16) := do
  let v1 := bnot v0
  return v1

def lean_int16_neg (v0 : BitVec 16) : Option (BitVec 16) := do
  let v1 := ineg v0
  return v1

def lean_int16_abs (v0 : BitVec 16) : Option (BitVec 16) := do
  let v1 := iconst 16 0x0
  let v2 := icmp_slt v0 v1
  let v3 := ineg v0
  let v4 := select v2 v3 v0
  return v4

def lean_int16_dec_eq (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 8) := do
  let v2 := icmp_eq v0 v1
  return v2

def lean_int16_dec_lt (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 8) := do
  let v2 := icmp_slt v0 v1
  return v2

def lean_int16_dec_le (v0 : BitVec 16) (v1 : BitVec 16) : Option (BitVec 8) := do
  let v2 := icmp_sle v0 v1
  return v2

def lean_int16_of_nat (lean_int16_of_big_int : BitVec 64 → BitVec 16) (v0 : BitVec 64) : Option (BitVec 16) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 16 v5
    let v3 := v6
    return v3
  else
    let v7 := lean_int16_of_big_int v0
    let v3 := v7
    return v3

def ofBoxed.lean_int16_of_nat (lean_int16_of_big_int : BitVec 64 → BitVec 16) (v0 : BitVec 64) : Option (BitVec 16) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v8 := ireduce 16 v0
    let v7 := v8
    return v7
  else
    let v9 := lean_int16_of_big_int v4
    let v7 := v9
    return v7

def lean_int16_of_int (lean_int16_of_big_int : BitVec 64 → BitVec 16) (v0 : BitVec 64) : Option (BitVec 16) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 32 v5
    let v7 := sextend 64 v6
    let v8 := ireduce 16 v7
    let v3 := v8
    return v3
  else
    let v9 := lean_int16_of_big_int v0
    let v3 := v9
    return v3

def ofBoxed.lean_int16_of_int (lean_int16_of_big_int : BitVec 64 → BitVec 16) (v0 : BitVec 64) : Option (BitVec 16) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v8 := ireduce 32 v0
    let v9 := sextend 64 v8
    let v10 := ireduce 16 v9
    let v7 := v10
    return v7
  else
    let v11 := lean_int16_of_big_int v4
    let v7 := v11
    return v7

def lean_int16_to_int (v0 : BitVec 16) : Option (BitVec 64) := do
  let v1 := sextend 32 v0
  let v2 := uextend 64 v1
  let v3 := iconst 64 0x1
  let v4 := ishl v2 v3
  let v5 := iconst 64 0x1
  let v6 := bor v4 v5
  return v6

def lean_int16_to_int8 (v0 : BitVec 16) : Option (BitVec 8) := do
  let v1 := ireduce 8 v0
  return v1

def lean_int16_to_int32 (v0 : BitVec 16) : Option (BitVec 32) := do
  let v1 := sextend 32 v0
  return v1

def lean_int16_to_int64 (v0 : BitVec 16) : Option (BitVec 64) := do
  let v1 := sextend 64 v0
  return v1

def lean_int16_to_isize (v0 : BitVec 16) : Option (BitVec 64) := do
  let v1 := sextend 64 v0
  return v1

def lean_bool_to_int16 (v0 : BitVec 8) : Option (BitVec 16) := do
  let v1 := uextend 16 v0
  return v1

def lean_int32_add (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := iadd v0 v1
  return v2

def lean_int32_sub (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := isub v0 v1
  return v2

def lean_int32_mul (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := imul v0 v1
  return v2

def lean_int32_div (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v3 := iconst 32 0x1
  let v4 := iadd v1 v3
  let v5 := iconst 32 0x1
  let v6 := icmp_ule v4 v5
  if v6 != 0 then
    let v8 := imul v0 v1
    let v2 := v8
    return v2
  else
    let v7 ← sdiv v0 v1
    let v2 := v7
    return v2

def byLiteral.lean_int32_div (v0 : BitVec 32) (literal : BitVec 32) : Option (BitVec 32) := do
  let v2 := literal
  let v3 := iconst 32 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 32 0xffffffff
  let v6 := icmp_eq v2 v5
  let v7 := bor v4 v6
  let v8 := iconst 32 0x1
  let v9 := select v7 v8 v2
  let v10 ← sdiv v0 v9
  let v11 := ineg v0
  let v12 := select v6 v11 v10
  let v13 := iconst 32 0x0
  let v14 := select v4 v13 v12
  return v14

def lean_int32_mod (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v3 := iconst 32 0x1
  let v4 := iadd v1 v3
  let v5 := iconst 32 0x1
  let v6 := icmp_ule v4 v5
  if v6 != 0 then
    let v8 := bnot v1
    let v9 := band v0 v8
    let v2 := v9
    return v2
  else
    let v7 ← srem v0 v1
    let v2 := v7
    return v2

def byLiteral.lean_int32_mod (v0 : BitVec 32) (literal : BitVec 32) : Option (BitVec 32) := do
  let v2 := literal
  let v3 := iconst 32 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 32 0xffffffff
  let v6 := icmp_eq v2 v5
  let v7 := bor v4 v6
  let v8 := iconst 32 0x1
  let v9 := select v7 v8 v2
  let v10 ← srem v0 v9
  let v11 := select v4 v0 v10
  return v11

def lean_int32_land (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := band v0 v1
  return v2

def lean_int32_lor (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := bor v0 v1
  return v2

def lean_int32_xor (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := bxor v0 v1
  return v2

def lean_int32_shift_left (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := ishl v0 v1
  return v2

def lean_int32_shift_right (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := sshr v0 v1
  return v2

def lean_int32_complement (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := bnot v0
  return v1

def lean_int32_neg (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := ineg v0
  return v1

def lean_int32_abs (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := iconst 32 0x0
  let v2 := icmp_slt v0 v1
  let v3 := ineg v0
  let v4 := select v2 v3 v0
  return v4

def lean_int32_dec_eq (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 8) := do
  let v2 := icmp_eq v0 v1
  return v2

def lean_int32_dec_lt (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 8) := do
  let v2 := icmp_slt v0 v1
  return v2

def lean_int32_dec_le (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 8) := do
  let v2 := icmp_sle v0 v1
  return v2

def lean_int32_of_nat (lean_int32_of_big_int : BitVec 64 → BitVec 32) (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 32 v5
    let v3 := v6
    return v3
  else
    let v7 := lean_int32_of_big_int v0
    let v3 := v7
    return v3

def ofBoxed.lean_int32_of_nat (lean_int32_of_big_int : BitVec 64 → BitVec 32) (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v8 := ireduce 32 v0
    let v7 := v8
    return v7
  else
    let v9 := lean_int32_of_big_int v4
    let v7 := v9
    return v7

def lean_int32_of_int (lean_int32_of_big_int : BitVec 64 → BitVec 32) (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 32 v5
    let v7 := sextend 64 v6
    let v8 := ireduce 32 v7
    let v3 := v8
    return v3
  else
    let v9 := lean_int32_of_big_int v0
    let v3 := v9
    return v3

def ofBoxed.lean_int32_of_int (lean_int32_of_big_int : BitVec 64 → BitVec 32) (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v8 := ireduce 32 v0
    let v9 := sextend 64 v8
    let v10 := ireduce 32 v9
    let v7 := v10
    return v7
  else
    let v11 := lean_int32_of_big_int v4
    let v7 := v11
    return v7

def lean_int32_to_int (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  let v2 := iconst 64 0x1
  let v3 := ishl v1 v2
  let v4 := iconst 64 0x1
  let v5 := bor v3 v4
  return v5

def lean_int32_to_int8 (v0 : BitVec 32) : Option (BitVec 8) := do
  let v1 := ireduce 8 v0
  return v1

def lean_int32_to_int16 (v0 : BitVec 32) : Option (BitVec 16) := do
  let v1 := ireduce 16 v0
  return v1

def lean_int32_to_int64 (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := sextend 64 v0
  return v1

def lean_int32_to_isize (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := sextend 64 v0
  return v1

def lean_bool_to_int32 (v0 : BitVec 8) : Option (BitVec 32) := do
  let v1 := uextend 32 v0
  return v1

def lean_int64_add (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iadd v0 v1
  return v2

def lean_int64_sub (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := isub v0 v1
  return v2

def lean_int64_mul (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := imul v0 v1
  return v2

def lean_int64_div (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := iadd v1 v3
  let v5 := iconst 64 0x1
  let v6 := icmp_ule v4 v5
  if v6 != 0 then
    let v8 := imul v0 v1
    let v2 := v8
    return v2
  else
    let v7 ← sdiv v0 v1
    let v2 := v7
    return v2

def byLiteral.lean_int64_div (v0 : BitVec 64) (literal : BitVec 64) : Option (BitVec 64) := do
  let v2 := literal
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 64 0xffffffffffffffff
  let v6 := icmp_eq v2 v5
  let v7 := bor v4 v6
  let v8 := iconst 64 0x1
  let v9 := select v7 v8 v2
  let v10 ← sdiv v0 v9
  let v11 := ineg v0
  let v12 := select v6 v11 v10
  let v13 := iconst 64 0x0
  let v14 := select v4 v13 v12
  return v14

def lean_int64_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := iadd v1 v3
  let v5 := iconst 64 0x1
  let v6 := icmp_ule v4 v5
  if v6 != 0 then
    let v8 := bnot v1
    let v9 := band v0 v8
    let v2 := v9
    return v2
  else
    let v7 ← srem v0 v1
    let v2 := v7
    return v2

def byLiteral.lean_int64_mod (v0 : BitVec 64) (literal : BitVec 64) : Option (BitVec 64) := do
  let v2 := literal
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 64 0xffffffffffffffff
  let v6 := icmp_eq v2 v5
  let v7 := bor v4 v6
  let v8 := iconst 64 0x1
  let v9 := select v7 v8 v2
  let v10 ← srem v0 v9
  let v11 := select v4 v0 v10
  return v11

def lean_int64_land (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  return v2

def lean_int64_lor (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := bor v0 v1
  return v2

def lean_int64_xor (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := bxor v0 v1
  return v2

def lean_int64_shift_left (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := ishl v0 v1
  return v2

def lean_int64_shift_right (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := sshr v0 v1
  return v2

def lean_int64_complement (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := bnot v0
  return v1

def lean_int64_neg (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := ineg v0
  return v1

def lean_int64_abs (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x0
  let v2 := icmp_slt v0 v1
  let v3 := ineg v0
  let v4 := select v2 v3 v0
  return v4

def lean_int64_dec_eq (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_eq v0 v1
  return v2

def lean_int64_dec_lt (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_slt v0 v1
  return v2

def lean_int64_dec_le (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_sle v0 v1
  return v2

def lean_int64_of_nat (lean_int64_of_big_int : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v3 := v5
    return v3
  else
    let v6 := lean_int64_of_big_int v0
    let v3 := v6
    return v3

def ofBoxed.lean_int64_of_nat (lean_int64_of_big_int : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v7 := v0
    return v7
  else
    let v8 := lean_int64_of_big_int v4
    let v7 := v8
    return v7

def lean_int64_of_int (lean_int64_of_big_int : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 32 v5
    let v7 := sextend 64 v6
    let v3 := v7
    return v3
  else
    let v8 := lean_int64_of_big_int v0
    let v3 := v8
    return v3

def ofBoxed.lean_int64_of_int (lean_int64_of_big_int : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v8 := ireduce 32 v0
    let v9 := sextend 64 v8
    let v7 := v9
    return v7
  else
    let v10 := lean_int64_of_big_int v4
    let v7 := v10
    return v7

def lean_int64_to_int_sint (lean_big_int64_to_int : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0xffffffff80000000
  let v2 := icmp_sge v0 v1
  let v3 := iconst 64 0x7fffffff
  let v4 := icmp_sle v0 v3
  let v5 := band v2 v4
  if v5 != 0 then
    let v7 := ireduce 32 v0
    let v8 := uextend 64 v7
    let v9 := iconst 64 0x1
    let v10 := ishl v8 v9
    let v11 := iconst 64 0x1
    let v12 := bor v10 v11
    let v6 := v12
    return v6
  else
    let v13 := lean_big_int64_to_int v0
    let v6 := v13
    return v6

def lean_int64_to_int8 (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := ireduce 8 v0
  return v1

def lean_int64_to_int16 (v0 : BitVec 64) : Option (BitVec 16) := do
  let v1 := ireduce 16 v0
  return v1

def lean_int64_to_int32 (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := ireduce 32 v0
  return v1

def lean_int64_to_isize (v0 : BitVec 64) : Option (BitVec 64) := do
  return v0

def lean_bool_to_int64 (v0 : BitVec 8) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  return v1

def lean_isize_add (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iadd v0 v1
  return v2

def lean_isize_sub (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := isub v0 v1
  return v2

def lean_isize_mul (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := imul v0 v1
  return v2

def lean_isize_div (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := iadd v1 v3
  let v5 := iconst 64 0x1
  let v6 := icmp_ule v4 v5
  if v6 != 0 then
    let v8 := imul v0 v1
    let v2 := v8
    return v2
  else
    let v7 ← sdiv v0 v1
    let v2 := v7
    return v2

def byLiteral.lean_isize_div (v0 : BitVec 64) (literal : BitVec 64) : Option (BitVec 64) := do
  let v2 := literal
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 64 0xffffffffffffffff
  let v6 := icmp_eq v2 v5
  let v7 := bor v4 v6
  let v8 := iconst 64 0x1
  let v9 := select v7 v8 v2
  let v10 ← sdiv v0 v9
  let v11 := ineg v0
  let v12 := select v6 v11 v10
  let v13 := iconst 64 0x0
  let v14 := select v4 v13 v12
  return v14

def lean_isize_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := iadd v1 v3
  let v5 := iconst 64 0x1
  let v6 := icmp_ule v4 v5
  if v6 != 0 then
    let v8 := bnot v1
    let v9 := band v0 v8
    let v2 := v9
    return v2
  else
    let v7 ← srem v0 v1
    let v2 := v7
    return v2

def byLiteral.lean_isize_mod (v0 : BitVec 64) (literal : BitVec 64) : Option (BitVec 64) := do
  let v2 := literal
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v2 v3
  let v5 := iconst 64 0xffffffffffffffff
  let v6 := icmp_eq v2 v5
  let v7 := bor v4 v6
  let v8 := iconst 64 0x1
  let v9 := select v7 v8 v2
  let v10 ← srem v0 v9
  let v11 := select v4 v0 v10
  return v11

def lean_isize_land (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  return v2

def lean_isize_lor (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := bor v0 v1
  return v2

def lean_isize_xor (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := bxor v0 v1
  return v2

def lean_isize_shift_left (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := ishl v0 v1
  return v2

def lean_isize_shift_right (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := sshr v0 v1
  return v2

def lean_isize_complement (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := bnot v0
  return v1

def lean_isize_neg (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := ineg v0
  return v1

def lean_isize_abs (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x0
  let v2 := icmp_slt v0 v1
  let v3 := ineg v0
  let v4 := select v2 v3 v0
  return v4

def lean_isize_dec_eq (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_eq v0 v1
  return v2

def lean_isize_dec_lt (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_slt v0 v1
  return v2

def lean_isize_dec_le (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_sle v0 v1
  return v2

def lean_isize_of_nat (lean_isize_of_big_int : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v3 := v5
    return v3
  else
    let v6 := lean_isize_of_big_int v0
    let v3 := v6
    return v3

def ofBoxed.lean_isize_of_nat (lean_isize_of_big_int : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v7 := v0
    return v7
  else
    let v8 := lean_isize_of_big_int v4
    let v7 := v8
    return v7

def lean_isize_of_int (lean_isize_of_big_int : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 32 v5
    let v7 := sextend 64 v6
    let v3 := v7
    return v3
  else
    let v8 := lean_isize_of_big_int v0
    let v3 := v8
    return v3

def ofBoxed.lean_isize_of_int (lean_isize_of_big_int : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := ishl v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v8 := ireduce 32 v0
    let v9 := sextend 64 v8
    let v7 := v9
    return v7
  else
    let v10 := lean_isize_of_big_int v4
    let v7 := v10
    return v7

def lean_isize_to_int (lean_big_int64_to_int : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0xffffffff80000000
  let v2 := icmp_sge v0 v1
  let v3 := iconst 64 0x7fffffff
  let v4 := icmp_sle v0 v3
  let v5 := band v2 v4
  if v5 != 0 then
    let v7 := ireduce 32 v0
    let v8 := uextend 64 v7
    let v9 := iconst 64 0x1
    let v10 := ishl v8 v9
    let v11 := iconst 64 0x1
    let v12 := bor v10 v11
    let v6 := v12
    return v6
  else
    let v13 := lean_big_int64_to_int v0
    let v6 := v13
    return v6

def lean_isize_to_int8 (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := ireduce 8 v0
  return v1

def lean_isize_to_int16 (v0 : BitVec 64) : Option (BitVec 16) := do
  let v1 := ireduce 16 v0
  return v1

def lean_isize_to_int32 (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := ireduce 32 v0
  return v1

def lean_isize_to_int64 (v0 : BitVec 64) : Option (BitVec 64) := do
  return v0

def lean_bool_to_isize (v0 : BitVec 8) : Option (BitVec 64) := do
  let v1 := uextend 64 v0
  return v1

def lean_uint64_mix_hash (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0xc6a4a7935bd1e995
  let v3 := imul v1 v2
  let v4 := iconst 64 0x2f
  let v5 := ushr v3 v4
  let v6 := bxor v3 v5
  let v7 := bxor v6 v2
  let v8 := bxor v0 v7
  let v9 := imul v8 v2
  return v9

def lean_nat_sub (lean_nat_big_sub : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0xffffffffffffffff
    let v7 := iadd v1 v6
    let v8 := (usub_overflow v0 v7).1
    let v9 := (usub_overflow v0 v7).2
    let v10 := iconst 64 0x1
    let v11 := select v9 v10 v8
    let v5 := v11
    return v5
  else
    let v12 := lean_nat_big_sub v0 v1
    let v5 := v12
    return v5

def ofSmall.lean_nat_sub (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0xffffffffffffffff
  let v3 := iadd v1 v2
  let v4 := (usub_overflow v0 v3).1
  let v5 := (usub_overflow v0 v3).2
  let v6 := iconst 64 0x1
  let v7 := select v5 v6 v4
  return v7

def ofFirstSmall.lean_nat_sub (lean_nat_big_sub : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := iconst 64 0xffffffffffffffff
    let v6 := iadd v1 v5
    let v7 := (usub_overflow v0 v6).1
    let v8 := (usub_overflow v0 v6).2
    let v9 := iconst 64 0x1
    let v10 := select v8 v9 v7
    let v4 := v10
    return v4
  else
    let v11 := lean_nat_big_sub v0 v1
    let v4 := v11
    return v4

def ofLastSmall.lean_nat_sub (lean_nat_big_sub : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0xffffffffffffffff
    let v6 := iadd v1 v5
    let v7 := (usub_overflow v0 v6).1
    let v8 := (usub_overflow v0 v6).2
    let v9 := iconst 64 0x1
    let v10 := select v8 v9 v7
    let v4 := v10
    return v4
  else
    let v11 := lean_nat_big_sub v0 v1
    let v4 := v11
    return v4

def ofItself.lean_nat_sub (lean_nat_big_sub : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0xffffffffffffffff
    let v6 := iadd v0 v5
    let v7 := (usub_overflow v0 v6).1
    let v8 := (usub_overflow v0 v6).2
    let v9 := iconst 64 0x1
    let v10 := select v8 v9 v7
    let v4 := v10
    return v4
  else
    let v11 := lean_nat_big_sub v0 v0
    let v4 := v11
    return v4

def noBorrow.lean_nat_sub (lean_nat_big_sub : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := icmp_uge v0 v1
    let v7 := isub v0 v1
    let v8 := iconst 64 0x1
    let v9 := iadd v7 v8
    let v10 := iconst 64 0x1
    let v11 := select v6 v9 v10
    let v5 := v11
    return v5
  else
    let v12 := lean_nat_big_sub v0 v1
    let v5 := v12
    return v5

def noBorrow.ofSmall.lean_nat_sub (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := icmp_uge v0 v1
  let v3 := isub v0 v1
  let v4 := iconst 64 0x1
  let v5 := iadd v3 v4
  let v6 := iconst 64 0x1
  let v7 := select v2 v5 v6
  return v7

def noBorrow.ofFirstSmall.lean_nat_sub (lean_nat_big_sub : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := icmp_uge v0 v1
    let v6 := isub v0 v1
    let v7 := iconst 64 0x1
    let v8 := iadd v6 v7
    let v9 := iconst 64 0x1
    let v10 := select v5 v8 v9
    let v4 := v10
    return v4
  else
    let v11 := lean_nat_big_sub v0 v1
    let v4 := v11
    return v4

def noBorrow.ofLastSmall.lean_nat_sub (lean_nat_big_sub : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := icmp_uge v0 v1
    let v6 := isub v0 v1
    let v7 := iconst 64 0x1
    let v8 := iadd v6 v7
    let v9 := iconst 64 0x1
    let v10 := select v5 v8 v9
    let v4 := v10
    return v4
  else
    let v11 := lean_nat_big_sub v0 v1
    let v4 := v11
    return v4

def noBorrow.ofItself.lean_nat_sub (lean_nat_big_sub : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := icmp_uge v0 v0
    let v6 := isub v0 v0
    let v7 := iconst 64 0x1
    let v8 := iadd v6 v7
    let v9 := iconst 64 0x1
    let v10 := select v5 v8 v9
    let v4 := v10
    return v4
  else
    let v11 := lean_nat_big_sub v0 v0
    let v4 := v11
    return v4

/-! ## The proofs -/

theorem bit_ne (b : Bool) : (bit b != 0) = b := by cases b <;> rfl
theorem bit_or (a b : Bool) : bor (bit a) (bit b) = bit (a || b) := by cases a <;> cases b <;> rfl
theorem bit_and (a b : Bool) : band (bit a) (bit b) = bit (a && b) := by cases a <;> cases b <;> rfl
theorem select_bit (c : Bool) (a b : BitVec w) : select (bit c) a b = if c then a else b := by simp only [select, bit_ne]

/-! ### Division -/

theorem one_ne_zero (h : 0 < w) : (1#w : BitVec w) ≠ 0#w := by
  intro e
  have := congrArg BitVec.toNat e
  simp [BitVec.toNat_ofNat, Nat.one_mod_two_pow h] at this

theorem neg_one_ne_zero (h : 0 < w) : (-1#w : BitVec w) ≠ 0#w := by rw [ne_eq, BitVec.neg_one_eq_zero_iff]; omega

theorem one_ne_neg_one (h : 1 < w) : (1#w : BitVec w) ≠ -1#w := by
  intro e
  have := congrArg BitVec.toNat e
  have h2 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) (by omega) h
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.one_mod_two_pow (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem sdiv_minus_one (a : BitVec w) (h : 0 < w) : a.sdiv (-1#w) = -a := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.neg_one_eq_allOnes, BitVec.toInt_sdiv, BitVec.toInt_allOnes, BitVec.toInt_neg]
  simp [h]

theorem srem_minus_one (a : BitVec w) (h : 0 < w) : a.srem (-1#w) = 0#w := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.neg_one_eq_allOnes, BitVec.toInt_srem, BitVec.toInt_allOnes]
  simp [h]

/-- By 0 it is 0; by -1 the number's negation, which the machine doesn't divide for; else the machine's quotient. -/
theorem sdiv_right (h : 1 < w) (a b : BitVec w) :
    (sdiv a (if b == 0#w || b == -1#w then 1#w else b)).map (fun q => if b == 0#w then 0#w else if b == -1#w then -a else q) =
      some (a.sdiv b) := by
  unfold sdiv
  by_cases h0 : b = 0#w
  · subst h0; simp [one_ne_zero (by omega : 0 < w), one_ne_neg_one h, BitVec.sdiv_zero]
  · by_cases h1 : b = -1#w
    · subst h1; simp [one_ne_zero (by omega : 0 < w), one_ne_neg_one h, h0, sdiv_minus_one a (by omega)]
    · simp [h0, h1]

theorem srem_right (h : 0 < w) (a b : BitVec w) :
    (srem a (if b == 0#w || b == -1#w then 1#w else b)).map (fun r => if b == 0#w then a else r) = some (a.srem b) := by
  unfold srem
  by_cases h0 : b = 0#w
  · subst h0; simp [one_ne_zero h]
  · by_cases h1 : b = -1#w
    · subst h1; simp [one_ne_zero h, h0, srem_minus_one a h]
    · simp [h0, h1]

theorem udiv_right (h : 0 < w) (a b : BitVec w) :
    (udiv a (if b == 0#w then 1#w else b)).map (fun q => if b == 0#w then 0#w else q) = some (a.udiv b) := by
  unfold udiv
  by_cases h0 : b = 0#w
  · subst h0; simp [one_ne_zero h]
  · simp [h0]

theorem urem_right (h : 0 < w) (a b : BitVec w) :
    (urem a (if b == 0#w then 1#w else b)).map (fun r => if b == 0#w then a else r) = some (a.umod b) := by
  unfold urem
  by_cases h0 : b = 0#w
  · subst h0; simp [one_ne_zero h]
  · simp [h0]

/-! ### Shifts

Lean takes the count modulo the width, and for a signed number the remainder that isn't below 0. -/

theorem toInt_mod (x : BitVec w) : x.toInt % 2 ^ w = x.toNat := by
  have : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
  rw [BitVec.toInt_eq_toNat_bmod, this, Int.bmod_emod, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr x.isLt)]

/-- The width of a word is a power of two, and so far below the largest number that the sign says nothing. -/
theorem toNat_smod_width {k : Nat} (hw : w = 2 ^ k) (h : w < 2 ^ (w - 1)) (b : BitVec w) :
    (b.smod (BitVec.ofNat w w)).toNat = b.toNat % w := by
  have hp : 0 < w := by rw [hw]; exact Nat.two_pow_pos k
  have h2 : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
  have hn : (BitVec.ofNat w w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hi : (BitVec.ofNat w w).toInt = w := by
    have h3 : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), hn]
  have hd : (w : Int) ∣ ((2 ^ w : Nat) : Int) := by
    rw [Int.natCast_dvd_natCast]
    conv => lhs; rw [hw]
    exact Nat.pow_dvd_pow 2 (Nat.le_of_lt (by rw [hw]; exact Nat.lt_two_pow_self))
  have hv : (b.smod (BitVec.ofNat w w)).toInt = (b.toNat : Int) % w := by
    rw [BitVec.toInt_smod, hi, Int.fmod_eq_emod_of_nonneg _ (by omega), BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
    split
    · rw [Int.emod_emod_of_dvd _ hd]
    · rw [Int.sub_emod, Int.emod_emod_of_dvd _ hd, Int.emod_eq_zero_of_dvd hd]
      simp
  have hr := Nat.mod_lt b.toNat hp
  have he := toInt_mod (b.smod (BitVec.ofNat w w))
  rw [hv, ← Int.natCast_emod, Int.emod_eq_of_lt (by omega) (by exact_mod_cast (by omega : b.toNat % w < 2 ^ w))] at he
  exact_mod_cast he.symm

/-! ### `log2` -/

theorem log2_or_one (n : Nat) : (n ||| 1).log2 = n.log2 := by
  have h : (n ||| 1) / 2 = n / 2 := by rw [Nat.or_div_two]; simp
  rw [Nat.log2_def, Nat.log2_def n, h]
  have h1 : n ≤ n ||| 1 := Nat.left_le_or
  by_cases h2 : 2 ≤ n
  · simp only [h2, Nat.le_trans h2 h1, ↓reduceIte]
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp

theorem log2_right (h : 0 < w) (a : BitVec w) : BitVec.ofNat w (w - 1) - (a ||| 1#w).clz = BitVec.ofNat w a.toNat.log2 := by
  have h1 : (1 : Nat) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hx : (a ||| 1#w).toNat = a.toNat ||| 1 := by rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  have h0 : a.toNat ||| 1 ≠ 0 := by have := Nat.right_le_or (n := a.toNat) (m := 1); omega
  have hz : (a ||| 1#w) ≠ 0#w := by intro e; rw [e] at hx; simp at hx; exact h0 hx.symm
  have hlo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero h hz
  have hhi := BitVec.toNat_lt_two_pow_sub_clz (x := a ||| 1#w)
  have hlt := BitVec.clz_lt_iff_ne_zero.mpr hz
  have hc : (a ||| 1#w).clz.toNat < w := by
    have := BitVec.lt_def.mp hlt
    rw [BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt Nat.lt_two_pow_self] at this
    exact this
  rw [hx] at hlo hhi
  have hl : (a.toNat ||| 1).log2 = w - 1 - (a ||| 1#w).clz.toNat :=
    (Nat.log2_eq_iff h0).mpr ⟨hlo, by have : w - 1 - (a ||| 1#w).clz.toNat + 1 = w - (a ||| 1#w).clz.toNat := by omega
                                      rw [this]; exact hhi⟩
  apply BitVec.eq_of_toNat_eq
  rw [← log2_or_one, hl, BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  · have : w < 2 ^ w := Nat.lt_two_pow_self
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : w < 2 ^ w := Nat.lt_two_pow_self; omega)]
    omega

/-- 0 and -1 are the two whose successor is at most 1. -/
theorem next_le_one (h : 1 < w) (b : BitVec w) : (icmp_ule (iadd b (iconst w 0x1)) (iconst w 0x1) != 0) = (b == 0#w || b == -1#w) := by
  have h2 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) (by omega) h
  have hb := b.isLt
  have h1 : (1#w : BitVec w).toNat = 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm : (-1#w : BitVec w).toNat = 2 ^ w - 1 := by rw [BitVec.toNat_neg, h1, Nat.mod_eq_of_lt (by omega)]
  rw [icmp_ule, bit_ne, Bool.eq_iff_iff]
  simp only [iadd, iconst, BitVec.ule, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, BitVec.toNat_add, h1, ← BitVec.toNat_inj, hm,
    BitVec.toNat_ofNat, Nat.zero_mod]
  by_cases e : b.toNat = 2 ^ w - 1
  · rw [e, show 2 ^ w - 1 + 1 = 2 ^ w by omega, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Neither of them divides, and by any other number the machine does. -/
theorem sdiv_seq (h : 1 < w) (a b : BitVec w) :
    (if (icmp_ule (iadd b (iconst w 0x1)) (iconst w 0x1) != 0) = true then some (imul a b) else (sdiv a b).bind some) = some
    (a.sdiv b) := by
  rw [next_le_one h]
  by_cases h0 : b = 0#w
  · subst h0; simp [imul, BitVec.sdiv_zero]
  · by_cases h1 : b = -1#w
    · subst h1; simp [imul, sdiv_minus_one a (by omega), BitVec.mul_neg]
    · simp [h0, h1, sdiv]

theorem srem_seq (h : 1 < w) (a b : BitVec w) :
    (if (icmp_ule (iadd b (iconst w 0x1)) (iconst w 0x1) != 0) = true then some (band a (bnot b)) else (srem a b).bind some) = some
    (a.srem b) := by
  rw [next_le_one h]
  by_cases h0 : b = 0#w
  · subst h0; simp [band, bnot]
  · by_cases h1 : b = -1#w
    · subst h1; rw [srem_minus_one a (by omega), BitVec.neg_one_eq_allOnes]; simp [band, bnot]
    · simp [h0, h1, srem]

theorem udiv_seq (a b : BitVec w) : (if (icmp_eq b (iconst w 0x0) != 0) = true then some b else (udiv a b).bind some) = some
    (a.udiv b) := by
  rw [icmp_eq, bit_ne]
  by_cases h0 : b = 0#w
  · subst h0; simp [iconst]
  · simp [h0, udiv, iconst]

theorem urem_seq (a b : BitVec w) : (if (icmp_eq b (iconst w 0x0) != 0) = true then some a else (urem a b).bind some) = some
    (a.umod b) := by
  rw [icmp_eq, bit_ne]
  by_cases h0 : b = 0#w
  · subst h0; simp [iconst]
  · simp [h0, urem, iconst]

/-! By a literal the choices are made as the code is compiled; the instructions say them all the same. -/

theorem sdiv_literal (h : 1 < w) (a b : BitVec w) {n : Nat} (hn : iconst w n = -1#w) :
    (sdiv a (select (bor (icmp_eq b (iconst w 0)) (icmp_eq b (iconst w n))) (iconst w 1) b)).bind (fun q =>
      some (select (icmp_eq b (iconst w 0)) (iconst w 0) (select (icmp_eq b (iconst w n)) (ineg a) q))) = some (a.sdiv b) := by
  rw [hn]
  simp only [icmp_eq, iconst, bit_or, select_bit, ineg]
  rw [← sdiv_right h a b]
  cases sdiv a (if (b == BitVec.ofNat w 0 || b == -1#w) = true then BitVec.ofNat w 1 else b) <;> rfl

theorem srem_literal (h : 0 < w) (a b : BitVec w) {n : Nat} (hn : iconst w n = -1#w) :
    (srem a (select (bor (icmp_eq b (iconst w 0)) (icmp_eq b (iconst w n))) (iconst w 1) b)).bind (fun r =>
      some (select (icmp_eq b (iconst w 0)) a r)) = some (a.srem b) := by
  rw [hn]
  simp only [icmp_eq, iconst, bit_or, select_bit]
  rw [← srem_right h a b]
  cases srem a (if (b == BitVec.ofNat w 0 || b == -1#w) = true then BitVec.ofNat w 1 else b) <;> rfl

theorem udiv_literal (h : 0 < w) (a b : BitVec w) :
    (udiv a (select (icmp_eq b (iconst w 0)) (iconst w 1) b)).bind (fun q => some (select (icmp_eq b (iconst w 0)) (iconst w 0) q)) =
      some (a.udiv b) := by
  simp only [icmp_eq, iconst, select_bit]
  rw [← udiv_right h a b]
  cases udiv a (if (b == BitVec.ofNat w 0) = true then BitVec.ofNat w 1 else b) <;> rfl

theorem urem_literal (h : 0 < w) (a b : BitVec w) :
    (urem a (select (icmp_eq b (iconst w 0)) (iconst w 1) b)).bind (fun r => some (select (icmp_eq b (iconst w 0)) a r)) =
      some (a.umod b) := by
  simp only [icmp_eq, iconst, select_bit]
  rw [← urem_right h a b]
  cases urem a (if (b == BitVec.ofNat w 0) = true then BitVec.ofNat w 1 else b) <;> rfl

theorem shl_smod {k : Nat} (hw : w = 2 ^ k) (h : w < 2 ^ (w - 1)) (a b : BitVec w) : ishl a b = a <<< b.smod (BitVec.ofNat w w) := by
  rw [ishl, BitVec.shiftLeft_eq', toNat_smod_width hw h]

theorem sshr_smod {k : Nat} (hw : w = 2 ^ k) (h : w < 2 ^ (w - 1)) (a b : BitVec w) :
    sshr a b = a.sshiftRight' (b.smod (BitVec.ofNat w w)) := by
  rw [sshr, BitVec.sshiftRight', toNat_smod_width hw h]

theorem abs_seq (a : BitVec w) : select (icmp_slt a (iconst w 0)) (ineg a) a = a.abs := by
  simp only [icmp_slt, iconst, select_bit, ineg, BitVec.abs_eq, BitVec.slt_zero_eq_msb]

theorem log2_seq (h : 0 < w) (a r : BitVec w) (hr : r.toNat = a.toNat.log2) :
    isub (iconst w (w - 1)) (clz (bor a (iconst w 1))) = r := by
  show BitVec.ofNat w (w - 1) - (a ||| 1#w).clz = r
  rw [log2_right h, ← hr, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A comparison: both sides are the byte of the same `Bool`. -/
macro "cmp" : tactic => `(tactic| (refine congrArg some (congrArg bit ?_); rw [Bool.eq_iff_iff, decide_eq_true_iff]; first
  | (rw [beq_iff_eq]; first
      | exact ⟨UInt8.toBitVec_inj.mp, UInt8.toBitVec_inj.mpr⟩ | exact ⟨UInt16.toBitVec_inj.mp, UInt16.toBitVec_inj.mpr⟩
      | exact ⟨UInt32.toBitVec_inj.mp, UInt32.toBitVec_inj.mpr⟩ | exact ⟨UInt64.toBitVec_inj.mp, UInt64.toBitVec_inj.mpr⟩
      | exact ⟨Int8.toBitVec_inj.mp, Int8.toBitVec_inj.mpr⟩ | exact ⟨Int16.toBitVec_inj.mp, Int16.toBitVec_inj.mpr⟩
      | exact ⟨Int32.toBitVec_inj.mp, Int32.toBitVec_inj.mpr⟩ | exact ⟨Int64.toBitVec_inj.mp, Int64.toBitVec_inj.mpr⟩)
  | exact ⟨fun h => h, fun h => h⟩
  | simp [BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def]; exact Iff.rfl))

/-- A conversion. -/
macro "conv" : tactic => `(tactic| first
  | rfl
  | (refine congrArg some (BitVec.eq_of_toNat_eq ?_); simp [uextend, sextend, ireduce]; done)
  | (refine congrArg some ?_; simp [uextend, sextend, ireduce, BitVec.signExtend_eq_setWidth_of_le]; done))

/-! ## Each function

`a.toBitVec` is the word that holds `a`, and `bit b` the byte that holds a `Bool`. -/

theorem lean_uint8_add_right (a b : UInt8) : lean_uint8_add a.toBitVec b.toBitVec = some (UInt8.add a b).toBitVec := rfl
theorem lean_uint8_sub_right (a b : UInt8) : lean_uint8_sub a.toBitVec b.toBitVec = some (UInt8.sub a b).toBitVec := rfl
theorem lean_uint8_mul_right (a b : UInt8) : lean_uint8_mul a.toBitVec b.toBitVec = some (UInt8.mul a b).toBitVec := rfl
theorem lean_uint8_land_right (a b : UInt8) : lean_uint8_land a.toBitVec b.toBitVec = some (UInt8.land a b).toBitVec := rfl
theorem lean_uint8_lor_right (a b : UInt8) : lean_uint8_lor a.toBitVec b.toBitVec = some (UInt8.lor a b).toBitVec := rfl
theorem lean_uint8_xor_right (a b : UInt8) : lean_uint8_xor a.toBitVec b.toBitVec = some (UInt8.xor a b).toBitVec := rfl
theorem lean_uint8_neg_right (a : UInt8) : lean_uint8_neg a.toBitVec = some (UInt8.neg a).toBitVec := rfl
theorem lean_uint8_complement_right (a : UInt8) : lean_uint8_complement a.toBitVec = some (UInt8.complement a).toBitVec := rfl
theorem lean_uint8_div_right (a b : UInt8) : lean_uint8_div a.toBitVec b.toBitVec = some (UInt8.div a b).toBitVec := udiv_seq _ _
theorem byLiteral.lean_uint8_div_right (a b : UInt8) :
    byLiteral.lean_uint8_div a.toBitVec b.toBitVec = some (UInt8.div a b).toBitVec := udiv_literal (by decide) _ _
theorem lean_uint8_mod_right (a b : UInt8) : lean_uint8_mod a.toBitVec b.toBitVec = some (UInt8.mod a b).toBitVec := urem_seq _ _
theorem byLiteral.lean_uint8_mod_right (a b : UInt8) :
    byLiteral.lean_uint8_mod a.toBitVec b.toBitVec = some (UInt8.mod a b).toBitVec := urem_literal (by decide) _ _
theorem lean_uint8_shift_left_right (a b : UInt8) : lean_uint8_shift_left a.toBitVec b.toBitVec = some (UInt8.shiftLeft a b).toBitVec := rfl
theorem lean_uint8_shift_right_right (a b : UInt8) :
    lean_uint8_shift_right a.toBitVec b.toBitVec = some (UInt8.shiftRight a b).toBitVec := rfl
theorem lean_uint8_log2_right (a : UInt8) :
    lean_uint8_log2 a.toBitVec = some (UInt8.log2 a).toBitVec := congrArg some (log2_seq (by decide) _ _ rfl)
theorem lean_uint8_dec_eq_right (a b : UInt8) : lean_uint8_dec_eq a.toBitVec b.toBitVec = some (bit (@decide _ (UInt8.decEq a b))) := by cmp
theorem lean_uint8_dec_lt_right (a b : UInt8) : lean_uint8_dec_lt a.toBitVec b.toBitVec = some (bit (@decide _ (UInt8.decLt a b))) := by cmp
theorem lean_uint8_dec_le_right (a b : UInt8) : lean_uint8_dec_le a.toBitVec b.toBitVec = some (bit (@decide _ (UInt8.decLe a b))) := by cmp
theorem lean_uint8_to_uint16_right (a : UInt8) : lean_uint8_to_uint16 a.toBitVec = some a.toUInt16.toBitVec := by conv
theorem lean_uint8_to_uint32_right (a : UInt8) : lean_uint8_to_uint32 a.toBitVec = some a.toUInt32.toBitVec := by conv
theorem lean_uint8_to_uint64_right (a : UInt8) : lean_uint8_to_uint64 a.toBitVec = some a.toUInt64.toBitVec := by conv
theorem lean_bool_to_uint8_right (b : Bool) : lean_bool_to_uint8 (bit b) = some b.toUInt8.toBitVec := by cases b <;> rfl

theorem lean_uint16_add_right (a b : UInt16) : lean_uint16_add a.toBitVec b.toBitVec = some (UInt16.add a b).toBitVec := rfl
theorem lean_uint16_sub_right (a b : UInt16) : lean_uint16_sub a.toBitVec b.toBitVec = some (UInt16.sub a b).toBitVec := rfl
theorem lean_uint16_mul_right (a b : UInt16) : lean_uint16_mul a.toBitVec b.toBitVec = some (UInt16.mul a b).toBitVec := rfl
theorem lean_uint16_land_right (a b : UInt16) : lean_uint16_land a.toBitVec b.toBitVec = some (UInt16.land a b).toBitVec := rfl
theorem lean_uint16_lor_right (a b : UInt16) : lean_uint16_lor a.toBitVec b.toBitVec = some (UInt16.lor a b).toBitVec := rfl
theorem lean_uint16_xor_right (a b : UInt16) : lean_uint16_xor a.toBitVec b.toBitVec = some (UInt16.xor a b).toBitVec := rfl
theorem lean_uint16_neg_right (a : UInt16) : lean_uint16_neg a.toBitVec = some (UInt16.neg a).toBitVec := rfl
theorem lean_uint16_complement_right (a : UInt16) : lean_uint16_complement a.toBitVec = some (UInt16.complement a).toBitVec := rfl
theorem lean_uint16_div_right (a b : UInt16) : lean_uint16_div a.toBitVec b.toBitVec = some (UInt16.div a b).toBitVec := udiv_seq _ _
theorem byLiteral.lean_uint16_div_right (a b : UInt16) :
    byLiteral.lean_uint16_div a.toBitVec b.toBitVec = some (UInt16.div a b).toBitVec := udiv_literal (by decide) _ _
theorem lean_uint16_mod_right (a b : UInt16) : lean_uint16_mod a.toBitVec b.toBitVec = some (UInt16.mod a b).toBitVec := urem_seq _ _
theorem byLiteral.lean_uint16_mod_right (a b : UInt16) :
    byLiteral.lean_uint16_mod a.toBitVec b.toBitVec = some (UInt16.mod a b).toBitVec := urem_literal (by decide) _ _
theorem lean_uint16_shift_left_right (a b : UInt16) :
    lean_uint16_shift_left a.toBitVec b.toBitVec = some (UInt16.shiftLeft a b).toBitVec := rfl
theorem lean_uint16_shift_right_right (a b : UInt16) :
    lean_uint16_shift_right a.toBitVec b.toBitVec = some (UInt16.shiftRight a b).toBitVec := rfl
theorem lean_uint16_log2_right (a : UInt16) :
    lean_uint16_log2 a.toBitVec = some (UInt16.log2 a).toBitVec := congrArg some (log2_seq (by decide) _ _ rfl)
theorem lean_uint16_dec_eq_right (a b : UInt16) :
    lean_uint16_dec_eq a.toBitVec b.toBitVec = some (bit (@decide _ (UInt16.decEq a b))) := by cmp
theorem lean_uint16_dec_lt_right (a b : UInt16) :
    lean_uint16_dec_lt a.toBitVec b.toBitVec = some (bit (@decide _ (UInt16.decLt a b))) := by cmp
theorem lean_uint16_dec_le_right (a b : UInt16) :
    lean_uint16_dec_le a.toBitVec b.toBitVec = some (bit (@decide _ (UInt16.decLe a b))) := by cmp
theorem lean_uint16_to_uint8_right (a : UInt16) : lean_uint16_to_uint8 a.toBitVec = some a.toUInt8.toBitVec := by conv
theorem lean_uint16_to_uint32_right (a : UInt16) : lean_uint16_to_uint32 a.toBitVec = some a.toUInt32.toBitVec := by conv
theorem lean_uint16_to_uint64_right (a : UInt16) : lean_uint16_to_uint64 a.toBitVec = some a.toUInt64.toBitVec := by conv
theorem lean_bool_to_uint16_right (b : Bool) : lean_bool_to_uint16 (bit b) = some b.toUInt16.toBitVec := by cases b <;> rfl

theorem lean_uint32_add_right (a b : UInt32) : lean_uint32_add a.toBitVec b.toBitVec = some (UInt32.add a b).toBitVec := rfl
theorem lean_uint32_sub_right (a b : UInt32) : lean_uint32_sub a.toBitVec b.toBitVec = some (UInt32.sub a b).toBitVec := rfl
theorem lean_uint32_mul_right (a b : UInt32) : lean_uint32_mul a.toBitVec b.toBitVec = some (UInt32.mul a b).toBitVec := rfl
theorem lean_uint32_land_right (a b : UInt32) : lean_uint32_land a.toBitVec b.toBitVec = some (UInt32.land a b).toBitVec := rfl
theorem lean_uint32_lor_right (a b : UInt32) : lean_uint32_lor a.toBitVec b.toBitVec = some (UInt32.lor a b).toBitVec := rfl
theorem lean_uint32_xor_right (a b : UInt32) : lean_uint32_xor a.toBitVec b.toBitVec = some (UInt32.xor a b).toBitVec := rfl
theorem lean_uint32_neg_right (a : UInt32) : lean_uint32_neg a.toBitVec = some (UInt32.neg a).toBitVec := rfl
theorem lean_uint32_complement_right (a : UInt32) : lean_uint32_complement a.toBitVec = some (UInt32.complement a).toBitVec := rfl
theorem lean_uint32_div_right (a b : UInt32) : lean_uint32_div a.toBitVec b.toBitVec = some (UInt32.div a b).toBitVec := udiv_seq _ _
theorem byLiteral.lean_uint32_div_right (a b : UInt32) :
    byLiteral.lean_uint32_div a.toBitVec b.toBitVec = some (UInt32.div a b).toBitVec := udiv_literal (by decide) _ _
theorem lean_uint32_mod_right (a b : UInt32) : lean_uint32_mod a.toBitVec b.toBitVec = some (UInt32.mod a b).toBitVec := urem_seq _ _
theorem byLiteral.lean_uint32_mod_right (a b : UInt32) :
    byLiteral.lean_uint32_mod a.toBitVec b.toBitVec = some (UInt32.mod a b).toBitVec := urem_literal (by decide) _ _
theorem lean_uint32_shift_left_right (a b : UInt32) :
    lean_uint32_shift_left a.toBitVec b.toBitVec = some (UInt32.shiftLeft a b).toBitVec := rfl
theorem lean_uint32_shift_right_right (a b : UInt32) :
    lean_uint32_shift_right a.toBitVec b.toBitVec = some (UInt32.shiftRight a b).toBitVec := rfl
theorem lean_uint32_log2_right (a : UInt32) :
    lean_uint32_log2 a.toBitVec = some (UInt32.log2 a).toBitVec := congrArg some (log2_seq (by decide) _ _ rfl)
theorem lean_uint32_dec_eq_right (a b : UInt32) :
    lean_uint32_dec_eq a.toBitVec b.toBitVec = some (bit (@decide _ (UInt32.decEq a b))) := by cmp
theorem lean_uint32_dec_lt_right (a b : UInt32) :
    lean_uint32_dec_lt a.toBitVec b.toBitVec = some (bit (@decide _ (UInt32.decLt a b))) := by cmp
theorem lean_uint32_dec_le_right (a b : UInt32) :
    lean_uint32_dec_le a.toBitVec b.toBitVec = some (bit (@decide _ (UInt32.decLe a b))) := by cmp
theorem lean_uint32_to_uint8_right (a : UInt32) : lean_uint32_to_uint8 a.toBitVec = some a.toUInt8.toBitVec := by conv
theorem lean_uint32_to_uint16_right (a : UInt32) : lean_uint32_to_uint16 a.toBitVec = some a.toUInt16.toBitVec := by conv
theorem lean_uint32_to_uint64_right (a : UInt32) : lean_uint32_to_uint64 a.toBitVec = some a.toUInt64.toBitVec := by conv
theorem lean_bool_to_uint32_right (b : Bool) : lean_bool_to_uint32 (bit b) = some b.toUInt32.toBitVec := by cases b <;> rfl

theorem lean_uint64_add_right (a b : UInt64) : lean_uint64_add a.toBitVec b.toBitVec = some (UInt64.add a b).toBitVec := rfl
theorem lean_uint64_sub_right (a b : UInt64) : lean_uint64_sub a.toBitVec b.toBitVec = some (UInt64.sub a b).toBitVec := rfl
theorem lean_uint64_mul_right (a b : UInt64) : lean_uint64_mul a.toBitVec b.toBitVec = some (UInt64.mul a b).toBitVec := rfl
theorem lean_uint64_land_right (a b : UInt64) : lean_uint64_land a.toBitVec b.toBitVec = some (UInt64.land a b).toBitVec := rfl
theorem lean_uint64_lor_right (a b : UInt64) : lean_uint64_lor a.toBitVec b.toBitVec = some (UInt64.lor a b).toBitVec := rfl
theorem lean_uint64_xor_right (a b : UInt64) : lean_uint64_xor a.toBitVec b.toBitVec = some (UInt64.xor a b).toBitVec := rfl
theorem lean_uint64_neg_right (a : UInt64) : lean_uint64_neg a.toBitVec = some (UInt64.neg a).toBitVec := rfl
theorem lean_uint64_complement_right (a : UInt64) : lean_uint64_complement a.toBitVec = some (UInt64.complement a).toBitVec := rfl
theorem lean_uint64_div_right (a b : UInt64) : lean_uint64_div a.toBitVec b.toBitVec = some (UInt64.div a b).toBitVec := udiv_seq _ _
theorem byLiteral.lean_uint64_div_right (a b : UInt64) :
    byLiteral.lean_uint64_div a.toBitVec b.toBitVec = some (UInt64.div a b).toBitVec := udiv_literal (by decide) _ _
theorem lean_uint64_mod_right (a b : UInt64) : lean_uint64_mod a.toBitVec b.toBitVec = some (UInt64.mod a b).toBitVec := urem_seq _ _
theorem byLiteral.lean_uint64_mod_right (a b : UInt64) :
    byLiteral.lean_uint64_mod a.toBitVec b.toBitVec = some (UInt64.mod a b).toBitVec := urem_literal (by decide) _ _
theorem lean_uint64_shift_left_right (a b : UInt64) :
    lean_uint64_shift_left a.toBitVec b.toBitVec = some (UInt64.shiftLeft a b).toBitVec := rfl
theorem lean_uint64_shift_right_right (a b : UInt64) :
    lean_uint64_shift_right a.toBitVec b.toBitVec = some (UInt64.shiftRight a b).toBitVec := rfl
theorem lean_uint64_log2_right (a : UInt64) :
    lean_uint64_log2 a.toBitVec = some (UInt64.log2 a).toBitVec := congrArg some (log2_seq (by decide) _ _ rfl)
theorem lean_uint64_dec_eq_right (a b : UInt64) :
    lean_uint64_dec_eq a.toBitVec b.toBitVec = some (bit (@decide _ (UInt64.decEq a b))) := by cmp
theorem lean_uint64_dec_lt_right (a b : UInt64) :
    lean_uint64_dec_lt a.toBitVec b.toBitVec = some (bit (@decide _ (UInt64.decLt a b))) := by cmp
theorem lean_uint64_dec_le_right (a b : UInt64) :
    lean_uint64_dec_le a.toBitVec b.toBitVec = some (bit (@decide _ (UInt64.decLe a b))) := by cmp
theorem lean_uint64_to_uint8_right (a : UInt64) : lean_uint64_to_uint8 a.toBitVec = some a.toUInt8.toBitVec := by conv
theorem lean_uint64_to_uint16_right (a : UInt64) : lean_uint64_to_uint16 a.toBitVec = some a.toUInt16.toBitVec := by conv
theorem lean_uint64_to_uint32_right (a : UInt64) : lean_uint64_to_uint32 a.toBitVec = some a.toUInt32.toBitVec := by conv
theorem lean_bool_to_uint64_right (b : Bool) : lean_bool_to_uint64 (bit b) = some b.toUInt64.toBitVec := by cases b <;> rfl

theorem lean_int8_add_right (a b : Int8) : lean_int8_add a.toBitVec b.toBitVec = some (Int8.add a b).toBitVec := rfl
theorem lean_int8_sub_right (a b : Int8) : lean_int8_sub a.toBitVec b.toBitVec = some (Int8.sub a b).toBitVec := rfl
theorem lean_int8_mul_right (a b : Int8) : lean_int8_mul a.toBitVec b.toBitVec = some (Int8.mul a b).toBitVec := rfl
theorem lean_int8_land_right (a b : Int8) : lean_int8_land a.toBitVec b.toBitVec = some (Int8.land a b).toBitVec := rfl
theorem lean_int8_lor_right (a b : Int8) : lean_int8_lor a.toBitVec b.toBitVec = some (Int8.lor a b).toBitVec := rfl
theorem lean_int8_xor_right (a b : Int8) : lean_int8_xor a.toBitVec b.toBitVec = some (Int8.xor a b).toBitVec := rfl
theorem lean_int8_neg_right (a : Int8) : lean_int8_neg a.toBitVec = some (Int8.neg a).toBitVec := rfl
theorem lean_int8_complement_right (a : Int8) : lean_int8_complement a.toBitVec = some (Int8.complement a).toBitVec := rfl
theorem lean_int8_div_right (a b : Int8) : lean_int8_div a.toBitVec b.toBitVec = some (Int8.div a b).toBitVec := sdiv_seq (by decide) _ _
theorem byLiteral.lean_int8_div_right (a b : Int8) :
    byLiteral.lean_int8_div a.toBitVec b.toBitVec = some (Int8.div a b).toBitVec := sdiv_literal (by decide) _ _ rfl
theorem lean_int8_mod_right (a b : Int8) : lean_int8_mod a.toBitVec b.toBitVec = some (Int8.mod a b).toBitVec := srem_seq (by decide) _ _
theorem byLiteral.lean_int8_mod_right (a b : Int8) :
    byLiteral.lean_int8_mod a.toBitVec b.toBitVec = some (Int8.mod a b).toBitVec := srem_literal (by decide) _ _ rfl
theorem lean_int8_shift_left_right (a b : Int8) :
    lean_int8_shift_left a.toBitVec b.toBitVec = some (Int8.shiftLeft a b).toBitVec := congrArg some (shl_smod (k := 3) rfl (by decide) _ _)
theorem lean_int8_shift_right_right (a b : Int8) :
    lean_int8_shift_right a.toBitVec b.toBitVec = some (Int8.shiftRight a b).toBitVec :=
      congrArg some (sshr_smod (k := 3) rfl (by decide) _ _)
theorem lean_int8_abs_right (a : Int8) : lean_int8_abs a.toBitVec = some (Int8.abs a).toBitVec := congrArg some (abs_seq _)
theorem lean_int8_dec_eq_right (a b : Int8) : lean_int8_dec_eq a.toBitVec b.toBitVec = some (bit (@decide _ (Int8.decEq a b))) := by cmp
theorem lean_int8_dec_lt_right (a b : Int8) : lean_int8_dec_lt a.toBitVec b.toBitVec = some (bit (@decide _ (Int8.decLt a b))) := by cmp
theorem lean_int8_dec_le_right (a b : Int8) : lean_int8_dec_le a.toBitVec b.toBitVec = some (bit (@decide _ (Int8.decLe a b))) := by cmp
theorem lean_int8_to_int16_right (a : Int8) : lean_int8_to_int16 a.toBitVec = some a.toInt16.toBitVec := by conv
theorem lean_int8_to_int32_right (a : Int8) : lean_int8_to_int32 a.toBitVec = some a.toInt32.toBitVec := by conv
theorem lean_int8_to_int64_right (a : Int8) : lean_int8_to_int64 a.toBitVec = some a.toInt64.toBitVec := by conv
theorem lean_bool_to_int8_right (b : Bool) : lean_bool_to_int8 (bit b) = some b.toInt8.toBitVec := by cases b <;> rfl

theorem lean_int16_add_right (a b : Int16) : lean_int16_add a.toBitVec b.toBitVec = some (Int16.add a b).toBitVec := rfl
theorem lean_int16_sub_right (a b : Int16) : lean_int16_sub a.toBitVec b.toBitVec = some (Int16.sub a b).toBitVec := rfl
theorem lean_int16_mul_right (a b : Int16) : lean_int16_mul a.toBitVec b.toBitVec = some (Int16.mul a b).toBitVec := rfl
theorem lean_int16_land_right (a b : Int16) : lean_int16_land a.toBitVec b.toBitVec = some (Int16.land a b).toBitVec := rfl
theorem lean_int16_lor_right (a b : Int16) : lean_int16_lor a.toBitVec b.toBitVec = some (Int16.lor a b).toBitVec := rfl
theorem lean_int16_xor_right (a b : Int16) : lean_int16_xor a.toBitVec b.toBitVec = some (Int16.xor a b).toBitVec := rfl
theorem lean_int16_neg_right (a : Int16) : lean_int16_neg a.toBitVec = some (Int16.neg a).toBitVec := rfl
theorem lean_int16_complement_right (a : Int16) : lean_int16_complement a.toBitVec = some (Int16.complement a).toBitVec := rfl
theorem lean_int16_div_right (a b : Int16) :
    lean_int16_div a.toBitVec b.toBitVec = some (Int16.div a b).toBitVec := sdiv_seq (by decide) _ _
theorem byLiteral.lean_int16_div_right (a b : Int16) :
    byLiteral.lean_int16_div a.toBitVec b.toBitVec = some (Int16.div a b).toBitVec := sdiv_literal (by decide) _ _ rfl
theorem lean_int16_mod_right (a b : Int16) :
    lean_int16_mod a.toBitVec b.toBitVec = some (Int16.mod a b).toBitVec := srem_seq (by decide) _ _
theorem byLiteral.lean_int16_mod_right (a b : Int16) :
    byLiteral.lean_int16_mod a.toBitVec b.toBitVec = some (Int16.mod a b).toBitVec := srem_literal (by decide) _ _ rfl
theorem lean_int16_shift_left_right (a b : Int16) :
    lean_int16_shift_left a.toBitVec b.toBitVec = some (Int16.shiftLeft a b).toBitVec :=
      congrArg some (shl_smod (k := 4) rfl (by decide) _ _)
theorem lean_int16_shift_right_right (a b : Int16) :
    lean_int16_shift_right a.toBitVec b.toBitVec = some (Int16.shiftRight a b).toBitVec :=
      congrArg some (sshr_smod (k := 4) rfl (by decide) _ _)
theorem lean_int16_abs_right (a : Int16) : lean_int16_abs a.toBitVec = some (Int16.abs a).toBitVec := congrArg some (abs_seq _)
theorem lean_int16_dec_eq_right (a b : Int16) : lean_int16_dec_eq a.toBitVec b.toBitVec = some (bit (@decide _ (Int16.decEq a b))) := by cmp
theorem lean_int16_dec_lt_right (a b : Int16) : lean_int16_dec_lt a.toBitVec b.toBitVec = some (bit (@decide _ (Int16.decLt a b))) := by cmp
theorem lean_int16_dec_le_right (a b : Int16) : lean_int16_dec_le a.toBitVec b.toBitVec = some (bit (@decide _ (Int16.decLe a b))) := by cmp
theorem lean_int16_to_int8_right (a : Int16) : lean_int16_to_int8 a.toBitVec = some a.toInt8.toBitVec := by conv
theorem lean_int16_to_int32_right (a : Int16) : lean_int16_to_int32 a.toBitVec = some a.toInt32.toBitVec := by conv
theorem lean_int16_to_int64_right (a : Int16) : lean_int16_to_int64 a.toBitVec = some a.toInt64.toBitVec := by conv
theorem lean_bool_to_int16_right (b : Bool) : lean_bool_to_int16 (bit b) = some b.toInt16.toBitVec := by cases b <;> rfl

theorem lean_int32_add_right (a b : Int32) : lean_int32_add a.toBitVec b.toBitVec = some (Int32.add a b).toBitVec := rfl
theorem lean_int32_sub_right (a b : Int32) : lean_int32_sub a.toBitVec b.toBitVec = some (Int32.sub a b).toBitVec := rfl
theorem lean_int32_mul_right (a b : Int32) : lean_int32_mul a.toBitVec b.toBitVec = some (Int32.mul a b).toBitVec := rfl
theorem lean_int32_land_right (a b : Int32) : lean_int32_land a.toBitVec b.toBitVec = some (Int32.land a b).toBitVec := rfl
theorem lean_int32_lor_right (a b : Int32) : lean_int32_lor a.toBitVec b.toBitVec = some (Int32.lor a b).toBitVec := rfl
theorem lean_int32_xor_right (a b : Int32) : lean_int32_xor a.toBitVec b.toBitVec = some (Int32.xor a b).toBitVec := rfl
theorem lean_int32_neg_right (a : Int32) : lean_int32_neg a.toBitVec = some (Int32.neg a).toBitVec := rfl
theorem lean_int32_complement_right (a : Int32) : lean_int32_complement a.toBitVec = some (Int32.complement a).toBitVec := rfl
theorem lean_int32_div_right (a b : Int32) :
    lean_int32_div a.toBitVec b.toBitVec = some (Int32.div a b).toBitVec := sdiv_seq (by decide) _ _
theorem byLiteral.lean_int32_div_right (a b : Int32) :
    byLiteral.lean_int32_div a.toBitVec b.toBitVec = some (Int32.div a b).toBitVec := sdiv_literal (by decide) _ _ rfl
theorem lean_int32_mod_right (a b : Int32) :
    lean_int32_mod a.toBitVec b.toBitVec = some (Int32.mod a b).toBitVec := srem_seq (by decide) _ _
theorem byLiteral.lean_int32_mod_right (a b : Int32) :
    byLiteral.lean_int32_mod a.toBitVec b.toBitVec = some (Int32.mod a b).toBitVec := srem_literal (by decide) _ _ rfl
theorem lean_int32_shift_left_right (a b : Int32) :
    lean_int32_shift_left a.toBitVec b.toBitVec = some (Int32.shiftLeft a b).toBitVec :=
      congrArg some (shl_smod (k := 5) rfl (by decide) _ _)
theorem lean_int32_shift_right_right (a b : Int32) :
    lean_int32_shift_right a.toBitVec b.toBitVec = some (Int32.shiftRight a b).toBitVec :=
      congrArg some (sshr_smod (k := 5) rfl (by decide) _ _)
theorem lean_int32_abs_right (a : Int32) : lean_int32_abs a.toBitVec = some (Int32.abs a).toBitVec := congrArg some (abs_seq _)
theorem lean_int32_dec_eq_right (a b : Int32) : lean_int32_dec_eq a.toBitVec b.toBitVec = some (bit (@decide _ (Int32.decEq a b))) := by cmp
theorem lean_int32_dec_lt_right (a b : Int32) : lean_int32_dec_lt a.toBitVec b.toBitVec = some (bit (@decide _ (Int32.decLt a b))) := by cmp
theorem lean_int32_dec_le_right (a b : Int32) : lean_int32_dec_le a.toBitVec b.toBitVec = some (bit (@decide _ (Int32.decLe a b))) := by cmp
theorem lean_int32_to_int8_right (a : Int32) : lean_int32_to_int8 a.toBitVec = some a.toInt8.toBitVec := by conv
theorem lean_int32_to_int16_right (a : Int32) : lean_int32_to_int16 a.toBitVec = some a.toInt16.toBitVec := by conv
theorem lean_int32_to_int64_right (a : Int32) : lean_int32_to_int64 a.toBitVec = some a.toInt64.toBitVec := by conv
theorem lean_bool_to_int32_right (b : Bool) : lean_bool_to_int32 (bit b) = some b.toInt32.toBitVec := by cases b <;> rfl

theorem lean_int64_add_right (a b : Int64) : lean_int64_add a.toBitVec b.toBitVec = some (Int64.add a b).toBitVec := rfl
theorem lean_int64_sub_right (a b : Int64) : lean_int64_sub a.toBitVec b.toBitVec = some (Int64.sub a b).toBitVec := rfl
theorem lean_int64_mul_right (a b : Int64) : lean_int64_mul a.toBitVec b.toBitVec = some (Int64.mul a b).toBitVec := rfl
theorem lean_int64_land_right (a b : Int64) : lean_int64_land a.toBitVec b.toBitVec = some (Int64.land a b).toBitVec := rfl
theorem lean_int64_lor_right (a b : Int64) : lean_int64_lor a.toBitVec b.toBitVec = some (Int64.lor a b).toBitVec := rfl
theorem lean_int64_xor_right (a b : Int64) : lean_int64_xor a.toBitVec b.toBitVec = some (Int64.xor a b).toBitVec := rfl
theorem lean_int64_neg_right (a : Int64) : lean_int64_neg a.toBitVec = some (Int64.neg a).toBitVec := rfl
theorem lean_int64_complement_right (a : Int64) : lean_int64_complement a.toBitVec = some (Int64.complement a).toBitVec := rfl
theorem lean_int64_div_right (a b : Int64) :
    lean_int64_div a.toBitVec b.toBitVec = some (Int64.div a b).toBitVec := sdiv_seq (by decide) _ _
theorem byLiteral.lean_int64_div_right (a b : Int64) :
    byLiteral.lean_int64_div a.toBitVec b.toBitVec = some (Int64.div a b).toBitVec := sdiv_literal (by decide) _ _ rfl
theorem lean_int64_mod_right (a b : Int64) :
    lean_int64_mod a.toBitVec b.toBitVec = some (Int64.mod a b).toBitVec := srem_seq (by decide) _ _
theorem byLiteral.lean_int64_mod_right (a b : Int64) :
    byLiteral.lean_int64_mod a.toBitVec b.toBitVec = some (Int64.mod a b).toBitVec := srem_literal (by decide) _ _ rfl
theorem lean_int64_shift_left_right (a b : Int64) :
    lean_int64_shift_left a.toBitVec b.toBitVec = some (Int64.shiftLeft a b).toBitVec :=
      congrArg some (shl_smod (k := 6) rfl (by decide) _ _)
theorem lean_int64_shift_right_right (a b : Int64) :
    lean_int64_shift_right a.toBitVec b.toBitVec = some (Int64.shiftRight a b).toBitVec :=
      congrArg some (sshr_smod (k := 6) rfl (by decide) _ _)
theorem lean_int64_abs_right (a : Int64) : lean_int64_abs a.toBitVec = some (Int64.abs a).toBitVec := congrArg some (abs_seq _)
theorem lean_int64_dec_eq_right (a b : Int64) : lean_int64_dec_eq a.toBitVec b.toBitVec = some (bit (@decide _ (Int64.decEq a b))) := by cmp
theorem lean_int64_dec_lt_right (a b : Int64) : lean_int64_dec_lt a.toBitVec b.toBitVec = some (bit (@decide _ (Int64.decLt a b))) := by cmp
theorem lean_int64_dec_le_right (a b : Int64) : lean_int64_dec_le a.toBitVec b.toBitVec = some (bit (@decide _ (Int64.decLe a b))) := by cmp
theorem lean_int64_to_int8_right (a : Int64) : lean_int64_to_int8 a.toBitVec = some a.toInt8.toBitVec := by conv
theorem lean_int64_to_int16_right (a : Int64) : lean_int64_to_int16 a.toBitVec = some a.toInt16.toBitVec := by conv
theorem lean_int64_to_int32_right (a : Int64) : lean_int64_to_int32 a.toBitVec = some a.toInt32.toBitVec := by conv
theorem lean_bool_to_int64_right (b : Bool) : lean_bool_to_int64 (bit b) = some b.toInt64.toBitVec := by cases b <;> rfl

/-! ### Words of the platform's width

A `USize` or an `ISize` has `System.Platform.numBits` bits. Whatever slean compiles for has 64, so the word that holds one is its `BitVec`,
taken as one of 64 bits (`cast h`). What a definition computes at every width it computes at that one. -/

theorem width0 (F : ∀ w, BitVec w) {w v : Nat} (h : w = v) : F v = (F w).cast h := by subst h; simp
theorem width1 (F : ∀ w, BitVec w → BitVec w) {w v : Nat} (h : w = v) (a : BitVec w) : F v (a.cast h) = (F w a).cast h := by
  subst h; simp
theorem width2 (F : ∀ w, BitVec w → BitVec w → BitVec w) {w v : Nat} (h : w = v) (a b : BitVec w) :
    F v (a.cast h) (b.cast h) = (F w a b).cast h := by subst h; simp
theorem width1' (F : ∀ w, BitVec w → α) {w v : Nat} (h : w = v) (a : BitVec w) : F v (a.cast h) = F w a := by subst h; simp
theorem width2' (F : ∀ w, BitVec w → BitVec w → α) {w v : Nat} (h : w = v) (a b : BitVec w) : F v (a.cast h) (b.cast h) = F w a b := by
  subst h; simp

theorem trunc (a : BitVec w) (hv : v ≤ w) : a.setWidth v = a.signExtend v := (BitVec.signExtend_eq_setWidth_of_le a hv).symm

/-- To a narrower word, or one as wide. -/
theorem ofWidthS {v : Nat} (h : w = 64) (hv : v ≤ 64) (a : BitVec w) : (a.cast h).setWidth v = a.signExtend v := by
  subst h; exact trunc _ hv
theorem ofWidthU {v : Nat} (h : w = 64) (a : BitVec w) : (a.cast h).setWidth v = BitVec.ofNat v a.toNat := by
  subst h; simp
/-- To the platform's width. -/
theorem toWidthS (h : w = 64) (a : BitVec v) : a.signExtend 64 = (a.signExtend w).cast h := by subst h; simp
theorem toWidthU (h : w = 64) (a : BitVec v) : a.setWidth 64 = (BitVec.ofNat w a.toNat).cast h := by subst h; simp
theorem toWidthLT (h : w = 64) (a : BitVec v) (hl : a.toNat < 2 ^ w) : a.setWidth 64 = (BitVec.ofNatLT a.toNat hl).cast h := by
  subst h; apply BitVec.eq_of_toNat_eq; simp; exact hl
theorem ofWidthLT (h : w = 64) (a : BitVec w) (hl : a.toNat < 2 ^ 64) : a.cast h = BitVec.ofNatLT a.toNat hl := by
  subst h; apply BitVec.eq_of_toNat_eq; simp

section
variable (h : System.Platform.numBits = 64)


theorem lean_usize_add_right (a b : USize) :
    lean_usize_add (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.add a b).toBitVec.cast h) :=
      congrArg some (width2 (fun _ a b => a + b) h _ _)
theorem lean_usize_sub_right (a b : USize) :
    lean_usize_sub (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.sub a b).toBitVec.cast h) :=
      congrArg some (width2 (fun _ a b => a - b) h _ _)
theorem lean_usize_mul_right (a b : USize) :
    lean_usize_mul (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.mul a b).toBitVec.cast h) :=
      congrArg some (width2 (fun _ a b => a * b) h _ _)
theorem lean_usize_land_right (a b : USize) :
    lean_usize_land (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.land a b).toBitVec.cast h) :=
      congrArg some (width2 (fun _ a b => a &&& b) h _ _)
theorem lean_usize_lor_right (a b : USize) :
    lean_usize_lor (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.lor a b).toBitVec.cast h) :=
      congrArg some (width2 (fun _ a b => a ||| b) h _ _)
theorem lean_usize_xor_right (a b : USize) :
    lean_usize_xor (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.xor a b).toBitVec.cast h) :=
      congrArg some (width2 (fun _ a b => a ^^^ b) h _ _)
theorem lean_usize_neg_right (a : USize) :
    lean_usize_neg (a.toBitVec.cast h) = some ((USize.neg a).toBitVec.cast h) := congrArg some (width1 (fun _ a => -a) h _)
theorem lean_usize_complement_right (a : USize) :
    lean_usize_complement (a.toBitVec.cast h) = some ((USize.complement a).toBitVec.cast h) := congrArg some (width1 (fun _ a => ~~~a) h _)
theorem lean_usize_div_right (a b : USize) :
    lean_usize_div (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.div a b).toBitVec.cast h) :=
      (udiv_seq _ _).trans (congrArg some (width2 (fun _ a b => a.udiv b) h _ _))
theorem byLiteral.lean_usize_div_right (a b : USize) :
    byLiteral.lean_usize_div (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.div a b).toBitVec.cast h) :=
      (udiv_literal (by decide) _ _).trans (congrArg some (width2 (fun _ a b => a.udiv b) h _ _))
theorem lean_usize_mod_right (a b : USize) :
    lean_usize_mod (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.mod a b).toBitVec.cast h) :=
      (urem_seq _ _).trans (congrArg some (width2 (fun _ a b => a.umod b) h _ _))
theorem byLiteral.lean_usize_mod_right (a b : USize) :
    byLiteral.lean_usize_mod (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.mod a b).toBitVec.cast h) :=
      (urem_literal (by decide) _ _).trans (congrArg some (width2 (fun _ a b => a.umod b) h _ _))
theorem lean_usize_shift_left_right (a b : USize) :
    lean_usize_shift_left (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.shiftLeft a b).toBitVec.cast h) :=
      congrArg some (width2 (fun w a b => a <<< b.umod (BitVec.ofNat w w)) h _ _)
theorem lean_usize_shift_right_right (a b : USize) :
    lean_usize_shift_right (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.shiftRight a b).toBitVec.cast h) :=
      congrArg some (width2 (fun w a b => a >>> b.umod (BitVec.ofNat w w)) h _ _)
theorem lean_usize_log2_right (a : USize) :
    lean_usize_log2 (a.toBitVec.cast h) = some ((USize.log2 a).toBitVec.cast h) :=
      by exact congrArg some (log2_seq (by decide) _ _ (by rw [BitVec.toNat_cast, BitVec.toNat_cast]; rfl))
theorem lean_usize_dec_eq_right (a b : USize) :
    lean_usize_dec_eq (a.toBitVec.cast h) (b.toBitVec.cast h) = some (bit (@decide _ (USize.decEq a b))) :=
      by refine congrArg some (congrArg bit ((width2'
    (fun _ a b => a == b) h _ _).trans ?_)); rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]; exact USize.toBitVec_inj
theorem lean_usize_dec_lt_right (a b : USize) :
    lean_usize_dec_lt (a.toBitVec.cast h) (b.toBitVec.cast h) = some (bit (@decide _ (USize.decLt a b))) :=
      by refine congrArg some (congrArg bit ((width2'
    (fun _ a b => a.ult b) h _ _).trans ?_)); rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp [BitVec.ult]; exact Iff.rfl
theorem lean_usize_dec_le_right (a b : USize) :
    lean_usize_dec_le (a.toBitVec.cast h) (b.toBitVec.cast h) = some (bit (@decide _ (USize.decLe a b))) :=
      by refine congrArg some (congrArg bit ((width2'
    (fun _ a b => a.ule b) h _ _).trans ?_)); rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp [BitVec.ule]; exact Iff.rfl
theorem lean_usize_to_uint8_right (a : USize) :
    lean_usize_to_uint8 (a.toBitVec.cast h) = some a.toUInt8.toBitVec := congrArg some (ofWidthU h _)
theorem lean_usize_to_uint16_right (a : USize) :
    lean_usize_to_uint16 (a.toBitVec.cast h) = some a.toUInt16.toBitVec := congrArg some (ofWidthU h _)
theorem lean_usize_to_uint32_right (a : USize) :
    lean_usize_to_uint32 (a.toBitVec.cast h) = some a.toUInt32.toBitVec := congrArg some (ofWidthU h _)
theorem lean_usize_to_uint64_right (a : USize) :
    lean_usize_to_uint64 (a.toBitVec.cast h) = some a.toUInt64.toBitVec := congrArg some (ofWidthLT h _ _)
theorem lean_bool_to_usize_right (b : Bool) :
    lean_bool_to_usize (bit b) = some (b.toUSize.toBitVec.cast h) :=
      by cases b; exact congrArg some (width0 (fun w => BitVec.ofNat w 0) h); exact congrArg some (width0 (fun w => BitVec.ofNat w 1) h)

theorem lean_isize_add_right (a b : ISize) :
    lean_isize_add (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.add a b).toBitVec.cast h) :=
      congrArg some (width2 (fun _ a b => a + b) h _ _)
theorem lean_isize_sub_right (a b : ISize) :
    lean_isize_sub (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.sub a b).toBitVec.cast h) :=
      congrArg some (width2 (fun _ a b => a - b) h _ _)
theorem lean_isize_mul_right (a b : ISize) :
    lean_isize_mul (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.mul a b).toBitVec.cast h) :=
      congrArg some (width2 (fun _ a b => a * b) h _ _)
theorem lean_isize_land_right (a b : ISize) :
    lean_isize_land (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.land a b).toBitVec.cast h) :=
      congrArg some (width2 (fun _ a b => a &&& b) h _ _)
theorem lean_isize_lor_right (a b : ISize) :
    lean_isize_lor (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.lor a b).toBitVec.cast h) :=
      congrArg some (width2 (fun _ a b => a ||| b) h _ _)
theorem lean_isize_xor_right (a b : ISize) :
    lean_isize_xor (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.xor a b).toBitVec.cast h) :=
      congrArg some (width2 (fun _ a b => a ^^^ b) h _ _)
theorem lean_isize_neg_right (a : ISize) :
    lean_isize_neg (a.toBitVec.cast h) = some ((ISize.neg a).toBitVec.cast h) := congrArg some (width1 (fun _ a => -a) h _)
theorem lean_isize_complement_right (a : ISize) :
    lean_isize_complement (a.toBitVec.cast h) = some ((ISize.complement a).toBitVec.cast h) := congrArg some (width1 (fun _ a => ~~~a) h _)
theorem lean_isize_div_right (a b : ISize) :
    lean_isize_div (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.div a b).toBitVec.cast h) :=
      (sdiv_seq (by decide) _ _).trans (congrArg some (width2 (fun _ a b => a.sdiv b) h _ _))
theorem byLiteral.lean_isize_div_right (a b : ISize) :
    byLiteral.lean_isize_div (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.div a b).toBitVec.cast h) :=
      (sdiv_literal (by decide) _ _ rfl).trans (congrArg some (width2 (fun _ a b => a.sdiv b) h _ _))
theorem lean_isize_mod_right (a b : ISize) :
    lean_isize_mod (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.mod a b).toBitVec.cast h) :=
      (srem_seq (by decide) _ _).trans (congrArg some (width2 (fun _ a b => a.srem b) h _ _))
theorem byLiteral.lean_isize_mod_right (a b : ISize) :
    byLiteral.lean_isize_mod (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.mod a b).toBitVec.cast h) :=
      (srem_literal (by decide) _ _ rfl).trans (congrArg some (width2 (fun _ a b => a.srem b) h _ _))
theorem lean_isize_shift_left_right (a b : ISize) :
    lean_isize_shift_left (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.shiftLeft a b).toBitVec.cast h) :=
      congrArg some ((shl_smod (k := 6) rfl (by decide) _ _).trans (width2 (fun w a b => a <<< b.smod (BitVec.ofNat w w)) h _ _))
theorem lean_isize_shift_right_right (a b : ISize) :
    lean_isize_shift_right (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.shiftRight a b).toBitVec.cast h) :=
      congrArg some ((sshr_smod (k := 6) rfl (by decide) _ _).trans (width2 (fun w a b => a.sshiftRight' (b.smod
    (BitVec.ofNat w w))) h _ _))
theorem lean_isize_abs_right (a : ISize) :
    lean_isize_abs (a.toBitVec.cast h) = some ((ISize.abs a).toBitVec.cast h) :=
      congrArg some ((abs_seq _).trans (width1 (fun _ a => a.abs) h _))
theorem lean_isize_dec_eq_right (a b : ISize) :
    lean_isize_dec_eq (a.toBitVec.cast h) (b.toBitVec.cast h) = some (bit (@decide _ (ISize.decEq a b))) :=
      by refine congrArg some (congrArg bit ((width2'
    (fun _ a b => a == b) h _ _).trans ?_)); rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]; exact ISize.toBitVec_inj
theorem lean_isize_dec_lt_right (a b : ISize) :
    lean_isize_dec_lt (a.toBitVec.cast h) (b.toBitVec.cast h) = some (bit (@decide _ (ISize.decLt a b))) :=
      by refine congrArg some (congrArg bit ((width2'
    (fun _ a b => a.slt b) h _ _).trans ?_)); rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact Iff.rfl
theorem lean_isize_dec_le_right (a b : ISize) :
    lean_isize_dec_le (a.toBitVec.cast h) (b.toBitVec.cast h) = some (bit (@decide _ (ISize.decLe a b))) :=
      by refine congrArg some (congrArg bit ((width2'
    (fun _ a b => a.sle b) h _ _).trans ?_)); rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact Iff.rfl
theorem lean_isize_to_int8_right (a : ISize) :
    lean_isize_to_int8 (a.toBitVec.cast h) = some a.toInt8.toBitVec := congrArg some (ofWidthS h (by decide) _)
theorem lean_isize_to_int16_right (a : ISize) :
    lean_isize_to_int16 (a.toBitVec.cast h) = some a.toInt16.toBitVec := congrArg some (ofWidthS h (by decide) _)
theorem lean_isize_to_int32_right (a : ISize) :
    lean_isize_to_int32 (a.toBitVec.cast h) = some a.toInt32.toBitVec := congrArg some (ofWidthS h (by decide) _)
theorem lean_isize_to_int64_right (a : ISize) :
    lean_isize_to_int64 (a.toBitVec.cast h) = some a.toInt64.toBitVec :=
      congrArg some ((BitVec.setWidth_eq _).symm.trans (ofWidthS h (by decide) _))
theorem lean_bool_to_isize_right (b : Bool) :
    lean_bool_to_isize (bit b) = some (b.toISize.toBitVec.cast h) :=
      by cases b; exact congrArg some (width0 (fun w => BitVec.ofNat w 0) h); exact congrArg some (width0 (fun w => BitVec.ofNat w 1) h)

theorem lean_uint8_to_usize_right (a : UInt8) :
    lean_uint8_to_usize a.toBitVec = some (a.toUSize.toBitVec.cast h) := congrArg some (toWidthLT h _ _)
theorem lean_uint16_to_usize_right (a : UInt16) :
    lean_uint16_to_usize a.toBitVec = some (a.toUSize.toBitVec.cast h) := congrArg some (toWidthLT h _ _)
theorem lean_uint32_to_usize_right (a : UInt32) :
    lean_uint32_to_usize a.toBitVec = some (a.toUSize.toBitVec.cast h) := congrArg some (toWidthLT h _ _)
theorem lean_uint64_to_usize_right (a : UInt64) :
    lean_uint64_to_usize a.toBitVec = some (a.toUSize.toBitVec.cast h) := congrArg some ((BitVec.setWidth_eq _).symm.trans (toWidthU h _))
theorem lean_int8_to_isize_right (a : Int8) :
    lean_int8_to_isize a.toBitVec = some (a.toISize.toBitVec.cast h) := congrArg some (toWidthS h _)
theorem lean_int16_to_isize_right (a : Int16) :
    lean_int16_to_isize a.toBitVec = some (a.toISize.toBitVec.cast h) := congrArg some (toWidthS h _)
theorem lean_int32_to_isize_right (a : Int32) :
    lean_int32_to_isize a.toBitVec = some (a.toISize.toBitVec.cast h) := congrArg some (toWidthS h _)
theorem lean_int64_to_isize_right (a : Int64) :
    lean_int64_to_isize a.toBitVec = some (a.toISize.toBitVec.cast h) := congrArg some ((BitVec.signExtend_eq _).symm.trans (toWidthS h _))

end

/-! ### Small numbers

A natural number below 2^63, and an integer of 32 bits, is the word that holds it with a last bit 1. Any other one is an object, whose
address is even: for that the instructions call the runtime, whose answer is `big` here. -/

def box (n : Nat) : BitVec 64 := BitVec.ofNat 64 (2 * n + 1)
def boxInt (i : Int) : BitVec 64 := box (i % 2 ^ 32).toNat
def IsObject (v : BitVec 64) : Prop := v.toNat % 2 = 0

theorem toNat_box {n : Nat} (h : n < 2 ^ 63) : (box n).toNat = 2 * n + 1 := by
  rw [box, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem last_bit (v : BitVec 64) : (band v (iconst 64 0x1) != 0) = decide (v.toNat % 2 = 1) := by
  have : (band v (iconst 64 0x1)).toNat = v.toNat % 2 := by
    simp only [band, iconst, BitVec.toNat_and]
    exact Nat.and_one_is_mod _
  rw [bne, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
  rw [← BitVec.toNat_inj, this]
  show ¬ v.toNat % 2 = 0 ↔ _
  omega

theorem box_last {n : Nat} (h : n < 2 ^ 63) : (band (box n) (iconst 64 0x1) != 0) = true := by
  rw [last_bit, toNat_box h]; simp

theorem object_last {v : BitVec 64} (h : IsObject v) : (band v (iconst 64 0x1) != 0) = false := by
  rw [last_bit]; simp [IsObject] at h ⊢; omega

theorem unbox {n : Nat} (h : n < 2 ^ 63) : ushr (box n) (iconst 64 0x1) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  show (box n).toNat >>> 1 = _
  rw [toNat_box h, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

theorem box_of (v : BitVec 64) : bor (ishl v (iconst 64 0x1)) (iconst 64 0x1) = box v.toNat := by
  apply BitVec.eq_of_toNat_eq
  have h : (ishl v (iconst 64 0x1)).toNat = 2 * (v.toNat % 2 ^ 63) := by
    show (v <<< 1).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [bor, BitVec.toNat_or, h]
  show 2 * (v.toNat % 2 ^ 63) ||| 1 = _
  rw [box, BitVec.toNat_ofNat]
  have h2 : 2 * (v.toNat % 2 ^ 63) ||| 1 = 2 * (v.toNat % 2 ^ 63) + 1 := by
    have := (Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) (v.toNat % 2 ^ 63)).symm
    simpa using this
  rw [h2]
  omega

/-! ### From and to natural numbers and integers

Where a number is an object, the instructions ask the runtime about it (`big`), which is taken to give Lean's answer. -/

def IsSmallInt (i : Int) : Prop := -2 ^ 31 ≤ i ∧ i < 2 ^ 31
instance (i : Int) : Decidable (IsSmallInt i) := inferInstanceAs (Decidable (_ ∧ _))

/-- `v` is `n`'s word, or the address of an object that holds it, about which `asked` says what the runtime gives. (A small number is in
an object where a program put it there, by `unsafeCast`.) -/
def NatAt (n : Nat) (v : BitVec 64) (asked : Prop) : Prop := n < 2 ^ 63 ∧ v = box n ∨ IsObject v ∧ asked
def IntAt (i : Int) (v : BitVec 64) (asked : Prop) : Prop := IsSmallInt i ∧ v = boxInt i ∨ IsObject v ∧ asked

theorem narrow {v : Nat} (hv : v ≤ 64) (n : Nat) : ireduce v (BitVec.ofNat 64 n) = BitVec.ofNat v n := by
  apply BitVec.eq_of_toNat_eq
  simp only [ireduce, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hv)

/-- The 32 bits of a small integer. -/
theorem int_bits {i : Int} (h : -2 ^ 31 ≤ i) (h' : i < 2 ^ 31) :
    sextend 64 (ireduce 32 (ushr (boxInt i) (iconst 64 0x1))) = BitVec.ofInt 64 i := by
  have hn : (i % 2 ^ 32).toNat < 2 ^ 32 := by omega
  rw [boxInt, unbox (by omega), narrow (by decide)]
  apply BitVec.eq_of_toInt_eq
  rw [sextend, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofNat', BitVec.toInt_ofInt]
  simp only [Int.bmod_def]
  omega

theorem boxInt_last (i : Int) : (band (boxInt i) (iconst 64 0x1) != 0) = true := box_last (by omega)

/-- `of_nat`: the runtime is asked only about an object. -/
theorem from_nat {w : Nat} (hw : w ≤ 64) (big : BitVec 64 → BitVec w) (n : Nat) (v : BitVec 64)
    (hv : NatAt n v (big v = BitVec.ofNat w n)) :
    (if (band v (iconst 64 0x1) != 0) = true then some (ireduce w (ushr v (iconst 64 0x1))) else some (big v)) = some
    (BitVec.ofNat w n) := by
  rcases hv with ⟨hn, rfl⟩ | ⟨ho, hb⟩
  · rw [box_last hn, unbox hn, narrow hw]; rfl
  · rw [object_last ho, hb]; rfl

theorem from_int {w : Nat} (hw : w ≤ 64) (big : BitVec 64 → BitVec w) (i : Int) (v : BitVec 64)
    (hv : IntAt i v (big v = BitVec.ofInt w i)) :
    (if (band v (iconst 64 0x1) != 0) = true then some (ireduce w (sextend 64 (ireduce 32 (ushr v (iconst 64 0x1))))) else some (big v)) =
      some (BitVec.ofInt w i) := by
  rcases hv with ⟨hn, rfl⟩ | ⟨ho, hb⟩
  · rw [boxInt_last, int_bits hn.1 hn.2]
    refine congrArg some ?_
    apply BitVec.eq_of_toNat_eq
    rw [ireduce, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have hd : ((2 ^ w : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := by exact_mod_cast Nat.pow_dvd_pow 2 hw
    have hp : (0 : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos w
    apply Int.natCast_inj.mp
    rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
      Int.emod_emod_of_dvd _ hd]
  · rw [object_last ho, hb]; rfl

theorem reduce_same (a : BitVec 64) : ireduce 64 a = a := BitVec.setWidth_eq a

theorem box_small {w : Nat} (hw : w ≤ 32) (a : BitVec w) :
    bor (ishl (uextend 64 a) (iconst 64 0x1)) (iconst 64 0x1) = box a.toNat := by
  rw [box_of, uextend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem to_int {big : BitVec 64 → BitVec 64} (a : BitVec 64) (i : Int) (ha : a.toInt = i) (hb : ¬ IsSmallInt i → big a = r) :
    (if (band (icmp_sge a (iconst 64 0xffffffff80000000)) (icmp_sle a (iconst 64 0x7fffffff)) != 0) = true then
      some (bor (ishl (uextend 64 (ireduce 32 a)) (iconst 64 0x1)) (iconst 64 0x1)) else some (big a)) =
      some (if IsSmallInt i then boxInt i else r) := by
  subst ha
  have hc : (band (icmp_sge a (iconst 64 0xffffffff80000000)) (icmp_sle a (iconst 64 0x7fffffff)) != 0) =
      decide (IsSmallInt a.toInt) := by
    rw [icmp_sge, icmp_sle, bit_and, bit_ne, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, BitVec.sle_iff_toInt_le, decide_eq_true_eq]
    have e1 : (iconst 64 0xffffffff80000000).toInt = -2 ^ 31 := by decide
    have e2 : (iconst 64 0x7fffffff).toInt = 2 ^ 31 - 1 := by decide
    rw [e1, e2, IsSmallInt]; omega
  rw [hc]
  by_cases hs : IsSmallInt a.toInt
  · simp only [hs, decide_true, ↓reduceIte]
    refine congrArg some ?_
    rw [box_small (by decide), boxInt]
    refine congrArg box ?_
    rw [ireduce, BitVec.toNat_setWidth]
    have := toInt_mod a
    obtain ⟨h1, h2⟩ := hs
    omega
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, hb hs]

theorem from_nat64 (big : BitVec 64 → BitVec 64) (n : Nat) (v : BitVec 64) (hv : NatAt n v (big v = BitVec.ofNat 64 n)) :
    (if (band v (iconst 64 0x1) != 0) = true then some (ushr v (iconst 64 0x1)) else some (big v)) = some (BitVec.ofNat 64 n) := by
  rw [← from_nat (Nat.le_refl 64) big n v hv, reduce_same]

theorem from_int64 (big : BitVec 64 → BitVec 64) (i : Int) (v : BitVec 64) (hv : IntAt i v (big v = BitVec.ofInt 64 i)) :
    (if (band v (iconst 64 0x1) != 0) = true then some (sextend 64 (ireduce 32 (ushr v (iconst 64 0x1)))) else some (big v)) =
      some (BitVec.ofInt 64 i) := by
  rw [← from_int (Nat.le_refl 64) big i v hv, reduce_same]

theorem to_nat {big : BitVec 64 → BitVec 64} (a : BitVec 64) (n : Nat) (ha : a.toNat = n) (hb : ¬ n < 2 ^ 63 → big a = r) :
    (if (icmp_sge a (iconst 64 0) != 0) = true then some (bor (ishl a (iconst 64 0x1)) (iconst 64 0x1)) else some (big a)) =
      some (if n < 2 ^ 63 then box n else r) := by
  subst ha
  have hc : (icmp_sge a (iconst 64 0) != 0) = decide (a.toNat < 2 ^ 63) := by
    rw [icmp_sge, bit_ne, Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, decide_eq_true_eq]
    have e : (iconst 64 0).toInt = 0 := by decide
    rw [e, BitVec.toInt_eq_toNat_cond]
    have := a.isLt
    split <;> omega
  rw [hc, box_of]
  by_cases hs : a.toNat < 2 ^ 63
  · simp [hs]
  · simp [hs, hb hs]

/-- An integer of at most 32 bits is small, always. -/
theorem to_int_narrow {w : Nat} (hw : w ≤ 32) (a : BitVec w) :
    bor (ishl (uextend 64 (sextend 32 a)) (iconst 64 0x1)) (iconst 64 0x1) = boxInt a.toInt := by
  have ht : (sextend 32 a).toInt = a.toInt := BitVec.toInt_signExtend_of_le hw
  have hm := toInt_mod (sextend 32 a)
  rw [box_small (by decide), boxInt, ← ht, hm]
  rfl

/-! Where the generator knows something of the operand, it leaves out what it needn't ask: the test of the top bit of a word whose top bit is
clear (`ofMasked`: here a mask cleared it), and the shift that takes a number out of its box where this code has just put it there
(`ofBoxed`). -/

/-- A box made of the word `a` here: its last bit is set, whatever `a` is. -/
def boxed (a : BitVec 64) : BitVec 64 := bor (ishl a (iconst 64 0x1)) (iconst 64 0x1)

theorem boxed_last (a : BitVec 64) : (band (boxed a) (iconst 64 0x1) != 0) = true := by
  rw [boxed, box_of, last_bit, box, BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

theorem from_boxed {small big : Option (BitVec w)} (a : BitVec 64) :
    (if (band (boxed a) (iconst 64 0x1) != 0) = true then small else big) = small := by
  rw [boxed_last]; rfl

/-- The 32 bits of a small integer's box. -/
theorem int_of_box {w : Nat} (hw : w ≤ 32) (a : BitVec 64) :
    ireduce w (sextend 64 (ireduce 32 a)) = BitVec.ofInt w (ireduce 32 a).toInt := by
  apply BitVec.eq_of_toNat_eq
  have hs : (sextend 64 (ireduce 32 a)).toInt = (ireduce 32 a).toInt := BitVec.toInt_signExtend_of_le (by decide)
  rw [ireduce, BitVec.toNat_setWidth, BitVec.toNat_ofInt, ← hs]
  have hd : ((2 ^ w : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := by exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
  have hp : (0 : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos w
  have hm := toInt_mod (sextend 64 (ireduce 32 a))
  apply Int.natCast_inj.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.natCast_emod, ← hm]
  exact Int.emod_emod_of_dvd _ hd

theorem int_of_box64 (a : BitVec 64) : sextend 64 (ireduce 32 a) = BitVec.ofInt 64 (ireduce 32 a).toInt := rfl

/-! What `Translator::top_bit_clear_at` answers yes for: a number below 2^63, a narrower word, a word that is masked by such a one, and one
shifted right by at least a bit. -/

theorem clear_iconst {n : Nat} (h : n < 2 ^ 63) : (iconst 64 n).toNat < 2 ^ 63 := by
  rw [iconst, BitVec.toNat_ofNat]; omega

theorem clear_uextend {w : Nat} (hw : w ≤ 32) (a : BitVec w) : (uextend 64 a).toNat < 2 ^ 63 := by
  have := a.isLt
  have := Nat.pow_le_pow_right (n := 2) (by decide) hw
  rw [uextend, BitVec.toNat_setWidth]
  omega

theorem clear_band {a b : BitVec 64} (h : a.toNat < 2 ^ 63 ∨ b.toNat < 2 ^ 63) : (band a b).toNat < 2 ^ 63 := by
  rw [band, BitVec.toNat_and]
  rcases h with h | h
  · exact Nat.lt_of_le_of_lt Nat.and_le_left h
  · exact Nat.lt_of_le_of_lt Nat.and_le_right h

theorem clear_ushr (a c : BitVec 64) (hc : c.toNat % 64 ≠ 0) : (ushr a c).toNat < 2 ^ 63 := by
  rw [ushr, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ c.toNat % 64 by omega)
  have := a.isLt
  omega

/-- A word whose top bit is clear, in its box without a test. -/
theorem small_box {a : BitVec 64} (h : a.toNat < 2 ^ 63) :
    bor (ishl a (iconst 64 0x1)) (iconst 64 0x1) = (if a.toNat < 2 ^ 63 then box a.toNat else r) := by
  rw [box_of]; simp [h]

theorem lean_uint8_of_nat_right (big : BitVec 64 → BitVec 8) (n : Nat) (v : BitVec 64) (hv : NatAt n v (big v = BitVec.ofNat 8 n)) :
    lean_uint8_of_nat big v = some (UInt8.ofNat n).toBitVec := (from_nat (by decide) big n v hv)
theorem ofBoxed.lean_uint8_of_nat_right (big : BitVec 64 → BitVec 8) (n : Nat) :
    ofBoxed.lean_uint8_of_nat big (BitVec.ofNat 64 n) = some (UInt8.ofNat n).toBitVec := (from_boxed _).trans (congrArg some (narrow (by decide) n))
theorem lean_uint8_to_nat_right (a : UInt8) : lean_uint8_to_nat a.toBitVec = some (box a.toNat) := congrArg some (box_small (by decide) _)
theorem lean_uint16_of_nat_right (big : BitVec 64 → BitVec 16) (n : Nat) (v : BitVec 64) (hv : NatAt n v (big v = BitVec.ofNat 16 n)) :
    lean_uint16_of_nat big v = some (UInt16.ofNat n).toBitVec := (from_nat (by decide) big n v hv)
theorem ofBoxed.lean_uint16_of_nat_right (big : BitVec 64 → BitVec 16) (n : Nat) :
    ofBoxed.lean_uint16_of_nat big (BitVec.ofNat 64 n) = some (UInt16.ofNat n).toBitVec := (from_boxed _).trans (congrArg some (narrow (by decide) n))
theorem lean_uint16_to_nat_right (a : UInt16) :
    lean_uint16_to_nat a.toBitVec = some (box a.toNat) := congrArg some (box_small (by decide) _)
theorem lean_uint32_of_nat_right (big : BitVec 64 → BitVec 32) (n : Nat) (v : BitVec 64) (hv : NatAt n v (big v = BitVec.ofNat 32 n)) :
    lean_uint32_of_nat big v = some (UInt32.ofNat n).toBitVec := (from_nat (by decide) big n v hv)
theorem ofBoxed.lean_uint32_of_nat_right (big : BitVec 64 → BitVec 32) (n : Nat) :
    ofBoxed.lean_uint32_of_nat big (BitVec.ofNat 64 n) = some (UInt32.ofNat n).toBitVec := (from_boxed _).trans (congrArg some (narrow (by decide) n))
theorem lean_uint32_to_nat_right (a : UInt32) :
    lean_uint32_to_nat a.toBitVec = some (box a.toNat) := congrArg some (box_small (by decide) _)
theorem lean_uint64_of_nat_right (big : BitVec 64 → BitVec 64) (n : Nat) (v : BitVec 64) (hv : NatAt n v (big v = BitVec.ofNat 64 n)) :
    lean_uint64_of_nat big v = some (UInt64.ofNat n).toBitVec := (from_nat64 big n v hv)
theorem ofBoxed.lean_uint64_of_nat_right (big : BitVec 64 → BitVec 64) (n : Nat) :
    ofBoxed.lean_uint64_of_nat big (BitVec.ofNat 64 n) = some (UInt64.ofNat n).toBitVec := from_boxed _
theorem lean_uint64_to_nat_right (big : BitVec 64 → BitVec 64) (a : UInt64) (r : BitVec 64) (hb : ¬ a.toNat < 2 ^ 63 → big a.toBitVec = r) :
    lean_uint64_to_nat big a.toBitVec = some (if a.toNat < 2 ^ 63 then box a.toNat else r) := to_nat _ _ rfl hb
theorem ofMasked.lean_uint64_to_nat_right (a : UInt64) (r : BitVec 64) :
    let m := a &&& 0x7fffffffffffffff
    ofMasked.lean_uint64_to_nat a.toBitVec = some (if m.toNat < 2 ^ 63 then box m.toNat else r) :=
      congrArg some (small_box (clear_band (.inr (by decide))))
theorem lean_usize_of_nat_right (h : System.Platform.numBits = 64) (big : BitVec 64 → BitVec 64) (n : Nat) (v : BitVec 64)
    (hv : NatAt n v (big v = BitVec.ofNat 64 n)) :
    lean_usize_of_nat big v = some ((USize.ofNat n).toBitVec.cast h) :=
      (from_nat64 big n v hv).trans (congrArg some (width0 (fun w => BitVec.ofNat w n) h))
theorem ofBoxed.lean_usize_of_nat_right (h : System.Platform.numBits = 64) (big : BitVec 64 → BitVec 64) (n : Nat) :
    ofBoxed.lean_usize_of_nat big (BitVec.ofNat 64 n) = some ((USize.ofNat n).toBitVec.cast h) :=
      (from_boxed _).trans (congrArg some (width0 (fun w => BitVec.ofNat w n) h))
theorem lean_usize_to_nat_right (h : System.Platform.numBits = 64) (big : BitVec 64 → BitVec 64) (a : USize) (r : BitVec 64)
    (hb : ¬ a.toNat < 2 ^ 63 → big (a.toBitVec.cast h) = r) :
    lean_usize_to_nat big (a.toBitVec.cast h) = some (if a.toNat < 2 ^ 63 then box a.toNat else r) := to_nat _ _ (BitVec.toNat_cast _ _) hb
theorem ofMasked.lean_usize_to_nat_right (h : System.Platform.numBits = 64) (a m : USize) (r : BitVec 64)
    (hm : m.toBitVec.cast h = band (a.toBitVec.cast h) (iconst 64 0x7fffffffffffffff)) :
    ofMasked.lean_usize_to_nat (a.toBitVec.cast h) = some (if m.toNat < 2 ^ 63 then box m.toNat else r) := by
  have e : m.toNat = (band (a.toBitVec.cast h) (iconst 64 0x7fffffffffffffff)).toNat := by rw [← hm, BitVec.toNat_cast]; rfl
  rw [e]
  exact congrArg some (small_box (clear_band (.inr (by decide))))
theorem lean_int8_of_nat_right (big : BitVec 64 → BitVec 8) (n : Nat) (v : BitVec 64) (hv : NatAt n v (big v = BitVec.ofNat 8 n)) :
    lean_int8_of_nat big v = some (Int8.ofNat n).toBitVec := (from_nat (by decide) big n v hv)
theorem ofBoxed.lean_int8_of_nat_right (big : BitVec 64 → BitVec 8) (n : Nat) :
    ofBoxed.lean_int8_of_nat big (BitVec.ofNat 64 n) = some (Int8.ofNat n).toBitVec := (from_boxed _).trans (congrArg some (narrow (by decide) n))
theorem lean_int8_of_int_right (big : BitVec 64 → BitVec 8) (i : Int) (v : BitVec 64) (hv : IntAt i v (big v = BitVec.ofInt 8 i)) :
    lean_int8_of_int big v = some (Int8.ofInt i).toBitVec := (from_int (by decide) big i v hv)
theorem ofBoxed.lean_int8_of_int_right (big : BitVec 64 → BitVec 8) (a : BitVec 64) :
    ofBoxed.lean_int8_of_int big a = some (Int8.ofInt (ireduce 32 a).toInt).toBitVec := (from_boxed _).trans (congrArg some (int_of_box (by decide) a))
theorem lean_int8_to_int_right (a : Int8) :
    lean_int8_to_int a.toBitVec = some (boxInt a.toInt) := congrArg some (to_int_narrow (by decide) _)
theorem lean_int16_of_nat_right (big : BitVec 64 → BitVec 16) (n : Nat) (v : BitVec 64) (hv : NatAt n v (big v = BitVec.ofNat 16 n)) :
    lean_int16_of_nat big v = some (Int16.ofNat n).toBitVec := (from_nat (by decide) big n v hv)
theorem ofBoxed.lean_int16_of_nat_right (big : BitVec 64 → BitVec 16) (n : Nat) :
    ofBoxed.lean_int16_of_nat big (BitVec.ofNat 64 n) = some (Int16.ofNat n).toBitVec := (from_boxed _).trans (congrArg some (narrow (by decide) n))
theorem lean_int16_of_int_right (big : BitVec 64 → BitVec 16) (i : Int) (v : BitVec 64) (hv : IntAt i v (big v = BitVec.ofInt 16 i)) :
    lean_int16_of_int big v = some (Int16.ofInt i).toBitVec := (from_int (by decide) big i v hv)
theorem ofBoxed.lean_int16_of_int_right (big : BitVec 64 → BitVec 16) (a : BitVec 64) :
    ofBoxed.lean_int16_of_int big a = some (Int16.ofInt (ireduce 32 a).toInt).toBitVec := (from_boxed _).trans (congrArg some (int_of_box (by decide) a))
theorem lean_int16_to_int_right (a : Int16) :
    lean_int16_to_int a.toBitVec = some (boxInt a.toInt) := congrArg some (to_int_narrow (by decide) _)
theorem lean_int32_of_nat_right (big : BitVec 64 → BitVec 32) (n : Nat) (v : BitVec 64) (hv : NatAt n v (big v = BitVec.ofNat 32 n)) :
    lean_int32_of_nat big v = some (Int32.ofNat n).toBitVec := (from_nat (by decide) big n v hv)
theorem ofBoxed.lean_int32_of_nat_right (big : BitVec 64 → BitVec 32) (n : Nat) :
    ofBoxed.lean_int32_of_nat big (BitVec.ofNat 64 n) = some (Int32.ofNat n).toBitVec := (from_boxed _).trans (congrArg some (narrow (by decide) n))
theorem lean_int32_of_int_right (big : BitVec 64 → BitVec 32) (i : Int) (v : BitVec 64) (hv : IntAt i v (big v = BitVec.ofInt 32 i)) :
    lean_int32_of_int big v = some (Int32.ofInt i).toBitVec := (from_int (by decide) big i v hv)
theorem ofBoxed.lean_int32_of_int_right (big : BitVec 64 → BitVec 32) (a : BitVec 64) :
    ofBoxed.lean_int32_of_int big a = some (Int32.ofInt (ireduce 32 a).toInt).toBitVec := (from_boxed _).trans (congrArg some (int_of_box (by decide) a))
theorem lean_int32_to_int_right (a : Int32) :
    lean_int32_to_int a.toBitVec = some (boxInt a.toInt) :=
      congrArg some ((congrArg (fun b => bor (ishl (uextend 64 b) (iconst 64 0x1)) (iconst 64 0x1)) (BitVec.signExtend_eq _).symm).trans
    (to_int_narrow (by decide) _))
theorem lean_int64_of_nat_right (big : BitVec 64 → BitVec 64) (n : Nat) (v : BitVec 64) (hv : NatAt n v (big v = BitVec.ofNat 64 n)) :
    lean_int64_of_nat big v = some (Int64.ofNat n).toBitVec := (from_nat64 big n v hv)
theorem ofBoxed.lean_int64_of_nat_right (big : BitVec 64 → BitVec 64) (n : Nat) :
    ofBoxed.lean_int64_of_nat big (BitVec.ofNat 64 n) = some (Int64.ofNat n).toBitVec := from_boxed _
theorem lean_int64_of_int_right (big : BitVec 64 → BitVec 64) (i : Int) (v : BitVec 64) (hv : IntAt i v (big v = BitVec.ofInt 64 i)) :
    lean_int64_of_int big v = some (Int64.ofInt i).toBitVec := (from_int64 big i v hv)
theorem ofBoxed.lean_int64_of_int_right (big : BitVec 64 → BitVec 64) (a : BitVec 64) :
    ofBoxed.lean_int64_of_int big a = some (Int64.ofInt (ireduce 32 a).toInt).toBitVec := (from_boxed _).trans (congrArg some (int_of_box64 a))
theorem lean_int64_to_int_sint_right (big : BitVec 64 → BitVec 64) (a : Int64) (r : BitVec 64)
    (hb : ¬ IsSmallInt a.toInt → big a.toBitVec = r) :
    lean_int64_to_int_sint big a.toBitVec = some (if IsSmallInt a.toInt then boxInt a.toInt else r) := to_int _ _ rfl hb
theorem lean_isize_of_nat_right (h : System.Platform.numBits = 64) (big : BitVec 64 → BitVec 64) (n : Nat) (v : BitVec 64)
    (hv : NatAt n v (big v = BitVec.ofNat 64 n)) :
    lean_isize_of_nat big v = some ((ISize.ofNat n).toBitVec.cast h) :=
      (from_nat64 big n v hv).trans (congrArg some (width0 (fun w => BitVec.ofNat w n) h))
theorem ofBoxed.lean_isize_of_nat_right (h : System.Platform.numBits = 64) (big : BitVec 64 → BitVec 64) (n : Nat) :
    ofBoxed.lean_isize_of_nat big (BitVec.ofNat 64 n) = some ((ISize.ofNat n).toBitVec.cast h) :=
      (from_boxed _).trans (congrArg some (width0 (fun w => BitVec.ofNat w n) h))
theorem lean_isize_of_int_right (h : System.Platform.numBits = 64) (big : BitVec 64 → BitVec 64) (i : Int) (v : BitVec 64)
    (hv : IntAt i v (big v = BitVec.ofInt 64 i)) :
    lean_isize_of_int big v = some ((ISize.ofInt i).toBitVec.cast h) :=
      (from_int64 big i v hv).trans (congrArg some (width0 (fun w => BitVec.ofInt w i) h))
theorem ofBoxed.lean_isize_of_int_right (h : System.Platform.numBits = 64) (big : BitVec 64 → BitVec 64) (a : BitVec 64) :
    ofBoxed.lean_isize_of_int big a = some ((ISize.ofInt (ireduce 32 a).toInt).toBitVec.cast h) :=
      (from_boxed _).trans (congrArg some ((int_of_box64 a).trans (width0 (fun w => BitVec.ofInt w (ireduce 32 a).toInt) h)))
theorem lean_isize_to_int_right (h : System.Platform.numBits = 64) (big : BitVec 64 → BitVec 64) (a : ISize) (r : BitVec 64)
    (hb : ¬ IsSmallInt a.toInt → big (a.toBitVec.cast h) = r) :
    lean_isize_to_int big (a.toBitVec.cast h) = some (if IsSmallInt a.toInt then boxInt a.toInt else r) :=
      to_int _ _ (width1' (fun _ a => BitVec.toInt a) h _) hb


/-! ### Operations on natural numbers

The instructions work on the words as they are, with their last bits set. Where one of the numbers is an object, the runtime is asked about
both, and `r` is its answer. -/

def NatsAt (m n : Nat) (v w r : BitVec 64) (small asked : BitVec 64) : Prop :=
  (m < 2 ^ 63 ∧ v = box m) ∧ (n < 2 ^ 63 ∧ w = box n) ∧ r = small ∨ (IsObject v ∨ IsObject w) ∧ r = asked

/-- The tags of two words are tested at once. -/
theorem both_last (v w : BitVec 64) :
    (band (band v w) (iconst 64 0x1) != 0) = ((band v (iconst 64 0x1) != 0) && (band w (iconst 64 0x1) != 0)) := by
  have h : (band v w).toNat = v.toNat &&& w.toNat := BitVec.toNat_and ..
  rw [last_bit, last_bit, last_bit, h, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  exact Nat.and_mod_two_eq_one

theorem of_two {small : Option (BitVec 64)} {m n : Nat} {v w r s asked : BitVec 64} (h : NatsAt m n v w r s asked)
    (hs : m < 2 ^ 63 → n < 2 ^ 63 → v = box m → w = box n → small = some s) :
    (if (band (band v w) (iconst 64 0x1) != 0) = true then small else some asked) = some r := by
  rw [both_last]
  rcases h with ⟨⟨hm, rfl⟩, ⟨hn, rfl⟩, rfl⟩ | ⟨h | h, rfl⟩
  · rw [box_last hm, box_last hn]; exact hs hm hn rfl rfl
  · rw [object_last h]; rfl
  · rw [object_last h, Bool.and_false]; rfl

/-- Where the first number is small, or the last, only the other one's tag is tested. -/
theorem of_first {small : Option (BitVec 64)} {m n : Nat} {w r s asked : BitVec 64} (hm : m < 2 ^ 63) (h : NatsAt m n (box m) w r s asked)
    (hs : n < 2 ^ 63 → w = box n → small = some s) : (if (band w (iconst 64 0x1) != 0) = true then small else some asked) = some r := by
  rcases h with ⟨_, ⟨hn, rfl⟩, rfl⟩ | ⟨h | h, rfl⟩
  · rw [box_last hn]; exact hs hn rfl
  · exact absurd (box_last hm) (by rw [object_last h]; decide)
  · rw [object_last h]; rfl

theorem of_last {small : Option (BitVec 64)} {m n : Nat} {v r s asked : BitVec 64} (hn : n < 2 ^ 63) (h : NatsAt m n v (box n) r s asked)
    (hs : m < 2 ^ 63 → v = box m → small = some s) : (if (band v (iconst 64 0x1) != 0) = true then small else some asked) = some r := by
  rcases h with ⟨⟨hm, rfl⟩, _, rfl⟩ | ⟨h | h, rfl⟩
  · rw [box_last hm]; exact hs hm rfl
  · rw [object_last h]; rfl
  · exact absurd (box_last hn) (by rw [object_last h]; decide)

/-- And where both are one variable, its tag once. -/
theorem of_itself {small : Option (BitVec 64)} {n : Nat} {v r s asked : BitVec 64} (h : NatsAt n n v v r s asked)
    (hs : n < 2 ^ 63 → v = box n → small = some s) : (if (band v (iconst 64 0x1) != 0) = true then small else some asked) = some r := by
  rcases h with ⟨⟨hn, rfl⟩, _, rfl⟩ | ⟨h | h, rfl⟩
  · rw [box_last hn]; exact hs hn rfl
  · rw [object_last h]; rfl
  · rw [object_last h]; rfl

theorem box_toNat {n : Nat} (h : n < 2 ^ 63) : (box n).toNat = 2 * n + 1 := by rw [box, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The even word below `n`'s, which `n`'s tag is taken off. -/
theorem untagged {n : Nat} {w : BitVec 64} (hw : w.toNat = 2 * n + 1) : (iadd w (iconst 64 0xffffffffffffffff)).toNat = 2 * n := by
  have h1 : (iconst 64 0xffffffffffffffff).toNat = 2 ^ 64 - 1 := by decide
  have := w.isLt
  rw [iadd, BitVec.toNat_add, h1, hw]; omega

theorem sub_small {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    select (usub_overflow v (iadd w (iconst 64 0xffffffffffffffff))).2 (iconst 64 0x1)
      (usub_overflow v (iadd w (iconst 64 0xffffffffffffffff))).1 = box (Nat.sub m n) := by
  have hb : v.toNat = 2 * m + 1 := by rw [hv, box_toNat hm]
  have hu : (iadd w (iconst 64 0xffffffffffffffff)).toNat = 2 * n := untagged (by rw [hw, box_toNat hn])
  have hr : (box (Nat.sub m n)).toNat = 2 * (m - n) + 1 := box_toNat (Nat.lt_of_le_of_lt (Nat.sub_le m n) hm)
  have h1 : (iconst 64 0x1).toNat = 1 := by decide
  generalize iadd w (iconst 64 0xffffffffffffffff) = u at hu
  clear hv hw hn
  apply BitVec.eq_of_toNat_eq
  rw [hr, usub_overflow, select_bit]
  have hc : v.ult u = decide (2 * m + 1 < 2 * n) := by rw [BitVec.ult, hb, hu]
  rw [hc]
  by_cases h : 2 * m + 1 < 2 * n
  · rw [decide_eq_true h]
    show (iconst 64 0x1).toNat = _
    rw [h1]; omega
  · rw [decide_eq_false h]
    show (v - u).toNat = _
    rw [BitVec.toNat_sub, hb, hu]; omega

/-- The same with a comparison, for a machine that can't choose by the borrow. -/
theorem sub_small' {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    select (icmp_uge v w) (iadd (isub v w) (iconst 64 0x1)) (iconst 64 0x1) = box (Nat.sub m n) := by
  have hb : v.toNat = 2 * m + 1 := by rw [hv, box_toNat hm]
  have hu : w.toNat = 2 * n + 1 := by rw [hw, box_toNat hn]
  have hr : (box (Nat.sub m n)).toNat = 2 * (m - n) + 1 := box_toNat (Nat.lt_of_le_of_lt (Nat.sub_le m n) hm)
  have h1 : (iconst 64 0x1).toNat = 1 := by decide
  clear hv hw
  apply BitVec.eq_of_toNat_eq
  rw [hr, icmp_uge, select_bit]
  have hc : w.ule v = decide (2 * n + 1 ≤ 2 * m + 1) := by rw [BitVec.ule, hb, hu]
  rw [hc]
  by_cases h : 2 * n + 1 ≤ 2 * m + 1
  · rw [decide_eq_true h]
    show (iadd (v - w) (iconst 64 0x1)).toNat = _
    rw [iadd, BitVec.toNat_add, BitVec.toNat_sub, hb, hu, h1]; omega
  · rw [decide_eq_false h]
    show (iconst 64 0x1).toNat = _
    rw [h1]; omega

theorem lean_nat_sub_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w r : BitVec 64)
    (h : NatsAt m n v w r (box (Nat.sub m n)) (big v w)) : lean_nat_sub big v w = some r :=
  of_two h fun hm hn hv hw => congrArg some (sub_small hm hn hv hw)
theorem ofSmall.lean_nat_sub_right (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    ofSmall.lean_nat_sub v w = some (box (Nat.sub m n)) := congrArg some (sub_small hm hn hv hw)
theorem ofFirstSmall.lean_nat_sub_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (w r : BitVec 64) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (box (Nat.sub m n)) (big (box m) w)) : ofFirstSmall.lean_nat_sub big (box m) w = some r :=
  of_first hm h fun hn hw => congrArg some (sub_small hm hn rfl hw)
theorem ofLastSmall.lean_nat_sub_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v r : BitVec 64) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (box (Nat.sub m n)) (big v (box n))) : ofLastSmall.lean_nat_sub big v (box n) = some r :=
  of_last hn h fun hm hv => congrArg some (sub_small hm hn hv rfl)
theorem ofItself.lean_nat_sub_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : NatsAt n n v v r (box (Nat.sub n n)) (big v v)) : ofItself.lean_nat_sub big v = some r :=
  of_itself h fun hn hv => congrArg some (sub_small hn hn hv hv)
theorem noBorrow.lean_nat_sub_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w r : BitVec 64)
    (h : NatsAt m n v w r (box (Nat.sub m n)) (big v w)) : noBorrow.lean_nat_sub big v w = some r :=
  of_two h fun hm hn hv hw => congrArg some (sub_small' hm hn hv hw)
theorem noBorrow.ofSmall.lean_nat_sub_right (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    noBorrow.ofSmall.lean_nat_sub v w = some (box (Nat.sub m n)) := congrArg some (sub_small' hm hn hv hw)
theorem noBorrow.ofFirstSmall.lean_nat_sub_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (w r : BitVec 64) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (box (Nat.sub m n)) (big (box m) w)) : noBorrow.ofFirstSmall.lean_nat_sub big (box m) w = some r :=
  of_first hm h fun hn hw => congrArg some (sub_small' hm hn rfl hw)
theorem noBorrow.ofLastSmall.lean_nat_sub_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v r : BitVec 64) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (box (Nat.sub m n)) (big v (box n))) : noBorrow.ofLastSmall.lean_nat_sub big v (box n) = some r :=
  of_last hn h fun hm hv => congrArg some (sub_small' hm hn hv rfl)
theorem noBorrow.ofItself.lean_nat_sub_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : NatsAt n n v v r (box (Nat.sub n n)) (big v v)) : noBorrow.ofItself.lean_nat_sub big v = some r :=
  of_itself h fun hn hv => congrArg some (sub_small' hn hn hv hv)

/-- `lean_uint64_mix_hash` as `lean.h` has it: `k *= m; k ^= k >> 47; k ^= m; h ^= k; h *= m`. (Lean's `mixHash` has no definition.) -/
def mixHash (h k : BitVec 64) : BitVec 64 :=
  let m := 0xc6a4a7935bd1e995#64
  let k := k * m
  let k := k ^^^ (k >>> 47)
  let k := k ^^^ m
  (h ^^^ k) * m

theorem lean_uint64_mix_hash_right (h k : BitVec 64) : lean_uint64_mix_hash h k = some (mixHash h k) := by
  rfl

/-! ## Nothing left out

Each definition of the generator's has a theorem of its name, about it and about the declaration of Lean's that names the C function (`@[extern
"lean_uint8_add"]` stands at `UInt8.add`), and no theorem rests on more than Lean's own axioms. (`mixHash` has no definition in Lean: there
the C function is written down above.) -/

open Lean Elab Command in
run_cmd
  let env ← getEnv
  let written := env.constants.foldStage2 (fun (all : Array (Name × String)) n c =>
    match n, c with
    | .str p s, .defnInfo _ => if s.startsWith "lean_" && p.getRoot == `MachineCode then all.push (n, s) else all
    | _, _ => all) #[]
  let named := env.constants.map₁.fold (fun (all : Std.HashMap String (List Name)) n _ =>
    match getExternNameFor env `c n with
    | some s => all.insert s (n :: all.getD s [])
    | none => all) {}
  for (n, s) in written do
    let proof := n.modifyBase fun
      | .str p s => .str p (s ++ "_right")
      | n => n
    let some (.thmInfo t) := env.find? proof | throwError "no theorem {proof}"
    let about := t.type.getUsedConstants
    unless about.contains n do throwError "{proof} isn't about {n}"
    unless s == "lean_uint64_mix_hash" || (named.getD s []).any about.contains do throwError "{proof} isn't about {named.getD s []}"
    logInfo m!"'{proof}' depends on axioms: {(← collectAxioms proof).toList}"
  unless written.size > 200 do throwError "{written.size} functions"

end MachineCode
