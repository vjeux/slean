import Lean
/-!
# Machine code in place of the functions on numbers and arrays

Where Lean's library names a function of `lean.h` on numbers of a fixed width (`UInt8.add` is `lean_uint8_add`), on natural numbers and
integers, on floating-point numbers, on arrays of bytes and of floating-point numbers, or for a change of an `Array`, slean's code generator
writes a few instructions of Cranelift's in its place (spec 015 FR110, FR114 to FR118), and so it does for each reference count (FR62). This file
says what each of these instructions does, has the instructions of each function as the generator writes them, and proves that they give what Lean's
definition gives, for all operands; of the counts, that they do what `lean.h`'s functions do. So it has those of an object's release some of whose fields go over to the function (FR130).

The part between the two headings below is the generator's: `the_proved_instructions_are_the_generators` (slean-ir) writes it anew from the
code that compiles programs, and fails where this file has something else. So these functions can't change without their proof, and the
table says only where they are:

| here | in the code | as read |
|---|---|---|
| `lean_uint8_add` and the others | `engines/slean-ir/src/jit/ops.rs` `Translator::word_op` | `23a948a8` |
| `lean_uint8_div`, `byLiteral.lean_uint8_div` and the others | `engines/slean-ir/src/jit/ops.rs` `Translator::divide` | `404b6cfe` |
| `divided`, and the machine's own division (`whole`) | `engines/slean-ir/src/jit/ops.rs` `Translator::divide_words` | `2ca420bd` |
| `lean_uint8_to_uint16` and the others | `engines/slean-ir/src/jit/ops.rs` `Translator::convert` | `cf6952c7` |
| `lean_uint64_mix_hash` | `engines/slean-ir/src/jit/ops.rs` `Translator::mix_hash` | `de308f7d` |
| `lean_uint64_to_nat`, `ofMasked.lean_uint64_to_nat`, and `USize`'s | `engines/slean-ir/src/jit/ops.rs` `Translator::usize_to_nat` | `cc53f35f` |
| `clear_iconst`, `clear_uextend`, `clear_band`, `clear_ushr` | `engines/slean-ir/src/jit/mod.rs` `Translator::top_bit_clear_at` | `469db09e` |
| `from_boxed`: what is taken out of a box | `engines/slean-ir/src/jit/ops.rs` `Translator::unbox_small` | `caa13e3e` |
| `boxed` | `engines/slean-ir/src/jit/ops.rs` `Translator::box_usize_small` | `42be9e9f` |
| `lean_float_add`, `lean_float32_minimum_number`, `lean_float_of_bits` and the others | `engines/slean-ir/src/jit/ops.rs` `Translator::float` | `64bc6e5b` |
| `lean_float_to_uint8`, `lean_int64_to_float32`, `lean_float_to_float32` and the others | `engines/slean-ir/src/jit/ops.rs` `Translator::run` | `95d7047c` |
| `lean_byte_array_get`, `lean_float_array_uset`, `lean_sarray_size` and the others | `engines/slean-ir/src/jit/ops.rs` `Translator::scalar_array` | `dd5e5928` |
| `lean_array_set` in every form | `engines/slean-ir/src/jit/ops.rs` `Translator::array_set` | `ed82366e` |
| `lean_array_uset`, `lean_array_fset` | `engines/slean-ir/src/jit/ops.rs` `Translator::array_uset` | `0b63ba7e` |
| `lean_array_swap` in every form | `engines/slean-ir/src/jit/ops.rs` `Translator::array_swap` | `6572b86c` |
| `lean_array_uswap`, `lean_array_fswap` | `engines/slean-ir/src/jit/ops.rs` `Translator::array_uswap` | `c6557b47` |
| `leaves.lean_uint8_mod` and the others | `engines/slean-ir/src/jit/leaves.rs` `Translator::leaves` | `6b176838` |
| `leaves.lean_nat_mod`, `ofSmall.leaves.lean_nat_mod` | `engines/slean-ir/src/jit/leaves.rs` `Translator::nat_leaves` | `9072746d` |
| `Leaves`: the numbers that `leaves` is given | `engines/slean-ir/src/jit/leaves.rs` `Leaves::of` | `b4f0e579` |
| `lean_nat_sub` in every form | `engines/slean-ir/src/jit/ops.rs` `Translator::nat_sub` | `1fa4a244` |
| `lean_nat_add` in every form | `engines/slean-ir/src/jit/ops.rs` `Translator::nat_add` | `25a67086` |
| `inRoom.lean_nat_add` | `engines/slean-ir/src/jit/small.rs` `Translator::sum_in_room` | `314955c9` |
| `lean_nat_mul` in every form | `engines/slean-ir/src/jit/ops.rs` `Translator::nat_mul` | `52c482e4` |
| `lean_nat_div`, `lean_nat_mod`, and where one is known small | `engines/slean-ir/src/jit/ops.rs` `Translator::nat_div_mod` | `07134654` |
| `byPower.lean_nat_div`, `byOther.lean_nat_mod` and the others by a literal | `engines/slean-ir/src/jit/divisor.rs` `Translator::nat_by_literal` | `7fd2ad26` |
| `Divisor`: the numbers that `byOther` is given | `engines/slean-ir/src/jit/divisor.rs` `Divisor::of` | `7e797be0` |
| `lean_nat_land`, `lean_nat_lor`, `lean_nat_lxor` in every form | `engines/slean-ir/src/jit/ops.rs` `Translator::nat_bits` | `928b5019` |
| `lean_nat_shiftr` in every form | `engines/slean-ir/src/jit/ops.rs` `Translator::nat_shr` | `c530d2fd` |
| `lean_nat_pred`, `ofSmall.lean_nat_pred` | `engines/slean-ir/src/jit/ops.rs` `Translator::nat_pred` | `7a37bd61` |
| `lean_nat_dec_eq`, `lean_nat_dec_lt`, `lean_nat_dec_le` in every form | `engines/slean-ir/src/jit/ops.rs` `Translator::cmp_small` | `cd0d6b06` |
| `lean_nat_abs` | `engines/slean-ir/src/jit/ops.rs` `Translator::nat_abs` | `a382fe91` |
| `l_Int_toNat` | `engines/slean-ir/src/jit/ops.rs` `Translator::int_to_nat` | `488f1200` |
| `lean_nat_to_int` | `engines/slean-ir/src/jit/ops.rs` `Translator::nat_to_int` | `ab41cbf5` |
| `lean_int_add`, `lean_int_sub`, `lean_int_mul` | `engines/slean-ir/src/jit/ops.rs` `Translator::small_int` | `8be7f3a5` |
| `lean_int_neg` | `engines/slean-ir/src/jit/ops.rs` `Translator::int_neg` | `f9786058` |
| `lean_int_div`, `lean_int_mod`, `lean_int_ediv`, `lean_int_emod` | `engines/slean-ir/src/jit/ops.rs` `Translator::int_divide` | `2d7c3ccb` |
| `lean_int_dec_lt`, `lean_int_dec_le` | `engines/slean-ir/src/jit/ops.rs` `Translator::int_cmp` | `bf2a73c9` |
| `lean_int_dec_nonneg` | `engines/slean-ir/src/jit/ops.rs` `Translator::int_nonneg` | `6b2c81bc` |
| `lean_inc_n`, `lean_dec`: whether there is a count | `engines/slean-ir/src/jit/mod.rs` `count_of` | `6291f1f9` |
| `lean_inc_n`, `byLiteral.lean_inc_n` | `engines/slean-ir/src/jit/mod.rs` `emit_inc` | `cc7263fe` |
| `lean_dec` | `engines/slean-ir/src/jit/mod.rs` `emit_one_less` | `592b679d` |
| `lean_dec` | `engines/slean-ir/src/jit/mod.rs` `emit_dec` | `6259c8f1` |
| `ofTwo.lean_dec_ref_known` and the others | `engines/slean-ir/src/jit/mod.rs` `Translator::dec_ref_known` | `d4746eca` |
| `bothOver.lean_dec_ref` and the two others | `engines/slean-ir/src/jit/hands.rs` `Translator::take_over` | `943a1e0a` |
| the references that are left of a field that goes over | `engines/slean-ir/src/jit/hands.rs` `one_less` | `dc9687f6` |

A function has more than one form where the generator knows something of the operand: a divisor, a factor or a shift that's a literal
(`byLiteral`; of a product's first factor `byFirst`), a word whose top bit is clear (`ofMasked`), a number that this code has just boxed
(`ofBoxed`), an array's index that is small (`atSmall`) or that it has just boxed (`atBoxed`), and an array that nothing else holds
(`heldOnce`). A remainder by a literal that only a comparison with another literal reads is that comparison (`leaves`), and no remainder is
computed. An operation on two natural numbers has one more where it knows that both are small (`ofSmall`), that the first or the last one is
(`ofFirstSmall`, `ofLastSmall`), and that they are one variable (`ofItself`). A natural number is divided by a literal that's a power of two
(`byPower`) or none (`byOther`), and a literal is added to one that has room for it (`inRoom`). `noBorrow` is for a machine that can't choose
by a subtraction's borrow, `whole` for one that takes no longer to divide 64 bits than 32 where both numbers are short.

What Cranelift makes of an instruction for a processor isn't here, and nor is what the runtime's functions answer for a number that is an
object, or make of a word that has no room in a small one, or of an array that somebody else holds or that's full: they are the parameters of
the functions below, under their names in C (slean-ir's tests/c_functions.rs asks them on numbers at every edge). What the theorems say of a
number that is an object is which of them is asked, and of what.

**Taken for granted of floating-point numbers:** that an instruction does what IEEE 754 says, as the definitions below have it by the bits
alone (a comparison, `fmin`, `fmax`, a conversion), or as Lean's own model of a `Float` has it (`Float.Model`: a sum, a difference, a product
and a quotient, the exact one's nearest number). For what's no number a processor may give any bits that are none: Lean has one value for
them all, and no theorem says which bits it has in a register.

**Taken for granted of arrays:** that an object is laid out as `IsScalars` says (`lean.h`'s `lean_sarray_object`, and `lean_array_object`, whose
elements are words) and lies below 2^63; that the runtime's copies of one give the same array (`Copies`), its `push` the one with an element more
(`Pushes`), and what it does where there is no such element the array as it was (`Keeps`). Which arrays nothing else holds is what the first check
of a function's code says (`proofs/ir-ownership`, `Own.once_ok`), and so is that each element is counted as often as something holds it.
-/

/-! ## What Lean has since v4.34.0

What's no number, the word for a natural number or the largest one, and which of two signs are the same. -/

def Float.nan : Float := .ofModel (.pack .notANumber)
def Float32.nan : Float32 := .ofModel (.pack .notANumber)
def BitVec.ofNatClamp (w : Nat) (n : Nat) : BitVec w :=
  if h : n < 2 ^ w then .ofNatLT n h else .ofNatLT (2 ^ w - 1) (by have := Nat.two_pow_pos w; omega)
instance : DecidableEq Float.Model.UnpackedFloat.Sign
  | .negative, .negative | .positive, .positive => isTrue rfl
  | .negative, .positive | .positive, .negative => isFalse nofun

/-! ## Four functions that Lean has since v4.36.0

IEEE's `minimum` and `maximum`, `minimumNumber` and `maximumNumber`. No declaration of Lean v4.33.1's names their C functions, so no program calls
them; the code generator has them all the same. These are v4.36.0's definitions, word for word (src/Init/Data/Float/Model/Unpacked/Operations/MinMax.lean,
src/Init/Data/Float/Model/Float.lean and Float32.lean, src/Init/Data/Float/Float.lean and Float32.lean). -/

namespace Float.Model.UnpackedFloat

def minimum : UnpackedFloat → UnpackedFloat → UnpackedFloat
  | .notANumber, _ => .notANumber
  | _, .notANumber => .notANumber
  | .zero .negative, .zero _ => .zero .negative
  | .zero .positive, .zero s => .zero s
  | a, b => if a.le b then a else b

def minimumNumber : UnpackedFloat → UnpackedFloat → UnpackedFloat
  | .notANumber, b => b
  | a, .notANumber => a
  | .zero .negative, .zero _ => .zero .negative
  | .zero .positive, .zero s => .zero s
  | a, b => if a.le b then a else b

def maximum : UnpackedFloat → UnpackedFloat → UnpackedFloat
  | .notANumber, _ => .notANumber
  | _, .notANumber => .notANumber
  | .zero .positive, .zero _ => .zero .positive
  | .zero .negative, .zero s => .zero s
  | a, b => if a.le b then b else a

def maximumNumber : UnpackedFloat → UnpackedFloat → UnpackedFloat
  | .notANumber, b => b
  | a, .notANumber => a
  | .zero .positive, .zero _ => .zero .positive
  | .zero .negative, .zero s => .zero s
  | a, b => if a.le b then b else a

end Float.Model.UnpackedFloat

namespace Float

def Model.minimum (a b : Float.Model) : Float.Model := pack (a.unpack.minimum b.unpack)
def Model.minimumNumber (a b : Float.Model) : Float.Model := pack (a.unpack.minimumNumber b.unpack)
def Model.maximum (a b : Float.Model) : Float.Model := pack (a.unpack.maximum b.unpack)
def Model.maximumNumber (a b : Float.Model) : Float.Model := pack (a.unpack.maximumNumber b.unpack)
def minimum : Float → Float → Float := fun a b => .ofModel (a.toModel.minimum b.toModel)
def minimumNumber : Float → Float → Float := fun a b => .ofModel (a.toModel.minimumNumber b.toModel)
def maximum : Float → Float → Float := fun a b => .ofModel (a.toModel.maximum b.toModel)
def maximumNumber : Float → Float → Float := fun a b => .ofModel (a.toModel.maximumNumber b.toModel)

end Float

namespace Float32

def Model.minimum (a b : Float32.Model) : Float32.Model := pack (a.unpack.minimum b.unpack)
def Model.minimumNumber (a b : Float32.Model) : Float32.Model := pack (a.unpack.minimumNumber b.unpack)
def Model.maximum (a b : Float32.Model) : Float32.Model := pack (a.unpack.maximum b.unpack)
def Model.maximumNumber (a b : Float32.Model) : Float32.Model := pack (a.unpack.maximumNumber b.unpack)
def minimum : Float32 → Float32 → Float32 := fun a b => .ofModel (a.toModel.minimum b.toModel)
def minimumNumber : Float32 → Float32 → Float32 := fun a b => .ofModel (a.toModel.minimumNumber b.toModel)
def maximum : Float32 → Float32 → Float32 := fun a b => .ofModel (a.toModel.maximum b.toModel)
def maximumNumber : Float32 → Float32 → Float32 := fun a b => .ofModel (a.toModel.maximumNumber b.toModel)

end Float32

namespace MachineCode

/-! ## Cranelift's instructions

A word of `w` bits is a `BitVec w`. An instruction that can raise gives `none` where it does; whatever follows is `none` then, too, so
that a function that gives `some` never raised. -/

def iconst (w : Nat) (n : Nat) : BitVec w := BitVec.ofNat w n
def iadd (a b : BitVec w) : BitVec w := a + b
def isub (a b : BitVec w) : BitVec w := a - b
def imul (a b : BitVec w) : BitVec w := a * b
def ineg (a : BitVec w) : BitVec w := -a
/-- A number below 0 without its sign; of the least one that's itself, 2 to the power of `w - 1` where it's read without a sign. -/
def iabs (a : BitVec w) : BitVec w := a.abs
/-- The upper half of the product of two numbers without a sign. -/
def umulhi (a b : BitVec w) : BitVec w := BitVec.ofNat w (a.toNat * b.toNat / 2 ^ w)
def band (a b : BitVec w) : BitVec w := a &&& b
def bor (a b : BitVec w) : BitVec w := a ||| b
def bxor (a b : BitVec w) : BitVec w := a ^^^ b
def bnot (a : BitVec w) : BitVec w := ~~~a

/-- A shift takes its count modulo the width. -/
def ishl (a b : BitVec w) : BitVec w := a <<< (b.toNat % w)
def ushr (a b : BitVec w) : BitVec w := a >>> (b.toNat % w)
def sshr (a b : BitVec w) : BitVec w := a.sshiftRight (b.toNat % w)
def rotr (a b : BitVec w) : BitVec w := a.rotateRight (b.toNat % w)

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
def icmp_ugt (a b : BitVec w) : BitVec 8 := bit (b.ult a)
def icmp_slt (a b : BitVec w) : BitVec 8 := bit (a.slt b)
def icmp_sgt (a b : BitVec w) : BitVec 8 := bit (b.slt a)
def icmp_sle (a b : BitVec w) : BitVec 8 := bit (a.sle b)
def icmp_sge (a b : BitVec w) : BitVec 8 := bit (b.sle a)
def icmp_uge (a b : BitVec w) : BitVec 8 := bit (b.ule a)

/-- A difference, and whether it's below 0: the number before it wraps around. -/
def usub_overflow (a b : BitVec w) : BitVec w × BitVec 8 := (a - b, bit (a.ult b))
/-- A sum, and whether it has no room in the width. -/
def uadd_overflow (a b : BitVec w) : BitVec w × BitVec 8 := (a + b, bit (a.uaddOverflow b))
/-- An operation on numbers with a sign, and whether its result has no room in the width. -/
def sadd_overflow (a b : BitVec w) : BitVec w × BitVec 8 := (a + b, bit (a.saddOverflow b))
def ssub_overflow (a b : BitVec w) : BitVec w × BitVec 8 := (a - b, bit (a.ssubOverflow b))
def smul_overflow (a b : BitVec w) : BitVec w × BitVec 8 := (a * b, bit (a.smulOverflow b))

def select (c : BitVec 8) (a b : BitVec w) : BitVec w := if c != 0 then a else b
def uextend (v : Nat) (a : BitVec w) : BitVec v := a.setWidth v
def sextend (v : Nat) (a : BitVec w) : BitVec v := a.signExtend v
def ireduce (v : Nat) (a : BitVec w) : BitVec v := a.setWidth v

/-! ### On floating-point numbers

A number of a format is its bits: from the top the sign, the exponent and the mantissa. As far as IEEE 754 says which bits an instruction
gives, so do these definitions, by the bits alone. For what's no number (NaN) it leaves the bits to the processor: `Cpu` has any choice. -/

section
open Float.Model (Format)
variable (s : Format)

/-- What the sign's place is worth, and what the others say: the number's size, in an order that's the order of the numbers. -/
def top : Nat := 2 ^ s.mantissaBitsWithoutImplicit * 2 ^ s.exponentBits
def mag (b : BitVec s.numBits) : Nat := b.toNat % top s
def isNeg (b : BitVec s.numBits) : Bool := decide (top s ≤ b.toNat)

/-- The size of an infinity. What's past it is no number. -/
def inf : Nat := 2 ^ s.mantissaBitsWithoutImplicit * (2 ^ s.exponentBits - 1)
def isNone (b : BitVec s.numBits) : Bool := decide (inf s < mag s b)

/-- The place in the order. (0 and -0 have one.) -/
def key (b : BitVec s.numBits) : Int := if isNeg s b then -(mag s b : Int) else mag s b

variable {s}

/-- Of two numbers the smaller and the greater, and -0 below 0. -/
def least (a b : BitVec s.numBits) : BitVec s.numBits := if key s a < key s b ∨ key s a = key s b ∧ isNeg s a = true then a else b
def most (a b : BitVec s.numBits) : BitVec s.numBits := if key s b < key s a ∨ key s a = key s b ∧ isNeg s b = true then a else b

/-- A finite number is `manOf * 2 ^ (expOf - bias - the mantissa's bits)`: the mantissa's first digit isn't written, but for the numbers below
the normal ones, which have none and the exponent of the first of those. -/
def expOf (b : BitVec s.numBits) : Nat := max (mag s b / 2 ^ s.mantissaBitsWithoutImplicit) 1
def manOf (b : BitVec s.numBits) : Nat :=
  mag s b % 2 ^ s.mantissaBitsWithoutImplicit + if mag s b < 2 ^ s.mantissaBitsWithoutImplicit then 0 else 2 ^ s.mantissaBitsWithoutImplicit

/-- `m * 2 ^ e` without its fraction, and that of a finite number. -/
def whole (m : Nat) (e : Int) : Nat := m * 2 ^ e.toNat / 2 ^ (-e).toNat
def wholeOf (b : BitVec s.numBits) : Nat := whole (manOf b) ((expOf b : Int) - (s.exponentBias + s.mantissaBitsWithoutImplicit))

/-- `a / d`, to the nearest number, and of two as near to the even one. -/
def near (a d : Nat) : Nat := if 2 * (a % d) < d ∨ 2 * (a % d) = d ∧ a / d % 2 = 0 then a / d else a / d + 1

/-- The bits of the number nearest to `n`, which has a mantissa of as many digits as there's room for from its first one on. (Where that is
full, it carries over into the exponent.) -/
def natBits (s : Format) (n : Nat) : Nat :=
  if n = 0 then 0 else
    (n.log2 + s.exponentBias - 1) * 2 ^ s.mantissaBitsWithoutImplicit +
      near (n * 2 ^ (s.mantissaBitsWithoutImplicit - n.log2)) (2 ^ (n.log2 - s.mantissaBitsWithoutImplicit))
end

abbrev F64 : Float.Model.Format := .binary64
abbrev F32 : Float.Model.Format := .binary32

/-- Which bits a processor gives for what's no number, by the instruction and its operands: some that are none. -/
structure Cpu where
  none : (s : Float.Model.Format) → String → Nat → Nat → BitVec s.numBits
  is_none : ∀ s op a b, isNone s (none s op a b) = true

section
open Float.Model Float.Model.UnpackedFloat
variable (s : Format)

def fcmpEq (a b : BitVec s.numBits) : BitVec 8 := bit (!isNone s a && !isNone s b && decide (key s a = key s b))
def fcmpLt (a b : BitVec s.numBits) : BitVec 8 := bit (!isNone s a && !isNone s b && decide (key s a < key s b))
def fcmpLe (a b : BitVec s.numBits) : BitVec 8 := bit (!isNone s a && !isNone s b && decide (key s a ≤ key s b))
def fcmpUno (a b : BitVec s.numBits) : BitVec 8 := bit (isNone s a || isNone s b)
def fminOf (cpu : Cpu) (a b : BitVec s.numBits) : BitVec s.numBits :=
  if isNone s a || isNone s b then cpu.none s "fmin" a.toNat b.toNat else least a b
def fmaxOf (cpu : Cpu) (a b : BitVec s.numBits) : BitVec s.numBits :=
  if isNone s a || isNone s b then cpu.none s "fmax" a.toNat b.toNat else most a b
def fnegOf (a : BitVec s.numBits) : BitVec s.numBits := BitVec.ofNat _ (if isNeg s a then mag s a else top s + mag s a)

/-- To a word of `w` bits: without the fraction, the least or the greatest one where there's no room for it, and 0 for what's no number. -/
def toUint (w : Nat) (a : BitVec s.numBits) : BitVec w :=
  if isNone s a || isNeg s a then 0#w else if mag s a = inf s then BitVec.allOnes w else BitVec.ofNat w (min (wholeOf a) (2 ^ w - 1))
def toSint (w : Nat) (a : BitVec s.numBits) : BitVec w :=
  if isNone s a then 0#w
  else if mag s a = inf s then if isNeg s a then BitVec.intMin w else BitVec.intMax w
  else BitVec.ofInt w (max (-2 ^ (w - 1)) (min (if isNeg s a then -(wholeOf a : Int) else wholeOf a) (2 ^ (w - 1) - 1)))

/-- From a word: the number nearest to it. -/
def ofUint (a : BitVec w) : BitVec s.numBits := BitVec.ofNat _ (natBits s a.toNat)
def ofSint (a : BitVec w) : BitVec s.numBits := BitVec.ofNat _ ((if a.toInt < 0 then top s else 0) + natBits s a.toInt.natAbs)

/-- A sum, a difference, a product and a quotient are IEEE's: the number nearest to the exact one. That's what Lean's model says as well
(`UnpackedFloat.add`…), and here it's the instruction's meaning. -/
def ieee (cpu : Cpu) (op : String) (a b : BitVec s.numBits) (r : UnpackedFloat) : BitVec s.numBits :=
  if isNone s (UnpackedFloat.pack s r) then cpu.none s op a.toNat b.toNat else UnpackedFloat.pack s r

/-- The nearest number of another format. -/
def toFormat (r : Format) (cpu : Cpu) (op : String) (a : BitVec s.numBits) : BitVec r.numBits :=
  match UnpackedFloat.unpack s a with
  | .notANumber => cpu.none r op a.toNat 0
  | .finite g m e _ => UnpackedFloat.pack r (round r g m e)
  | x => UnpackedFloat.pack r x
end

def f64const (n : Nat) : BitVec 64 := BitVec.ofNat 64 n
def f32const (n : Nat) : BitVec 32 := BitVec.ofNat 32 n
def bitcast (a : BitVec w) : BitVec w := a
def fcmp_eq_f64 (a b : BitVec 64) : BitVec 8 := fcmpEq F64 a b
def fcmp_eq_f32 (a b : BitVec 32) : BitVec 8 := fcmpEq F32 a b
def fcmp_lt_f64 (a b : BitVec 64) : BitVec 8 := fcmpLt F64 a b
def fcmp_lt_f32 (a b : BitVec 32) : BitVec 8 := fcmpLt F32 a b
def fcmp_le_f64 (a b : BitVec 64) : BitVec 8 := fcmpLe F64 a b
def fcmp_le_f32 (a b : BitVec 32) : BitVec 8 := fcmpLe F32 a b
def fcmp_uno_f64 (a b : BitVec 64) : BitVec 8 := fcmpUno F64 a b
def fcmp_uno_f32 (a b : BitVec 32) : BitVec 8 := fcmpUno F32 a b
def fmin_f64 (cpu : Cpu) (a b : BitVec 64) : BitVec 64 := fminOf F64 cpu a b
def fmin_f32 (cpu : Cpu) (a b : BitVec 32) : BitVec 32 := fminOf F32 cpu a b
def fmax_f64 (cpu : Cpu) (a b : BitVec 64) : BitVec 64 := fmaxOf F64 cpu a b
def fmax_f32 (cpu : Cpu) (a b : BitVec 32) : BitVec 32 := fmaxOf F32 cpu a b
def fneg_f64 (a : BitVec 64) : BitVec 64 := fnegOf F64 a
def fneg_f32 (a : BitVec 32) : BitVec 32 := fnegOf F32 a
def fcvt_to_uint_sat_f64 (w : Nat) (a : BitVec 64) : BitVec w := toUint F64 w a
def fcvt_to_uint_sat_f32 (w : Nat) (a : BitVec 32) : BitVec w := toUint F32 w a
def fcvt_to_sint_sat_f64 (w : Nat) (a : BitVec 64) : BitVec w := toSint F64 w a
def fcvt_to_sint_sat_f32 (w : Nat) (a : BitVec 32) : BitVec w := toSint F32 w a
def fcvt_from_uint_f64 (a : BitVec w) : BitVec 64 := ofUint F64 a
def fcvt_from_uint_f32 (a : BitVec w) : BitVec 32 := ofUint F32 a
def fcvt_from_sint_f64 (a : BitVec w) : BitVec 64 := ofSint F64 a
def fcvt_from_sint_f32 (a : BitVec w) : BitVec 32 := ofSint F32 a

section
open Float.Model Float.Model.UnpackedFloat
def fadd_f64 (cpu : Cpu) (a b : BitVec 64) : BitVec 64 := ieee F64 cpu "fadd" a b (add F64 (unpack F64 a) (unpack F64 b))
def fadd_f32 (cpu : Cpu) (a b : BitVec 32) : BitVec 32 := ieee F32 cpu "fadd" a b (add F32 (unpack F32 a) (unpack F32 b))
def fsub_f64 (cpu : Cpu) (a b : BitVec 64) : BitVec 64 := ieee F64 cpu "fsub" a b (sub F64 (unpack F64 a) (unpack F64 b))
def fsub_f32 (cpu : Cpu) (a b : BitVec 32) : BitVec 32 := ieee F32 cpu "fsub" a b (sub F32 (unpack F32 a) (unpack F32 b))
def fmul_f64 (cpu : Cpu) (a b : BitVec 64) : BitVec 64 := ieee F64 cpu "fmul" a b (mul F64 (unpack F64 a) (unpack F64 b))
def fmul_f32 (cpu : Cpu) (a b : BitVec 32) : BitVec 32 := ieee F32 cpu "fmul" a b (mul F32 (unpack F32 a) (unpack F32 b))
def fdiv_f64 (cpu : Cpu) (a b : BitVec 64) : BitVec 64 := ieee F64 cpu "fdiv" a b (div F64 (unpack F64 a) (unpack F64 b))
def fdiv_f32 (cpu : Cpu) (a b : BitVec 32) : BitVec 32 := ieee F32 cpu "fdiv" a b (div F32 (unpack F32 a) (unpack F32 b))
def fdemote_f64 (cpu : Cpu) (a : BitVec 64) : BitVec 32 := toFormat F64 F32 cpu "fdemote" a
def fpromote_f32 (cpu : Cpu) (a : BitVec 32) : BitVec 64 := toFormat F32 F64 cpu "fpromote" a
end

/-! ### On memory -/

/-- Memory: a byte at each address. -/
abbrev Mem := Nat → BitVec 8

/-- The `n` bytes from `p` on as a number, the lowest one first, and as many with the bytes of `v` in them. -/
def loadN (m : Mem) (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (m p).toNat + 256 * loadN m (p + 1) n
def storeN (m : Mem) (p n v : Nat) : Mem := fun q => if p ≤ q ∧ q < p + n then BitVec.ofNat 8 (v / 256 ^ (q - p)) else m q

def load (w : Nat) (m : Mem) (p : BitVec 64) (off : Nat) : BitVec w := BitVec.ofNat w (loadN m ((p.toNat + off) % 2 ^ 64) (w / 8))
def store (m : Mem) (v : BitVec w) (p : BitVec 64) (off : Nat) : Mem := storeN m ((p.toNat + off) % 2 ^ 64) (w / 8) v.toNat
/-- `v` less at `p`, in one step that no other thread comes between. (What was there goes to nobody here.) -/
def atomic_rmw_sub (m : Mem) (p : BitVec 64) (v : BitVec w) : Mem := store m (load w m p 0 - v) p 0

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

def leaves.lean_uint8_mod (v0 : BitVec 8) (rest inverse twos times : BitVec 8) : Option (BitVec 8) := do
  let v2 := rest
  let v3 := inverse
  let v4 := twos
  let v5 := times
  let v6 := isub v0 v2
  let v7 := imul v6 v3
  let v8 := rotr v7 v4
  let v9 := icmp_ule v8 v5
  return v9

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

def lean_float_to_uint8 (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := fcvt_to_uint_sat_f64 8 v0
  return v1

def lean_float32_to_uint8 (v0 : BitVec 32) : Option (BitVec 8) := do
  let v1 := fcvt_to_uint_sat_f32 8 v0
  return v1

def lean_uint8_to_float (v0 : BitVec 8) : Option (BitVec 64) := do
  let v1 := fcvt_from_uint_f64 v0
  return v1

def lean_uint8_to_float32 (v0 : BitVec 8) : Option (BitVec 32) := do
  let v1 := fcvt_from_uint_f32 v0
  return v1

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

def leaves.lean_uint16_mod (v0 : BitVec 16) (rest inverse twos times : BitVec 16) : Option (BitVec 8) := do
  let v2 := rest
  let v3 := inverse
  let v4 := twos
  let v5 := times
  let v6 := isub v0 v2
  let v7 := imul v6 v3
  let v8 := rotr v7 v4
  let v9 := icmp_ule v8 v5
  return v9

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

def lean_float_to_uint16 (v0 : BitVec 64) : Option (BitVec 16) := do
  let v1 := fcvt_to_uint_sat_f64 16 v0
  return v1

def lean_float32_to_uint16 (v0 : BitVec 32) : Option (BitVec 16) := do
  let v1 := fcvt_to_uint_sat_f32 16 v0
  return v1

def lean_uint16_to_float (v0 : BitVec 16) : Option (BitVec 64) := do
  let v1 := fcvt_from_uint_f64 v0
  return v1

def lean_uint16_to_float32 (v0 : BitVec 16) : Option (BitVec 32) := do
  let v1 := fcvt_from_uint_f32 v0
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

def leaves.lean_uint32_mod (v0 : BitVec 32) (rest inverse twos times : BitVec 32) : Option (BitVec 8) := do
  let v2 := rest
  let v3 := inverse
  let v4 := twos
  let v5 := times
  let v6 := isub v0 v2
  let v7 := imul v6 v3
  let v8 := rotr v7 v4
  let v9 := icmp_ule v8 v5
  return v9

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

def lean_float_to_uint32 (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := fcvt_to_uint_sat_f64 32 v0
  return v1

def lean_float32_to_uint32 (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := fcvt_to_uint_sat_f32 32 v0
  return v1

def lean_uint32_to_float (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := fcvt_from_uint_f64 v0
  return v1

def lean_uint32_to_float32 (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := fcvt_from_uint_f32 v0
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
    let v5 := bor v0 v1
    let v6 := iconst 64 0x20
    let v7 := ushr v5 v6
    if v7 != 0 then
      let v13 ← udiv v0 v1
      let v8 := v13
      let v2 := v8
      return v2
    else
      let v9 := ireduce 32 v0
      let v10 := ireduce 32 v1
      let v11 ← udiv v9 v10
      let v12 := uextend 64 v11
      let v8 := v12
      let v2 := v8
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

def whole.lean_uint64_div (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v1
    return v2
  else
    let v5 ← udiv v0 v1
    let v2 := v5
    return v2

def lean_uint64_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v0
    return v2
  else
    let v5 := bor v0 v1
    let v6 := iconst 64 0x20
    let v7 := ushr v5 v6
    if v7 != 0 then
      let v13 ← urem v0 v1
      let v8 := v13
      let v2 := v8
      return v2
    else
      let v9 := ireduce 32 v0
      let v10 := ireduce 32 v1
      let v11 ← urem v9 v10
      let v12 := uextend 64 v11
      let v8 := v12
      let v2 := v8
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

def leaves.lean_uint64_mod (v0 : BitVec 64) (rest inverse twos times : BitVec 64) : Option (BitVec 8) := do
  let v2 := rest
  let v3 := inverse
  let v4 := twos
  let v5 := times
  let v6 := isub v0 v2
  let v7 := imul v6 v3
  let v8 := rotr v7 v4
  let v9 := icmp_ule v8 v5
  return v9

def whole.lean_uint64_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v0
    return v2
  else
    let v5 ← urem v0 v1
    let v2 := v5
    return v2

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

def lean_float_to_uint64 (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := fcvt_to_uint_sat_f64 64 v0
  return v1

def lean_float32_to_uint64 (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := fcvt_to_uint_sat_f32 64 v0
  return v1

def lean_uint64_to_float (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := fcvt_from_uint_f64 v0
  return v1

def lean_uint64_to_float32 (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := fcvt_from_uint_f32 v0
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
    let v5 := bor v0 v1
    let v6 := iconst 64 0x20
    let v7 := ushr v5 v6
    if v7 != 0 then
      let v13 ← udiv v0 v1
      let v8 := v13
      let v2 := v8
      return v2
    else
      let v9 := ireduce 32 v0
      let v10 := ireduce 32 v1
      let v11 ← udiv v9 v10
      let v12 := uextend 64 v11
      let v8 := v12
      let v2 := v8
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

def whole.lean_usize_div (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v1
    return v2
  else
    let v5 ← udiv v0 v1
    let v2 := v5
    return v2

def lean_usize_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v0
    return v2
  else
    let v5 := bor v0 v1
    let v6 := iconst 64 0x20
    let v7 := ushr v5 v6
    if v7 != 0 then
      let v13 ← urem v0 v1
      let v8 := v13
      let v2 := v8
      return v2
    else
      let v9 := ireduce 32 v0
      let v10 := ireduce 32 v1
      let v11 ← urem v9 v10
      let v12 := uextend 64 v11
      let v8 := v12
      let v2 := v8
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

def leaves.lean_usize_mod (v0 : BitVec 64) (rest inverse twos times : BitVec 64) : Option (BitVec 8) := do
  let v2 := rest
  let v3 := inverse
  let v4 := twos
  let v5 := times
  let v6 := isub v0 v2
  let v7 := imul v6 v3
  let v8 := rotr v7 v4
  let v9 := icmp_ule v8 v5
  return v9

def whole.lean_usize_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x0
  let v4 := icmp_eq v1 v3
  if v4 != 0 then
    let v2 := v0
    return v2
  else
    let v5 ← urem v0 v1
    let v2 := v5
    return v2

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

def lean_float_to_usize (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := fcvt_to_uint_sat_f64 64 v0
  return v1

def lean_float32_to_usize (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := fcvt_to_uint_sat_f32 64 v0
  return v1

def lean_usize_to_float (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := fcvt_from_uint_f64 v0
  return v1

def lean_usize_to_float32 (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := fcvt_from_uint_f32 v0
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

def lean_float_to_int8 (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := fcvt_to_sint_sat_f64 8 v0
  return v1

def lean_float32_to_int8 (v0 : BitVec 32) : Option (BitVec 8) := do
  let v1 := fcvt_to_sint_sat_f32 8 v0
  return v1

def lean_int8_to_float (v0 : BitVec 8) : Option (BitVec 64) := do
  let v1 := fcvt_from_sint_f64 v0
  return v1

def lean_int8_to_float32 (v0 : BitVec 8) : Option (BitVec 32) := do
  let v1 := fcvt_from_sint_f32 v0
  return v1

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

def lean_float_to_int16 (v0 : BitVec 64) : Option (BitVec 16) := do
  let v1 := fcvt_to_sint_sat_f64 16 v0
  return v1

def lean_float32_to_int16 (v0 : BitVec 32) : Option (BitVec 16) := do
  let v1 := fcvt_to_sint_sat_f32 16 v0
  return v1

def lean_int16_to_float (v0 : BitVec 16) : Option (BitVec 64) := do
  let v1 := fcvt_from_sint_f64 v0
  return v1

def lean_int16_to_float32 (v0 : BitVec 16) : Option (BitVec 32) := do
  let v1 := fcvt_from_sint_f32 v0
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

def lean_float_to_int32 (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := fcvt_to_sint_sat_f64 32 v0
  return v1

def lean_float32_to_int32 (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := fcvt_to_sint_sat_f32 32 v0
  return v1

def lean_int32_to_float (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := fcvt_from_sint_f64 v0
  return v1

def lean_int32_to_float32 (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := fcvt_from_sint_f32 v0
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
    let v16 := imul v0 v1
    let v2 := v16
    return v2
  else
    let v7 := bor v0 v1
    let v8 := iconst 64 0x20
    let v9 := ushr v7 v8
    if v9 != 0 then
      let v15 ← sdiv v0 v1
      let v10 := v15
      let v2 := v10
      return v2
    else
      let v11 := ireduce 32 v0
      let v12 := ireduce 32 v1
      let v13 ← udiv v11 v12
      let v14 := uextend 64 v13
      let v10 := v14
      let v2 := v10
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

def whole.lean_int64_div (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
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

def lean_int64_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := iadd v1 v3
  let v5 := iconst 64 0x1
  let v6 := icmp_ule v4 v5
  if v6 != 0 then
    let v16 := bnot v1
    let v17 := band v0 v16
    let v2 := v17
    return v2
  else
    let v7 := bor v0 v1
    let v8 := iconst 64 0x20
    let v9 := ushr v7 v8
    if v9 != 0 then
      let v15 ← srem v0 v1
      let v10 := v15
      let v2 := v10
      return v2
    else
      let v11 := ireduce 32 v0
      let v12 := ireduce 32 v1
      let v13 ← urem v11 v12
      let v14 := uextend 64 v13
      let v10 := v14
      let v2 := v10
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

def whole.lean_int64_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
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
  let v1 := ireduce 32 v0
  let v2 := sextend 64 v1
  let v3 := icmp_eq v2 v0
  if v3 != 0 then
    let v5 := uextend 64 v1
    let v6 := iconst 64 0x1
    let v7 := ishl v5 v6
    let v8 := iconst 64 0x1
    let v9 := bor v7 v8
    let v4 := v9
    return v4
  else
    let v10 := lean_big_int64_to_int v0
    let v4 := v10
    return v4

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

def lean_float_to_int64 (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := fcvt_to_sint_sat_f64 64 v0
  return v1

def lean_float32_to_int64 (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := fcvt_to_sint_sat_f32 64 v0
  return v1

def lean_int64_to_float (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := fcvt_from_sint_f64 v0
  return v1

def lean_int64_to_float32 (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := fcvt_from_sint_f32 v0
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
    let v16 := imul v0 v1
    let v2 := v16
    return v2
  else
    let v7 := bor v0 v1
    let v8 := iconst 64 0x20
    let v9 := ushr v7 v8
    if v9 != 0 then
      let v15 ← sdiv v0 v1
      let v10 := v15
      let v2 := v10
      return v2
    else
      let v11 := ireduce 32 v0
      let v12 := ireduce 32 v1
      let v13 ← udiv v11 v12
      let v14 := uextend 64 v13
      let v10 := v14
      let v2 := v10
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

def whole.lean_isize_div (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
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

def lean_isize_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := iadd v1 v3
  let v5 := iconst 64 0x1
  let v6 := icmp_ule v4 v5
  if v6 != 0 then
    let v16 := bnot v1
    let v17 := band v0 v16
    let v2 := v17
    return v2
  else
    let v7 := bor v0 v1
    let v8 := iconst 64 0x20
    let v9 := ushr v7 v8
    if v9 != 0 then
      let v15 ← srem v0 v1
      let v10 := v15
      let v2 := v10
      return v2
    else
      let v11 := ireduce 32 v0
      let v12 := ireduce 32 v1
      let v13 ← urem v11 v12
      let v14 := uextend 64 v13
      let v10 := v14
      let v2 := v10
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

def whole.lean_isize_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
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
  let v1 := ireduce 32 v0
  let v2 := sextend 64 v1
  let v3 := icmp_eq v2 v0
  if v3 != 0 then
    let v5 := uextend 64 v1
    let v6 := iconst 64 0x1
    let v7 := ishl v5 v6
    let v8 := iconst 64 0x1
    let v9 := bor v7 v8
    let v4 := v9
    return v4
  else
    let v10 := lean_big_int64_to_int v0
    let v4 := v10
    return v4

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

def lean_float_to_isize (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := fcvt_to_sint_sat_f64 64 v0
  return v1

def lean_float32_to_isize (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := fcvt_to_sint_sat_f32 64 v0
  return v1

def lean_isize_to_float (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := fcvt_from_sint_f64 v0
  return v1

def lean_isize_to_float32 (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := fcvt_from_sint_f32 v0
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

def lean_float_add (cpu : Cpu) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := fadd_f64 cpu v0 v1
  return v2

def lean_float_sub (cpu : Cpu) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := fsub_f64 cpu v0 v1
  return v2

def lean_float_mul (cpu : Cpu) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := fmul_f64 cpu v0 v1
  return v2

def lean_float_div (cpu : Cpu) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := fdiv_f64 cpu v0 v1
  return v2

def lean_float_negate (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := fneg_f64 v0
  return v1

def lean_float_beq (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := fcmp_eq_f64 v0 v1
  return v2

def lean_float_decLt (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := fcmp_lt_f64 v0 v1
  return v2

def lean_float_decLe (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := fcmp_le_f64 v0 v1
  return v2

def lean_float_minimum (cpu : Cpu) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := fmin_f64 cpu v0 v1
  return v2

def lean_float_maximum (cpu : Cpu) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := fmax_f64 cpu v0 v1
  return v2

def lean_float_minimum_number (cpu : Cpu) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := fmin_f64 cpu v0 v1
  let v3 := fcmp_uno_f64 v1 v1
  let v4 := select v3 v0 v2
  let v5 := fcmp_uno_f64 v0 v0
  let v6 := select v5 v1 v4
  return v6

def lean_float_maximum_number (cpu : Cpu) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := fmax_f64 cpu v0 v1
  let v3 := fcmp_uno_f64 v1 v1
  let v4 := select v3 v0 v2
  let v5 := fcmp_uno_f64 v0 v0
  let v6 := select v5 v1 v4
  return v6

def lean_float_to_bits (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := bitcast v0
  let v2 := iconst 64 0x7ff8000000000000
  let v3 := fcmp_uno_f64 v0 v0
  let v4 := select v3 v2 v1
  return v4

def lean_float_of_bits (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := bitcast v0
  let v2 := f64const 0x7ff8000000000000
  let v3 := fcmp_uno_f64 v1 v1
  let v4 := select v3 v2 v1
  return v4

def lean_float_to_float32 (cpu : Cpu) (v0 : BitVec 64) : Option (BitVec 32) := do
  let v1 := fdemote_f64 cpu v0
  return v1

def lean_float32_add (cpu : Cpu) (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := fadd_f32 cpu v0 v1
  return v2

def lean_float32_sub (cpu : Cpu) (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := fsub_f32 cpu v0 v1
  return v2

def lean_float32_mul (cpu : Cpu) (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := fmul_f32 cpu v0 v1
  return v2

def lean_float32_div (cpu : Cpu) (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := fdiv_f32 cpu v0 v1
  return v2

def lean_float32_negate (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := fneg_f32 v0
  return v1

def lean_float32_beq (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 8) := do
  let v2 := fcmp_eq_f32 v0 v1
  return v2

def lean_float32_decLt (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 8) := do
  let v2 := fcmp_lt_f32 v0 v1
  return v2

def lean_float32_decLe (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 8) := do
  let v2 := fcmp_le_f32 v0 v1
  return v2

def lean_float32_minimum (cpu : Cpu) (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := fmin_f32 cpu v0 v1
  return v2

def lean_float32_maximum (cpu : Cpu) (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := fmax_f32 cpu v0 v1
  return v2

def lean_float32_minimum_number (cpu : Cpu) (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := fmin_f32 cpu v0 v1
  let v3 := fcmp_uno_f32 v1 v1
  let v4 := select v3 v0 v2
  let v5 := fcmp_uno_f32 v0 v0
  let v6 := select v5 v1 v4
  return v6

def lean_float32_maximum_number (cpu : Cpu) (v0 : BitVec 32) (v1 : BitVec 32) : Option (BitVec 32) := do
  let v2 := fmax_f32 cpu v0 v1
  let v3 := fcmp_uno_f32 v1 v1
  let v4 := select v3 v0 v2
  let v5 := fcmp_uno_f32 v0 v0
  let v6 := select v5 v1 v4
  return v6

def lean_float32_to_bits (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := bitcast v0
  let v2 := iconst 32 0x7fc00000
  let v3 := fcmp_uno_f32 v0 v0
  let v4 := select v3 v2 v1
  return v4

def lean_float32_of_bits (v0 : BitVec 32) : Option (BitVec 32) := do
  let v1 := bitcast v0
  let v2 := f32const 0x7fc00000
  let v3 := fcmp_uno_f32 v1 v1
  let v4 := select v3 v2 v1
  return v4

def lean_float32_to_float (cpu : Cpu) (v0 : BitVec 32) : Option (BitVec 64) := do
  let v1 := fpromote_f32 cpu v0
  return v1

def lean_nat_add (lean_big_usize_to_nat : BitVec 64 → BitVec 64) (lean_nat_big_add : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := band v0 v1
  let v4 := iconst 64 0x1
  let v5 := band v3 v4
  if v5 != 0 then
    let v7 := iconst 64 0xffffffffffffffff
    let v8 := iadd v0 v7
    let v9 := (uadd_overflow v8 v1).1
    let v10 := (uadd_overflow v8 v1).2
    if v10 != 0 then
      let v11 := iconst 64 0x1
      let v12 := ushr v0 v11
      let v13 := iconst 64 0x1
      let v14 := ushr v1 v13
      let v15 := iadd v12 v14
      let v16 := lean_big_usize_to_nat v15
      let v2 := v16
      return v2
    else
      let v2 := v9
      return v2
  else
    let v6 := lean_nat_big_add v0 v1
    let v2 := v6
    return v2

def ofSmall.lean_nat_add (lean_big_usize_to_nat : BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0xffffffffffffffff
  let v4 := iadd v0 v3
  let v5 := (uadd_overflow v4 v1).1
  let v6 := (uadd_overflow v4 v1).2
  if v6 != 0 then
    let v7 := iconst 64 0x1
    let v8 := ushr v0 v7
    let v9 := iconst 64 0x1
    let v10 := ushr v1 v9
    let v11 := iadd v8 v10
    let v12 := lean_big_usize_to_nat v11
    let v2 := v12
    return v2
  else
    let v2 := v5
    return v2

def ofFirstSmall.lean_nat_add (lean_big_usize_to_nat : BitVec 64 → BitVec 64) (lean_nat_big_add : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := band v1 v3
  if v4 != 0 then
    let v6 := iconst 64 0xffffffffffffffff
    let v7 := iadd v0 v6
    let v8 := (uadd_overflow v7 v1).1
    let v9 := (uadd_overflow v7 v1).2
    if v9 != 0 then
      let v10 := iconst 64 0x1
      let v11 := ushr v0 v10
      let v12 := iconst 64 0x1
      let v13 := ushr v1 v12
      let v14 := iadd v11 v13
      let v15 := lean_big_usize_to_nat v14
      let v2 := v15
      return v2
    else
      let v2 := v8
      return v2
  else
    let v5 := lean_nat_big_add v0 v1
    let v2 := v5
    return v2

def ofLastSmall.lean_nat_add (lean_big_usize_to_nat : BitVec 64 → BitVec 64) (lean_nat_big_add : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := band v0 v3
  if v4 != 0 then
    let v6 := iconst 64 0xffffffffffffffff
    let v7 := iadd v0 v6
    let v8 := (uadd_overflow v7 v1).1
    let v9 := (uadd_overflow v7 v1).2
    if v9 != 0 then
      let v10 := iconst 64 0x1
      let v11 := ushr v0 v10
      let v12 := iconst 64 0x1
      let v13 := ushr v1 v12
      let v14 := iadd v11 v13
      let v15 := lean_big_usize_to_nat v14
      let v2 := v15
      return v2
    else
      let v2 := v8
      return v2
  else
    let v5 := lean_nat_big_add v0 v1
    let v2 := v5
    return v2

def ofItself.lean_nat_add (lean_big_usize_to_nat : BitVec 64 → BitVec 64) (lean_nat_big_add : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := band v0 v3
  if v4 != 0 then
    let v6 := iconst 64 0xffffffffffffffff
    let v7 := iadd v0 v6
    let v8 := (uadd_overflow v7 v0).1
    let v9 := (uadd_overflow v7 v0).2
    if v9 != 0 then
      let v10 := iconst 64 0x1
      let v11 := ushr v0 v10
      let v12 := iconst 64 0x1
      let v13 := ushr v0 v12
      let v14 := iadd v11 v13
      let v15 := lean_big_usize_to_nat v14
      let v2 := v15
      return v2
    else
      let v2 := v8
      return v2
  else
    let v5 := lean_nat_big_add v0 v0
    let v2 := v5
    return v2

def inRoom.lean_nat_add (v0 : BitVec 64) (twice : BitVec 64) : Option (BitVec 64) := do
  let v2 := twice
  let v3 := iadd v0 v2
  return v3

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

def lean_nat_mul (lean_nat_big_mul : BitVec 64 → BitVec 64 → BitVec 64) (lean_nat_overflow_mul : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := iconst 64 0x1
    let v9 := ushr v1 v8
    let v10 := imul v7 v9
    let v11 := umulhi v7 v9
    let v12 := iconst 64 0x3f
    let v13 := ushr v10 v12
    let v14 := bor v11 v13
    if v14 != 0 then
      let v20 := lean_nat_overflow_mul v7 v9
      let v15 := v20
      let v5 := v15
      return v5
    else
      let v16 := iconst 64 0x1
      let v17 := ishl v10 v16
      let v18 := iconst 64 0x1
      let v19 := bor v17 v18
      let v15 := v19
      let v5 := v15
      return v5
  else
    let v21 := lean_nat_big_mul v0 v1
    let v5 := v21
    return v5

def ofSmall.lean_nat_mul (lean_nat_overflow_mul : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v0 v2
  let v4 := iconst 64 0x1
  let v5 := ushr v1 v4
  let v6 := imul v3 v5
  let v7 := umulhi v3 v5
  let v8 := iconst 64 0x3f
  let v9 := ushr v6 v8
  let v10 := bor v7 v9
  if v10 != 0 then
    let v16 := lean_nat_overflow_mul v3 v5
    let v11 := v16
    return v11
  else
    let v12 := iconst 64 0x1
    let v13 := ishl v6 v12
    let v14 := iconst 64 0x1
    let v15 := bor v13 v14
    let v11 := v15
    return v11

def ofFirstSmall.lean_nat_mul (lean_nat_big_mul : BitVec 64 → BitVec 64 → BitVec 64) (lean_nat_overflow_mul : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v1 v7
    let v9 := imul v6 v8
    let v10 := umulhi v6 v8
    let v11 := iconst 64 0x3f
    let v12 := ushr v9 v11
    let v13 := bor v10 v12
    if v13 != 0 then
      let v19 := lean_nat_overflow_mul v6 v8
      let v14 := v19
      let v4 := v14
      return v4
    else
      let v15 := iconst 64 0x1
      let v16 := ishl v9 v15
      let v17 := iconst 64 0x1
      let v18 := bor v16 v17
      let v14 := v18
      let v4 := v14
      return v4
  else
    let v20 := lean_nat_big_mul v0 v1
    let v4 := v20
    return v4

def ofLastSmall.lean_nat_mul (lean_nat_big_mul : BitVec 64 → BitVec 64 → BitVec 64) (lean_nat_overflow_mul : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v1 v7
    let v9 := imul v6 v8
    let v10 := umulhi v6 v8
    let v11 := iconst 64 0x3f
    let v12 := ushr v9 v11
    let v13 := bor v10 v12
    if v13 != 0 then
      let v19 := lean_nat_overflow_mul v6 v8
      let v14 := v19
      let v4 := v14
      return v4
    else
      let v15 := iconst 64 0x1
      let v16 := ishl v9 v15
      let v17 := iconst 64 0x1
      let v18 := bor v16 v17
      let v14 := v18
      let v4 := v14
      return v4
  else
    let v20 := lean_nat_big_mul v0 v1
    let v4 := v20
    return v4

def ofItself.lean_nat_mul (lean_nat_big_mul : BitVec 64 → BitVec 64 → BitVec 64) (lean_nat_overflow_mul : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v0 v7
    let v9 := imul v6 v8
    let v10 := umulhi v6 v8
    let v11 := iconst 64 0x3f
    let v12 := ushr v9 v11
    let v13 := bor v10 v12
    if v13 != 0 then
      let v19 := lean_nat_overflow_mul v6 v8
      let v14 := v19
      let v4 := v14
      return v4
    else
      let v15 := iconst 64 0x1
      let v16 := ishl v9 v15
      let v17 := iconst 64 0x1
      let v18 := bor v16 v17
      let v14 := v18
      let v4 := v14
      return v4
  else
    let v20 := lean_nat_big_mul v0 v0
    let v4 := v20
    return v4

def byLiteral.lean_nat_mul (lean_nat_big_mul : BitVec 64 → BitVec 64 → BitVec 64) (lean_nat_overflow_mul : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) (factor most : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := most
    let v8 := icmp_ugt v6 v7
    if v8 != 0 then
      let v16 := factor
      let v17 := lean_nat_overflow_mul v6 v16
      let v9 := v17
      let v4 := v9
      return v4
    else
      let v10 := factor
      let v11 := imul v6 v10
      let v12 := iconst 64 0x1
      let v13 := ishl v11 v12
      let v14 := iconst 64 0x1
      let v15 := bor v13 v14
      let v9 := v15
      let v4 := v9
      return v4
  else
    let v18 := lean_nat_big_mul v0 v1
    let v4 := v18
    return v4

def ofSmall.byLiteral.lean_nat_mul (lean_nat_overflow_mul : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (factor most : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v0 v2
  let v4 := most
  let v5 := icmp_ugt v3 v4
  if v5 != 0 then
    let v13 := factor
    let v14 := lean_nat_overflow_mul v3 v13
    let v6 := v14
    return v6
  else
    let v7 := factor
    let v8 := imul v3 v7
    let v9 := iconst 64 0x1
    let v10 := ishl v8 v9
    let v11 := iconst 64 0x1
    let v12 := bor v10 v11
    let v6 := v12
    return v6

def byFirst.lean_nat_mul (lean_nat_big_mul : BitVec 64 → BitVec 64 → BitVec 64) (lean_nat_overflow_mul : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) (factor most : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v1 v5
    let v7 := most
    let v8 := icmp_ugt v6 v7
    if v8 != 0 then
      let v16 := factor
      let v17 := lean_nat_overflow_mul v6 v16
      let v9 := v17
      let v4 := v9
      return v4
    else
      let v10 := factor
      let v11 := imul v6 v10
      let v12 := iconst 64 0x1
      let v13 := ishl v11 v12
      let v14 := iconst 64 0x1
      let v15 := bor v13 v14
      let v9 := v15
      let v4 := v9
      return v4
  else
    let v18 := lean_nat_big_mul v1 v0
    let v4 := v18
    return v4

def ofSmall.byFirst.lean_nat_mul (lean_nat_overflow_mul : BitVec 64 → BitVec 64 → BitVec 64) (v1 : BitVec 64) (factor most : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v1 v2
  let v4 := most
  let v5 := icmp_ugt v3 v4
  if v5 != 0 then
    let v13 := factor
    let v14 := lean_nat_overflow_mul v3 v13
    let v6 := v14
    return v6
  else
    let v7 := factor
    let v8 := imul v3 v7
    let v9 := iconst 64 0x1
    let v10 := ishl v8 v9
    let v11 := iconst 64 0x1
    let v12 := bor v10 v11
    let v6 := v12
    return v6

def lean_nat_div (lean_nat_big_div : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := iconst 64 0x1
    let v9 := ushr v1 v8
    let v10 := iconst 64 0x1
    if v9 != 0 then
      let v12 := bor v7 v9
      let v13 := iconst 64 0x20
      let v14 := ushr v12 v13
      if v14 != 0 then
        let v20 ← udiv v7 v9
        let v15 := v20
        let v21 := iconst 64 0x1
        let v22 := ishl v15 v21
        let v23 := iconst 64 0x1
        let v24 := bor v22 v23
        let v11 := v24
        let v5 := v11
        return v5
      else
        let v16 := ireduce 32 v7
        let v17 := ireduce 32 v9
        let v18 ← udiv v16 v17
        let v19 := uextend 64 v18
        let v15 := v19
        let v21 := iconst 64 0x1
        let v22 := ishl v15 v21
        let v23 := iconst 64 0x1
        let v24 := bor v22 v23
        let v11 := v24
        let v5 := v11
        return v5
    else
      let v11 := v10
      let v5 := v11
      return v5
  else
    let v25 := lean_nat_big_div v0 v1
    let v5 := v25
    return v5

def ofSmall.lean_nat_div (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v0 v2
  let v4 := iconst 64 0x1
  let v5 := ushr v1 v4
  let v6 := iconst 64 0x1
  if v5 != 0 then
    let v8 := bor v3 v5
    let v9 := iconst 64 0x20
    let v10 := ushr v8 v9
    if v10 != 0 then
      let v16 ← udiv v3 v5
      let v11 := v16
      let v17 := iconst 64 0x1
      let v18 := ishl v11 v17
      let v19 := iconst 64 0x1
      let v20 := bor v18 v19
      let v7 := v20
      return v7
    else
      let v12 := ireduce 32 v3
      let v13 := ireduce 32 v5
      let v14 ← udiv v12 v13
      let v15 := uextend 64 v14
      let v11 := v15
      let v17 := iconst 64 0x1
      let v18 := ishl v11 v17
      let v19 := iconst 64 0x1
      let v20 := bor v18 v19
      let v7 := v20
      return v7
  else
    let v7 := v6
    return v7

def ofFirstSmall.lean_nat_div (lean_nat_big_div : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v1 v7
    let v9 := iconst 64 0x1
    if v8 != 0 then
      let v11 := bor v6 v8
      let v12 := iconst 64 0x20
      let v13 := ushr v11 v12
      if v13 != 0 then
        let v19 ← udiv v6 v8
        let v14 := v19
        let v20 := iconst 64 0x1
        let v21 := ishl v14 v20
        let v22 := iconst 64 0x1
        let v23 := bor v21 v22
        let v10 := v23
        let v4 := v10
        return v4
      else
        let v15 := ireduce 32 v6
        let v16 := ireduce 32 v8
        let v17 ← udiv v15 v16
        let v18 := uextend 64 v17
        let v14 := v18
        let v20 := iconst 64 0x1
        let v21 := ishl v14 v20
        let v22 := iconst 64 0x1
        let v23 := bor v21 v22
        let v10 := v23
        let v4 := v10
        return v4
    else
      let v10 := v9
      let v4 := v10
      return v4
  else
    let v24 := lean_nat_big_div v0 v1
    let v4 := v24
    return v4

def ofLastSmall.lean_nat_div (lean_nat_big_div : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v1 v7
    let v9 := iconst 64 0x1
    if v8 != 0 then
      let v11 := bor v6 v8
      let v12 := iconst 64 0x20
      let v13 := ushr v11 v12
      if v13 != 0 then
        let v19 ← udiv v6 v8
        let v14 := v19
        let v20 := iconst 64 0x1
        let v21 := ishl v14 v20
        let v22 := iconst 64 0x1
        let v23 := bor v21 v22
        let v10 := v23
        let v4 := v10
        return v4
      else
        let v15 := ireduce 32 v6
        let v16 := ireduce 32 v8
        let v17 ← udiv v15 v16
        let v18 := uextend 64 v17
        let v14 := v18
        let v20 := iconst 64 0x1
        let v21 := ishl v14 v20
        let v22 := iconst 64 0x1
        let v23 := bor v21 v22
        let v10 := v23
        let v4 := v10
        return v4
    else
      let v10 := v9
      let v4 := v10
      return v4
  else
    let v24 := lean_nat_big_div v0 v1
    let v4 := v24
    return v4

def ofItself.lean_nat_div (lean_nat_big_div : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v0 v7
    let v9 := iconst 64 0x1
    if v8 != 0 then
      let v11 := bor v6 v8
      let v12 := iconst 64 0x20
      let v13 := ushr v11 v12
      if v13 != 0 then
        let v19 ← udiv v6 v8
        let v14 := v19
        let v20 := iconst 64 0x1
        let v21 := ishl v14 v20
        let v22 := iconst 64 0x1
        let v23 := bor v21 v22
        let v10 := v23
        let v4 := v10
        return v4
      else
        let v15 := ireduce 32 v6
        let v16 := ireduce 32 v8
        let v17 ← udiv v15 v16
        let v18 := uextend 64 v17
        let v14 := v18
        let v20 := iconst 64 0x1
        let v21 := ishl v14 v20
        let v22 := iconst 64 0x1
        let v23 := bor v21 v22
        let v10 := v23
        let v4 := v10
        return v4
    else
      let v10 := v9
      let v4 := v10
      return v4
  else
    let v24 := lean_nat_big_div v0 v0
    let v4 := v24
    return v4

def byPower.lean_nat_div (lean_nat_big_div : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) (more : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := more
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ishl v6 v7
    let v9 := iconst 64 0x1
    let v10 := bor v8 v9
    let v4 := v10
    return v4
  else
    let v11 := lean_nat_big_div v0 v1
    let v4 := v11
    return v4

def ofSmall.byPower.lean_nat_div (v0 : BitVec 64) (more : BitVec 64) : Option (BitVec 64) := do
  let v2 := more
  let v3 := ushr v0 v2
  let v4 := iconst 64 0x1
  let v5 := ishl v3 v4
  let v6 := iconst 64 0x1
  let v7 := bor v5 v6
  return v7

def byOther.lean_nat_div (lean_nat_big_div : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) (times shift : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := times
    let v8 := umulhi v6 v7
    let v9 := shift
    let v10 := ushr v8 v9
    let v11 := iconst 64 0x1
    let v12 := ishl v10 v11
    let v13 := iconst 64 0x1
    let v14 := bor v12 v13
    let v4 := v14
    return v4
  else
    let v15 := lean_nat_big_div v0 v1
    let v4 := v15
    return v4

def ofSmall.byOther.lean_nat_div (v0 : BitVec 64) (times shift : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v0 v2
  let v4 := times
  let v5 := umulhi v3 v4
  let v6 := shift
  let v7 := ushr v5 v6
  let v8 := iconst 64 0x1
  let v9 := ishl v7 v8
  let v10 := iconst 64 0x1
  let v11 := bor v9 v10
  return v11

def whole.lean_nat_div (lean_nat_big_div : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := iconst 64 0x1
    let v9 := ushr v1 v8
    let v10 := iconst 64 0x1
    if v9 != 0 then
      let v12 ← udiv v7 v9
      let v13 := iconst 64 0x1
      let v14 := ishl v12 v13
      let v15 := iconst 64 0x1
      let v16 := bor v14 v15
      let v11 := v16
      let v5 := v11
      return v5
    else
      let v11 := v10
      let v5 := v11
      return v5
  else
    let v17 := lean_nat_big_div v0 v1
    let v5 := v17
    return v5

def whole.ofSmall.lean_nat_div (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v0 v2
  let v4 := iconst 64 0x1
  let v5 := ushr v1 v4
  let v6 := iconst 64 0x1
  if v5 != 0 then
    let v8 ← udiv v3 v5
    let v9 := iconst 64 0x1
    let v10 := ishl v8 v9
    let v11 := iconst 64 0x1
    let v12 := bor v10 v11
    let v7 := v12
    return v7
  else
    let v7 := v6
    return v7

def whole.ofFirstSmall.lean_nat_div (lean_nat_big_div : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v1 v7
    let v9 := iconst 64 0x1
    if v8 != 0 then
      let v11 ← udiv v6 v8
      let v12 := iconst 64 0x1
      let v13 := ishl v11 v12
      let v14 := iconst 64 0x1
      let v15 := bor v13 v14
      let v10 := v15
      let v4 := v10
      return v4
    else
      let v10 := v9
      let v4 := v10
      return v4
  else
    let v16 := lean_nat_big_div v0 v1
    let v4 := v16
    return v4

def whole.ofLastSmall.lean_nat_div (lean_nat_big_div : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v1 v7
    let v9 := iconst 64 0x1
    if v8 != 0 then
      let v11 ← udiv v6 v8
      let v12 := iconst 64 0x1
      let v13 := ishl v11 v12
      let v14 := iconst 64 0x1
      let v15 := bor v13 v14
      let v10 := v15
      let v4 := v10
      return v4
    else
      let v10 := v9
      let v4 := v10
      return v4
  else
    let v16 := lean_nat_big_div v0 v1
    let v4 := v16
    return v4

def whole.ofItself.lean_nat_div (lean_nat_big_div : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v0 v7
    let v9 := iconst 64 0x1
    if v8 != 0 then
      let v11 ← udiv v6 v8
      let v12 := iconst 64 0x1
      let v13 := ishl v11 v12
      let v14 := iconst 64 0x1
      let v15 := bor v13 v14
      let v10 := v15
      let v4 := v10
      return v4
    else
      let v10 := v9
      let v4 := v10
      return v4
  else
    let v16 := lean_nat_big_div v0 v0
    let v4 := v16
    return v4

def lean_nat_mod (lean_nat_big_mod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := iconst 64 0x1
    let v9 := ushr v1 v8
    if v9 != 0 then
      let v11 := bor v7 v9
      let v12 := iconst 64 0x20
      let v13 := ushr v11 v12
      if v13 != 0 then
        let v19 ← urem v7 v9
        let v14 := v19
        let v20 := iconst 64 0x1
        let v21 := ishl v14 v20
        let v22 := iconst 64 0x1
        let v23 := bor v21 v22
        let v10 := v23
        let v5 := v10
        return v5
      else
        let v15 := ireduce 32 v7
        let v16 := ireduce 32 v9
        let v17 ← urem v15 v16
        let v18 := uextend 64 v17
        let v14 := v18
        let v20 := iconst 64 0x1
        let v21 := ishl v14 v20
        let v22 := iconst 64 0x1
        let v23 := bor v21 v22
        let v10 := v23
        let v5 := v10
        return v5
    else
      let v10 := v0
      let v5 := v10
      return v5
  else
    let v24 := lean_nat_big_mod v0 v1
    let v5 := v24
    return v5

def ofSmall.lean_nat_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v0 v2
  let v4 := iconst 64 0x1
  let v5 := ushr v1 v4
  if v5 != 0 then
    let v7 := bor v3 v5
    let v8 := iconst 64 0x20
    let v9 := ushr v7 v8
    if v9 != 0 then
      let v15 ← urem v3 v5
      let v10 := v15
      let v16 := iconst 64 0x1
      let v17 := ishl v10 v16
      let v18 := iconst 64 0x1
      let v19 := bor v17 v18
      let v6 := v19
      return v6
    else
      let v11 := ireduce 32 v3
      let v12 := ireduce 32 v5
      let v13 ← urem v11 v12
      let v14 := uextend 64 v13
      let v10 := v14
      let v16 := iconst 64 0x1
      let v17 := ishl v10 v16
      let v18 := iconst 64 0x1
      let v19 := bor v17 v18
      let v6 := v19
      return v6
  else
    let v6 := v0
    return v6

def ofFirstSmall.lean_nat_mod (lean_nat_big_mod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v1 v7
    if v8 != 0 then
      let v10 := bor v6 v8
      let v11 := iconst 64 0x20
      let v12 := ushr v10 v11
      if v12 != 0 then
        let v18 ← urem v6 v8
        let v13 := v18
        let v19 := iconst 64 0x1
        let v20 := ishl v13 v19
        let v21 := iconst 64 0x1
        let v22 := bor v20 v21
        let v9 := v22
        let v4 := v9
        return v4
      else
        let v14 := ireduce 32 v6
        let v15 := ireduce 32 v8
        let v16 ← urem v14 v15
        let v17 := uextend 64 v16
        let v13 := v17
        let v19 := iconst 64 0x1
        let v20 := ishl v13 v19
        let v21 := iconst 64 0x1
        let v22 := bor v20 v21
        let v9 := v22
        let v4 := v9
        return v4
    else
      let v9 := v0
      let v4 := v9
      return v4
  else
    let v23 := lean_nat_big_mod v0 v1
    let v4 := v23
    return v4

def ofLastSmall.lean_nat_mod (lean_nat_big_mod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v1 v7
    if v8 != 0 then
      let v10 := bor v6 v8
      let v11 := iconst 64 0x20
      let v12 := ushr v10 v11
      if v12 != 0 then
        let v18 ← urem v6 v8
        let v13 := v18
        let v19 := iconst 64 0x1
        let v20 := ishl v13 v19
        let v21 := iconst 64 0x1
        let v22 := bor v20 v21
        let v9 := v22
        let v4 := v9
        return v4
      else
        let v14 := ireduce 32 v6
        let v15 := ireduce 32 v8
        let v16 ← urem v14 v15
        let v17 := uextend 64 v16
        let v13 := v17
        let v19 := iconst 64 0x1
        let v20 := ishl v13 v19
        let v21 := iconst 64 0x1
        let v22 := bor v20 v21
        let v9 := v22
        let v4 := v9
        return v4
    else
      let v9 := v0
      let v4 := v9
      return v4
  else
    let v23 := lean_nat_big_mod v0 v1
    let v4 := v23
    return v4

def ofItself.lean_nat_mod (lean_nat_big_mod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v0 v7
    if v8 != 0 then
      let v10 := bor v6 v8
      let v11 := iconst 64 0x20
      let v12 := ushr v10 v11
      if v12 != 0 then
        let v18 ← urem v6 v8
        let v13 := v18
        let v19 := iconst 64 0x1
        let v20 := ishl v13 v19
        let v21 := iconst 64 0x1
        let v22 := bor v20 v21
        let v9 := v22
        let v4 := v9
        return v4
      else
        let v14 := ireduce 32 v6
        let v15 := ireduce 32 v8
        let v16 ← urem v14 v15
        let v17 := uextend 64 v16
        let v13 := v17
        let v19 := iconst 64 0x1
        let v20 := ishl v13 v19
        let v21 := iconst 64 0x1
        let v22 := bor v20 v21
        let v9 := v22
        let v4 := v9
        return v4
    else
      let v9 := v0
      let v4 := v9
      return v4
  else
    let v23 := lean_nat_big_mod v0 v0
    let v4 := v23
    return v4

def byPower.lean_nat_mod (lean_nat_big_mod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) (mask : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := mask
    let v6 := band v0 v5
    let v7 := iconst 64 0x1
    let v8 := bor v6 v7
    let v4 := v8
    return v4
  else
    let v9 := lean_nat_big_mod v0 v1
    let v4 := v9
    return v4

def ofSmall.byPower.lean_nat_mod (v0 : BitVec 64) (mask : BitVec 64) : Option (BitVec 64) := do
  let v2 := mask
  let v3 := band v0 v2
  let v4 := iconst 64 0x1
  let v5 := bor v3 v4
  return v5

def byOther.lean_nat_mod (lean_nat_big_mod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) (times shift : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := times
    let v8 := umulhi v6 v7
    let v9 := shift
    let v10 := ushr v8 v9
    let v11 := iconst 64 0x1
    let v12 := ushr v1 v11
    let v13 := imul v10 v12
    let v14 := isub v6 v13
    let v15 := iconst 64 0x1
    let v16 := ishl v14 v15
    let v17 := iconst 64 0x1
    let v18 := bor v16 v17
    let v4 := v18
    return v4
  else
    let v19 := lean_nat_big_mod v0 v1
    let v4 := v19
    return v4

def ofSmall.byOther.lean_nat_mod (v0 : BitVec 64) (v1 : BitVec 64) (times shift : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v0 v2
  let v4 := times
  let v5 := umulhi v3 v4
  let v6 := shift
  let v7 := ushr v5 v6
  let v8 := iconst 64 0x1
  let v9 := ushr v1 v8
  let v10 := imul v7 v9
  let v11 := isub v3 v10
  let v12 := iconst 64 0x1
  let v13 := ishl v11 v12
  let v14 := iconst 64 0x1
  let v15 := bor v13 v14
  return v15

def leaves.lean_nat_mod (lean_nat_big_mod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) (rest inverse twos times : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := rest
    let v8 := inverse
    let v9 := twos
    let v10 := times
    let v11 := isub v6 v7
    let v12 := imul v11 v8
    let v13 := rotr v12 v9
    let v14 := icmp_ule v13 v10
    let v4 := v14
    return v4
  else
    let v15 := lean_nat_big_mod v0 v1
    let v16 := rest
    let v17 := iconst 64 0x1
    let v18 := ishl v16 v17
    let v19 := iconst 64 0x1
    let v20 := bor v18 v19
    let v21 := icmp_eq v15 v20
    let v4 := v21
    return v4

def ofSmall.leaves.lean_nat_mod (v0 : BitVec 64) (rest inverse twos times : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v0 v2
  let v4 := rest
  let v5 := inverse
  let v6 := twos
  let v7 := times
  let v8 := isub v3 v4
  let v9 := imul v8 v5
  let v10 := rotr v9 v6
  let v11 := icmp_ule v10 v7
  return v11

def whole.lean_nat_mod (lean_nat_big_mod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := iconst 64 0x1
    let v9 := ushr v1 v8
    if v9 != 0 then
      let v11 ← urem v7 v9
      let v12 := iconst 64 0x1
      let v13 := ishl v11 v12
      let v14 := iconst 64 0x1
      let v15 := bor v13 v14
      let v10 := v15
      let v5 := v10
      return v5
    else
      let v10 := v0
      let v5 := v10
      return v5
  else
    let v16 := lean_nat_big_mod v0 v1
    let v5 := v16
    return v5

def whole.ofSmall.lean_nat_mod (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v0 v2
  let v4 := iconst 64 0x1
  let v5 := ushr v1 v4
  if v5 != 0 then
    let v7 ← urem v3 v5
    let v8 := iconst 64 0x1
    let v9 := ishl v7 v8
    let v10 := iconst 64 0x1
    let v11 := bor v9 v10
    let v6 := v11
    return v6
  else
    let v6 := v0
    return v6

def whole.ofFirstSmall.lean_nat_mod (lean_nat_big_mod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v1 v7
    if v8 != 0 then
      let v10 ← urem v6 v8
      let v11 := iconst 64 0x1
      let v12 := ishl v10 v11
      let v13 := iconst 64 0x1
      let v14 := bor v12 v13
      let v9 := v14
      let v4 := v9
      return v4
    else
      let v9 := v0
      let v4 := v9
      return v4
  else
    let v15 := lean_nat_big_mod v0 v1
    let v4 := v15
    return v4

def whole.ofLastSmall.lean_nat_mod (lean_nat_big_mod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v1 v7
    if v8 != 0 then
      let v10 ← urem v6 v8
      let v11 := iconst 64 0x1
      let v12 := ishl v10 v11
      let v13 := iconst 64 0x1
      let v14 := bor v12 v13
      let v9 := v14
      let v4 := v9
      return v4
    else
      let v9 := v0
      let v4 := v9
      return v4
  else
    let v15 := lean_nat_big_mod v0 v1
    let v4 := v15
    return v4

def whole.ofItself.lean_nat_mod (lean_nat_big_mod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := ushr v0 v7
    if v8 != 0 then
      let v10 ← urem v6 v8
      let v11 := iconst 64 0x1
      let v12 := ishl v10 v11
      let v13 := iconst 64 0x1
      let v14 := bor v12 v13
      let v9 := v14
      let v4 := v9
      return v4
    else
      let v9 := v0
      let v4 := v9
      return v4
  else
    let v15 := lean_nat_big_mod v0 v0
    let v4 := v15
    return v4

def lean_nat_land (lean_nat_big_land : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := band v0 v1
    let v5 := v6
    return v5
  else
    let v7 := lean_nat_big_land v0 v1
    let v5 := v7
    return v5

def ofSmall.lean_nat_land (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  return v2

def ofFirstSmall.lean_nat_land (lean_nat_big_land : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := band v0 v1
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_land v0 v1
    let v4 := v6
    return v4

def ofLastSmall.lean_nat_land (lean_nat_big_land : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := band v0 v1
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_land v0 v1
    let v4 := v6
    return v4

def ofItself.lean_nat_land (lean_nat_big_land : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := band v0 v0
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_land v0 v0
    let v4 := v6
    return v4

def lean_nat_lor (lean_nat_big_lor : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := bor v0 v1
    let v5 := v6
    return v5
  else
    let v7 := lean_nat_big_lor v0 v1
    let v5 := v7
    return v5

def ofSmall.lean_nat_lor (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := bor v0 v1
  return v2

def ofFirstSmall.lean_nat_lor (lean_nat_big_lor : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := bor v0 v1
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_lor v0 v1
    let v4 := v6
    return v4

def ofLastSmall.lean_nat_lor (lean_nat_big_lor : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := bor v0 v1
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_lor v0 v1
    let v4 := v6
    return v4

def ofItself.lean_nat_lor (lean_nat_big_lor : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := bor v0 v0
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_lor v0 v0
    let v4 := v6
    return v4

def lean_nat_lxor (lean_nat_big_xor : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := bxor v0 v1
    let v7 := iconst 64 0x1
    let v8 := bor v6 v7
    let v5 := v8
    return v5
  else
    let v9 := lean_nat_big_xor v0 v1
    let v5 := v9
    return v5

def ofSmall.lean_nat_lxor (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := bxor v0 v1
  let v3 := iconst 64 0x1
  let v4 := bor v2 v3
  return v4

def ofFirstSmall.lean_nat_lxor (lean_nat_big_xor : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := bxor v0 v1
    let v6 := iconst 64 0x1
    let v7 := bor v5 v6
    let v4 := v7
    return v4
  else
    let v8 := lean_nat_big_xor v0 v1
    let v4 := v8
    return v4

def ofLastSmall.lean_nat_lxor (lean_nat_big_xor : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := bxor v0 v1
    let v6 := iconst 64 0x1
    let v7 := bor v5 v6
    let v4 := v7
    return v4
  else
    let v8 := lean_nat_big_xor v0 v1
    let v4 := v8
    return v4

def ofItself.lean_nat_lxor (lean_nat_big_xor : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := bxor v0 v0
    let v6 := iconst 64 0x1
    let v7 := bor v5 v6
    let v4 := v7
    return v4
  else
    let v8 := lean_nat_big_xor v0 v0
    let v4 := v8
    return v4

def lean_nat_shiftr (lean_nat_big_shiftr : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v1 v6
    let v8 := ushr v0 v7
    let v9 := iconst 64 0x1
    let v10 := bor v8 v9
    let v11 := iconst 64 0x1
    let v12 := iconst 64 0x40
    let v13 := icmp_ult v7 v12
    let v14 := select v13 v10 v11
    let v5 := v14
    return v5
  else
    let v15 := lean_nat_big_shiftr v0 v1
    let v5 := v15
    return v5

def ofSmall.lean_nat_shiftr (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v1 v2
  let v4 := ushr v0 v3
  let v5 := iconst 64 0x1
  let v6 := bor v4 v5
  let v7 := iconst 64 0x1
  let v8 := iconst 64 0x40
  let v9 := icmp_ult v3 v8
  let v10 := select v9 v6 v7
  return v10

def ofFirstSmall.lean_nat_shiftr (lean_nat_big_shiftr : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v1 v5
    let v7 := ushr v0 v6
    let v8 := iconst 64 0x1
    let v9 := bor v7 v8
    let v10 := iconst 64 0x1
    let v11 := iconst 64 0x40
    let v12 := icmp_ult v6 v11
    let v13 := select v12 v9 v10
    let v4 := v13
    return v4
  else
    let v14 := lean_nat_big_shiftr v0 v1
    let v4 := v14
    return v4

def ofLastSmall.lean_nat_shiftr (lean_nat_big_shiftr : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v1 v5
    let v7 := ushr v0 v6
    let v8 := iconst 64 0x1
    let v9 := bor v7 v8
    let v10 := iconst 64 0x1
    let v11 := iconst 64 0x40
    let v12 := icmp_ult v6 v11
    let v13 := select v12 v9 v10
    let v4 := v13
    return v4
  else
    let v14 := lean_nat_big_shiftr v0 v1
    let v4 := v14
    return v4

def ofItself.lean_nat_shiftr (lean_nat_big_shiftr : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := iconst 64 0x1
    let v6 := ushr v0 v5
    let v7 := ushr v0 v6
    let v8 := iconst 64 0x1
    let v9 := bor v7 v8
    let v10 := iconst 64 0x1
    let v11 := iconst 64 0x40
    let v12 := icmp_ult v6 v11
    let v13 := select v12 v9 v10
    let v4 := v13
    return v4
  else
    let v14 := lean_nat_big_shiftr v0 v0
    let v4 := v14
    return v4

def byLiteral.lean_nat_shiftr (lean_nat_big_shiftr : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) (count : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := count
    let v6 := ushr v0 v5
    let v7 := iconst 64 0x1
    let v8 := bor v6 v7
    let v4 := v8
    return v4
  else
    let v9 := lean_nat_big_shiftr v0 v1
    let v4 := v9
    return v4

def ofSmall.byLiteral.lean_nat_shiftr (v0 : BitVec 64) (count : BitVec 64) : Option (BitVec 64) := do
  let v2 := count
  let v3 := ushr v0 v2
  let v4 := iconst 64 0x1
  let v5 := bor v3 v4
  return v5

def lean_nat_pred (lean_nat_big_sub : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x3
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

def ofSmall.lean_nat_pred (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x3
  let v2 := iconst 64 0xffffffffffffffff
  let v3 := iadd v1 v2
  let v4 := (usub_overflow v0 v3).1
  let v5 := (usub_overflow v0 v3).2
  let v6 := iconst 64 0x1
  let v7 := select v5 v6 v4
  return v7

def noBorrow.lean_nat_pred (lean_nat_big_sub : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x3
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

def noBorrow.ofSmall.lean_nat_pred (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x3
  let v2 := icmp_uge v0 v1
  let v3 := isub v0 v1
  let v4 := iconst 64 0x1
  let v5 := iadd v3 v4
  let v6 := iconst 64 0x1
  let v7 := select v2 v5 v6
  return v7

def lean_nat_dec_eq (lean_nat_big_eq : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := icmp_eq v0 v1
    let v5 := v6
    return v5
  else
    let v7 := lean_nat_big_eq v0 v1
    let v5 := v7
    return v5

def ofSmall.lean_nat_dec_eq (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_eq v0 v1
  return v2

def ofFirstSmall.lean_nat_dec_eq (lean_nat_big_eq : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := icmp_eq v0 v1
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_eq v0 v1
    let v4 := v6
    return v4

def ofLastSmall.lean_nat_dec_eq (lean_nat_big_eq : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := icmp_eq v0 v1
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_eq v0 v1
    let v4 := v6
    return v4

def ofItself.lean_nat_dec_eq (lean_nat_big_eq : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := icmp_eq v0 v0
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_eq v0 v0
    let v4 := v6
    return v4

def ofBoxed.lean_nat_dec_eq (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := ishl v0 v2
  let v4 := iconst 64 0x1
  let _v5 := bor v3 v4
  let v6 := iconst 64 0x1
  let v7 := ishl v1 v6
  let v8 := iconst 64 0x1
  let _v9 := bor v7 v8
  let v10 := icmp_eq v0 v1
  return v10

def lean_nat_dec_lt (lean_nat_big_lt : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := icmp_ult v0 v1
    let v5 := v6
    return v5
  else
    let v7 := lean_nat_big_lt v0 v1
    let v5 := v7
    return v5

def ofSmall.lean_nat_dec_lt (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_ult v0 v1
  return v2

def ofFirstSmall.lean_nat_dec_lt (lean_nat_big_lt : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := icmp_ult v0 v1
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_lt v0 v1
    let v4 := v6
    return v4

def ofLastSmall.lean_nat_dec_lt (lean_nat_big_lt : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := icmp_ult v0 v1
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_lt v0 v1
    let v4 := v6
    return v4

def ofItself.lean_nat_dec_lt (lean_nat_big_lt : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := icmp_ult v0 v0
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_lt v0 v0
    let v4 := v6
    return v4

def ofBoxed.lean_nat_dec_lt (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := ishl v0 v2
  let v4 := iconst 64 0x1
  let _v5 := bor v3 v4
  let v6 := iconst 64 0x1
  let v7 := ishl v1 v6
  let v8 := iconst 64 0x1
  let _v9 := bor v7 v8
  let v10 := icmp_ult v0 v1
  return v10

def lean_nat_dec_le (lean_nat_big_le : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := icmp_ule v0 v1
    let v5 := v6
    return v5
  else
    let v7 := lean_nat_big_le v0 v1
    let v5 := v7
    return v5

def ofSmall.lean_nat_dec_le (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := icmp_ule v0 v1
  return v2

def ofFirstSmall.lean_nat_dec_le (lean_nat_big_le : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    let v5 := icmp_ule v0 v1
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_le v0 v1
    let v4 := v6
    return v4

def ofLastSmall.lean_nat_dec_le (lean_nat_big_le : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := icmp_ule v0 v1
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_le v0 v1
    let v4 := v6
    return v4

def ofItself.lean_nat_dec_le (lean_nat_big_le : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := band v0 v2
  if v3 != 0 then
    let v5 := icmp_ule v0 v0
    let v4 := v5
    return v4
  else
    let v6 := lean_nat_big_le v0 v0
    let v4 := v6
    return v4

def ofBoxed.lean_nat_dec_le (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := ishl v0 v2
  let v4 := iconst 64 0x1
  let _v5 := bor v3 v4
  let v6 := iconst 64 0x1
  let v7 := ishl v1 v6
  let v8 := iconst 64 0x1
  let _v9 := bor v7 v8
  let v10 := icmp_ule v0 v1
  return v10

def lean_nat_to_int (lean_big_size_t_to_int : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0xffffffff
  let v2 := icmp_ule v0 v1
  if v2 != 0 then
    let v3 := v0
    return v3
  else
    let v4 := iconst 64 0x1
    let v5 := band v0 v4
    if v5 != 0 then
      let v6 := iconst 64 0x1
      let v7 := ushr v0 v6
      let v8 := lean_big_size_t_to_int v7
      let v3 := v8
      return v3
    else
      let v3 := v0
      return v3

def lean_nat_abs (lean_big_int_to_nat : Mem → BitVec 64 → Mem × BitVec 64) (lean_int_big_lt : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 8) (lean_int_big_neg : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 32 v5
    let v7 := iabs v6
    let v8 := uextend 64 v7
    let v9 := iconst 64 0x1
    let v10 := ishl v8 v9
    let v11 := iconst 64 0x1
    let v12 := bor v10 v11
    let v3 := v12
    return (m, v3)
  else
    let v13 := iconst 64 0x1
    let v14 := (lean_int_big_lt m v0 v13).2
    let m := (lean_int_big_lt m v0 v13).1
    if v14 != 0 then
      let v17 := (lean_int_big_neg m v0).2
      let m := (lean_int_big_neg m v0).1
      let v18 := iconst 64 0x1
      let v19 := band v17 v18
      if v19 != 0 then
        let v16 := v17
        let v3 := v16
        return (m, v3)
      else
        let v15 := v17
        let v31 := (lean_big_int_to_nat m v15).2
        let m := (lean_big_int_to_nat m v15).1
        let v16 := v31
        let v3 := v16
        return (m, v3)
    else
      let v20 := load 32 m v0 0
      let v21 := iconst 32 0x0
      let v22 := icmp_eq v20 v21
      if v22 != 0 then
        let v15 := v0
        let v31 := (lean_big_int_to_nat m v15).2
        let m := (lean_big_int_to_nat m v15).1
        let v16 := v31
        let v3 := v16
        return (m, v3)
      else
        let v23 := iconst 32 0x0
        let v24 := icmp_slt v20 v23
        if v24 != 0 then
          let v27 := iconst 32 0x90000000
          let v28 := icmp_ugt v20 v27
          if v28 != 0 then
            let v29 := iconst 32 0x1
            let m := atomic_rmw_sub m v0 v29
            let v15 := v0
            let v31 := (lean_big_int_to_nat m v15).2
            let m := (lean_big_int_to_nat m v15).1
            let v16 := v31
            let v3 := v16
            return (m, v3)
          else
            let v15 := v0
            let v31 := (lean_big_int_to_nat m v15).2
            let m := (lean_big_int_to_nat m v15).1
            let v16 := v31
            let v3 := v16
            return (m, v3)
        else
          let v25 := iconst 32 0x1
          let v26 := iadd v20 v25
          let m := store m v26 v0 0
          let v15 := v0
          let v31 := (lean_big_int_to_nat m v15).2
          let m := (lean_big_int_to_nat m v15).1
          let v16 := v31
          let v3 := v16
          return (m, v3)

def lean_int_add (lean_big_int64_to_int : BitVec 64 → BitVec 64) (lean_int_big_add : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := ireduce 32 v7
    let v9 := iconst 64 0x1
    let v10 := ushr v1 v9
    let v11 := ireduce 32 v10
    let v12 := (sadd_overflow v8 v11).1
    let v13 := (sadd_overflow v8 v11).2
    if v13 != 0 then
      let v20 := sextend 64 v8
      let v21 := sextend 64 v11
      let v22 := iadd v20 v21
      let v23 := lean_big_int64_to_int v22
      let v14 := v23
      let v5 := v14
      return v5
    else
      let v15 := uextend 64 v12
      let v16 := iconst 64 0x1
      let v17 := ishl v15 v16
      let v18 := iconst 64 0x1
      let v19 := bor v17 v18
      let v14 := v19
      let v5 := v14
      return v5
  else
    let v24 := lean_int_big_add v0 v1
    let v5 := v24
    return v5

def lean_int_sub (lean_big_int64_to_int : BitVec 64 → BitVec 64) (lean_int_big_sub : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := ireduce 32 v7
    let v9 := iconst 64 0x1
    let v10 := ushr v1 v9
    let v11 := ireduce 32 v10
    let v12 := (ssub_overflow v8 v11).1
    let v13 := (ssub_overflow v8 v11).2
    if v13 != 0 then
      let v20 := sextend 64 v8
      let v21 := sextend 64 v11
      let v22 := isub v20 v21
      let v23 := lean_big_int64_to_int v22
      let v14 := v23
      let v5 := v14
      return v5
    else
      let v15 := uextend 64 v12
      let v16 := iconst 64 0x1
      let v17 := ishl v15 v16
      let v18 := iconst 64 0x1
      let v19 := bor v17 v18
      let v14 := v19
      let v5 := v14
      return v5
  else
    let v24 := lean_int_big_sub v0 v1
    let v5 := v24
    return v5

def lean_int_mul (lean_big_int64_to_int : BitVec 64 → BitVec 64) (lean_int_big_mul : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := ireduce 32 v7
    let v9 := iconst 64 0x1
    let v10 := ushr v1 v9
    let v11 := ireduce 32 v10
    let v12 := (smul_overflow v8 v11).1
    let v13 := (smul_overflow v8 v11).2
    if v13 != 0 then
      let v20 := sextend 64 v8
      let v21 := sextend 64 v11
      let v22 := imul v20 v21
      let v23 := lean_big_int64_to_int v22
      let v14 := v23
      let v5 := v14
      return v5
    else
      let v15 := uextend 64 v12
      let v16 := iconst 64 0x1
      let v17 := ishl v15 v16
      let v18 := iconst 64 0x1
      let v19 := bor v17 v18
      let v14 := v19
      let v5 := v14
      return v5
  else
    let v24 := lean_int_big_mul v0 v1
    let v5 := v24
    return v5

def lean_int_div (lean_big_int64_to_int : BitVec 64 → BitVec 64) (lean_int_big_div : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := ireduce 32 v7
    let v9 := iconst 64 0x1
    let v10 := ushr v1 v9
    let v11 := ireduce 32 v10
    let v12 := iconst 64 0x1
    if v11 != 0 then
      let v14 := iabs v11
      let v15 := iconst 32 0x1f
      let _v16 := sshr v8 v15
      let v17 := iabs v8
      let v18 ← udiv v17 v14
      let v19 := uextend 64 v18
      let v20 := bxor v8 v11
      let v21 := ineg v19
      let v22 := iconst 32 0x0
      let v23 := icmp_slt v20 v22
      let v24 := select v23 v21 v19
      let v25 := ireduce 32 v24
      let v26 := sextend 64 v25
      let v27 := icmp_eq v26 v24
      if v27 != 0 then
        let v29 := uextend 64 v25
        let v30 := iconst 64 0x1
        let v31 := ishl v29 v30
        let v32 := iconst 64 0x1
        let v33 := bor v31 v32
        let v28 := v33
        let v13 := v28
        let v5 := v13
        return v5
      else
        let v34 := lean_big_int64_to_int v24
        let v28 := v34
        let v13 := v28
        let v5 := v13
        return v5
    else
      let v13 := v12
      let v5 := v13
      return v5
  else
    let v35 := lean_int_big_div v0 v1
    let v5 := v35
    return v5

def lean_int_mod (lean_int_big_mod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := ireduce 32 v7
    let v9 := iconst 64 0x1
    let v10 := ushr v1 v9
    let v11 := ireduce 32 v10
    if v11 != 0 then
      let v13 := iabs v11
      let v14 := iconst 32 0x1f
      let v15 := sshr v8 v14
      let v16 := iabs v8
      let v17 ← urem v16 v13
      let v18 := bxor v17 v15
      let v19 := isub v18 v15
      let v20 := uextend 64 v19
      let v21 := iconst 64 0x1
      let v22 := ishl v20 v21
      let v23 := iconst 64 0x1
      let v24 := bor v22 v23
      let v12 := v24
      let v5 := v12
      return v5
    else
      let v12 := v0
      let v5 := v12
      return v5
  else
    let v25 := lean_int_big_mod v0 v1
    let v5 := v25
    return v5

def lean_int_ediv (lean_big_int64_to_int : BitVec 64 → BitVec 64) (lean_int_big_ediv : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := ireduce 32 v7
    let v9 := iconst 64 0x1
    let v10 := ushr v1 v9
    let v11 := ireduce 32 v10
    let v12 := iconst 64 0x1
    if v11 != 0 then
      let v14 := iabs v11
      let v15 := iconst 32 0x1f
      let v16 := sshr v8 v15
      let v17 := bxor v8 v16
      let v18 ← udiv v17 v14
      let v19 := bxor v18 v16
      let v20 := sextend 64 v19
      let v21 := ineg v20
      let v22 := iconst 32 0x0
      let v23 := icmp_slt v11 v22
      let v24 := select v23 v21 v20
      let v25 := ireduce 32 v24
      let v26 := sextend 64 v25
      let v27 := icmp_eq v26 v24
      if v27 != 0 then
        let v29 := uextend 64 v25
        let v30 := iconst 64 0x1
        let v31 := ishl v29 v30
        let v32 := iconst 64 0x1
        let v33 := bor v31 v32
        let v28 := v33
        let v13 := v28
        let v5 := v13
        return v5
      else
        let v34 := lean_big_int64_to_int v24
        let v28 := v34
        let v13 := v28
        let v5 := v13
        return v5
    else
      let v13 := v12
      let v5 := v13
      return v5
  else
    let v35 := lean_int_big_ediv v0 v1
    let v5 := v35
    return v5

def lean_int_emod (lean_int_big_emod : BitVec 64 → BitVec 64 → BitVec 64) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := ireduce 32 v7
    let v9 := iconst 64 0x1
    let v10 := ushr v1 v9
    let v11 := ireduce 32 v10
    if v11 != 0 then
      let v13 := iabs v11
      let v14 := iconst 32 0x1f
      let v15 := sshr v8 v14
      let v16 := bxor v8 v15
      let v17 ← urem v16 v13
      let v18 := bxor v17 v15
      let v19 := band v13 v15
      let v20 := iadd v18 v19
      let v21 := uextend 64 v20
      let v22 := iconst 64 0x1
      let v23 := ishl v21 v22
      let v24 := iconst 64 0x1
      let v25 := bor v23 v24
      let v12 := v25
      let v5 := v12
      return v5
    else
      let v12 := v0
      let v5 := v12
      return v5
  else
    let v26 := lean_int_big_emod v0 v1
    let v5 := v26
    return v5

def lean_int_neg (lean_big_int64_to_int : BitVec 64 → BitVec 64) (lean_int_big_neg : BitVec 64 → BitVec 64) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 32 v5
    let v7 := iconst 32 0x0
    let v8 := (ssub_overflow v7 v6).1
    let v9 := (ssub_overflow v7 v6).2
    if v9 != 0 then
      let v16 := sextend 64 v7
      let v17 := sextend 64 v6
      let v18 := isub v16 v17
      let v19 := lean_big_int64_to_int v18
      let v10 := v19
      let v3 := v10
      return v3
    else
      let v11 := uextend 64 v8
      let v12 := iconst 64 0x1
      let v13 := ishl v11 v12
      let v14 := iconst 64 0x1
      let v15 := bor v13 v14
      let v10 := v15
      let v3 := v10
      return v3
  else
    let v20 := lean_int_big_neg v0
    let v3 := v20
    return v3

def lean_int_dec_eq (lean_int_big_eq : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := icmp_eq v0 v1
    let v5 := v6
    return v5
  else
    let v7 := lean_int_big_eq v0 v1
    let v5 := v7
    return v5

def lean_int_dec_lt (lean_int_big_lt : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := ireduce 32 v7
    let v9 := iconst 64 0x1
    let v10 := ushr v1 v9
    let v11 := ireduce 32 v10
    let v12 := icmp_slt v8 v11
    let v5 := v12
    return v5
  else
    let v13 := lean_int_big_lt v0 v1
    let v5 := v13
    return v5

def lean_int_dec_le (lean_int_big_le : BitVec 64 → BitVec 64 → BitVec 8) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := band v0 v1
  let v3 := iconst 64 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v0 v6
    let v8 := ireduce 32 v7
    let v9 := iconst 64 0x1
    let v10 := ushr v1 v9
    let v11 := ireduce 32 v10
    let v12 := icmp_sle v8 v11
    let v5 := v12
    return v5
  else
    let v13 := lean_int_big_le v0 v1
    let v5 := v13
    return v5

def lean_int_dec_nonneg (lean_int_big_nonneg : BitVec 64 → BitVec 8) (v0 : BitVec 64) : Option (BitVec 8) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 32 v5
    let v7 := iconst 32 0x0
    let v8 := icmp_sge v6 v7
    let v3 := v8
    return v3
  else
    let v9 := lean_int_big_nonneg v0
    let v3 := v9
    return v3

def l_Int_toNat (lean_big_int_to_nat : Mem → BitVec 64 → Mem × BitVec 64) (lean_int_big_lt : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 8) (m : Mem) (v0 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v1 := iconst 64 0x1
  let v2 := band v0 v1
  if v2 != 0 then
    let v4 := iconst 64 0x1
    let v5 := ushr v0 v4
    let v6 := ireduce 32 v5
    let v7 := iconst 32 0x0
    let v8 := icmp_slt v6 v7
    let v9 := iconst 64 0x1
    let v10 := select v8 v9 v0
    let v3 := v10
    return (m, v3)
  else
    let v11 := iconst 64 0x1
    let v12 := (lean_int_big_lt m v0 v11).2
    let m := (lean_int_big_lt m v0 v11).1
    if v12 != 0 then
      let v13 := v11
      let v3 := v13
      return (m, v3)
    else
      let v14 := load 32 m v0 0
      let v15 := iconst 32 0x0
      let v16 := icmp_eq v14 v15
      if v16 != 0 then
        let v25 := (lean_big_int_to_nat m v0).2
        let m := (lean_big_int_to_nat m v0).1
        let v13 := v25
        let v3 := v13
        return (m, v3)
      else
        let v17 := iconst 32 0x0
        let v18 := icmp_slt v14 v17
        if v18 != 0 then
          let v21 := iconst 32 0x90000000
          let v22 := icmp_ugt v14 v21
          if v22 != 0 then
            let v23 := iconst 32 0x1
            let m := atomic_rmw_sub m v0 v23
            let v25 := (lean_big_int_to_nat m v0).2
            let m := (lean_big_int_to_nat m v0).1
            let v13 := v25
            let v3 := v13
            return (m, v3)
          else
            let v25 := (lean_big_int_to_nat m v0).2
            let m := (lean_big_int_to_nat m v0).1
            let v13 := v25
            let v3 := v13
            return (m, v3)
        else
          let v19 := iconst 32 0x1
          let v20 := iadd v14 v19
          let m := store m v20 v0 0
          let v25 := (lean_big_int_to_nat m v0).2
          let m := (lean_big_int_to_nat m v0).1
          let v13 := v25
          let v3 := v13
          return (m, v3)

def lean_array_fset (lean_copy_expand_array_nonlinear : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := load 32 m v0 0
  let v6 := iconst 32 0x1
  let v7 := icmp_eq v5 v6
  if v7 != 0 then
    let v8 := v0
    let v11 := iconst 64 0x3
    let v12 := ishl v4 v11
    let v13 := iadd v8 v12
    let v14 := load 64 m v13 24
    let m := store m v2 v13 24
    let v15 := ireduce 8 v14
    let v16 := iconst 8 0x1
    let v17 := band v15 v16
    if v17 != 0 then
      return (m, v8)
    else
      let v18 := load 32 m v14 0
      let v19 := iconst 32 0x0
      let v20 := icmp_eq v18 v19
      if v20 != 0 then
        return (m, v8)
      else
        let v21 := iconst 32 0x1
        let v22 := icmp_sle v18 v21
        if v22 != 0 then
          let m := lean_dec_ref_cold m v14
          return (m, v8)
        else
          let v23 := iconst 32 0x1
          let v24 := isub v18 v23
          let m := store m v24 v14 0
          return (m, v8)
  else
    let v9 := iconst 8 0x0
    let v10 := (lean_copy_expand_array_nonlinear m v0 v9).2
    let m := (lean_copy_expand_array_nonlinear m v0 v9).1
    let v8 := v10
    let v11 := iconst 64 0x3
    let v12 := ishl v4 v11
    let v13 := iadd v8 v12
    let v14 := load 64 m v13 24
    let m := store m v2 v13 24
    let v15 := ireduce 8 v14
    let v16 := iconst 8 0x1
    let v17 := band v15 v16
    if v17 != 0 then
      return (m, v8)
    else
      let v18 := load 32 m v14 0
      let v19 := iconst 32 0x0
      let v20 := icmp_eq v18 v19
      if v20 != 0 then
        return (m, v8)
      else
        let v21 := iconst 32 0x1
        let v22 := icmp_sle v18 v21
        if v22 != 0 then
          let m := lean_dec_ref_cold m v14
          return (m, v8)
        else
          let v23 := iconst 32 0x1
          let v24 := isub v18 v23
          let m := store m v24 v14 0
          return (m, v8)

def atBoxed.lean_array_fset (lean_copy_expand_array_nonlinear : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x1
  let _v6 := bor v4 v5
  let v7 := load 32 m v0 0
  let v8 := iconst 32 0x1
  let v9 := icmp_eq v7 v8
  if v9 != 0 then
    let v10 := v0
    let v13 := iconst 64 0x3
    let v14 := ishl v1 v13
    let v15 := iadd v10 v14
    let v16 := load 64 m v15 24
    let m := store m v2 v15 24
    let v17 := ireduce 8 v16
    let v18 := iconst 8 0x1
    let v19 := band v17 v18
    if v19 != 0 then
      return (m, v10)
    else
      let v20 := load 32 m v16 0
      let v21 := iconst 32 0x0
      let v22 := icmp_eq v20 v21
      if v22 != 0 then
        return (m, v10)
      else
        let v23 := iconst 32 0x1
        let v24 := icmp_sle v20 v23
        if v24 != 0 then
          let m := lean_dec_ref_cold m v16
          return (m, v10)
        else
          let v25 := iconst 32 0x1
          let v26 := isub v20 v25
          let m := store m v26 v16 0
          return (m, v10)
  else
    let v11 := iconst 8 0x0
    let v12 := (lean_copy_expand_array_nonlinear m v0 v11).2
    let m := (lean_copy_expand_array_nonlinear m v0 v11).1
    let v10 := v12
    let v13 := iconst 64 0x3
    let v14 := ishl v1 v13
    let v15 := iadd v10 v14
    let v16 := load 64 m v15 24
    let m := store m v2 v15 24
    let v17 := ireduce 8 v16
    let v18 := iconst 8 0x1
    let v19 := band v17 v18
    if v19 != 0 then
      return (m, v10)
    else
      let v20 := load 32 m v16 0
      let v21 := iconst 32 0x0
      let v22 := icmp_eq v20 v21
      if v22 != 0 then
        return (m, v10)
      else
        let v23 := iconst 32 0x1
        let v24 := icmp_sle v20 v23
        if v24 != 0 then
          let m := lean_dec_ref_cold m v16
          return (m, v10)
        else
          let v25 := iconst 32 0x1
          let v26 := isub v20 v25
          let m := store m v26 v16 0
          return (m, v10)

def heldOnce.lean_array_fset (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := iconst 64 0x3
  let v6 := ishl v4 v5
  let v7 := iadd v0 v6
  let v8 := load 64 m v7 24
  let m := store m v2 v7 24
  let v9 := ireduce 8 v8
  let v10 := iconst 8 0x1
  let v11 := band v9 v10
  if v11 != 0 then
    return (m, v0)
  else
    let v12 := load 32 m v8 0
    let v13 := iconst 32 0x0
    let v14 := icmp_eq v12 v13
    if v14 != 0 then
      return (m, v0)
    else
      let v15 := iconst 32 0x1
      let v16 := icmp_sle v12 v15
      if v16 != 0 then
        let m := lean_dec_ref_cold m v8
        return (m, v0)
      else
        let v17 := iconst 32 0x1
        let v18 := isub v12 v17
        let m := store m v18 v8 0
        return (m, v0)

def atBoxed.heldOnce.lean_array_fset (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x1
  let _v6 := bor v4 v5
  let v7 := iconst 64 0x3
  let v8 := ishl v1 v7
  let v9 := iadd v0 v8
  let v10 := load 64 m v9 24
  let m := store m v2 v9 24
  let v11 := ireduce 8 v10
  let v12 := iconst 8 0x1
  let v13 := band v11 v12
  if v13 != 0 then
    return (m, v0)
  else
    let v14 := load 32 m v10 0
    let v15 := iconst 32 0x0
    let v16 := icmp_eq v14 v15
    if v16 != 0 then
      return (m, v0)
    else
      let v17 := iconst 32 0x1
      let v18 := icmp_sle v14 v17
      if v18 != 0 then
        let m := lean_dec_ref_cold m v10
        return (m, v0)
      else
        let v19 := iconst 32 0x1
        let v20 := isub v14 v19
        let m := store m v20 v10 0
        return (m, v0)

def lean_array_uset (lean_copy_expand_array_nonlinear : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := load 32 m v0 0
  let v4 := iconst 32 0x1
  let v5 := icmp_eq v3 v4
  if v5 != 0 then
    let v6 := v0
    let v9 := iconst 64 0x3
    let v10 := ishl v1 v9
    let v11 := iadd v6 v10
    let v12 := load 64 m v11 24
    let m := store m v2 v11 24
    let v13 := ireduce 8 v12
    let v14 := iconst 8 0x1
    let v15 := band v13 v14
    if v15 != 0 then
      return (m, v6)
    else
      let v16 := load 32 m v12 0
      let v17 := iconst 32 0x0
      let v18 := icmp_eq v16 v17
      if v18 != 0 then
        return (m, v6)
      else
        let v19 := iconst 32 0x1
        let v20 := icmp_sle v16 v19
        if v20 != 0 then
          let m := lean_dec_ref_cold m v12
          return (m, v6)
        else
          let v21 := iconst 32 0x1
          let v22 := isub v16 v21
          let m := store m v22 v12 0
          return (m, v6)
  else
    let v7 := iconst 8 0x0
    let v8 := (lean_copy_expand_array_nonlinear m v0 v7).2
    let m := (lean_copy_expand_array_nonlinear m v0 v7).1
    let v6 := v8
    let v9 := iconst 64 0x3
    let v10 := ishl v1 v9
    let v11 := iadd v6 v10
    let v12 := load 64 m v11 24
    let m := store m v2 v11 24
    let v13 := ireduce 8 v12
    let v14 := iconst 8 0x1
    let v15 := band v13 v14
    if v15 != 0 then
      return (m, v6)
    else
      let v16 := load 32 m v12 0
      let v17 := iconst 32 0x0
      let v18 := icmp_eq v16 v17
      if v18 != 0 then
        return (m, v6)
      else
        let v19 := iconst 32 0x1
        let v20 := icmp_sle v16 v19
        if v20 != 0 then
          let m := lean_dec_ref_cold m v12
          return (m, v6)
        else
          let v21 := iconst 32 0x1
          let v22 := isub v16 v21
          let m := store m v22 v12 0
          return (m, v6)

def heldOnce.lean_array_uset (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x3
  let v4 := ishl v1 v3
  let v5 := iadd v0 v4
  let v6 := load 64 m v5 24
  let m := store m v2 v5 24
  let v7 := ireduce 8 v6
  let v8 := iconst 8 0x1
  let v9 := band v7 v8
  if v9 != 0 then
    return (m, v0)
  else
    let v10 := load 32 m v6 0
    let v11 := iconst 32 0x0
    let v12 := icmp_eq v10 v11
    if v12 != 0 then
      return (m, v0)
    else
      let v13 := iconst 32 0x1
      let v14 := icmp_sle v10 v13
      if v14 != 0 then
        let m := lean_dec_ref_cold m v6
        return (m, v0)
      else
        let v15 := iconst 32 0x1
        let v16 := isub v10 v15
        let m := store m v16 v6 0
        return (m, v0)

def lean_array_set (lean_array_set_panic : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64) (lean_copy_expand_array_nonlinear : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v4 := iconst 64 0x1
  let v5 := band v1 v4
  if v5 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v1 v6
    let v8 := load 64 m v0 8
    let v9 := icmp_ult v7 v8
    if v9 != 0 then
      let v10 := load 32 m v0 0
      let v11 := iconst 32 0x1
      let v12 := icmp_eq v10 v11
      if v12 != 0 then
        let v13 := v0
        let v16 := iconst 64 0x3
        let v17 := ishl v7 v16
        let v18 := iadd v13 v17
        let v19 := load 64 m v18 24
        let m := store m v2 v18 24
        let v20 := ireduce 8 v19
        let v21 := iconst 8 0x1
        let v22 := band v20 v21
        if v22 != 0 then
          let v3 := v13
          return (m, v3)
        else
          let v23 := load 32 m v19 0
          let v24 := iconst 32 0x0
          let v25 := icmp_eq v23 v24
          if v25 != 0 then
            let v3 := v13
            return (m, v3)
          else
            let v26 := iconst 32 0x1
            let v27 := icmp_sle v23 v26
            if v27 != 0 then
              let m := lean_dec_ref_cold m v19
              let v3 := v13
              return (m, v3)
            else
              let v28 := iconst 32 0x1
              let v29 := isub v23 v28
              let m := store m v29 v19 0
              let v3 := v13
              return (m, v3)
      else
        let v14 := iconst 8 0x0
        let v15 := (lean_copy_expand_array_nonlinear m v0 v14).2
        let m := (lean_copy_expand_array_nonlinear m v0 v14).1
        let v13 := v15
        let v16 := iconst 64 0x3
        let v17 := ishl v7 v16
        let v18 := iadd v13 v17
        let v19 := load 64 m v18 24
        let m := store m v2 v18 24
        let v20 := ireduce 8 v19
        let v21 := iconst 8 0x1
        let v22 := band v20 v21
        if v22 != 0 then
          let v3 := v13
          return (m, v3)
        else
          let v23 := load 32 m v19 0
          let v24 := iconst 32 0x0
          let v25 := icmp_eq v23 v24
          if v25 != 0 then
            let v3 := v13
            return (m, v3)
          else
            let v26 := iconst 32 0x1
            let v27 := icmp_sle v23 v26
            if v27 != 0 then
              let m := lean_dec_ref_cold m v19
              let v3 := v13
              return (m, v3)
            else
              let v28 := iconst 32 0x1
              let v29 := isub v23 v28
              let m := store m v29 v19 0
              let v3 := v13
              return (m, v3)
    else
      let v30 := (lean_array_set_panic m v0 v2).2
      let m := (lean_array_set_panic m v0 v2).1
      let v3 := v30
      return (m, v3)
  else
    let v30 := (lean_array_set_panic m v0 v2).2
    let m := (lean_array_set_panic m v0 v2).1
    let v3 := v30
    return (m, v3)

def atSmall.lean_array_set (lean_array_set_panic : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64) (lean_copy_expand_array_nonlinear : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v4 := iconst 64 0x1
  let v5 := ushr v1 v4
  let v6 := load 64 m v0 8
  let v7 := icmp_ult v5 v6
  if v7 != 0 then
    let v8 := load 32 m v0 0
    let v9 := iconst 32 0x1
    let v10 := icmp_eq v8 v9
    if v10 != 0 then
      let v11 := v0
      let v14 := iconst 64 0x3
      let v15 := ishl v5 v14
      let v16 := iadd v11 v15
      let v17 := load 64 m v16 24
      let m := store m v2 v16 24
      let v18 := ireduce 8 v17
      let v19 := iconst 8 0x1
      let v20 := band v18 v19
      if v20 != 0 then
        let v3 := v11
        return (m, v3)
      else
        let v21 := load 32 m v17 0
        let v22 := iconst 32 0x0
        let v23 := icmp_eq v21 v22
        if v23 != 0 then
          let v3 := v11
          return (m, v3)
        else
          let v24 := iconst 32 0x1
          let v25 := icmp_sle v21 v24
          if v25 != 0 then
            let m := lean_dec_ref_cold m v17
            let v3 := v11
            return (m, v3)
          else
            let v26 := iconst 32 0x1
            let v27 := isub v21 v26
            let m := store m v27 v17 0
            let v3 := v11
            return (m, v3)
    else
      let v12 := iconst 8 0x0
      let v13 := (lean_copy_expand_array_nonlinear m v0 v12).2
      let m := (lean_copy_expand_array_nonlinear m v0 v12).1
      let v11 := v13
      let v14 := iconst 64 0x3
      let v15 := ishl v5 v14
      let v16 := iadd v11 v15
      let v17 := load 64 m v16 24
      let m := store m v2 v16 24
      let v18 := ireduce 8 v17
      let v19 := iconst 8 0x1
      let v20 := band v18 v19
      if v20 != 0 then
        let v3 := v11
        return (m, v3)
      else
        let v21 := load 32 m v17 0
        let v22 := iconst 32 0x0
        let v23 := icmp_eq v21 v22
        if v23 != 0 then
          let v3 := v11
          return (m, v3)
        else
          let v24 := iconst 32 0x1
          let v25 := icmp_sle v21 v24
          if v25 != 0 then
            let m := lean_dec_ref_cold m v17
            let v3 := v11
            return (m, v3)
          else
            let v26 := iconst 32 0x1
            let v27 := isub v21 v26
            let m := store m v27 v17 0
            let v3 := v11
            return (m, v3)
  else
    let v28 := (lean_array_set_panic m v0 v2).2
    let m := (lean_array_set_panic m v0 v2).1
    let v3 := v28
    return (m, v3)

def atBoxed.lean_array_set (lean_array_set_panic : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64) (lean_copy_expand_array_nonlinear : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x1
  let v6 := bor v4 v5
  let v8 := iconst 64 0x1
  let v9 := band v6 v8
  if v9 != 0 then
    let v10 := load 64 m v0 8
    let v11 := icmp_ult v1 v10
    if v11 != 0 then
      let v12 := load 32 m v0 0
      let v13 := iconst 32 0x1
      let v14 := icmp_eq v12 v13
      if v14 != 0 then
        let v15 := v0
        let v18 := iconst 64 0x3
        let v19 := ishl v1 v18
        let v20 := iadd v15 v19
        let v21 := load 64 m v20 24
        let m := store m v2 v20 24
        let v22 := ireduce 8 v21
        let v23 := iconst 8 0x1
        let v24 := band v22 v23
        if v24 != 0 then
          let v7 := v15
          return (m, v7)
        else
          let v25 := load 32 m v21 0
          let v26 := iconst 32 0x0
          let v27 := icmp_eq v25 v26
          if v27 != 0 then
            let v7 := v15
            return (m, v7)
          else
            let v28 := iconst 32 0x1
            let v29 := icmp_sle v25 v28
            if v29 != 0 then
              let m := lean_dec_ref_cold m v21
              let v7 := v15
              return (m, v7)
            else
              let v30 := iconst 32 0x1
              let v31 := isub v25 v30
              let m := store m v31 v21 0
              let v7 := v15
              return (m, v7)
      else
        let v16 := iconst 8 0x0
        let v17 := (lean_copy_expand_array_nonlinear m v0 v16).2
        let m := (lean_copy_expand_array_nonlinear m v0 v16).1
        let v15 := v17
        let v18 := iconst 64 0x3
        let v19 := ishl v1 v18
        let v20 := iadd v15 v19
        let v21 := load 64 m v20 24
        let m := store m v2 v20 24
        let v22 := ireduce 8 v21
        let v23 := iconst 8 0x1
        let v24 := band v22 v23
        if v24 != 0 then
          let v7 := v15
          return (m, v7)
        else
          let v25 := load 32 m v21 0
          let v26 := iconst 32 0x0
          let v27 := icmp_eq v25 v26
          if v27 != 0 then
            let v7 := v15
            return (m, v7)
          else
            let v28 := iconst 32 0x1
            let v29 := icmp_sle v25 v28
            if v29 != 0 then
              let m := lean_dec_ref_cold m v21
              let v7 := v15
              return (m, v7)
            else
              let v30 := iconst 32 0x1
              let v31 := isub v25 v30
              let m := store m v31 v21 0
              let v7 := v15
              return (m, v7)
    else
      let v32 := (lean_array_set_panic m v0 v2).2
      let m := (lean_array_set_panic m v0 v2).1
      let v7 := v32
      return (m, v7)
  else
    let v32 := (lean_array_set_panic m v0 v2).2
    let m := (lean_array_set_panic m v0 v2).1
    let v7 := v32
    return (m, v7)

def heldOnce.lean_array_set (lean_array_set_panic : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64) (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v4 := iconst 64 0x1
  let v5 := band v1 v4
  if v5 != 0 then
    let v6 := iconst 64 0x1
    let v7 := ushr v1 v6
    let v8 := load 64 m v0 8
    let v9 := icmp_ult v7 v8
    if v9 != 0 then
      let v10 := iconst 64 0x3
      let v11 := ishl v7 v10
      let v12 := iadd v0 v11
      let v13 := load 64 m v12 24
      let m := store m v2 v12 24
      let v14 := ireduce 8 v13
      let v15 := iconst 8 0x1
      let v16 := band v14 v15
      if v16 != 0 then
        let v3 := v0
        return (m, v3)
      else
        let v17 := load 32 m v13 0
        let v18 := iconst 32 0x0
        let v19 := icmp_eq v17 v18
        if v19 != 0 then
          let v3 := v0
          return (m, v3)
        else
          let v20 := iconst 32 0x1
          let v21 := icmp_sle v17 v20
          if v21 != 0 then
            let m := lean_dec_ref_cold m v13
            let v3 := v0
            return (m, v3)
          else
            let v22 := iconst 32 0x1
            let v23 := isub v17 v22
            let m := store m v23 v13 0
            let v3 := v0
            return (m, v3)
    else
      let v24 := (lean_array_set_panic m v0 v2).2
      let m := (lean_array_set_panic m v0 v2).1
      let v3 := v24
      return (m, v3)
  else
    let v24 := (lean_array_set_panic m v0 v2).2
    let m := (lean_array_set_panic m v0 v2).1
    let v3 := v24
    return (m, v3)

def atSmall.heldOnce.lean_array_set (lean_array_set_panic : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64) (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v4 := iconst 64 0x1
  let v5 := ushr v1 v4
  let v6 := load 64 m v0 8
  let v7 := icmp_ult v5 v6
  if v7 != 0 then
    let v8 := iconst 64 0x3
    let v9 := ishl v5 v8
    let v10 := iadd v0 v9
    let v11 := load 64 m v10 24
    let m := store m v2 v10 24
    let v12 := ireduce 8 v11
    let v13 := iconst 8 0x1
    let v14 := band v12 v13
    if v14 != 0 then
      let v3 := v0
      return (m, v3)
    else
      let v15 := load 32 m v11 0
      let v16 := iconst 32 0x0
      let v17 := icmp_eq v15 v16
      if v17 != 0 then
        let v3 := v0
        return (m, v3)
      else
        let v18 := iconst 32 0x1
        let v19 := icmp_sle v15 v18
        if v19 != 0 then
          let m := lean_dec_ref_cold m v11
          let v3 := v0
          return (m, v3)
        else
          let v20 := iconst 32 0x1
          let v21 := isub v15 v20
          let m := store m v21 v11 0
          let v3 := v0
          return (m, v3)
  else
    let v22 := (lean_array_set_panic m v0 v2).2
    let m := (lean_array_set_panic m v0 v2).1
    let v3 := v22
    return (m, v3)

def atBoxed.heldOnce.lean_array_set (lean_array_set_panic : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64) (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x1
  let v6 := bor v4 v5
  let v8 := iconst 64 0x1
  let v9 := band v6 v8
  if v9 != 0 then
    let v10 := load 64 m v0 8
    let v11 := icmp_ult v1 v10
    if v11 != 0 then
      let v12 := iconst 64 0x3
      let v13 := ishl v1 v12
      let v14 := iadd v0 v13
      let v15 := load 64 m v14 24
      let m := store m v2 v14 24
      let v16 := ireduce 8 v15
      let v17 := iconst 8 0x1
      let v18 := band v16 v17
      if v18 != 0 then
        let v7 := v0
        return (m, v7)
      else
        let v19 := load 32 m v15 0
        let v20 := iconst 32 0x0
        let v21 := icmp_eq v19 v20
        if v21 != 0 then
          let v7 := v0
          return (m, v7)
        else
          let v22 := iconst 32 0x1
          let v23 := icmp_sle v19 v22
          if v23 != 0 then
            let m := lean_dec_ref_cold m v15
            let v7 := v0
            return (m, v7)
          else
            let v24 := iconst 32 0x1
            let v25 := isub v19 v24
            let m := store m v25 v15 0
            let v7 := v0
            return (m, v7)
    else
      let v26 := (lean_array_set_panic m v0 v2).2
      let m := (lean_array_set_panic m v0 v2).1
      let v7 := v26
      return (m, v7)
  else
    let v26 := (lean_array_set_panic m v0 v2).2
    let m := (lean_array_set_panic m v0 v2).1
    let v7 := v26
    return (m, v7)

def lean_array_fswap (lean_copy_expand_array_nonlinear : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := iconst 64 0x1
  let v6 := ushr v2 v5
  let v7 := load 32 m v0 0
  let v8 := iconst 32 0x1
  let v9 := icmp_eq v7 v8
  if v9 != 0 then
    let v10 := v0
    let v13 := iconst 64 0x3
    let v14 := ishl v4 v13
    let v15 := iconst 64 0x3
    let v16 := ishl v6 v15
    let v17 := iadd v10 v14
    let v18 := iadd v10 v16
    let v19 := load 64 m v17 24
    let v20 := load 64 m v18 24
    let m := store m v20 v17 24
    let m := store m v19 v18 24
    return (m, v10)
  else
    let v11 := iconst 8 0x0
    let v12 := (lean_copy_expand_array_nonlinear m v0 v11).2
    let m := (lean_copy_expand_array_nonlinear m v0 v11).1
    let v10 := v12
    let v13 := iconst 64 0x3
    let v14 := ishl v4 v13
    let v15 := iconst 64 0x3
    let v16 := ishl v6 v15
    let v17 := iadd v10 v14
    let v18 := iadd v10 v16
    let v19 := load 64 m v17 24
    let v20 := load 64 m v18 24
    let m := store m v20 v17 24
    let m := store m v19 v18 24
    return (m, v10)

def heldOnce.lean_array_fswap (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := iconst 64 0x1
  let v6 := ushr v2 v5
  let v7 := iconst 64 0x3
  let v8 := ishl v4 v7
  let v9 := iconst 64 0x3
  let v10 := ishl v6 v9
  let v11 := iadd v0 v8
  let v12 := iadd v0 v10
  let v13 := load 64 m v11 24
  let v14 := load 64 m v12 24
  let m := store m v14 v11 24
  let m := store m v13 v12 24
  return (m, v0)

def lean_array_uswap (lean_copy_expand_array_nonlinear : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := load 32 m v0 0
  let v4 := iconst 32 0x1
  let v5 := icmp_eq v3 v4
  if v5 != 0 then
    let v6 := v0
    let v9 := iconst 64 0x3
    let v10 := ishl v1 v9
    let v11 := iconst 64 0x3
    let v12 := ishl v2 v11
    let v13 := iadd v6 v10
    let v14 := iadd v6 v12
    let v15 := load 64 m v13 24
    let v16 := load 64 m v14 24
    let m := store m v16 v13 24
    let m := store m v15 v14 24
    return (m, v6)
  else
    let v7 := iconst 8 0x0
    let v8 := (lean_copy_expand_array_nonlinear m v0 v7).2
    let m := (lean_copy_expand_array_nonlinear m v0 v7).1
    let v6 := v8
    let v9 := iconst 64 0x3
    let v10 := ishl v1 v9
    let v11 := iconst 64 0x3
    let v12 := ishl v2 v11
    let v13 := iadd v6 v10
    let v14 := iadd v6 v12
    let v15 := load 64 m v13 24
    let v16 := load 64 m v14 24
    let m := store m v16 v13 24
    let m := store m v15 v14 24
    return (m, v6)

def heldOnce.lean_array_uswap (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x3
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x3
  let v6 := ishl v2 v5
  let v7 := iadd v0 v4
  let v8 := iadd v0 v6
  let v9 := load 64 m v7 24
  let v10 := load 64 m v8 24
  let m := store m v10 v7 24
  let m := store m v9 v8 24
  return (m, v0)

def lean_array_swap (lean_copy_expand_array_nonlinear : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v4 := band v1 v2
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v7 := iconst 64 0x1
    let v8 := ushr v1 v7
    let v9 := iconst 64 0x1
    let v10 := ushr v2 v9
    let v11 := load 64 m v0 8
    let v12 := icmp_ult v8 v11
    let v13 := icmp_ult v10 v11
    let v14 := band v12 v13
    if v14 != 0 then
      let v15 := load 32 m v0 0
      let v16 := iconst 32 0x1
      let v17 := icmp_eq v15 v16
      if v17 != 0 then
        let v18 := v0
        let v21 := iconst 64 0x3
        let v22 := ishl v8 v21
        let v23 := iconst 64 0x3
        let v24 := ishl v10 v23
        let v25 := iadd v18 v22
        let v26 := iadd v18 v24
        let v27 := load 64 m v25 24
        let v28 := load 64 m v26 24
        let m := store m v28 v25 24
        let m := store m v27 v26 24
        let v3 := v18
        return (m, v3)
      else
        let v19 := iconst 8 0x0
        let v20 := (lean_copy_expand_array_nonlinear m v0 v19).2
        let m := (lean_copy_expand_array_nonlinear m v0 v19).1
        let v18 := v20
        let v21 := iconst 64 0x3
        let v22 := ishl v8 v21
        let v23 := iconst 64 0x3
        let v24 := ishl v10 v23
        let v25 := iadd v18 v22
        let v26 := iadd v18 v24
        let v27 := load 64 m v25 24
        let v28 := load 64 m v26 24
        let m := store m v28 v25 24
        let m := store m v27 v26 24
        let v3 := v18
        return (m, v3)
    else
      let v3 := v0
      return (m, v3)
  else
    let v3 := v0
    return (m, v3)

def atSmall.lean_array_swap (lean_copy_expand_array_nonlinear : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v4 := iconst 64 0x1
  let v5 := ushr v1 v4
  let v6 := iconst 64 0x1
  let v7 := ushr v2 v6
  let v8 := load 64 m v0 8
  let v9 := icmp_ult v5 v8
  let v10 := icmp_ult v7 v8
  let v11 := band v9 v10
  if v11 != 0 then
    let v12 := load 32 m v0 0
    let v13 := iconst 32 0x1
    let v14 := icmp_eq v12 v13
    if v14 != 0 then
      let v15 := v0
      let v18 := iconst 64 0x3
      let v19 := ishl v5 v18
      let v20 := iconst 64 0x3
      let v21 := ishl v7 v20
      let v22 := iadd v15 v19
      let v23 := iadd v15 v21
      let v24 := load 64 m v22 24
      let v25 := load 64 m v23 24
      let m := store m v25 v22 24
      let m := store m v24 v23 24
      let v3 := v15
      return (m, v3)
    else
      let v16 := iconst 8 0x0
      let v17 := (lean_copy_expand_array_nonlinear m v0 v16).2
      let m := (lean_copy_expand_array_nonlinear m v0 v16).1
      let v15 := v17
      let v18 := iconst 64 0x3
      let v19 := ishl v5 v18
      let v20 := iconst 64 0x3
      let v21 := ishl v7 v20
      let v22 := iadd v15 v19
      let v23 := iadd v15 v21
      let v24 := load 64 m v22 24
      let v25 := load 64 m v23 24
      let m := store m v25 v22 24
      let m := store m v24 v23 24
      let v3 := v15
      return (m, v3)
  else
    let v3 := v0
    return (m, v3)

def heldOnce.lean_array_swap (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v4 := band v1 v2
  let v5 := iconst 64 0x1
  let v6 := band v4 v5
  if v6 != 0 then
    let v7 := iconst 64 0x1
    let v8 := ushr v1 v7
    let v9 := iconst 64 0x1
    let v10 := ushr v2 v9
    let v11 := load 64 m v0 8
    let v12 := icmp_ult v8 v11
    let v13 := icmp_ult v10 v11
    let v14 := band v12 v13
    if v14 != 0 then
      let v15 := iconst 64 0x3
      let v16 := ishl v8 v15
      let v17 := iconst 64 0x3
      let v18 := ishl v10 v17
      let v19 := iadd v0 v16
      let v20 := iadd v0 v18
      let v21 := load 64 m v19 24
      let v22 := load 64 m v20 24
      let m := store m v22 v19 24
      let m := store m v21 v20 24
      let v3 := v0
      return (m, v3)
    else
      let v3 := v0
      return (m, v3)
  else
    let v3 := v0
    return (m, v3)

def atSmall.heldOnce.lean_array_swap (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v4 := iconst 64 0x1
  let v5 := ushr v1 v4
  let v6 := iconst 64 0x1
  let v7 := ushr v2 v6
  let v8 := load 64 m v0 8
  let v9 := icmp_ult v5 v8
  let v10 := icmp_ult v7 v8
  let v11 := band v9 v10
  if v11 != 0 then
    let v12 := iconst 64 0x3
    let v13 := ishl v5 v12
    let v14 := iconst 64 0x3
    let v15 := ishl v7 v14
    let v16 := iadd v0 v13
    let v17 := iadd v0 v15
    let v18 := load 64 m v16 24
    let v19 := load 64 m v17 24
    let m := store m v19 v16 24
    let m := store m v18 v17 24
    let v3 := v0
    return (m, v3)
  else
    let v3 := v0
    return (m, v3)

def lean_sarray_size (m : Mem) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := load 64 m v0 8
  return v1

def lean_byte_array_size (m : Mem) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := load 64 m v0 8
  let v2 := iconst 64 0x1
  let v3 := ishl v1 v2
  let v4 := iconst 64 0x1
  let v5 := bor v3 v4
  return v5

def lean_byte_array_fget (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v1 v2
  let v4 := iadd v0 v3
  let v5 := load 8 m v4 24
  return v5

def atBoxed.lean_byte_array_fget (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := ishl v1 v2
  let v4 := iconst 64 0x1
  let _v5 := bor v3 v4
  let v6 := iadd v0 v1
  let v7 := load 8 m v6 24
  return v7

def lean_byte_array_uget (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iadd v0 v1
  let v3 := load 8 m v2 24
  return v3

def lean_byte_array_get (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v1 v2
  let v4 := load 64 m v0 8
  let v5 := icmp_ult v3 v4
  let v6 := iconst 64 0x1
  let v7 := band v1 v6
  let v8 := uextend 64 v5
  let v9 := band v7 v8
  if v9 != 0 then
    let v11 := iadd v0 v3
    let v12 := load 8 m v11 24
    let v10 := v12
    return v10
  else
    let v13 := iconst 8 0x0
    let v10 := v13
    return v10

def atSmall.lean_byte_array_get (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v1 v2
  let v4 := load 64 m v0 8
  let v5 := icmp_ult v3 v4
  if v5 != 0 then
    let v7 := iadd v0 v3
    let v8 := load 8 m v7 24
    let v6 := v8
    return v6
  else
    let v9 := iconst 8 0x0
    let v6 := v9
    return v6

def atBoxed.lean_byte_array_get (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 8) := do
  let v2 := iconst 64 0x1
  let v3 := ishl v1 v2
  let v4 := iconst 64 0x1
  let v5 := bor v3 v4
  let v6 := load 64 m v0 8
  let v7 := icmp_ult v1 v6
  let v8 := iconst 64 0x1
  let v9 := band v5 v8
  let v10 := uextend 64 v7
  let v11 := band v9 v10
  if v11 != 0 then
    let v13 := iadd v0 v1
    let v14 := load 8 m v13 24
    let v12 := v14
    return v12
  else
    let v15 := iconst 8 0x0
    let v12 := v15
    return v12

def lean_byte_array_fset (lean_copy_byte_array : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := load 32 m v0 0
  let v6 := iconst 32 0x1
  let v7 := icmp_eq v5 v6
  if v7 != 0 then
    let v8 := v0
    let v10 := iadd v8 v4
    let m := store m v2 v10 24
    return (m, v8)
  else
    let v9 := (lean_copy_byte_array m v0).2
    let m := (lean_copy_byte_array m v0).1
    let v8 := v9
    let v10 := iadd v8 v4
    let m := store m v2 v10 24
    return (m, v8)

def atBoxed.lean_byte_array_fset (lean_copy_byte_array : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x1
  let _v6 := bor v4 v5
  let v7 := load 32 m v0 0
  let v8 := iconst 32 0x1
  let v9 := icmp_eq v7 v8
  if v9 != 0 then
    let v10 := v0
    let v12 := iadd v10 v1
    let m := store m v2 v12 24
    return (m, v10)
  else
    let v11 := (lean_copy_byte_array m v0).2
    let m := (lean_copy_byte_array m v0).1
    let v10 := v11
    let v12 := iadd v10 v1
    let m := store m v2 v12 24
    return (m, v10)

def heldOnce.lean_byte_array_fset (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := iadd v0 v4
  let m := store m v2 v5 24
  return (m, v0)

def atBoxed.heldOnce.lean_byte_array_fset (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x1
  let _v6 := bor v4 v5
  let v7 := iadd v0 v1
  let m := store m v2 v7 24
  return (m, v0)

def lean_byte_array_uset (lean_copy_byte_array : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v3 := load 32 m v0 0
  let v4 := iconst 32 0x1
  let v5 := icmp_eq v3 v4
  if v5 != 0 then
    let v6 := v0
    let v8 := iadd v6 v1
    let m := store m v2 v8 24
    return (m, v6)
  else
    let v7 := (lean_copy_byte_array m v0).2
    let m := (lean_copy_byte_array m v0).1
    let v6 := v7
    let v8 := iadd v6 v1
    let m := store m v2 v8 24
    return (m, v6)

def heldOnce.lean_byte_array_uset (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v3 := iadd v0 v1
  let m := store m v2 v3 24
  return (m, v0)

def lean_byte_array_set (lean_copy_byte_array : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := load 64 m v0 8
  let v6 := icmp_ult v4 v5
  let v7 := iconst 64 0x1
  let v8 := band v1 v7
  let v9 := uextend 64 v6
  let v10 := band v8 v9
  if v10 != 0 then
    let v12 := load 32 m v0 0
    let v13 := iconst 32 0x1
    let v14 := icmp_eq v12 v13
    if v14 != 0 then
      let v15 := v0
      let v17 := iadd v15 v4
      let m := store m v2 v17 24
      let v11 := v15
      return (m, v11)
    else
      let v16 := (lean_copy_byte_array m v0).2
      let m := (lean_copy_byte_array m v0).1
      let v15 := v16
      let v17 := iadd v15 v4
      let m := store m v2 v17 24
      let v11 := v15
      return (m, v11)
  else
    let v11 := v0
    return (m, v11)

def atSmall.lean_byte_array_set (lean_copy_byte_array : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := load 64 m v0 8
  let v6 := icmp_ult v4 v5
  if v6 != 0 then
    let v8 := load 32 m v0 0
    let v9 := iconst 32 0x1
    let v10 := icmp_eq v8 v9
    if v10 != 0 then
      let v11 := v0
      let v13 := iadd v11 v4
      let m := store m v2 v13 24
      let v7 := v11
      return (m, v7)
    else
      let v12 := (lean_copy_byte_array m v0).2
      let m := (lean_copy_byte_array m v0).1
      let v11 := v12
      let v13 := iadd v11 v4
      let m := store m v2 v13 24
      let v7 := v11
      return (m, v7)
  else
    let v7 := v0
    return (m, v7)

def atBoxed.lean_byte_array_set (lean_copy_byte_array : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x1
  let v6 := bor v4 v5
  let v7 := load 64 m v0 8
  let v8 := icmp_ult v1 v7
  let v9 := iconst 64 0x1
  let v10 := band v6 v9
  let v11 := uextend 64 v8
  let v12 := band v10 v11
  if v12 != 0 then
    let v14 := load 32 m v0 0
    let v15 := iconst 32 0x1
    let v16 := icmp_eq v14 v15
    if v16 != 0 then
      let v17 := v0
      let v19 := iadd v17 v1
      let m := store m v2 v19 24
      let v13 := v17
      return (m, v13)
    else
      let v18 := (lean_copy_byte_array m v0).2
      let m := (lean_copy_byte_array m v0).1
      let v17 := v18
      let v19 := iadd v17 v1
      let m := store m v2 v19 24
      let v13 := v17
      return (m, v13)
  else
    let v13 := v0
    return (m, v13)

def heldOnce.lean_byte_array_set (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := load 64 m v0 8
  let v6 := icmp_ult v4 v5
  let v7 := iconst 64 0x1
  let v8 := band v1 v7
  let v9 := uextend 64 v6
  let v10 := band v8 v9
  if v10 != 0 then
    let v12 := iadd v0 v4
    let m := store m v2 v12 24
    let v11 := v0
    return (m, v11)
  else
    let v11 := v0
    return (m, v11)

def atSmall.heldOnce.lean_byte_array_set (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := load 64 m v0 8
  let v6 := icmp_ult v4 v5
  if v6 != 0 then
    let v8 := iadd v0 v4
    let m := store m v2 v8 24
    let v7 := v0
    return (m, v7)
  else
    let v7 := v0
    return (m, v7)

def atBoxed.heldOnce.lean_byte_array_set (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x1
  let v6 := bor v4 v5
  let v7 := load 64 m v0 8
  let v8 := icmp_ult v1 v7
  let v9 := iconst 64 0x1
  let v10 := band v6 v9
  let v11 := uextend 64 v8
  let v12 := band v10 v11
  if v12 != 0 then
    let v14 := iadd v0 v1
    let m := store m v2 v14 24
    let v13 := v0
    return (m, v13)
  else
    let v13 := v0
    return (m, v13)

def lean_byte_array_push (lean_byte_array_push : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v2 := load 32 m v0 0
  let v3 := iconst 32 0x1
  let v4 := icmp_eq v2 v3
  let v5 := load 64 m v0 8
  let v6 := load 64 m v0 16
  let v7 := icmp_ult v5 v6
  let v8 := band v4 v7
  if v8 != 0 then
    let v10 := iadd v0 v5
    let m := store m v1 v10 24
    let v11 := iconst 64 0x1
    let v12 := iadd v5 v11
    let m := store m v12 v0 8
    let v9 := v0
    return (m, v9)
  else
    let v13 := (lean_byte_array_push m v0 v1).2
    let m := (lean_byte_array_push m v0 v1).1
    let v9 := v13
    return (m, v9)

def heldOnce.lean_byte_array_push (lean_byte_array_push : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 8) : Option (Mem × BitVec 64) := do
  let v2 := load 64 m v0 8
  let v3 := load 64 m v0 16
  let v4 := icmp_ult v2 v3
  if v4 != 0 then
    let v6 := iadd v0 v2
    let m := store m v1 v6 24
    let v7 := iconst 64 0x1
    let v8 := iadd v2 v7
    let m := store m v8 v0 8
    let v5 := v0
    return (m, v5)
  else
    let v9 := (lean_byte_array_push m v0 v1).2
    let m := (lean_byte_array_push m v0 v1).1
    let v5 := v9
    return (m, v5)

def lean_float_array_size (m : Mem) (v0 : BitVec 64) : Option (BitVec 64) := do
  let v1 := load 64 m v0 8
  let v2 := iconst 64 0x1
  let v3 := ishl v1 v2
  let v4 := iconst 64 0x1
  let v5 := bor v3 v4
  return v5

def lean_float_array_fget (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v1 v2
  let v4 := iconst 64 0x3
  let v5 := ishl v3 v4
  let v6 := iadd v0 v5
  let v7 := load 64 m v6 24
  return v7

def atBoxed.lean_float_array_fget (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ishl v1 v2
  let v4 := iconst 64 0x1
  let _v5 := bor v3 v4
  let v6 := iconst 64 0x3
  let v7 := ishl v1 v6
  let v8 := iadd v0 v7
  let v9 := load 64 m v8 24
  return v9

def lean_float_array_uget (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x3
  let v3 := ishl v1 v2
  let v4 := iadd v0 v3
  let v5 := load 64 m v4 24
  return v5

def lean_float_array_get (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v1 v2
  let v4 := load 64 m v0 8
  let v5 := icmp_ult v3 v4
  let v6 := iconst 64 0x1
  let v7 := band v1 v6
  let v8 := uextend 64 v5
  let v9 := band v7 v8
  if v9 != 0 then
    let v11 := iconst 64 0x3
    let v12 := ishl v3 v11
    let v13 := iadd v0 v12
    let v14 := load 64 m v13 24
    let v10 := v14
    return v10
  else
    let v15 := f64const 0x0
    let v10 := v15
    return v10

def atSmall.lean_float_array_get (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ushr v1 v2
  let v4 := load 64 m v0 8
  let v5 := icmp_ult v3 v4
  if v5 != 0 then
    let v7 := iconst 64 0x3
    let v8 := ishl v3 v7
    let v9 := iadd v0 v8
    let v10 := load 64 m v9 24
    let v6 := v10
    return v6
  else
    let v11 := f64const 0x0
    let v6 := v11
    return v6

def atBoxed.lean_float_array_get (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (BitVec 64) := do
  let v2 := iconst 64 0x1
  let v3 := ishl v1 v2
  let v4 := iconst 64 0x1
  let v5 := bor v3 v4
  let v6 := load 64 m v0 8
  let v7 := icmp_ult v1 v6
  let v8 := iconst 64 0x1
  let v9 := band v5 v8
  let v10 := uextend 64 v7
  let v11 := band v9 v10
  if v11 != 0 then
    let v13 := iconst 64 0x3
    let v14 := ishl v1 v13
    let v15 := iadd v0 v14
    let v16 := load 64 m v15 24
    let v12 := v16
    return v12
  else
    let v17 := f64const 0x0
    let v12 := v17
    return v12

def lean_float_array_fset (lean_copy_float_array : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := load 32 m v0 0
  let v6 := iconst 32 0x1
  let v7 := icmp_eq v5 v6
  if v7 != 0 then
    let v8 := v0
    let v10 := iconst 64 0x3
    let v11 := ishl v4 v10
    let v12 := iadd v8 v11
    let m := store m v2 v12 24
    return (m, v8)
  else
    let v9 := (lean_copy_float_array m v0).2
    let m := (lean_copy_float_array m v0).1
    let v8 := v9
    let v10 := iconst 64 0x3
    let v11 := ishl v4 v10
    let v12 := iadd v8 v11
    let m := store m v2 v12 24
    return (m, v8)

def atBoxed.lean_float_array_fset (lean_copy_float_array : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x1
  let _v6 := bor v4 v5
  let v7 := load 32 m v0 0
  let v8 := iconst 32 0x1
  let v9 := icmp_eq v7 v8
  if v9 != 0 then
    let v10 := v0
    let v12 := iconst 64 0x3
    let v13 := ishl v1 v12
    let v14 := iadd v10 v13
    let m := store m v2 v14 24
    return (m, v10)
  else
    let v11 := (lean_copy_float_array m v0).2
    let m := (lean_copy_float_array m v0).1
    let v10 := v11
    let v12 := iconst 64 0x3
    let v13 := ishl v1 v12
    let v14 := iadd v10 v13
    let m := store m v2 v14 24
    return (m, v10)

def heldOnce.lean_float_array_fset (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := iconst 64 0x3
  let v6 := ishl v4 v5
  let v7 := iadd v0 v6
  let m := store m v2 v7 24
  return (m, v0)

def atBoxed.heldOnce.lean_float_array_fset (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x1
  let _v6 := bor v4 v5
  let v7 := iconst 64 0x3
  let v8 := ishl v1 v7
  let v9 := iadd v0 v8
  let m := store m v2 v9 24
  return (m, v0)

def lean_float_array_uset (lean_copy_float_array : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := load 32 m v0 0
  let v4 := iconst 32 0x1
  let v5 := icmp_eq v3 v4
  if v5 != 0 then
    let v6 := v0
    let v8 := iconst 64 0x3
    let v9 := ishl v1 v8
    let v10 := iadd v6 v9
    let m := store m v2 v10 24
    return (m, v6)
  else
    let v7 := (lean_copy_float_array m v0).2
    let m := (lean_copy_float_array m v0).1
    let v6 := v7
    let v8 := iconst 64 0x3
    let v9 := ishl v1 v8
    let v10 := iadd v6 v9
    let m := store m v2 v10 24
    return (m, v6)

def heldOnce.lean_float_array_uset (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x3
  let v4 := ishl v1 v3
  let v5 := iadd v0 v4
  let m := store m v2 v5 24
  return (m, v0)

def lean_float_array_set (lean_copy_float_array : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := load 64 m v0 8
  let v6 := icmp_ult v4 v5
  let v7 := iconst 64 0x1
  let v8 := band v1 v7
  let v9 := uextend 64 v6
  let v10 := band v8 v9
  if v10 != 0 then
    let v12 := load 32 m v0 0
    let v13 := iconst 32 0x1
    let v14 := icmp_eq v12 v13
    if v14 != 0 then
      let v15 := v0
      let v17 := iconst 64 0x3
      let v18 := ishl v4 v17
      let v19 := iadd v15 v18
      let m := store m v2 v19 24
      let v11 := v15
      return (m, v11)
    else
      let v16 := (lean_copy_float_array m v0).2
      let m := (lean_copy_float_array m v0).1
      let v15 := v16
      let v17 := iconst 64 0x3
      let v18 := ishl v4 v17
      let v19 := iadd v15 v18
      let m := store m v2 v19 24
      let v11 := v15
      return (m, v11)
  else
    let v11 := v0
    return (m, v11)

def atSmall.lean_float_array_set (lean_copy_float_array : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := load 64 m v0 8
  let v6 := icmp_ult v4 v5
  if v6 != 0 then
    let v8 := load 32 m v0 0
    let v9 := iconst 32 0x1
    let v10 := icmp_eq v8 v9
    if v10 != 0 then
      let v11 := v0
      let v13 := iconst 64 0x3
      let v14 := ishl v4 v13
      let v15 := iadd v11 v14
      let m := store m v2 v15 24
      let v7 := v11
      return (m, v7)
    else
      let v12 := (lean_copy_float_array m v0).2
      let m := (lean_copy_float_array m v0).1
      let v11 := v12
      let v13 := iconst 64 0x3
      let v14 := ishl v4 v13
      let v15 := iadd v11 v14
      let m := store m v2 v15 24
      let v7 := v11
      return (m, v7)
  else
    let v7 := v0
    return (m, v7)

def atBoxed.lean_float_array_set (lean_copy_float_array : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x1
  let v6 := bor v4 v5
  let v7 := load 64 m v0 8
  let v8 := icmp_ult v1 v7
  let v9 := iconst 64 0x1
  let v10 := band v6 v9
  let v11 := uextend 64 v8
  let v12 := band v10 v11
  if v12 != 0 then
    let v14 := load 32 m v0 0
    let v15 := iconst 32 0x1
    let v16 := icmp_eq v14 v15
    if v16 != 0 then
      let v17 := v0
      let v19 := iconst 64 0x3
      let v20 := ishl v1 v19
      let v21 := iadd v17 v20
      let m := store m v2 v21 24
      let v13 := v17
      return (m, v13)
    else
      let v18 := (lean_copy_float_array m v0).2
      let m := (lean_copy_float_array m v0).1
      let v17 := v18
      let v19 := iconst 64 0x3
      let v20 := ishl v1 v19
      let v21 := iadd v17 v20
      let m := store m v2 v21 24
      let v13 := v17
      return (m, v13)
  else
    let v13 := v0
    return (m, v13)

def heldOnce.lean_float_array_set (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := load 64 m v0 8
  let v6 := icmp_ult v4 v5
  let v7 := iconst 64 0x1
  let v8 := band v1 v7
  let v9 := uextend 64 v6
  let v10 := band v8 v9
  if v10 != 0 then
    let v12 := iconst 64 0x3
    let v13 := ishl v4 v12
    let v14 := iadd v0 v13
    let m := store m v2 v14 24
    let v11 := v0
    return (m, v11)
  else
    let v11 := v0
    return (m, v11)

def atSmall.heldOnce.lean_float_array_set (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ushr v1 v3
  let v5 := load 64 m v0 8
  let v6 := icmp_ult v4 v5
  if v6 != 0 then
    let v8 := iconst 64 0x3
    let v9 := ishl v4 v8
    let v10 := iadd v0 v9
    let m := store m v2 v10 24
    let v7 := v0
    return (m, v7)
  else
    let v7 := v0
    return (m, v7)

def atBoxed.heldOnce.lean_float_array_set (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v3 := iconst 64 0x1
  let v4 := ishl v1 v3
  let v5 := iconst 64 0x1
  let v6 := bor v4 v5
  let v7 := load 64 m v0 8
  let v8 := icmp_ult v1 v7
  let v9 := iconst 64 0x1
  let v10 := band v6 v9
  let v11 := uextend 64 v8
  let v12 := band v10 v11
  if v12 != 0 then
    let v14 := iconst 64 0x3
    let v15 := ishl v1 v14
    let v16 := iadd v0 v15
    let m := store m v2 v16 24
    let v13 := v0
    return (m, v13)
  else
    let v13 := v0
    return (m, v13)

def lean_float_array_push (lean_float_array_push : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v2 := load 32 m v0 0
  let v3 := iconst 32 0x1
  let v4 := icmp_eq v2 v3
  let v5 := load 64 m v0 8
  let v6 := load 64 m v0 16
  let v7 := icmp_ult v5 v6
  let v8 := band v4 v7
  if v8 != 0 then
    let v10 := iconst 64 0x3
    let v11 := ishl v5 v10
    let v12 := iadd v0 v11
    let m := store m v1 v12 24
    let v13 := iconst 64 0x1
    let v14 := iadd v5 v13
    let m := store m v14 v0 8
    let v9 := v0
    return (m, v9)
  else
    let v15 := (lean_float_array_push m v0 v1).2
    let m := (lean_float_array_push m v0 v1).1
    let v9 := v15
    return (m, v9)

def heldOnce.lean_float_array_push (lean_float_array_push : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (Mem × BitVec 64) := do
  let v2 := load 64 m v0 8
  let v3 := load 64 m v0 16
  let v4 := icmp_ult v2 v3
  if v4 != 0 then
    let v6 := iconst 64 0x3
    let v7 := ishl v2 v6
    let v8 := iadd v0 v7
    let m := store m v1 v8 24
    let v9 := iconst 64 0x1
    let v10 := iadd v2 v9
    let m := store m v10 v0 8
    let v5 := v0
    return (m, v5)
  else
    let v11 := (lean_float_array_push m v0 v1).2
    let m := (lean_float_array_push m v0 v1).1
    let v5 := v11
    return (m, v5)

def byLiteral.lean_inc_n (m : Mem) (v0 : BitVec 64) (literal : BitVec 32) : Option (Mem) := do
  let v1 := ireduce 8 v0
  let v2 := iconst 8 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    return m
  else
    let v4 := load 32 m v0 0
    let v5 := iconst 32 0x0
    let v6 := icmp_eq v4 v5
    if v6 != 0 then
      return m
    else
      let v7 := iconst 32 0x0
      let v8 := icmp_slt v4 v7
      if v8 != 0 then
        let v11 := iconst 32 0x90000000
        let v12 := icmp_ugt v4 v11
        if v12 != 0 then
          let v13 := literal
          let m := atomic_rmw_sub m v0 v13
          return m
        else
          return m
      else
        let v9 := literal
        let v10 := iadd v4 v9
        let m := store m v10 v0 0
        return m

def lean_inc_n (m : Mem) (v0 : BitVec 64) (v1 : BitVec 32) : Option (Mem) := do
  let v2 := ireduce 8 v0
  let v3 := iconst 8 0x1
  let v4 := band v2 v3
  if v4 != 0 then
    return m
  else
    let v5 := load 32 m v0 0
    let v6 := iconst 32 0x0
    let v7 := icmp_eq v5 v6
    if v7 != 0 then
      return m
    else
      let v8 := iconst 32 0x0
      let v9 := icmp_slt v5 v8
      if v9 != 0 then
        let v11 := iconst 32 0x90000000
        let v12 := icmp_ugt v5 v11
        if v12 != 0 then
          let m := atomic_rmw_sub m v0 v1
          return m
        else
          return m
      else
        let v10 := iadd v5 v1
        let m := store m v10 v0 0
        return m

def lean_dec (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) : Option (Mem) := do
  let v1 := ireduce 8 v0
  let v2 := iconst 8 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    return m
  else
    let v4 := load 32 m v0 0
    let v5 := iconst 32 0x0
    let v6 := icmp_eq v4 v5
    if v6 != 0 then
      return m
    else
      let v7 := iconst 32 0x1
      let v8 := icmp_sle v4 v7
      if v8 != 0 then
        let m := lean_dec_ref_cold m v0
        return m
      else
        let v9 := iconst 32 0x1
        let v10 := isub v4 v9
        let m := store m v10 v0 0
        return m

def ofNone.lean_dec_ref_known (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (lean_free_object : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) : Option (Mem) := do
  let v1 := ireduce 8 v0
  let v2 := iconst 8 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    return m
  else
    let v4 := load 32 m v0 0
    let v5 := iconst 32 0x0
    let v6 := icmp_eq v4 v5
    if v6 != 0 then
      return m
    else
      let v7 := iconst 32 0x1
      let v8 := icmp_sle v4 v7
      if v8 != 0 then
        let v11 := iconst 32 0x1
        let v12 := icmp_eq v4 v11
        if v12 != 0 then
          let m := lean_free_object m v0
          return m
        else
          let m := lean_dec_ref_cold m v0
          return m
      else
        let v9 := iconst 32 0x1
        let v10 := isub v4 v9
        let m := store m v10 v0 0
        return m

def ofOne.lean_dec_ref_known (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (lean_free_object : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) : Option (Mem) := do
  let v1 := ireduce 8 v0
  let v2 := iconst 8 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    return m
  else
    let v4 := load 32 m v0 0
    let v5 := iconst 32 0x0
    let v6 := icmp_eq v4 v5
    if v6 != 0 then
      return m
    else
      let v7 := iconst 32 0x1
      let v8 := icmp_sle v4 v7
      if v8 != 0 then
        let v11 := iconst 32 0x1
        let v12 := icmp_eq v4 v11
        if v12 != 0 then
          let v13 := load 64 m v0 8
          let v14 := ireduce 8 v13
          let v15 := iconst 8 0x1
          let v16 := band v14 v15
          if v16 != 0 then
            let m := lean_free_object m v0
            return m
          else
            let v17 := load 32 m v13 0
            let v18 := iconst 32 0x0
            let v19 := icmp_eq v17 v18
            if v19 != 0 then
              let m := lean_free_object m v0
              return m
            else
              let v20 := iconst 32 0x1
              let v21 := icmp_sle v17 v20
              if v21 != 0 then
                let m := lean_dec_ref_cold m v13
                let m := lean_free_object m v0
                return m
              else
                let v22 := iconst 32 0x1
                let v23 := isub v17 v22
                let m := store m v23 v13 0
                let m := lean_free_object m v0
                return m
        else
          let m := lean_dec_ref_cold m v0
          return m
      else
        let v9 := iconst 32 0x1
        let v10 := isub v4 v9
        let m := store m v10 v0 0
        return m

def ofTwo.lean_dec_ref_known (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (lean_free_object : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) : Option (Mem) := do
  let v1 := ireduce 8 v0
  let v2 := iconst 8 0x1
  let v3 := band v1 v2
  if v3 != 0 then
    return m
  else
    let v4 := load 32 m v0 0
    let v5 := iconst 32 0x0
    let v6 := icmp_eq v4 v5
    if v6 != 0 then
      return m
    else
      let v7 := iconst 32 0x1
      let v8 := icmp_sle v4 v7
      if v8 != 0 then
        let v11 := iconst 32 0x1
        let v12 := icmp_eq v4 v11
        if v12 != 0 then
          let v13 := load 64 m v0 8
          let v14 := ireduce 8 v13
          let v15 := iconst 8 0x1
          let v16 := band v14 v15
          if v16 != 0 then
            let v24 := load 64 m v0 16
            let v25 := ireduce 8 v24
            let v26 := iconst 8 0x1
            let v27 := band v25 v26
            if v27 != 0 then
              let m := lean_free_object m v0
              return m
            else
              let v28 := load 32 m v24 0
              let v29 := iconst 32 0x0
              let v30 := icmp_eq v28 v29
              if v30 != 0 then
                let m := lean_free_object m v0
                return m
              else
                let v31 := iconst 32 0x1
                let v32 := icmp_sle v28 v31
                if v32 != 0 then
                  let m := lean_dec_ref_cold m v24
                  let m := lean_free_object m v0
                  return m
                else
                  let v33 := iconst 32 0x1
                  let v34 := isub v28 v33
                  let m := store m v34 v24 0
                  let m := lean_free_object m v0
                  return m
          else
            let v17 := load 32 m v13 0
            let v18 := iconst 32 0x0
            let v19 := icmp_eq v17 v18
            if v19 != 0 then
              let v24 := load 64 m v0 16
              let v25 := ireduce 8 v24
              let v26 := iconst 8 0x1
              let v27 := band v25 v26
              if v27 != 0 then
                let m := lean_free_object m v0
                return m
              else
                let v28 := load 32 m v24 0
                let v29 := iconst 32 0x0
                let v30 := icmp_eq v28 v29
                if v30 != 0 then
                  let m := lean_free_object m v0
                  return m
                else
                  let v31 := iconst 32 0x1
                  let v32 := icmp_sle v28 v31
                  if v32 != 0 then
                    let m := lean_dec_ref_cold m v24
                    let m := lean_free_object m v0
                    return m
                  else
                    let v33 := iconst 32 0x1
                    let v34 := isub v28 v33
                    let m := store m v34 v24 0
                    let m := lean_free_object m v0
                    return m
            else
              let v20 := iconst 32 0x1
              let v21 := icmp_sle v17 v20
              if v21 != 0 then
                let m := lean_dec_ref_cold m v13
                let v24 := load 64 m v0 16
                let v25 := ireduce 8 v24
                let v26 := iconst 8 0x1
                let v27 := band v25 v26
                if v27 != 0 then
                  let m := lean_free_object m v0
                  return m
                else
                  let v28 := load 32 m v24 0
                  let v29 := iconst 32 0x0
                  let v30 := icmp_eq v28 v29
                  if v30 != 0 then
                    let m := lean_free_object m v0
                    return m
                  else
                    let v31 := iconst 32 0x1
                    let v32 := icmp_sle v28 v31
                    if v32 != 0 then
                      let m := lean_dec_ref_cold m v24
                      let m := lean_free_object m v0
                      return m
                    else
                      let v33 := iconst 32 0x1
                      let v34 := isub v28 v33
                      let m := store m v34 v24 0
                      let m := lean_free_object m v0
                      return m
              else
                let v22 := iconst 32 0x1
                let v23 := isub v17 v22
                let m := store m v23 v13 0
                let v24 := load 64 m v0 16
                let v25 := ireduce 8 v24
                let v26 := iconst 8 0x1
                let v27 := band v25 v26
                if v27 != 0 then
                  let m := lean_free_object m v0
                  return m
                else
                  let v28 := load 32 m v24 0
                  let v29 := iconst 32 0x0
                  let v30 := icmp_eq v28 v29
                  if v30 != 0 then
                    let m := lean_free_object m v0
                    return m
                  else
                    let v31 := iconst 32 0x1
                    let v32 := icmp_sle v28 v31
                    if v32 != 0 then
                      let m := lean_dec_ref_cold m v24
                      let m := lean_free_object m v0
                      return m
                    else
                      let v33 := iconst 32 0x1
                      let v34 := isub v28 v33
                      let m := store m v34 v24 0
                      let m := lean_free_object m v0
                      return m
        else
          let m := lean_dec_ref_cold m v0
          return m
      else
        let v9 := iconst 32 0x1
        let v10 := isub v4 v9
        let m := store m v10 v0 0
        return m

def firstOver.lean_dec_ref (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (lean_free_object : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (Mem) := do
  let v2 := load 32 m v0 0
  let v3 := iconst 32 0x1
  let v4 := icmp_eq v2 v3
  if v4 != 0 then
    let v5 := load 64 m v0 16
    let v6 := ireduce 8 v5
    let v7 := iconst 8 0x1
    let v8 := band v6 v7
    if v8 != 0 then
      let m := lean_free_object m v0
      return m
    else
      let v9 := load 32 m v5 0
      let v10 := iconst 32 0x0
      let v11 := icmp_eq v9 v10
      if v11 != 0 then
        let m := lean_free_object m v0
        return m
      else
        let v12 := iconst 32 0x1
        let v13 := icmp_sle v9 v12
        if v13 != 0 then
          let m := lean_dec_ref_cold m v5
          let m := lean_free_object m v0
          return m
        else
          let v14 := iconst 32 0x1
          let v15 := isub v9 v14
          let m := store m v15 v5 0
          let m := lean_free_object m v0
          return m
  else
    let v16 := ireduce 8 v1
    let v17 := iconst 8 0x1
    let v18 := band v16 v17
    if v18 != 0 then
      let v30 := load 32 m v0 0
      let v31 := iconst 32 0x0
      let v32 := icmp_eq v30 v31
      if v32 != 0 then
        return m
      else
        let v33 := iconst 32 0x1
        let v34 := icmp_sle v30 v33
        if v34 != 0 then
          let m := lean_dec_ref_cold m v0
          return m
        else
          let v35 := iconst 32 0x1
          let v36 := isub v30 v35
          let m := store m v36 v0 0
          return m
    else
      let v19 := load 32 m v1 0
      let v20 := iconst 32 0x0
      let v21 := icmp_eq v19 v20
      if v21 != 0 then
        let v30 := load 32 m v0 0
        let v31 := iconst 32 0x0
        let v32 := icmp_eq v30 v31
        if v32 != 0 then
          return m
        else
          let v33 := iconst 32 0x1
          let v34 := icmp_sle v30 v33
          if v34 != 0 then
            let m := lean_dec_ref_cold m v0
            return m
          else
            let v35 := iconst 32 0x1
            let v36 := isub v30 v35
            let m := store m v36 v0 0
            return m
      else
        let v22 := iconst 32 0x0
        let v23 := icmp_slt v19 v22
        if v23 != 0 then
          let v26 := iconst 32 0x90000000
          let v27 := icmp_ugt v19 v26
          if v27 != 0 then
            let v28 := iconst 32 0x1
            let m := atomic_rmw_sub m v1 v28
            let v30 := load 32 m v0 0
            let v31 := iconst 32 0x0
            let v32 := icmp_eq v30 v31
            if v32 != 0 then
              return m
            else
              let v33 := iconst 32 0x1
              let v34 := icmp_sle v30 v33
              if v34 != 0 then
                let m := lean_dec_ref_cold m v0
                return m
              else
                let v35 := iconst 32 0x1
                let v36 := isub v30 v35
                let m := store m v36 v0 0
                return m
          else
            let v30 := load 32 m v0 0
            let v31 := iconst 32 0x0
            let v32 := icmp_eq v30 v31
            if v32 != 0 then
              return m
            else
              let v33 := iconst 32 0x1
              let v34 := icmp_sle v30 v33
              if v34 != 0 then
                let m := lean_dec_ref_cold m v0
                return m
              else
                let v35 := iconst 32 0x1
                let v36 := isub v30 v35
                let m := store m v36 v0 0
                return m
        else
          let v24 := iconst 32 0x1
          let v25 := iadd v19 v24
          let m := store m v25 v1 0
          let v30 := load 32 m v0 0
          let v31 := iconst 32 0x0
          let v32 := icmp_eq v30 v31
          if v32 != 0 then
            return m
          else
            let v33 := iconst 32 0x1
            let v34 := icmp_sle v30 v33
            if v34 != 0 then
              let m := lean_dec_ref_cold m v0
              return m
            else
              let v35 := iconst 32 0x1
              let v36 := isub v30 v35
              let m := store m v36 v0 0
              return m

def secondOver.lean_dec_ref (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (lean_free_object : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) : Option (Mem) := do
  let v2 := load 32 m v0 0
  let v3 := iconst 32 0x1
  let v4 := icmp_eq v2 v3
  if v4 != 0 then
    let v5 := load 64 m v0 8
    let v6 := ireduce 8 v5
    let v7 := iconst 8 0x1
    let v8 := band v6 v7
    if v8 != 0 then
      let m := lean_free_object m v0
      return m
    else
      let v9 := load 32 m v5 0
      let v10 := iconst 32 0x0
      let v11 := icmp_eq v9 v10
      if v11 != 0 then
        let m := lean_free_object m v0
        return m
      else
        let v12 := iconst 32 0x1
        let v13 := icmp_sle v9 v12
        if v13 != 0 then
          let m := lean_dec_ref_cold m v5
          let m := lean_free_object m v0
          return m
        else
          let v14 := iconst 32 0x1
          let v15 := isub v9 v14
          let m := store m v15 v5 0
          let m := lean_free_object m v0
          return m
  else
    let v16 := ireduce 8 v1
    let v17 := iconst 8 0x1
    let v18 := band v16 v17
    if v18 != 0 then
      let v30 := load 32 m v0 0
      let v31 := iconst 32 0x0
      let v32 := icmp_eq v30 v31
      if v32 != 0 then
        return m
      else
        let v33 := iconst 32 0x1
        let v34 := icmp_sle v30 v33
        if v34 != 0 then
          let m := lean_dec_ref_cold m v0
          return m
        else
          let v35 := iconst 32 0x1
          let v36 := isub v30 v35
          let m := store m v36 v0 0
          return m
    else
      let v19 := load 32 m v1 0
      let v20 := iconst 32 0x0
      let v21 := icmp_eq v19 v20
      if v21 != 0 then
        let v30 := load 32 m v0 0
        let v31 := iconst 32 0x0
        let v32 := icmp_eq v30 v31
        if v32 != 0 then
          return m
        else
          let v33 := iconst 32 0x1
          let v34 := icmp_sle v30 v33
          if v34 != 0 then
            let m := lean_dec_ref_cold m v0
            return m
          else
            let v35 := iconst 32 0x1
            let v36 := isub v30 v35
            let m := store m v36 v0 0
            return m
      else
        let v22 := iconst 32 0x0
        let v23 := icmp_slt v19 v22
        if v23 != 0 then
          let v26 := iconst 32 0x90000000
          let v27 := icmp_ugt v19 v26
          if v27 != 0 then
            let v28 := iconst 32 0x1
            let m := atomic_rmw_sub m v1 v28
            let v30 := load 32 m v0 0
            let v31 := iconst 32 0x0
            let v32 := icmp_eq v30 v31
            if v32 != 0 then
              return m
            else
              let v33 := iconst 32 0x1
              let v34 := icmp_sle v30 v33
              if v34 != 0 then
                let m := lean_dec_ref_cold m v0
                return m
              else
                let v35 := iconst 32 0x1
                let v36 := isub v30 v35
                let m := store m v36 v0 0
                return m
          else
            let v30 := load 32 m v0 0
            let v31 := iconst 32 0x0
            let v32 := icmp_eq v30 v31
            if v32 != 0 then
              return m
            else
              let v33 := iconst 32 0x1
              let v34 := icmp_sle v30 v33
              if v34 != 0 then
                let m := lean_dec_ref_cold m v0
                return m
              else
                let v35 := iconst 32 0x1
                let v36 := isub v30 v35
                let m := store m v36 v0 0
                return m
        else
          let v24 := iconst 32 0x1
          let v25 := iadd v19 v24
          let m := store m v25 v1 0
          let v30 := load 32 m v0 0
          let v31 := iconst 32 0x0
          let v32 := icmp_eq v30 v31
          if v32 != 0 then
            return m
          else
            let v33 := iconst 32 0x1
            let v34 := icmp_sle v30 v33
            if v34 != 0 then
              let m := lean_dec_ref_cold m v0
              return m
            else
              let v35 := iconst 32 0x1
              let v36 := isub v30 v35
              let m := store m v36 v0 0
              return m

def bothOver.lean_dec_ref (lean_dec_ref_cold : Mem → BitVec 64 → Mem) (lean_free_object : Mem → BitVec 64 → Mem) (m : Mem) (v0 : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 64) : Option (Mem) := do
  let v3 := load 32 m v0 0
  let v4 := iconst 32 0x1
  let v5 := icmp_eq v3 v4
  if v5 != 0 then
    let v6 := ireduce 8 v2
    let v7 := iconst 8 0x1
    let v8 := band v6 v7
    if v8 != 0 then
      let m := lean_free_object m v0
      return m
    else
      let v9 := load 32 m v2 0
      let v10 := iconst 32 0x0
      let v11 := icmp_eq v9 v10
      if v11 != 0 then
        let m := lean_free_object m v0
        return m
      else
        let v12 := iconst 32 0x0
        let v13 := icmp_slt v9 v12
        if v13 != 0 then
          let v16 := iconst 32 0x90000000
          let v17 := icmp_ugt v9 v16
          if v17 != 0 then
            let v18 := iconst 32 0x1
            let m := atomic_rmw_sub m v2 v18
            let m := lean_free_object m v0
            return m
          else
            let m := lean_free_object m v0
            return m
        else
          let v14 := iconst 32 0x1
          let v15 := iadd v9 v14
          let m := store m v15 v2 0
          let m := lean_free_object m v0
          return m
  else
    let v20 := ireduce 8 v1
    let v21 := iconst 8 0x1
    let v22 := band v20 v21
    if v22 != 0 then
      let v34 := ireduce 8 v2
      let v35 := iconst 8 0x1
      let v36 := band v34 v35
      if v36 != 0 then
        let v48 := load 32 m v0 0
        let v49 := iconst 32 0x0
        let v50 := icmp_eq v48 v49
        if v50 != 0 then
          return m
        else
          let v51 := iconst 32 0x1
          let v52 := icmp_sle v48 v51
          if v52 != 0 then
            let m := lean_dec_ref_cold m v0
            return m
          else
            let v53 := iconst 32 0x1
            let v54 := isub v48 v53
            let m := store m v54 v0 0
            return m
      else
        let v37 := load 32 m v2 0
        let v38 := iconst 32 0x0
        let v39 := icmp_eq v37 v38
        if v39 != 0 then
          let v48 := load 32 m v0 0
          let v49 := iconst 32 0x0
          let v50 := icmp_eq v48 v49
          if v50 != 0 then
            return m
          else
            let v51 := iconst 32 0x1
            let v52 := icmp_sle v48 v51
            if v52 != 0 then
              let m := lean_dec_ref_cold m v0
              return m
            else
              let v53 := iconst 32 0x1
              let v54 := isub v48 v53
              let m := store m v54 v0 0
              return m
        else
          let v40 := iconst 32 0x0
          let v41 := icmp_slt v37 v40
          if v41 != 0 then
            let v44 := iconst 32 0x90000000
            let v45 := icmp_ugt v37 v44
            if v45 != 0 then
              let v46 := iconst 32 0x2
              let m := atomic_rmw_sub m v2 v46
              let v48 := load 32 m v0 0
              let v49 := iconst 32 0x0
              let v50 := icmp_eq v48 v49
              if v50 != 0 then
                return m
              else
                let v51 := iconst 32 0x1
                let v52 := icmp_sle v48 v51
                if v52 != 0 then
                  let m := lean_dec_ref_cold m v0
                  return m
                else
                  let v53 := iconst 32 0x1
                  let v54 := isub v48 v53
                  let m := store m v54 v0 0
                  return m
            else
              let v48 := load 32 m v0 0
              let v49 := iconst 32 0x0
              let v50 := icmp_eq v48 v49
              if v50 != 0 then
                return m
              else
                let v51 := iconst 32 0x1
                let v52 := icmp_sle v48 v51
                if v52 != 0 then
                  let m := lean_dec_ref_cold m v0
                  return m
                else
                  let v53 := iconst 32 0x1
                  let v54 := isub v48 v53
                  let m := store m v54 v0 0
                  return m
          else
            let v42 := iconst 32 0x2
            let v43 := iadd v37 v42
            let m := store m v43 v2 0
            let v48 := load 32 m v0 0
            let v49 := iconst 32 0x0
            let v50 := icmp_eq v48 v49
            if v50 != 0 then
              return m
            else
              let v51 := iconst 32 0x1
              let v52 := icmp_sle v48 v51
              if v52 != 0 then
                let m := lean_dec_ref_cold m v0
                return m
              else
                let v53 := iconst 32 0x1
                let v54 := isub v48 v53
                let m := store m v54 v0 0
                return m
    else
      let v23 := load 32 m v1 0
      let v24 := iconst 32 0x0
      let v25 := icmp_eq v23 v24
      if v25 != 0 then
        let v34 := ireduce 8 v2
        let v35 := iconst 8 0x1
        let v36 := band v34 v35
        if v36 != 0 then
          let v48 := load 32 m v0 0
          let v49 := iconst 32 0x0
          let v50 := icmp_eq v48 v49
          if v50 != 0 then
            return m
          else
            let v51 := iconst 32 0x1
            let v52 := icmp_sle v48 v51
            if v52 != 0 then
              let m := lean_dec_ref_cold m v0
              return m
            else
              let v53 := iconst 32 0x1
              let v54 := isub v48 v53
              let m := store m v54 v0 0
              return m
        else
          let v37 := load 32 m v2 0
          let v38 := iconst 32 0x0
          let v39 := icmp_eq v37 v38
          if v39 != 0 then
            let v48 := load 32 m v0 0
            let v49 := iconst 32 0x0
            let v50 := icmp_eq v48 v49
            if v50 != 0 then
              return m
            else
              let v51 := iconst 32 0x1
              let v52 := icmp_sle v48 v51
              if v52 != 0 then
                let m := lean_dec_ref_cold m v0
                return m
              else
                let v53 := iconst 32 0x1
                let v54 := isub v48 v53
                let m := store m v54 v0 0
                return m
          else
            let v40 := iconst 32 0x0
            let v41 := icmp_slt v37 v40
            if v41 != 0 then
              let v44 := iconst 32 0x90000000
              let v45 := icmp_ugt v37 v44
              if v45 != 0 then
                let v46 := iconst 32 0x2
                let m := atomic_rmw_sub m v2 v46
                let v48 := load 32 m v0 0
                let v49 := iconst 32 0x0
                let v50 := icmp_eq v48 v49
                if v50 != 0 then
                  return m
                else
                  let v51 := iconst 32 0x1
                  let v52 := icmp_sle v48 v51
                  if v52 != 0 then
                    let m := lean_dec_ref_cold m v0
                    return m
                  else
                    let v53 := iconst 32 0x1
                    let v54 := isub v48 v53
                    let m := store m v54 v0 0
                    return m
              else
                let v48 := load 32 m v0 0
                let v49 := iconst 32 0x0
                let v50 := icmp_eq v48 v49
                if v50 != 0 then
                  return m
                else
                  let v51 := iconst 32 0x1
                  let v52 := icmp_sle v48 v51
                  if v52 != 0 then
                    let m := lean_dec_ref_cold m v0
                    return m
                  else
                    let v53 := iconst 32 0x1
                    let v54 := isub v48 v53
                    let m := store m v54 v0 0
                    return m
            else
              let v42 := iconst 32 0x2
              let v43 := iadd v37 v42
              let m := store m v43 v2 0
              let v48 := load 32 m v0 0
              let v49 := iconst 32 0x0
              let v50 := icmp_eq v48 v49
              if v50 != 0 then
                return m
              else
                let v51 := iconst 32 0x1
                let v52 := icmp_sle v48 v51
                if v52 != 0 then
                  let m := lean_dec_ref_cold m v0
                  return m
                else
                  let v53 := iconst 32 0x1
                  let v54 := isub v48 v53
                  let m := store m v54 v0 0
                  return m
      else
        let v26 := iconst 32 0x0
        let v27 := icmp_slt v23 v26
        if v27 != 0 then
          let v30 := iconst 32 0x90000000
          let v31 := icmp_ugt v23 v30
          if v31 != 0 then
            let v32 := iconst 32 0x1
            let m := atomic_rmw_sub m v1 v32
            let v34 := ireduce 8 v2
            let v35 := iconst 8 0x1
            let v36 := band v34 v35
            if v36 != 0 then
              let v48 := load 32 m v0 0
              let v49 := iconst 32 0x0
              let v50 := icmp_eq v48 v49
              if v50 != 0 then
                return m
              else
                let v51 := iconst 32 0x1
                let v52 := icmp_sle v48 v51
                if v52 != 0 then
                  let m := lean_dec_ref_cold m v0
                  return m
                else
                  let v53 := iconst 32 0x1
                  let v54 := isub v48 v53
                  let m := store m v54 v0 0
                  return m
            else
              let v37 := load 32 m v2 0
              let v38 := iconst 32 0x0
              let v39 := icmp_eq v37 v38
              if v39 != 0 then
                let v48 := load 32 m v0 0
                let v49 := iconst 32 0x0
                let v50 := icmp_eq v48 v49
                if v50 != 0 then
                  return m
                else
                  let v51 := iconst 32 0x1
                  let v52 := icmp_sle v48 v51
                  if v52 != 0 then
                    let m := lean_dec_ref_cold m v0
                    return m
                  else
                    let v53 := iconst 32 0x1
                    let v54 := isub v48 v53
                    let m := store m v54 v0 0
                    return m
              else
                let v40 := iconst 32 0x0
                let v41 := icmp_slt v37 v40
                if v41 != 0 then
                  let v44 := iconst 32 0x90000000
                  let v45 := icmp_ugt v37 v44
                  if v45 != 0 then
                    let v46 := iconst 32 0x2
                    let m := atomic_rmw_sub m v2 v46
                    let v48 := load 32 m v0 0
                    let v49 := iconst 32 0x0
                    let v50 := icmp_eq v48 v49
                    if v50 != 0 then
                      return m
                    else
                      let v51 := iconst 32 0x1
                      let v52 := icmp_sle v48 v51
                      if v52 != 0 then
                        let m := lean_dec_ref_cold m v0
                        return m
                      else
                        let v53 := iconst 32 0x1
                        let v54 := isub v48 v53
                        let m := store m v54 v0 0
                        return m
                  else
                    let v48 := load 32 m v0 0
                    let v49 := iconst 32 0x0
                    let v50 := icmp_eq v48 v49
                    if v50 != 0 then
                      return m
                    else
                      let v51 := iconst 32 0x1
                      let v52 := icmp_sle v48 v51
                      if v52 != 0 then
                        let m := lean_dec_ref_cold m v0
                        return m
                      else
                        let v53 := iconst 32 0x1
                        let v54 := isub v48 v53
                        let m := store m v54 v0 0
                        return m
                else
                  let v42 := iconst 32 0x2
                  let v43 := iadd v37 v42
                  let m := store m v43 v2 0
                  let v48 := load 32 m v0 0
                  let v49 := iconst 32 0x0
                  let v50 := icmp_eq v48 v49
                  if v50 != 0 then
                    return m
                  else
                    let v51 := iconst 32 0x1
                    let v52 := icmp_sle v48 v51
                    if v52 != 0 then
                      let m := lean_dec_ref_cold m v0
                      return m
                    else
                      let v53 := iconst 32 0x1
                      let v54 := isub v48 v53
                      let m := store m v54 v0 0
                      return m
          else
            let v34 := ireduce 8 v2
            let v35 := iconst 8 0x1
            let v36 := band v34 v35
            if v36 != 0 then
              let v48 := load 32 m v0 0
              let v49 := iconst 32 0x0
              let v50 := icmp_eq v48 v49
              if v50 != 0 then
                return m
              else
                let v51 := iconst 32 0x1
                let v52 := icmp_sle v48 v51
                if v52 != 0 then
                  let m := lean_dec_ref_cold m v0
                  return m
                else
                  let v53 := iconst 32 0x1
                  let v54 := isub v48 v53
                  let m := store m v54 v0 0
                  return m
            else
              let v37 := load 32 m v2 0
              let v38 := iconst 32 0x0
              let v39 := icmp_eq v37 v38
              if v39 != 0 then
                let v48 := load 32 m v0 0
                let v49 := iconst 32 0x0
                let v50 := icmp_eq v48 v49
                if v50 != 0 then
                  return m
                else
                  let v51 := iconst 32 0x1
                  let v52 := icmp_sle v48 v51
                  if v52 != 0 then
                    let m := lean_dec_ref_cold m v0
                    return m
                  else
                    let v53 := iconst 32 0x1
                    let v54 := isub v48 v53
                    let m := store m v54 v0 0
                    return m
              else
                let v40 := iconst 32 0x0
                let v41 := icmp_slt v37 v40
                if v41 != 0 then
                  let v44 := iconst 32 0x90000000
                  let v45 := icmp_ugt v37 v44
                  if v45 != 0 then
                    let v46 := iconst 32 0x2
                    let m := atomic_rmw_sub m v2 v46
                    let v48 := load 32 m v0 0
                    let v49 := iconst 32 0x0
                    let v50 := icmp_eq v48 v49
                    if v50 != 0 then
                      return m
                    else
                      let v51 := iconst 32 0x1
                      let v52 := icmp_sle v48 v51
                      if v52 != 0 then
                        let m := lean_dec_ref_cold m v0
                        return m
                      else
                        let v53 := iconst 32 0x1
                        let v54 := isub v48 v53
                        let m := store m v54 v0 0
                        return m
                  else
                    let v48 := load 32 m v0 0
                    let v49 := iconst 32 0x0
                    let v50 := icmp_eq v48 v49
                    if v50 != 0 then
                      return m
                    else
                      let v51 := iconst 32 0x1
                      let v52 := icmp_sle v48 v51
                      if v52 != 0 then
                        let m := lean_dec_ref_cold m v0
                        return m
                      else
                        let v53 := iconst 32 0x1
                        let v54 := isub v48 v53
                        let m := store m v54 v0 0
                        return m
                else
                  let v42 := iconst 32 0x2
                  let v43 := iadd v37 v42
                  let m := store m v43 v2 0
                  let v48 := load 32 m v0 0
                  let v49 := iconst 32 0x0
                  let v50 := icmp_eq v48 v49
                  if v50 != 0 then
                    return m
                  else
                    let v51 := iconst 32 0x1
                    let v52 := icmp_sle v48 v51
                    if v52 != 0 then
                      let m := lean_dec_ref_cold m v0
                      return m
                    else
                      let v53 := iconst 32 0x1
                      let v54 := isub v48 v53
                      let m := store m v54 v0 0
                      return m
        else
          let v28 := iconst 32 0x1
          let v29 := iadd v23 v28
          let m := store m v29 v1 0
          let v34 := ireduce 8 v2
          let v35 := iconst 8 0x1
          let v36 := band v34 v35
          if v36 != 0 then
            let v48 := load 32 m v0 0
            let v49 := iconst 32 0x0
            let v50 := icmp_eq v48 v49
            if v50 != 0 then
              return m
            else
              let v51 := iconst 32 0x1
              let v52 := icmp_sle v48 v51
              if v52 != 0 then
                let m := lean_dec_ref_cold m v0
                return m
              else
                let v53 := iconst 32 0x1
                let v54 := isub v48 v53
                let m := store m v54 v0 0
                return m
          else
            let v37 := load 32 m v2 0
            let v38 := iconst 32 0x0
            let v39 := icmp_eq v37 v38
            if v39 != 0 then
              let v48 := load 32 m v0 0
              let v49 := iconst 32 0x0
              let v50 := icmp_eq v48 v49
              if v50 != 0 then
                return m
              else
                let v51 := iconst 32 0x1
                let v52 := icmp_sle v48 v51
                if v52 != 0 then
                  let m := lean_dec_ref_cold m v0
                  return m
                else
                  let v53 := iconst 32 0x1
                  let v54 := isub v48 v53
                  let m := store m v54 v0 0
                  return m
            else
              let v40 := iconst 32 0x0
              let v41 := icmp_slt v37 v40
              if v41 != 0 then
                let v44 := iconst 32 0x90000000
                let v45 := icmp_ugt v37 v44
                if v45 != 0 then
                  let v46 := iconst 32 0x2
                  let m := atomic_rmw_sub m v2 v46
                  let v48 := load 32 m v0 0
                  let v49 := iconst 32 0x0
                  let v50 := icmp_eq v48 v49
                  if v50 != 0 then
                    return m
                  else
                    let v51 := iconst 32 0x1
                    let v52 := icmp_sle v48 v51
                    if v52 != 0 then
                      let m := lean_dec_ref_cold m v0
                      return m
                    else
                      let v53 := iconst 32 0x1
                      let v54 := isub v48 v53
                      let m := store m v54 v0 0
                      return m
                else
                  let v48 := load 32 m v0 0
                  let v49 := iconst 32 0x0
                  let v50 := icmp_eq v48 v49
                  if v50 != 0 then
                    return m
                  else
                    let v51 := iconst 32 0x1
                    let v52 := icmp_sle v48 v51
                    if v52 != 0 then
                      let m := lean_dec_ref_cold m v0
                      return m
                    else
                      let v53 := iconst 32 0x1
                      let v54 := isub v48 v53
                      let m := store m v54 v0 0
                      return m
              else
                let v42 := iconst 32 0x2
                let v43 := iadd v37 v42
                let m := store m v43 v2 0
                let v48 := load 32 m v0 0
                let v49 := iconst 32 0x0
                let v50 := icmp_eq v48 v49
                if v50 != 0 then
                  return m
                else
                  let v51 := iconst 32 0x1
                  let v52 := icmp_sle v48 v51
                  if v52 != 0 then
                    let m := lean_dec_ref_cold m v0
                    return m
                  else
                    let v53 := iconst 32 0x1
                    let v54 := isub v48 v53
                    let m := store m v54 v0 0
                    return m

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

/-! Two words of 64 bits are divided as words of 32 bits where neither has more (and so none is below 0): many CPUs take three times as long
and more for the others. -/

/-- A division of two words, `whole` by the instruction for 64 bits and `short` by the one for 32, and what's done with the result. -/
def divided (whole : BitVec 64 → BitVec 64 → Option (BitVec 64)) (short : BitVec 32 → BitVec 32 → Option (BitVec 32)) (a b : BitVec 64)
    (f : BitVec 64 → Option α) : Option α :=
  if (ushr (bor a b) (iconst 64 0x20) != 0) = true then (whole a b).bind f
  else (short (ireduce 32 a) (ireduce 32 b)).bind fun r => f (uextend 64 r)

theorem both_short {a b : BitVec 64} (h : ¬(ushr (bor a b) (iconst 64 0x20) != 0) = true) : a.toNat < 2 ^ 32 ∧ b.toNat < 2 ^ 32 := by
  have h1 : (a ||| b) >>> 32 = 0#64 := by simpa [ushr, bor, iconst] using h
  have h2 : (a.toNat ||| b.toNat) / 2 ^ 32 = 0 := by simpa [Nat.shiftRight_eq_div_pow] using congrArg BitVec.toNat h1
  have h3 : a.toNat ||| b.toNat < 2 ^ 32 := by omega
  exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h3, Nat.lt_of_le_of_lt Nat.right_le_or h3⟩

theorem short_word {a : BitVec 64} (h : a.toNat < 2 ^ 32) : (ireduce 32 a).toNat = a.toNat := by
  rw [ireduce, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

theorem short_zero {b : BitVec 64} (h : b.toNat < 2 ^ 32) : ireduce 32 b = 0#32 ↔ b = 0#64 := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, short_word h]; rfl

theorem udiv_short (a b : BitVec 64) (f : BitVec 64 → Option α) : divided udiv udiv a b f = (udiv a b).bind f := by
  unfold divided
  split
  · rfl
  rename_i h
  obtain ⟨ha, hb⟩ := both_short h
  simp only [udiv, short_zero hb]
  split
  · rfl
  refine congrArg f (BitVec.eq_of_toNat_eq ?_)
  have : a.toNat / b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.isLt
  rw [uextend, BitVec.toNat_setWidth, BitVec.udiv_eq, BitVec.udiv_eq, BitVec.toNat_udiv, BitVec.toNat_udiv, short_word ha, short_word hb,
    Nat.mod_eq_of_lt this]

theorem urem_short (a b : BitVec 64) (f : BitVec 64 → Option α) : divided urem urem a b f = (urem a b).bind f := by
  unfold divided
  split
  · rfl
  rename_i h
  obtain ⟨ha, hb⟩ := both_short h
  simp only [urem, short_zero hb]
  split
  · rfl
  refine congrArg f (BitVec.eq_of_toNat_eq ?_)
  have : a.toNat % b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le ..) a.isLt
  rw [uextend, BitVec.toNat_setWidth, BitVec.umod_eq, BitVec.umod_eq, BitVec.toNat_umod, BitVec.toNat_umod, short_word ha, short_word hb,
    Nat.mod_eq_of_lt this]

theorem short_positive {a : BitVec 64} (h : a.toNat < 2 ^ 32) : a.msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega

theorem sdiv_short (a b : BitVec 64) (f : BitVec 64 → Option α) : divided sdiv udiv a b f = (sdiv a b).bind f := by
  unfold divided
  split
  · rfl
  rename_i h
  obtain ⟨ha, hb⟩ := both_short h
  have least : a ≠ BitVec.intMin 64 := fun e => by rw [e] at ha; exact absurd ha (by decide)
  have e : sdiv a b = udiv a b := by
    simp only [sdiv, udiv, least, false_and, or_false, BitVec.sdiv_eq, short_positive ha, short_positive hb]
  have u := udiv_short a b f
  rw [divided, if_neg h] at u
  rw [e]; exact u

theorem srem_short (a b : BitVec 64) (f : BitVec 64 → Option α) : divided srem urem a b f = (srem a b).bind f := by
  unfold divided
  split
  · rfl
  rename_i h
  obtain ⟨ha, hb⟩ := both_short h
  have e : srem a b = urem a b := by
    simp only [srem, urem, BitVec.srem_eq, short_positive ha, short_positive hb]; rfl
  have u := urem_short a b f
  rw [divided, if_neg h] at u
  rw [e]; exact u

theorem udiv_seq' (a b : BitVec 64) : (if (icmp_eq b (iconst 64 0x0) != 0) = true then some b else divided udiv udiv a b some) = some
    (a.udiv b) := by rw [udiv_short]; exact udiv_seq a b
theorem urem_seq' (a b : BitVec 64) : (if (icmp_eq b (iconst 64 0x0) != 0) = true then some a else divided urem urem a b some) = some
    (a.umod b) := by rw [urem_short]; exact urem_seq a b

theorem sdiv_seq' (a b : BitVec 64) :
    (if (icmp_ule (iadd b (iconst 64 0x1)) (iconst 64 0x1) != 0) = true then some (imul a b) else divided sdiv udiv a b some) = some
    (a.sdiv b) := by rw [sdiv_short]; exact sdiv_seq (by decide) a b
theorem srem_seq' (a b : BitVec 64) :
    (if (icmp_ule (iadd b (iconst 64 0x1)) (iconst 64 0x1) != 0) = true then some (band a (bnot b)) else divided srem urem a b some) = some
    (a.srem b) := by rw [srem_short]; exact srem_seq (by decide) a b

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
theorem lean_uint64_div_right (a b : UInt64) : lean_uint64_div a.toBitVec b.toBitVec = some (UInt64.div a b).toBitVec := udiv_seq' _ _
theorem whole.lean_uint64_div_right (a b : UInt64) : whole.lean_uint64_div a.toBitVec b.toBitVec = some (UInt64.div a b).toBitVec := udiv_seq _ _
theorem byLiteral.lean_uint64_div_right (a b : UInt64) :
    byLiteral.lean_uint64_div a.toBitVec b.toBitVec = some (UInt64.div a b).toBitVec := udiv_literal (by decide) _ _
theorem lean_uint64_mod_right (a b : UInt64) : lean_uint64_mod a.toBitVec b.toBitVec = some (UInt64.mod a b).toBitVec := urem_seq' _ _
theorem whole.lean_uint64_mod_right (a b : UInt64) : whole.lean_uint64_mod a.toBitVec b.toBitVec = some (UInt64.mod a b).toBitVec := urem_seq _ _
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
    lean_int64_div a.toBitVec b.toBitVec = some (Int64.div a b).toBitVec := sdiv_seq' _ _
theorem whole.lean_int64_div_right (a b : Int64) :
    whole.lean_int64_div a.toBitVec b.toBitVec = some (Int64.div a b).toBitVec := sdiv_seq (by decide) _ _
theorem byLiteral.lean_int64_div_right (a b : Int64) :
    byLiteral.lean_int64_div a.toBitVec b.toBitVec = some (Int64.div a b).toBitVec := sdiv_literal (by decide) _ _ rfl
theorem lean_int64_mod_right (a b : Int64) :
    lean_int64_mod a.toBitVec b.toBitVec = some (Int64.mod a b).toBitVec := srem_seq' _ _
theorem whole.lean_int64_mod_right (a b : Int64) :
    whole.lean_int64_mod a.toBitVec b.toBitVec = some (Int64.mod a b).toBitVec := srem_seq (by decide) _ _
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
      (udiv_seq' _ _).trans (congrArg some (width2 (fun _ a b => a.udiv b) h _ _))
theorem whole.lean_usize_div_right (a b : USize) :
    whole.lean_usize_div (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.div a b).toBitVec.cast h) :=
      (udiv_seq _ _).trans (congrArg some (width2 (fun _ a b => a.udiv b) h _ _))
theorem byLiteral.lean_usize_div_right (a b : USize) :
    byLiteral.lean_usize_div (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.div a b).toBitVec.cast h) :=
      (udiv_literal (by decide) _ _).trans (congrArg some (width2 (fun _ a b => a.udiv b) h _ _))
theorem lean_usize_mod_right (a b : USize) :
    lean_usize_mod (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.mod a b).toBitVec.cast h) :=
      (urem_seq' _ _).trans (congrArg some (width2 (fun _ a b => a.umod b) h _ _))
theorem whole.lean_usize_mod_right (a b : USize) :
    whole.lean_usize_mod (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((USize.mod a b).toBitVec.cast h) :=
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
      (sdiv_seq' _ _).trans (congrArg some (width2 (fun _ a b => a.sdiv b) h _ _))
theorem whole.lean_isize_div_right (a b : ISize) :
    whole.lean_isize_div (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.div a b).toBitVec.cast h) :=
      (sdiv_seq (by decide) _ _).trans (congrArg some (width2 (fun _ a b => a.sdiv b) h _ _))
theorem byLiteral.lean_isize_div_right (a b : ISize) :
    byLiteral.lean_isize_div (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.div a b).toBitVec.cast h) :=
      (sdiv_literal (by decide) _ _ rfl).trans (congrArg some (width2 (fun _ a b => a.sdiv b) h _ _))
theorem lean_isize_mod_right (a b : ISize) :
    lean_isize_mod (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.mod a b).toBitVec.cast h) :=
      (srem_seq' _ _).trans (congrArg some (width2 (fun _ a b => a.srem b) h _ _))
theorem whole.lean_isize_mod_right (a b : ISize) :
    whole.lean_isize_mod (a.toBitVec.cast h) (b.toBitVec.cast h) = some ((ISize.mod a b).toBitVec.cast h) :=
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

/-- A number of 64 bits is a small integer where its low 32 bits say all of it. -/
theorem to_int {big : BitVec 64 → BitVec 64} (a : BitVec 64) (i : Int) (ha : a.toInt = i) (hb : ¬ IsSmallInt i → big a = r) :
    (if (icmp_eq (sextend 64 (ireduce 32 a)) a != 0) = true then
      some (bor (ishl (uextend 64 (ireduce 32 a)) (iconst 64 0x1)) (iconst 64 0x1)) else some (big a)) =
      some (if IsSmallInt i then boxInt i else r) := by
  subst ha
  have hm := toInt_mod a
  have hl := BitVec.toInt_lt (x := a)
  have hg := BitVec.le_toInt a
  have hr : (ireduce 32 a).toInt = Int.bmod a.toNat (2 ^ 32) := by
    rw [BitVec.toInt_eq_toNat_bmod, ireduce, BitVec.toNat_setWidth, Int.natCast_emod]; exact Int.emod_bmod ..
  have hs : (sextend 64 (ireduce 32 a)).toInt = (ireduce 32 a).toInt := BitVec.toInt_signExtend_of_le (by decide)
  have hc : (icmp_eq (sextend 64 (ireduce 32 a)) a != 0) = decide (IsSmallInt a.toInt) := by
    rw [icmp_eq, bit_ne, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toInt_inj, hs, hr, IsSmallInt, Int.bmod_def]
    omega
  rw [hc]
  by_cases hs : IsSmallInt a.toInt
  · simp only [hs, decide_true, ↓reduceIte]
    refine congrArg some ?_
    rw [box_small (by decide), boxInt]
    refine congrArg box ?_
    rw [ireduce, BitVec.toNat_setWidth]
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


/-! ### Whether a number leaves another one by a literal

`a - c` times the inverse of `d`'s odd part, with as many of its last bits moved to the top as zeros end `d`, is the quotient where `d` divides
`a - c`, and more than any quotient where it doesn't. -/

/-- What the generator has seen of the four numbers that it computes from the literals `d` and `c` (`Leaves::of` gives none where it isn't so):
`d` is an odd number times `2 ^ twos`, `inverse` is that odd number's among the words of `w` bits, and `times` how often `d` goes into what's
left above `c`. -/
structure Leaves (d c : Nat) (rest inverse twos times : BitVec w) : Prop where
  odd : ∃ o, 0 < o ∧ o * 2 ^ twos.toNat = d ∧ inverse.toNat * o % 2 ^ w = 1
  below : twos.toNat < w
  less : c < d
  rest : rest.toNat = c
  times : times.toNat = (2 ^ w - 1 - c) / d

theorem rotr_toNat (a b : BitVec w) (h : b.toNat < w) :
    (rotr a b).toNat = a.toNat / 2 ^ b.toNat + a.toNat % 2 ^ b.toNat * 2 ^ (w - b.toNat) := by
  have hw : 2 ^ w = 2 ^ b.toNat * 2 ^ (w - b.toNat) := by rw [← Nat.pow_add]; congr 1; omega
  have hlt : a.toNat / 2 ^ b.toNat < 2 ^ (w - b.toNat) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hw]; exact a.isLt
  rw [rotr, BitVec.toNat_rotateRight, Nat.mod_mod, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hw, Nat.mul_mod_mul_right,
    Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq, Nat.add_comm]

/-- For `y` below `2 ^ w`, the product by the inverse of `o`, its last `k` bits moved to the top, is the quotient by `o * 2 ^ k` where that
divides `y`, and more than any quotient where it doesn't. -/
theorem quotient (w y o i k : Nat) (hy : y < 2 ^ w) (hi : i * o % 2 ^ w = 1) (hk : k ≤ w) (ho : 0 < o) :
    let m := y * i % 2 ^ w
    let q := m / 2 ^ k + m % 2 ^ k * 2 ^ (w - k)
    (y % (o * 2 ^ k) = 0 → q = y / (o * 2 ^ k)) ∧ (q ≤ (2 ^ w - 1) / (o * 2 ^ k) → y % (o * 2 ^ k) = 0) := by
  intro m q
  have hw := Nat.two_pow_pos w
  have hp := Nat.two_pow_pos k
  have hd : 0 < o * 2 ^ k := Nat.mul_pos ho hp
  -- the product by `o` is `y` again
  have back : m * o % 2 ^ w = y := by
    show y * i % 2 ^ w * o % 2 ^ w = y
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, hi, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hy]
  have hm : m < 2 ^ w := Nat.mod_lt _ hw
  have hsplit : 2 ^ w = 2 ^ (w - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  constructor
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, y = o * 2 ^ k * j := ⟨y / (o * 2 ^ k), by have := Nat.div_add_mod y (o * 2 ^ k); omega⟩
    have hj' : 2 ^ k * j ≤ y := by rw [hj, Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ ho
    have e : m = 2 ^ k * j := by
      show y * i % 2 ^ w = _
      have : y * i = 2 ^ k * j * (i * o) := by rw [hj]; ac_rfl
      rw [this, Nat.mul_mod, hi, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    show m / 2 ^ k + m % 2 ^ k * 2 ^ (w - k) = _
    rw [e, Nat.mul_div_cancel_left _ hp, Nat.mul_mod_right, Nat.zero_mul, Nat.add_zero, hj, Nat.mul_div_cancel_left _ hd]
  · intro (h : m / 2 ^ k + m % 2 ^ k * 2 ^ (w - k) ≤ _)
    have hle : (2 ^ w - 1) / (o * 2 ^ k) < 2 ^ (w - k) := by
      rw [Nat.div_lt_iff_lt_mul hd]
      have : 2 ^ (w - k) * 2 ^ k ≤ 2 ^ (w - k) * (o * 2 ^ k) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ho)
      omega
    have hz : m % 2 ^ k = 0 := by
      rcases Nat.eq_zero_or_pos (m % 2 ^ k) with h0 | h0
      · exact h0
      · have h1 : 2 ^ (w - k) ≤ m % 2 ^ k * 2 ^ (w - k) := Nat.le_mul_of_pos_left _ h0
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans (Nat.le_add_left _ _) h)) hle) (Nat.lt_irrefl _)
    rw [hz, Nat.zero_mul, Nat.add_zero, Nat.le_div_iff_mul_le hd] at h
    have e : m * o = m / 2 ^ k * (o * 2 ^ k) := by
      have := Nat.div_add_mod m (2 ^ k)
      rw [hz, Nat.add_zero] at this
      conv => lhs; rw [← this]
      ac_rfl
    rw [e, Nat.mod_eq_of_lt (by omega)] at back
    rw [← back, Nat.mul_mod_left]

theorem leaves {d c : Nat} {rest inverse twos times : BitVec w} (h : Leaves d c rest inverse twos times) (a : BitVec w) :
    icmp_ule (rotr (imul (isub a rest) inverse) twos) times = bit (decide (a.toNat % d = c)) := by
  obtain ⟨⟨o, ho, hod, hi⟩, hk, hc, hr, hm⟩ := h
  have hd : 0 < d := by omega
  have ha := a.isLt
  have hy := (isub a rest).isLt
  obtain ⟨q1, q2⟩ := quotient w (isub a rest).toNat o inverse.toNat twos.toNat hy hi (Nat.le_of_lt hk) ho
  rw [hod] at q1 q2
  have hq : (rotr (imul (isub a rest) inverse) twos).toNat =
      (isub a rest).toNat * inverse.toNat % 2 ^ w / 2 ^ twos.toNat + (isub a rest).toNat * inverse.toNat % 2 ^ w % 2 ^ twos.toNat * 2 ^ (w - twos.toNat) := by
    rw [rotr_toNat _ _ hk, imul, BitVec.toNat_mul]
  rw [← hq] at q1 q2
  have hs : (isub a rest).toNat = (2 ^ w - c + a.toNat) % 2 ^ w := by rw [isub, BitVec.toNat_sub, hr]
  have hcw : c < 2 ^ w := by rw [← hr]; exact rest.isLt
  have le1 : (2 ^ w - 1 - c) / d ≤ (2 ^ w - 1) / d := Nat.div_le_div_right (Nat.sub_le _ _)
  have le2 := Nat.div_mul_le_self (2 ^ w - 1 - c) d
  show bit (BitVec.ule _ _) = _
  congr 1
  rw [BitVec.ule, hm, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro hle
    have h0 := q2 (Nat.le_trans hle le1)
    have hQ := q1 h0
    have hback := Nat.div_add_mod (isub a rest).toNat d
    rw [h0, Nat.add_zero, ← hQ] at hback
    have hle' := Nat.mul_le_mul_left d hle
    rw [hback, Nat.mul_comm] at hle'
    rcases Nat.lt_or_ge a.toNat c with hac | hac
    · rw [hs, Nat.mod_eq_of_lt (by omega)] at hle'
      omega
    · have e : (isub a rest).toNat = a.toNat - c := by
        rw [hs, show 2 ^ w - c + a.toNat = a.toNat - c + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [e] at h0
      have : a.toNat = a.toNat - c + c := by omega
      rw [this, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hc]
  · intro hac
    have hge : c ≤ a.toNat := by rw [← hac]; exact Nat.mod_le _ _
    have e : (isub a rest).toNat = a.toNat - c := by
      rw [hs, show 2 ^ w - c + a.toNat = a.toNat - c + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h0 : (isub a rest).toNat % d = 0 := by
      rw [e]
      have hdm := Nat.div_add_mod a.toNat d
      rw [hac] at hdm
      rw [← hdm, Nat.add_sub_cancel, Nat.mul_mod_right]
    rw [q1 h0, e]
    exact Nat.div_le_div_right (by omega)
/-- (`c` and `d` are literals of the program's: `x % d == c`.) -/
theorem leaves_word {d c a rest inverse twos times : BitVec w} (h : Leaves d.toNat c.toNat rest inverse twos times) :
    icmp_ule (rotr (imul (isub a rest) inverse) twos) times = bit (decide (a.umod d = c)) := by
  rw [leaves h]
  congr 2
  rw [← BitVec.toNat_inj, BitVec.umod_eq, BitVec.toNat_umod]

theorem leaves.lean_uint8_mod_right (a d c : UInt8) (h : Leaves d.toNat c.toNat rest inverse twos times) :
    leaves.lean_uint8_mod a.toBitVec rest inverse twos times = some (bit (@decide _ (UInt8.decEq (UInt8.mod a d) c))) := by
  refine congrArg some ((leaves_word h).trans (congrArg bit ?_))
  exact decide_eq_decide.mpr UInt8.toBitVec_inj
theorem leaves.lean_uint16_mod_right (a d c : UInt16) (h : Leaves d.toNat c.toNat rest inverse twos times) :
    leaves.lean_uint16_mod a.toBitVec rest inverse twos times = some (bit (@decide _ (UInt16.decEq (UInt16.mod a d) c))) := by
  refine congrArg some ((leaves_word h).trans (congrArg bit ?_))
  exact decide_eq_decide.mpr UInt16.toBitVec_inj
theorem leaves.lean_uint32_mod_right (a d c : UInt32) (h : Leaves d.toNat c.toNat rest inverse twos times) :
    leaves.lean_uint32_mod a.toBitVec rest inverse twos times = some (bit (@decide _ (UInt32.decEq (UInt32.mod a d) c))) := by
  refine congrArg some ((leaves_word h).trans (congrArg bit ?_))
  exact decide_eq_decide.mpr UInt32.toBitVec_inj
theorem leaves.lean_uint64_mod_right (a d c : UInt64) (h : Leaves d.toNat c.toNat rest inverse twos times) :
    leaves.lean_uint64_mod a.toBitVec rest inverse twos times = some (bit (@decide _ (UInt64.decEq (UInt64.mod a d) c))) := by
  refine congrArg some ((leaves_word h).trans (congrArg bit ?_))
  exact decide_eq_decide.mpr UInt64.toBitVec_inj
theorem leaves.lean_usize_mod_right (hw : System.Platform.numBits = 64) (a d c : USize) (h : Leaves d.toNat c.toNat rest inverse twos times) :
    leaves.lean_usize_mod (a.toBitVec.cast hw) rest inverse twos times = some (bit (@decide _ (USize.decEq (USize.mod a d) c))) := by
  refine congrArg some ((leaves h _).trans (congrArg bit (decide_eq_decide.mpr ?_)))
  rw [BitVec.toNat_cast, ← USize.toNat_inj]
  exact (USize.toNat_mod a d) ▸ Iff.rfl

/-! ### Operations on natural numbers

The instructions work on the words as they are, with their last bits set. Where one of the numbers is an object, the runtime is asked about
both, and `r` is its answer. -/

def NatsAt {bits : Nat} (m n : Nat) (v w : BitVec 64) (r small asked : BitVec bits) : Prop :=
  (m < 2 ^ 63 ∧ v = box m) ∧ (n < 2 ^ 63 ∧ w = box n) ∧ r = small ∨ (IsObject v ∨ IsObject w) ∧ r = asked

/-- The tags of two words are tested at once. -/
theorem both_last (v w : BitVec 64) :
    (band (band v w) (iconst 64 0x1) != 0) = ((band v (iconst 64 0x1) != 0) && (band w (iconst 64 0x1) != 0)) := by
  have h : (band v w).toNat = v.toNat &&& w.toNat := BitVec.toNat_and ..
  rw [last_bit, last_bit, last_bit, h, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  exact Nat.and_mod_two_eq_one

theorem of_two {small : Option (BitVec bits)} {m n : Nat} {v w : BitVec 64} {r s asked : BitVec bits} (h : NatsAt m n v w r s asked)
    (hs : m < 2 ^ 63 → n < 2 ^ 63 → v = box m → w = box n → small = some s) :
    (if (band (band v w) (iconst 64 0x1) != 0) = true then small else some asked) = some r := by
  rw [both_last]
  rcases h with ⟨⟨hm, rfl⟩, ⟨hn, rfl⟩, rfl⟩ | ⟨h | h, rfl⟩
  · rw [box_last hm, box_last hn]; exact hs hm hn rfl rfl
  · rw [object_last h]; rfl
  · rw [object_last h, Bool.and_false]; rfl

/-- Where the first number is small, or the last, only the other one's tag is tested. -/
theorem of_first {small : Option (BitVec bits)} {m n : Nat} {w : BitVec 64} {r s asked : BitVec bits} (hm : m < 2 ^ 63) (h : NatsAt m n (box m) w r s asked)
    (hs : n < 2 ^ 63 → w = box n → small = some s) : (if (band w (iconst 64 0x1) != 0) = true then small else some asked) = some r := by
  rcases h with ⟨_, ⟨hn, rfl⟩, rfl⟩ | ⟨h | h, rfl⟩
  · rw [box_last hn]; exact hs hn rfl
  · exact absurd (box_last hm) (by rw [object_last h]; decide)
  · rw [object_last h]; rfl

theorem of_last {small : Option (BitVec bits)} {m n : Nat} {v : BitVec 64} {r s asked : BitVec bits} (hn : n < 2 ^ 63) (h : NatsAt m n v (box n) r s asked)
    (hs : m < 2 ^ 63 → v = box m → small = some s) : (if (band v (iconst 64 0x1) != 0) = true then small else some asked) = some r := by
  rcases h with ⟨⟨hm, rfl⟩, _, rfl⟩ | ⟨h | h, rfl⟩
  · rw [box_last hm]; exact hs hm rfl
  · rw [object_last h]; rfl
  · exact absurd (box_last hn) (by rw [object_last h]; decide)

/-- And where both are one variable, its tag once. -/
theorem of_itself {small : Option (BitVec bits)} {n : Nat} {v : BitVec 64} {r s asked : BitVec bits} (h : NatsAt n n v v r s asked)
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

/-! ## Bits, shifts and quotients of natural numbers

The box of `n` is `2 * n + 1`. So `and` and `or` of two boxes are the box of the numbers' own, and `n >>> k` stands in the box moved by `k`. -/

theorem box_eq {n : Nat} {v : BitVec 64} (hn : n < 2 ^ 63) (h : v.toNat = 2 * n + 1) : v = box n :=
  BitVec.eq_of_toNat_eq (by rw [h, box_toNat hn])

theorem one_bits (i : Nat) : (1 : Nat).testBit (i + 1) = false := by rw [Nat.testBit_succ]; simp
theorem box_bits (n i : Nat) : (2 * n + 1).testBit (i + 1) = n.testBit i := by
  rw [Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]
theorem box_bit (n : Nat) : (2 * n + 1).testBit 0 = true := by rw [Nat.testBit_zero, decide_eq_true_eq]; omega

theorem land_small {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    band v w = box (Nat.land m n) := by
  have hr : Nat.land m n < 2 ^ 63 := Nat.and_lt_two_pow _ hn
  refine box_eq hr ?_
  rw [hv, hw, band, BitVec.toNat_and, box_toNat hm, box_toNat hn]
  refine Nat.eq_of_testBit_eq fun i => ?_
  cases i with
  | zero => rw [Nat.testBit_and, box_bit, box_bit, box_bit]; rfl
  | succ i => rw [Nat.testBit_and, box_bits, box_bits, box_bits]; exact (Nat.testBit_and ..).symm

theorem lor_small {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    bor v w = box (Nat.lor m n) := by
  have hr : Nat.lor m n < 2 ^ 63 := Nat.or_lt_two_pow hm hn
  refine box_eq hr ?_
  rw [hv, hw, bor, BitVec.toNat_or, box_toNat hm, box_toNat hn]
  refine Nat.eq_of_testBit_eq fun i => ?_
  cases i with
  | zero => rw [Nat.testBit_or, box_bit, box_bit, box_bit]; rfl
  | succ i => rw [Nat.testBit_or, box_bits, box_bits, box_bits]; exact (Nat.testBit_or ..).symm

theorem xor_small {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    bor (bxor v w) (iconst 64 0x1) = box (Nat.xor m n) := by
  have hr : Nat.xor m n < 2 ^ 63 := Nat.xor_lt_two_pow hm hn
  refine box_eq hr ?_
  rw [hv, hw, bor, bxor, BitVec.toNat_or, BitVec.toNat_xor, box_toNat hm, box_toNat hn, show (iconst 64 0x1).toNat = 1 by decide]
  refine Nat.eq_of_testBit_eq fun i => ?_
  cases i with
  | zero => rw [Nat.testBit_or, box_bit, show (1 : Nat).testBit 0 = true by decide, Bool.or_true]
  | succ i => rw [Nat.testBit_or, Nat.testBit_xor, box_bits, box_bits, box_bits, one_bits, Bool.or_false]; exact (Nat.testBit_xor ..).symm

/-- A box moved by `k`, with its tag put back. -/
theorem moved {n k : Nat} (hn : n < 2 ^ 63) (hk : k < 64) : bor (ushr (box n) (BitVec.ofNat 64 k)) (iconst 64 0x1) = box (Nat.shiftRight n k) := by
  have hr : Nat.shiftRight n k < 2 ^ 63 := by
    show n >>> k < _; rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  refine box_eq hr ?_
  rw [bor, ushr, BitVec.toNat_or, BitVec.toNat_ushiftRight, box_toNat hn, show (iconst 64 0x1).toNat = 1 by decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk]
  refine Nat.eq_of_testBit_eq fun i => ?_
  cases i with
  | zero => rw [Nat.testBit_or, box_bit, show (1 : Nat).testBit 0 = true by decide, Bool.or_true]
  | succ i =>
    rw [Nat.testBit_or, Nat.testBit_shiftRight, box_bits, one_bits, Bool.or_false, show k + (i + 1) = k + i + 1 by omega, box_bits]
    exact (Nat.testBit_shiftRight ..).symm

theorem shr_small {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    select (icmp_ult (ushr w (iconst 64 0x1)) (iconst 64 0x40)) (bor (ushr v (ushr w (iconst 64 0x1))) (iconst 64 0x1)) (iconst 64 0x1) =
      box (Nat.shiftRight m n) := by
  rw [hv, hw, unbox hn, icmp_ult, select_bit, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    show (iconst 64 0x40).toNat = 64 by decide]
  by_cases h : n < 64
  · rw [decide_eq_true h]; exact moved hm h
  · rw [decide_eq_false h]
    have : Nat.shiftRight m n = 0 := by
      show m >>> n = 0
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
      exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    rw [this]; rfl

theorem pred_small {n : Nat} (hn : n < 2 ^ 63) {v : BitVec 64} (hv : v = box n) :
    select (usub_overflow v (iadd (iconst 64 0x3) (iconst 64 0xffffffffffffffff))).2 (iconst 64 0x1)
      (usub_overflow v (iadd (iconst 64 0x3) (iconst 64 0xffffffffffffffff))).1 = box (Nat.pred n) :=
  sub_small hn (show 1 < 2 ^ 63 by decide) hv (by decide)
theorem pred_small' {n : Nat} (hn : n < 2 ^ 63) {v : BitVec 64} (hv : v = box n) :
    select (icmp_uge v (iconst 64 0x3)) (iadd (isub v (iconst 64 0x3)) (iconst 64 0x1)) (iconst 64 0x1) = box (Nat.pred n) :=
  sub_small' hn (show 1 < 2 ^ 63 by decide) hv (by decide)

/-! ### By a literal -/

theorem div_power {n k : Nat} (hn : n < 2 ^ 63) (hk : k < 63) :
    bor (ishl (ushr (box n) (BitVec.ofNat 64 (k + 1))) (iconst 64 0x1)) (iconst 64 0x1) = box (Nat.div n (2 ^ k)) := by
  rw [box_of]
  congr 1
  rw [ushr, BitVec.toNat_ushiftRight, box_toNat hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show k + 1 < 64 by omega), Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm (2 ^ k), ← Nat.div_div_eq_div_mul,
    show (2 * n + 1) / 2 = n by omega]
  rfl

theorem mod_power {n k : Nat} (hn : n < 2 ^ 63) (hk : k < 63) :
    bor (band (box n) (BitVec.ofNat 64 (2 ^ (k + 1) - 1))) (iconst 64 0x1) = box (Nat.mod n (2 ^ k)) := by
  have hp : 2 ^ (k + 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hr : n % 2 ^ k < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn
  refine box_eq hr ?_
  rw [bor, band, BitVec.toNat_or, BitVec.toNat_and, box_toNat hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.and_two_pow_sub_one_eq_mod, show (iconst 64 0x1).toNat = 1 by decide]
  have e : (2 * n + 1) % 2 ^ (k + 1) = 2 * (n % 2 ^ k) + 1 := by
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mod_mul, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega, Nat.add_comm]
  rw [e]
  refine Nat.eq_of_testBit_eq fun i => ?_
  cases i with
  | zero => rw [Nat.testBit_or, box_bit, Bool.true_or]; exact (box_bit _).symm
  | succ i => rw [Nat.testBit_or, one_bits, Bool.or_false]; rfl

/-- What the generator has checked of the two numbers that it computes for `d`, which is no power of two: `times * d` is above 2 to the power of
`64 + shift`, by `2 ^ (shift + 1)` at most. -/
structure Divisor (d : Nat) (times shift : BitVec 64) : Prop where
  small : d < 2 ^ 63
  within : shift.toNat < 64
  above : 2 ^ (64 + shift.toNat) < times.toNat * d
  most : times.toNat * d ≤ 2 ^ (64 + shift.toNat) + 2 ^ (shift.toNat + 1)

/-- For a number that has 63 bits, the high word of its product with `times`, shifted, is the quotient. -/
theorem quotient_by_literal {d : Nat} {times shift : BitVec 64} (h : Divisor d times shift) {n : Nat} (hn : n < 2 ^ 63) :
    n * times.toNat / 2 ^ 64 / 2 ^ shift.toNat = n / d := by
  obtain ⟨_, _, h1, h2⟩ := h
  generalize shift.toNat = s at h1 h2 ⊢
  generalize times.toNat = t at h1 h2 ⊢
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at h1; exact Nat.not_lt_zero _ h1
  have hP : 2 ^ (64 + s) = 2 ^ 63 * 2 ^ (s + 1) := by rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  generalize hp : 2 ^ (64 + s) = P at h1 h2 hP ⊢
  generalize ha : 2 ^ (s + 1) = A at h2 hP
  have hA : 0 < A := by rw [← ha]; exact Nat.two_pow_pos _
  have hq := Nat.div_add_mod n d
  have hr := Nat.mod_lt n hd
  generalize n / d = q at hq ⊢
  generalize n % d = r at hq hr
  -- both sides times `d`
  have e : n * t * d = n * (t * d) := Nat.mul_assoc ..
  refine Nat.div_eq_of_lt_le ?_ ?_
  · refine Nat.le_of_mul_le_mul_right (c := d) ?_ hd
    calc q * P * d = d * q * P := by rw [Nat.mul_right_comm, Nat.mul_comm q d]
      _ ≤ n * P := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n * (t * d) := Nat.mul_le_mul_left _ (by omega)
      _ = n * t * d := e.symm
  · refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
    calc n * t * d = n * (t * d) := e
      _ ≤ n * (P + A) := Nat.mul_le_mul_left _ h2
      _ = n * P + n * A := Nat.mul_add ..
      _ < n * P + P := by
        refine Nat.add_lt_add_left ?_ _
        rw [hP]; exact Nat.mul_lt_mul_of_pos_right hn hA
      _ = (n + 1) * P := (Nat.succ_mul ..).symm
      _ ≤ (d * q + d) * P := Nat.mul_le_mul_right _ (by omega)
      _ = (q + 1) * P * d := by rw [← Nat.mul_succ, Nat.mul_comm d, Nat.mul_right_comm]

theorem high {d : Nat} {times shift : BitVec 64} (h : Divisor d times shift) {n : Nat} (hn : n < 2 ^ 63) :
    ushr (umulhi (BitVec.ofNat 64 n) times) shift = BitVec.ofNat 64 (n / d) := by
  apply BitVec.eq_of_toNat_eq
  have hq : n / d < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hh : n * times.toNat / 2 ^ 64 < 2 ^ 64 := by
    refine Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' (by omega) times.isLt)
  rw [ushr, umulhi, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt h.within, Nat.shiftRight_eq_div_pow, quotient_by_literal h hn, Nat.mod_eq_of_lt hq]

theorem div_other {d : Nat} {times shift : BitVec 64} (h : Divisor d times shift) {n : Nat} (hn : n < 2 ^ 63) :
    bor (ishl (ushr (umulhi (ushr (box n) (iconst 64 0x1)) times) shift) (iconst 64 0x1)) (iconst 64 0x1) = box (Nat.div n d) := by
  have hq : n / d < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [unbox hn, high h hn, box_of, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]; rfl

theorem mod_other {d : Nat} {times shift : BitVec 64} (h : Divisor d times shift) {n : Nat} (hn : n < 2 ^ 63) :
    bor (ishl (isub (ushr (box n) (iconst 64 0x1)) (imul (ushr (umulhi (ushr (box n) (iconst 64 0x1)) times) shift) (ushr (box d) (iconst 64 0x1))))
      (iconst 64 0x1)) (iconst 64 0x1) = box (Nat.mod n d) := by
  rw [unbox hn, unbox h.small, high h hn, box_of]
  congr 1
  have hd := h.small
  have hq : n / d < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hm : n / d * d ≤ n := Nat.div_mul_le_self ..
  have e := Nat.div_add_mod n d
  rw [Nat.mul_comm] at e
  rw [isub, imul, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,
    Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n / d * d < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  show _ = n % d
  omega

/-- By a number that may be 0, which is asked first. -/
theorem asks_zero {n : Nat} (hn : n < 2 ^ 63) : (BitVec.ofNat 64 n != 0) = decide (n ≠ 0) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  refine ⟨fun h e => h (e ▸ rfl), fun h e => h ?_⟩
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] at this; exact this

theorem div_any {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    (if (ushr w (iconst 64 0x1) != 0) = true then
      (udiv (ushr v (iconst 64 0x1)) (ushr w (iconst 64 0x1))).bind fun q => some (bor (ishl q (iconst 64 0x1)) (iconst 64 0x1))
    else some (iconst 64 0x1)) = some (box (Nat.div m n)) := by
  rw [hv, hw, unbox hm, unbox hn, asks_zero hn]
  by_cases h : n = 0
  · subst h
    rw [show Nat.div m 0 = 0 from Nat.div_zero m]; rfl
  · have hz : BitVec.ofNat 64 n ≠ 0#64 := bne_iff_ne.mp ((asks_zero hn).trans (decide_eq_true h))
    simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte, udiv, hz, Option.bind_some, box_of]
    refine congrArg some (congrArg box ?_)
    show (BitVec.ofNat 64 m / BitVec.ofNat 64 n).toNat = m / n
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega)]

theorem mod_any {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    (if (ushr w (iconst 64 0x1) != 0) = true then
      (urem (ushr v (iconst 64 0x1)) (ushr w (iconst 64 0x1))).bind fun r => some (bor (ishl r (iconst 64 0x1)) (iconst 64 0x1))
    else some v) = some (box (Nat.mod m n)) := by
  rw [hv, hw, unbox hm, unbox hn, asks_zero hn]
  by_cases h : n = 0
  · subst h
    rw [show Nat.mod m 0 = m from Nat.mod_zero m]; rfl
  · have hz : BitVec.ofNat 64 n ≠ 0#64 := bne_iff_ne.mp ((asks_zero hn).trans (decide_eq_true h))
    simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte, urem, hz, Option.bind_some, box_of]
    refine congrArg some (congrArg box ?_)
    show (BitVec.ofNat 64 m % BitVec.ofNat 64 n).toNat = m % n
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega)]

theorem div_any' {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    (if (ushr w (iconst 64 0x1) != 0) = true then
      divided udiv udiv (ushr v (iconst 64 0x1)) (ushr w (iconst 64 0x1)) fun q => some (bor (ishl q (iconst 64 0x1)) (iconst 64 0x1))
    else some (iconst 64 0x1)) = some (box (Nat.div m n)) := by rw [udiv_short]; exact div_any hm hn hv hw

theorem mod_any' {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    (if (ushr w (iconst 64 0x1) != 0) = true then
      divided urem urem (ushr v (iconst 64 0x1)) (ushr w (iconst 64 0x1)) fun r => some (bor (ishl r (iconst 64 0x1)) (iconst 64 0x1))
    else some v) = some (box (Nat.mod m n)) := by rw [urem_short]; exact mod_any hm hn hv hw

theorem lean_nat_land_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w r : BitVec 64)
    (h : NatsAt m n v w r (box (Nat.land m n)) (big v w)) : lean_nat_land big v w = some r :=
  of_two h fun hm hn hv hw => congrArg some (land_small hm hn hv hw)
theorem ofSmall.lean_nat_land_right (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    ofSmall.lean_nat_land v w = some (box (Nat.land m n)) := congrArg some (land_small hm hn hv hw)
theorem ofFirstSmall.lean_nat_land_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (w r : BitVec 64) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (box (Nat.land m n)) (big (box m) w)) : ofFirstSmall.lean_nat_land big (box m) w = some r :=
  of_first hm h fun hn hw => congrArg some (land_small hm hn rfl hw)
theorem ofLastSmall.lean_nat_land_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v r : BitVec 64) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (box (Nat.land m n)) (big v (box n))) : ofLastSmall.lean_nat_land big v (box n) = some r :=
  of_last hn h fun hm hv => congrArg some (land_small hm hn hv rfl)
theorem ofItself.lean_nat_land_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : NatsAt n n v v r (box (Nat.land n n)) (big v v)) : ofItself.lean_nat_land big v = some r :=
  of_itself h fun hn hv => congrArg some (land_small hn hn hv hv)
theorem lean_nat_lor_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w r : BitVec 64)
    (h : NatsAt m n v w r (box (Nat.lor m n)) (big v w)) : lean_nat_lor big v w = some r :=
  of_two h fun hm hn hv hw => congrArg some (lor_small hm hn hv hw)
theorem ofSmall.lean_nat_lor_right (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    ofSmall.lean_nat_lor v w = some (box (Nat.lor m n)) := congrArg some (lor_small hm hn hv hw)
theorem ofFirstSmall.lean_nat_lor_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (w r : BitVec 64) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (box (Nat.lor m n)) (big (box m) w)) : ofFirstSmall.lean_nat_lor big (box m) w = some r :=
  of_first hm h fun hn hw => congrArg some (lor_small hm hn rfl hw)
theorem ofLastSmall.lean_nat_lor_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v r : BitVec 64) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (box (Nat.lor m n)) (big v (box n))) : ofLastSmall.lean_nat_lor big v (box n) = some r :=
  of_last hn h fun hm hv => congrArg some (lor_small hm hn hv rfl)
theorem ofItself.lean_nat_lor_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : NatsAt n n v v r (box (Nat.lor n n)) (big v v)) : ofItself.lean_nat_lor big v = some r :=
  of_itself h fun hn hv => congrArg some (lor_small hn hn hv hv)
theorem lean_nat_lxor_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w r : BitVec 64)
    (h : NatsAt m n v w r (box (Nat.xor m n)) (big v w)) : lean_nat_lxor big v w = some r :=
  of_two h fun hm hn hv hw => congrArg some (xor_small hm hn hv hw)
theorem ofSmall.lean_nat_lxor_right (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    ofSmall.lean_nat_lxor v w = some (box (Nat.xor m n)) := congrArg some (xor_small hm hn hv hw)
theorem ofFirstSmall.lean_nat_lxor_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (w r : BitVec 64) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (box (Nat.xor m n)) (big (box m) w)) : ofFirstSmall.lean_nat_lxor big (box m) w = some r :=
  of_first hm h fun hn hw => congrArg some (xor_small hm hn rfl hw)
theorem ofLastSmall.lean_nat_lxor_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v r : BitVec 64) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (box (Nat.xor m n)) (big v (box n))) : ofLastSmall.lean_nat_lxor big v (box n) = some r :=
  of_last hn h fun hm hv => congrArg some (xor_small hm hn hv rfl)
theorem ofItself.lean_nat_lxor_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : NatsAt n n v v r (box (Nat.xor n n)) (big v v)) : ofItself.lean_nat_lxor big v = some r :=
  of_itself h fun hn hv => congrArg some (xor_small hn hn hv hv)
theorem lean_nat_shiftr_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w r : BitVec 64)
    (h : NatsAt m n v w r (box (Nat.shiftRight m n)) (big v w)) : lean_nat_shiftr big v w = some r :=
  of_two h fun hm hn hv hw => congrArg some (shr_small hm hn hv hw)
theorem ofSmall.lean_nat_shiftr_right (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    ofSmall.lean_nat_shiftr v w = some (box (Nat.shiftRight m n)) := congrArg some (shr_small hm hn hv hw)
theorem ofFirstSmall.lean_nat_shiftr_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (w r : BitVec 64) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (box (Nat.shiftRight m n)) (big (box m) w)) : ofFirstSmall.lean_nat_shiftr big (box m) w = some r :=
  of_first hm h fun hn hw => congrArg some (shr_small hm hn rfl hw)
theorem ofLastSmall.lean_nat_shiftr_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v r : BitVec 64) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (box (Nat.shiftRight m n)) (big v (box n))) : ofLastSmall.lean_nat_shiftr big v (box n) = some r :=
  of_last hn h fun hm hv => congrArg some (shr_small hm hn hv rfl)
theorem ofItself.lean_nat_shiftr_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : NatsAt n n v v r (box (Nat.shiftRight n n)) (big v v)) : ofItself.lean_nat_shiftr big v = some r :=
  of_itself h fun hn hv => congrArg some (shr_small hn hn hv hv)
theorem byLiteral.lean_nat_shiftr_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n k : Nat) (hk : k < 64) (v r : BitVec 64)
    (h : NatsAt n k v (box k) r (box (Nat.shiftRight n k)) (big v (box k))) : byLiteral.lean_nat_shiftr big v (box k) (BitVec.ofNat 64 k) = some r :=
  of_last (by omega) h fun hn hv => by rw [hv]; exact congrArg some (moved hn hk)
theorem ofSmall.byLiteral.lean_nat_shiftr_right (n k : Nat) (hn : n < 2 ^ 63) (hk : k < 64) :
    ofSmall.byLiteral.lean_nat_shiftr (box n) (BitVec.ofNat 64 k) = some (box (Nat.shiftRight n k)) := congrArg some (moved hn hk)
theorem lean_nat_pred_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : NatsAt n 1 v (box 1) r (box (Nat.pred n)) (big v (box 1))) : lean_nat_pred big v = some r :=
  of_last (by decide) h fun hn hv => congrArg some (pred_small hn hv)
theorem ofSmall.lean_nat_pred_right (n : Nat) (hn : n < 2 ^ 63) : ofSmall.lean_nat_pred (box n) = some (box (Nat.pred n)) :=
  congrArg some (pred_small hn rfl)
theorem noBorrow.lean_nat_pred_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : NatsAt n 1 v (box 1) r (box (Nat.pred n)) (big v (box 1))) : noBorrow.lean_nat_pred big v = some r :=
  of_last (by decide) h fun hn hv => congrArg some (pred_small' hn hv)
theorem noBorrow.ofSmall.lean_nat_pred_right (n : Nat) (hn : n < 2 ^ 63) : noBorrow.ofSmall.lean_nat_pred (box n) = some (box (Nat.pred n)) :=
  congrArg some (pred_small' hn rfl)
theorem byPower.lean_nat_div_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n k : Nat) (hk : k < 63) (v r : BitVec 64)
    (h : NatsAt n (2 ^ k) v (box (2 ^ k)) r (box (Nat.div n (2 ^ k))) (big v (box (2 ^ k)))) :
    byPower.lean_nat_div big v (box (2 ^ k)) (BitVec.ofNat 64 (k + 1)) = some r :=
  of_last (Nat.pow_lt_pow_right (by decide) hk) h fun hn hv => by rw [hv]; exact congrArg some (div_power hn hk)
theorem ofSmall.byPower.lean_nat_div_right (n k : Nat) (hn : n < 2 ^ 63) (hk : k < 63) :
    ofSmall.byPower.lean_nat_div (box n) (BitVec.ofNat 64 (k + 1)) = some (box (Nat.div n (2 ^ k))) := congrArg some (div_power hn hk)
theorem byOther.lean_nat_div_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n d : Nat) (times shift : BitVec 64) (hd : Divisor d times shift)
    (v r : BitVec 64) (h : NatsAt n d v (box d) r (box (Nat.div n d)) (big v (box d))) : byOther.lean_nat_div big v (box d) times shift = some r :=
  of_last hd.small h fun hn hv => by rw [hv]; exact congrArg some (div_other hd hn)
theorem ofSmall.byOther.lean_nat_div_right (n d : Nat) (hn : n < 2 ^ 63) (times shift : BitVec 64) (hd : Divisor d times shift) :
    ofSmall.byOther.lean_nat_div (box n) times shift = some (box (Nat.div n d)) := congrArg some (div_other hd hn)
theorem lean_nat_div_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w r : BitVec 64)
    (h : NatsAt m n v w r (box (Nat.div m n)) (big v w)) : lean_nat_div big v w = some r :=
  of_two h fun hm hn hv hw => div_any' hm hn hv hw
theorem whole.lean_nat_div_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w r : BitVec 64)
    (h : NatsAt m n v w r (box (Nat.div m n)) (big v w)) : whole.lean_nat_div big v w = some r :=
  of_two h fun hm hn hv hw => div_any hm hn hv hw
theorem ofSmall.lean_nat_div_right (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    ofSmall.lean_nat_div v w = some (box (Nat.div m n)) := div_any' hm hn hv hw
theorem whole.ofSmall.lean_nat_div_right (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    whole.ofSmall.lean_nat_div v w = some (box (Nat.div m n)) := div_any hm hn hv hw
theorem ofFirstSmall.lean_nat_div_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (w r : BitVec 64) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (box (Nat.div m n)) (big (box m) w)) : ofFirstSmall.lean_nat_div big (box m) w = some r :=
  of_first hm h fun hn hw => div_any' hm hn rfl hw
theorem whole.ofFirstSmall.lean_nat_div_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (w r : BitVec 64) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (box (Nat.div m n)) (big (box m) w)) : whole.ofFirstSmall.lean_nat_div big (box m) w = some r :=
  of_first hm h fun hn hw => div_any hm hn rfl hw
theorem ofLastSmall.lean_nat_div_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v r : BitVec 64) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (box (Nat.div m n)) (big v (box n))) : ofLastSmall.lean_nat_div big v (box n) = some r :=
  of_last hn h fun hm hv => div_any' hm hn hv rfl
theorem whole.ofLastSmall.lean_nat_div_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v r : BitVec 64) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (box (Nat.div m n)) (big v (box n))) : whole.ofLastSmall.lean_nat_div big v (box n) = some r :=
  of_last hn h fun hm hv => div_any hm hn hv rfl
theorem ofItself.lean_nat_div_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : NatsAt n n v v r (box (Nat.div n n)) (big v v)) : ofItself.lean_nat_div big v = some r :=
  of_itself h fun hn hv => div_any' hn hn hv hv
theorem whole.ofItself.lean_nat_div_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : NatsAt n n v v r (box (Nat.div n n)) (big v v)) : whole.ofItself.lean_nat_div big v = some r :=
  of_itself h fun hn hv => div_any hn hn hv hv
theorem byPower.lean_nat_mod_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n k : Nat) (hk : k < 63) (v r : BitVec 64)
    (h : NatsAt n (2 ^ k) v (box (2 ^ k)) r (box (Nat.mod n (2 ^ k))) (big v (box (2 ^ k)))) :
    byPower.lean_nat_mod big v (box (2 ^ k)) (BitVec.ofNat 64 (2 ^ (k + 1) - 1)) = some r :=
  of_last (Nat.pow_lt_pow_right (by decide) hk) h fun hn hv => by rw [hv]; exact congrArg some (mod_power hn hk)
theorem ofSmall.byPower.lean_nat_mod_right (n k : Nat) (hn : n < 2 ^ 63) (hk : k < 63) :
    ofSmall.byPower.lean_nat_mod (box n) (BitVec.ofNat 64 (2 ^ (k + 1) - 1)) = some (box (Nat.mod n (2 ^ k))) := congrArg some (mod_power hn hk)
theorem byOther.lean_nat_mod_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n d : Nat) (times shift : BitVec 64) (hd : Divisor d times shift)
    (v r : BitVec 64) (h : NatsAt n d v (box d) r (box (Nat.mod n d)) (big v (box d))) : byOther.lean_nat_mod big v (box d) times shift = some r :=
  of_last hd.small h fun hn hv => by rw [hv]; exact congrArg some (mod_other hd hn)
theorem ofSmall.byOther.lean_nat_mod_right (n d : Nat) (hn : n < 2 ^ 63) (times shift : BitVec 64) (hd : Divisor d times shift) :
    ofSmall.byOther.lean_nat_mod (box n) (box d) times shift = some (box (Nat.mod n d)) := congrArg some (mod_other hd hn)
theorem lean_nat_mod_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w r : BitVec 64)
    (h : NatsAt m n v w r (box (Nat.mod m n)) (big v w)) : lean_nat_mod big v w = some r :=
  of_two h fun hm hn hv hw => mod_any' hm hn hv hw
theorem whole.lean_nat_mod_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w r : BitVec 64)
    (h : NatsAt m n v w r (box (Nat.mod m n)) (big v w)) : whole.lean_nat_mod big v w = some r :=
  of_two h fun hm hn hv hw => mod_any hm hn hv hw
theorem ofSmall.lean_nat_mod_right (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    ofSmall.lean_nat_mod v w = some (box (Nat.mod m n)) := mod_any' hm hn hv hw
theorem whole.ofSmall.lean_nat_mod_right (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    whole.ofSmall.lean_nat_mod v w = some (box (Nat.mod m n)) := mod_any hm hn hv hw
theorem ofFirstSmall.lean_nat_mod_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (w r : BitVec 64) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (box (Nat.mod m n)) (big (box m) w)) : ofFirstSmall.lean_nat_mod big (box m) w = some r :=
  of_first hm h fun hn hw => mod_any' hm hn rfl hw
theorem whole.ofFirstSmall.lean_nat_mod_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (w r : BitVec 64) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (box (Nat.mod m n)) (big (box m) w)) : whole.ofFirstSmall.lean_nat_mod big (box m) w = some r :=
  of_first hm h fun hn hw => mod_any hm hn rfl hw
theorem ofLastSmall.lean_nat_mod_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v r : BitVec 64) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (box (Nat.mod m n)) (big v (box n))) : ofLastSmall.lean_nat_mod big v (box n) = some r :=
  of_last hn h fun hm hv => mod_any' hm hn hv rfl
theorem whole.ofLastSmall.lean_nat_mod_right (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v r : BitVec 64) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (box (Nat.mod m n)) (big v (box n))) : whole.ofLastSmall.lean_nat_mod big v (box n) = some r :=
  of_last hn h fun hm hv => mod_any hm hn hv rfl
theorem ofItself.lean_nat_mod_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : NatsAt n n v v r (box (Nat.mod n n)) (big v v)) : ofItself.lean_nat_mod big v = some r :=
  of_itself h fun hn hv => mod_any' hn hn hv hv
theorem whole.ofItself.lean_nat_mod_right (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : NatsAt n n v v r (box (Nat.mod n n)) (big v v)) : whole.ofItself.lean_nat_mod big v = some r :=
  of_itself h fun hn hv => mod_any hn hn hv hv

/-! ### Sums, products and comparisons -/

/-- `n` as compiled code has it: its box, or the object that the runtime makes of its 64 bits. -/
def asNat (big : BitVec 64 → BitVec 64) (n : Nat) : BitVec 64 := if n < 2 ^ 63 then box n else big (BitVec.ofNat 64 n)

/-- The even word below the one and the other one are the sum's box, and there's a carry where the sum isn't small. -/
theorem add_small (big : BitVec 64 → BitVec 64) {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    (if ((uadd_overflow (iadd v (iconst 64 0xffffffffffffffff)) w).2 != 0) = true then
      some (big (iadd (ushr v (iconst 64 0x1)) (ushr w (iconst 64 0x1)))) else some (uadd_overflow (iadd v (iconst 64 0xffffffffffffffff)) w).1) =
      some (asNat big (Nat.add m n)) := by
  have hu : (iadd v (iconst 64 0xffffffffffffffff)).toNat = 2 * m := untagged (by rw [hv, box_toNat hm])
  have hs : iadd (ushr v (iconst 64 0x1)) (ushr w (iconst 64 0x1)) = BitVec.ofNat 64 (m + n) := by
    rw [hv, hw, unbox hm, unbox hn, iadd, BitVec.ofNat_add]
  have hb : w.toNat = 2 * n + 1 := by rw [hw, box_toNat hn]
  rw [hs]
  generalize iadd v (iconst 64 0xffffffffffffffff) = u at hu
  clear hv hw hs
  have hc : ((uadd_overflow u w).2 != 0) = decide (¬ m + n < 2 ^ 63) := by
    rw [uadd_overflow, bit_ne, BitVec.uaddOverflow, hu, hb, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; omega
  show _ = some (asNat big (m + n))
  rw [hc, asNat]
  by_cases h : m + n < 2 ^ 63
  · simp only [h, not_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine congrArg some (box_eq h ?_)
    show (u + w).toNat = _
    rw [BitVec.toNat_add, hu, hb]; omega
  · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]

theorem sum_in_room {m k : Nat} (h : m + k < 2 ^ 63) : iadd (box m) (BitVec.ofNat 64 (2 * k)) = box (Nat.add m k) := by
  refine box_eq (n := m + k) h ?_
  rw [iadd, BitVec.toNat_add, box_toNat (by omega), BitVec.toNat_ofNat]; omega

/-- `p`, the product of `m` and `n`, as compiled code has it: its box, or what the runtime makes of the two factors. -/
def asProduct (over : BitVec 64 → BitVec 64 → BitVec 64) (m n p : Nat) : BitVec 64 :=
  if p < 2 ^ 63 then box p else over (BitVec.ofNat 64 m) (BitVec.ofNat 64 n)

theorem mul_small (over : BitVec 64 → BitVec 64 → BitVec 64) {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m)
    (hw : w = box n) :
    (if (bor (umulhi (ushr v (iconst 64 0x1)) (ushr w (iconst 64 0x1))) (ushr (imul (ushr v (iconst 64 0x1)) (ushr w (iconst 64 0x1))) (iconst 64 0x3f)) !=
      0) = true then some (over (ushr v (iconst 64 0x1)) (ushr w (iconst 64 0x1)))
      else some (bor (ishl (imul (ushr v (iconst 64 0x1)) (ushr w (iconst 64 0x1))) (iconst 64 0x1)) (iconst 64 0x1))) = some (asProduct over m n (Nat.mul m n)) := by
  rw [hv, hw, unbox hm, unbox hn]
  have hm' : (BitVec.ofNat 64 m).toNat = m := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn' : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl : (imul (BitVec.ofNat 64 m) (BitVec.ofNat 64 n)).toNat = m * n % 2 ^ 64 := by rw [imul, BitVec.toNat_mul, hm', hn']
  have hh : (umulhi (BitVec.ofNat 64 m) (BitVec.ofNat 64 n)).toNat = m * n / 2 ^ 64 := by
    rw [umulhi, hm', hn', BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' (by omega) (by omega))
  have ht : (ushr (imul (BitVec.ofNat 64 m) (BitVec.ofNat 64 n)) (iconst 64 0x3f)).toNat = m * n % 2 ^ 64 / 2 ^ 63 := by
    rw [ushr, BitVec.toNat_ushiftRight, hl, show (iconst 64 0x3f).toNat % 64 = 63 by decide, Nat.shiftRight_eq_div_pow]
  have hc : (bor (umulhi (BitVec.ofNat 64 m) (BitVec.ofNat 64 n)) (ushr (imul (BitVec.ofNat 64 m) (BitVec.ofNat 64 n)) (iconst 64 0x3f)) != 0) =
      decide (¬ m * n < 2 ^ 63) := by
    rw [bne, Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, bor]
    refine not_congr ?_
    show _ = 0#64 ↔ _
    rw [BitVec.or_eq_zero_iff, ← BitVec.toNat_inj, ← BitVec.toNat_inj, hh, ht]
    show m * n / 2 ^ 64 = 0 ∧ m * n % 2 ^ 64 / 2 ^ 63 = 0 ↔ _
    omega
  show _ = some (if m * n < 2 ^ 63 then box (m * n) else _)
  rw [hc]
  by_cases h : m * n < 2 ^ 63
  · simp only [h, not_true, decide_false, Bool.false_eq_true, ↓reduceIte, box_of, hl, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide : 2 ^ 63 < 2 ^ 64))]
  · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]

/-- By a literal: the product is small where the other number is at most the quotient of the largest small one. -/
theorem mul_literal (over : BitVec 64 → BitVec 64 → BitVec 64) {m k : Nat} (hm : m < 2 ^ 63) (hk : 0 < k) :
    (if (icmp_ugt (ushr (box m) (iconst 64 0x1)) (BitVec.ofNat 64 ((2 ^ 63 - 1) / k)) != 0) = true then
      some (over (ushr (box m) (iconst 64 0x1)) (BitVec.ofNat 64 k))
      else some (bor (ishl (imul (ushr (box m) (iconst 64 0x1)) (BitVec.ofNat 64 k)) (iconst 64 0x1)) (iconst 64 0x1))) = some (asProduct over m k (Nat.mul m k)) := by
  rw [unbox hm]
  have hq : (2 ^ 63 - 1) / k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have hc : (icmp_ugt (BitVec.ofNat 64 m) (BitVec.ofNat 64 ((2 ^ 63 - 1) / k)) != 0) = decide (¬ m * k < 2 ^ 63) := by
    rw [icmp_ugt, bit_ne, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega),
      Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Nat.div_lt_iff_lt_mul hk]
    omega
  show _ = some (if m * k < 2 ^ 63 then box (m * k) else _)
  rw [hc]
  by_cases h : m * k < 2 ^ 63
  · have hl : (imul (BitVec.ofNat 64 m) (BitVec.ofNat 64 k)).toNat = m * k := by
      rw [imul, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [h, not_true, decide_false, Bool.false_eq_true, ↓reduceIte, box_of, hl]
  · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]

/-- Boxes compare as the numbers do. -/
theorem box_eq_box {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    icmp_eq v w = bit (@decide _ (Nat.decEq m n)) := by
  rw [icmp_eq]; congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, hv, hw, box_toNat hm, box_toNat hn]; omega
theorem box_lt_box {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    icmp_ult v w = bit (@decide _ (Nat.decLt m n)) := by
  rw [icmp_ult]; congr 1
  rw [Bool.eq_iff_iff, BitVec.ult, decide_eq_true_eq, decide_eq_true_eq, hv, hw, box_toNat hm, box_toNat hn]; omega
theorem box_le_box {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) {v w : BitVec 64} (hv : v = box m) (hw : w = box n) :
    icmp_ule v w = bit (@decide _ (Nat.decLe m n)) := by
  rw [icmp_ule]; congr 1
  rw [Bool.eq_iff_iff, BitVec.ule, decide_eq_true_eq, decide_eq_true_eq, hv, hw, box_toNat hm, box_toNat hn]; omega

theorem lean_nat_add_right (sum : BitVec 64 → BitVec 64) (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w : BitVec 64) (r : BitVec 64)
    (h : NatsAt m n v w r (asNat sum (Nat.add m n)) (big v w)) : lean_nat_add sum big v w = some r :=
  of_two h fun hm hn hv hw => add_small sum hm hn hv hw
theorem ofSmall.lean_nat_add_right (sum : BitVec 64 → BitVec 64) (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    ofSmall.lean_nat_add sum  v w = some (asNat sum (Nat.add m n)) := add_small sum hm hn hv hw
theorem ofFirstSmall.lean_nat_add_right (sum : BitVec 64 → BitVec 64) (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (w : BitVec 64) (r : BitVec 64) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (asNat sum (Nat.add m n)) (big (box m) w)) : ofFirstSmall.lean_nat_add sum big (box m) w = some r :=
  of_first hm h fun hn hw => add_small sum hm hn rfl hw
theorem ofLastSmall.lean_nat_add_right (sum : BitVec 64 → BitVec 64) (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v : BitVec 64) (r : BitVec 64) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (asNat sum (Nat.add m n)) (big v (box n))) : ofLastSmall.lean_nat_add sum big v (box n) = some r :=
  of_last hn h fun hm hv => add_small sum hm hn hv rfl
theorem ofItself.lean_nat_add_right (sum : BitVec 64 → BitVec 64) (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v : BitVec 64) (r : BitVec 64)
    (h : NatsAt n n v v r (asNat sum (Nat.add n n)) (big v v)) : ofItself.lean_nat_add sum big v = some r :=
  of_itself h fun hn hv => add_small sum hn hn hv hv
theorem inRoom.lean_nat_add_right (m k : Nat) (h : m + k < 2 ^ 63) :
    inRoom.lean_nat_add (box m) (BitVec.ofNat 64 (2 * k)) = some (box (Nat.add m k)) := congrArg some (sum_in_room h)
theorem lean_nat_mul_right (over : BitVec 64 → BitVec 64 → BitVec 64) (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w : BitVec 64) (r : BitVec 64)
    (h : NatsAt m n v w r (asProduct over m n (Nat.mul m n)) (big v w)) : lean_nat_mul big over v w = some r :=
  of_two h fun hm hn hv hw => mul_small over hm hn hv hw
theorem ofSmall.lean_nat_mul_right (over : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    ofSmall.lean_nat_mul  over v w = some (asProduct over m n (Nat.mul m n)) := mul_small over hm hn hv hw
theorem ofFirstSmall.lean_nat_mul_right (over : BitVec 64 → BitVec 64 → BitVec 64) (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (w : BitVec 64) (r : BitVec 64) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (asProduct over m n (Nat.mul m n)) (big (box m) w)) : ofFirstSmall.lean_nat_mul big over (box m) w = some r :=
  of_first hm h fun hn hw => mul_small over hm hn rfl hw
theorem ofLastSmall.lean_nat_mul_right (over : BitVec 64 → BitVec 64 → BitVec 64) (big : BitVec 64 → BitVec 64 → BitVec 64) (m n : Nat) (v : BitVec 64) (r : BitVec 64) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (asProduct over m n (Nat.mul m n)) (big v (box n))) : ofLastSmall.lean_nat_mul big over v (box n) = some r :=
  of_last hn h fun hm hv => mul_small over hm hn hv rfl
theorem ofItself.lean_nat_mul_right (over : BitVec 64 → BitVec 64 → BitVec 64) (big : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) (v : BitVec 64) (r : BitVec 64)
    (h : NatsAt n n v v r (asProduct over n n (Nat.mul n n)) (big v v)) : ofItself.lean_nat_mul big over v = some r :=
  of_itself h fun hn hv => mul_small over hn hn hv hv
theorem byLiteral.lean_nat_mul_right (over big : BitVec 64 → BitVec 64 → BitVec 64) (n k : Nat) (hk : 0 < k) (hk' : k < 2 ^ 63) (v r : BitVec 64)
    (h : NatsAt n k v (box k) r (asProduct over n k (Nat.mul n k)) (big v (box k))) :
    byLiteral.lean_nat_mul big over v (box k) (BitVec.ofNat 64 k) (BitVec.ofNat 64 ((2 ^ 63 - 1) / k)) = some r :=
  of_last hk' h fun hn hv => by rw [hv]; exact mul_literal over hn hk
theorem ofSmall.byLiteral.lean_nat_mul_right (over : BitVec 64 → BitVec 64 → BitVec 64) (n k : Nat) (hn : n < 2 ^ 63) (hk : 0 < k) :
    ofSmall.byLiteral.lean_nat_mul over (box n) (BitVec.ofNat 64 k) (BitVec.ofNat 64 ((2 ^ 63 - 1) / k)) = some (asProduct over n k (Nat.mul n k)) :=
  mul_literal over hn hk
/-- The first one is the literal: the runtime is given the two the other way round, and a product is that of `n` and `k` as well. -/
theorem byFirst.lean_nat_mul_right (over big : BitVec 64 → BitVec 64 → BitVec 64) (k n : Nat) (hk : 0 < k) (hk' : k < 2 ^ 63) (v r : BitVec 64)
    (h : NatsAt n k v (box k) r (asProduct over n k (Nat.mul k n)) (big v (box k))) :
    byFirst.lean_nat_mul big over (box k) v (BitVec.ofNat 64 k) (BitVec.ofNat 64 ((2 ^ 63 - 1) / k)) = some r :=
  of_last hk' h fun hn hv => by
    have e : Nat.mul k n = Nat.mul n k := Nat.mul_comm ..
    rw [hv, e]; exact mul_literal over hn hk
theorem ofSmall.byFirst.lean_nat_mul_right (over : BitVec 64 → BitVec 64 → BitVec 64) (k n : Nat) (hn : n < 2 ^ 63) (hk : 0 < k) :
    ofSmall.byFirst.lean_nat_mul over (box n) (BitVec.ofNat 64 k) (BitVec.ofNat 64 ((2 ^ 63 - 1) / k)) =
      some (asProduct over n k (Nat.mul k n)) := by
  have e : Nat.mul k n = Nat.mul n k := Nat.mul_comm ..
  rw [e]; exact mul_literal over hn hk
theorem lean_nat_dec_eq_right  (big : BitVec 64 → BitVec 64 → BitVec 8) (m n : Nat) (v w : BitVec 64) (r : BitVec 8)
    (h : NatsAt m n v w r (bit (@decide _ (Nat.decEq m n))) (big v w)) : lean_nat_dec_eq big v w = some r :=
  of_two h fun hm hn hv hw => congrArg some (box_eq_box hm hn hv hw)
theorem ofSmall.lean_nat_dec_eq_right  (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    ofSmall.lean_nat_dec_eq  v w = some (bit (@decide _ (Nat.decEq m n))) := congrArg some (box_eq_box hm hn hv hw)
theorem ofFirstSmall.lean_nat_dec_eq_right  (big : BitVec 64 → BitVec 64 → BitVec 8) (m n : Nat) (w : BitVec 64) (r : BitVec 8) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (bit (@decide _ (Nat.decEq m n))) (big (box m) w)) : ofFirstSmall.lean_nat_dec_eq big (box m) w = some r :=
  of_first hm h fun hn hw => congrArg some (box_eq_box hm hn rfl hw)
theorem ofLastSmall.lean_nat_dec_eq_right  (big : BitVec 64 → BitVec 64 → BitVec 8) (m n : Nat) (v : BitVec 64) (r : BitVec 8) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (bit (@decide _ (Nat.decEq m n))) (big v (box n))) : ofLastSmall.lean_nat_dec_eq big v (box n) = some r :=
  of_last hn h fun hm hv => congrArg some (box_eq_box hm hn hv rfl)
theorem ofItself.lean_nat_dec_eq_right  (big : BitVec 64 → BitVec 64 → BitVec 8) (n : Nat) (v : BitVec 64) (r : BitVec 8)
    (h : NatsAt n n v v r (bit (@decide _ (Nat.decEq n n))) (big v v)) : ofItself.lean_nat_dec_eq big v = some r :=
  of_itself h fun hn hv => congrArg some (box_eq_box hn hn hv hv)
/-- Two numbers that this code has just boxed compare as they are, without the boxes. -/
theorem ofBoxed.lean_nat_dec_eq_right (m n : Nat) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) :
    ofBoxed.lean_nat_dec_eq (BitVec.ofNat 64 m) (BitVec.ofNat 64 n) = some (bit (@decide _ (Nat.decEq m n))) := by
  show some (icmp_eq _ _) = _
  rw [icmp_eq]
  refine congrArg (fun b => some (bit b)) ?_
  rw [Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
theorem lean_nat_dec_lt_right  (big : BitVec 64 → BitVec 64 → BitVec 8) (m n : Nat) (v w : BitVec 64) (r : BitVec 8)
    (h : NatsAt m n v w r (bit (@decide _ (Nat.decLt m n))) (big v w)) : lean_nat_dec_lt big v w = some r :=
  of_two h fun hm hn hv hw => congrArg some (box_lt_box hm hn hv hw)
theorem ofSmall.lean_nat_dec_lt_right  (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    ofSmall.lean_nat_dec_lt  v w = some (bit (@decide _ (Nat.decLt m n))) := congrArg some (box_lt_box hm hn hv hw)
theorem ofFirstSmall.lean_nat_dec_lt_right  (big : BitVec 64 → BitVec 64 → BitVec 8) (m n : Nat) (w : BitVec 64) (r : BitVec 8) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (bit (@decide _ (Nat.decLt m n))) (big (box m) w)) : ofFirstSmall.lean_nat_dec_lt big (box m) w = some r :=
  of_first hm h fun hn hw => congrArg some (box_lt_box hm hn rfl hw)
theorem ofLastSmall.lean_nat_dec_lt_right  (big : BitVec 64 → BitVec 64 → BitVec 8) (m n : Nat) (v : BitVec 64) (r : BitVec 8) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (bit (@decide _ (Nat.decLt m n))) (big v (box n))) : ofLastSmall.lean_nat_dec_lt big v (box n) = some r :=
  of_last hn h fun hm hv => congrArg some (box_lt_box hm hn hv rfl)
theorem ofItself.lean_nat_dec_lt_right  (big : BitVec 64 → BitVec 64 → BitVec 8) (n : Nat) (v : BitVec 64) (r : BitVec 8)
    (h : NatsAt n n v v r (bit (@decide _ (Nat.decLt n n))) (big v v)) : ofItself.lean_nat_dec_lt big v = some r :=
  of_itself h fun hn hv => congrArg some (box_lt_box hn hn hv hv)
/-- Two numbers that this code has just boxed compare as they are, without the boxes. -/
theorem ofBoxed.lean_nat_dec_lt_right (m n : Nat) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) :
    ofBoxed.lean_nat_dec_lt (BitVec.ofNat 64 m) (BitVec.ofNat 64 n) = some (bit (@decide _ (Nat.decLt m n))) := by
  show some (icmp_ult _ _) = _
  rw [icmp_ult]
  refine congrArg (fun b => some (bit b)) ?_
  rw [Bool.eq_iff_iff, BitVec.ult, decide_eq_true_eq, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
theorem lean_nat_dec_le_right  (big : BitVec 64 → BitVec 64 → BitVec 8) (m n : Nat) (v w : BitVec 64) (r : BitVec 8)
    (h : NatsAt m n v w r (bit (@decide _ (Nat.decLe m n))) (big v w)) : lean_nat_dec_le big v w = some r :=
  of_two h fun hm hn hv hw => congrArg some (box_le_box hm hn hv hw)
theorem ofSmall.lean_nat_dec_le_right  (m n : Nat) (v w : BitVec 64) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (hv : v = box m) (hw : w = box n) :
    ofSmall.lean_nat_dec_le  v w = some (bit (@decide _ (Nat.decLe m n))) := congrArg some (box_le_box hm hn hv hw)
theorem ofFirstSmall.lean_nat_dec_le_right  (big : BitVec 64 → BitVec 64 → BitVec 8) (m n : Nat) (w : BitVec 64) (r : BitVec 8) (hm : m < 2 ^ 63)
    (h : NatsAt m n (box m) w r (bit (@decide _ (Nat.decLe m n))) (big (box m) w)) : ofFirstSmall.lean_nat_dec_le big (box m) w = some r :=
  of_first hm h fun hn hw => congrArg some (box_le_box hm hn rfl hw)
theorem ofLastSmall.lean_nat_dec_le_right  (big : BitVec 64 → BitVec 64 → BitVec 8) (m n : Nat) (v : BitVec 64) (r : BitVec 8) (hn : n < 2 ^ 63)
    (h : NatsAt m n v (box n) r (bit (@decide _ (Nat.decLe m n))) (big v (box n))) : ofLastSmall.lean_nat_dec_le big v (box n) = some r :=
  of_last hn h fun hm hv => congrArg some (box_le_box hm hn hv rfl)
theorem ofItself.lean_nat_dec_le_right  (big : BitVec 64 → BitVec 64 → BitVec 8) (n : Nat) (v : BitVec 64) (r : BitVec 8)
    (h : NatsAt n n v v r (bit (@decide _ (Nat.decLe n n))) (big v v)) : ofItself.lean_nat_dec_le big v = some r :=
  of_itself h fun hn hv => congrArg some (box_le_box hn hn hv hv)
/-- Two numbers that this code has just boxed compare as they are, without the boxes. -/
theorem ofBoxed.lean_nat_dec_le_right (m n : Nat) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) :
    ofBoxed.lean_nat_dec_le (BitVec.ofNat 64 m) (BitVec.ofNat 64 n) = some (bit (@decide _ (Nat.decLe m n))) := by
  show some (icmp_ule _ _) = _
  rw [icmp_ule]
  refine congrArg (fun b => some (bit b)) ?_
  rw [Bool.eq_iff_iff, BitVec.ule, decide_eq_true_eq, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## Integers

A small integer's box has its 32 bits, `BitVec.ofInt 32 i`. What the runtime is taken to give for a small result that isn't one of these (`r`), and for
an operand that is an object (`asked`), are parameters, as for the natural numbers. -/

def IntsAt (i j : Int) (v w r : BitVec 64) (small asked : BitVec 64) : Prop :=
  (IsSmallInt i ∧ v = boxInt i) ∧ (IsSmallInt j ∧ w = boxInt j) ∧ r = small ∨ (IsObject v ∨ IsObject w) ∧ r = asked

/-- `i` as compiled code has it: its box, or the object that the runtime makes of its 64 bits. -/
def asInt (big : BitVec 64 → BitVec 64) (i : Int) : BitVec 64 := if IsSmallInt i then boxInt i else big (BitVec.ofInt 64 i)

theorem word_of (i : Int) : ireduce 32 (ushr (boxInt i) (iconst 64 0x1)) = BitVec.ofInt 32 i := by
  have hn : (i % 2 ^ 32).toNat < 2 ^ 32 := by omega
  rw [boxInt, unbox (by omega), narrow (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.mod_eq_of_lt hn]; rfl

theorem small_toInt {i : Int} (h : IsSmallInt i) : (BitVec.ofInt 32 i).toInt = i := BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

theorem of_two_ints {α : Type} {small : Option α} {i j : Int} {v w : BitVec 64} {r s asked : α}
    (h : (IsSmallInt i ∧ v = boxInt i) ∧ (IsSmallInt j ∧ w = boxInt j) ∧ r = s ∨ (IsObject v ∨ IsObject w) ∧ r = asked)
    (hs : IsSmallInt i → IsSmallInt j → v = boxInt i → w = boxInt j → small = some s) :
    (if (band (band v w) (iconst 64 0x1) != 0) = true then small else some asked) = some r := by
  rw [both_last]
  rcases h with ⟨⟨hm, rfl⟩, ⟨hn, rfl⟩, rfl⟩ | ⟨h | h, rfl⟩
  · rw [boxInt_last, boxInt_last]; exact hs hm hn rfl rfl
  · rw [object_last h]; rfl
  · rw [object_last h, Bool.and_false]; rfl

theorem of_one_int {α : Type} {small : Option α} {i : Int} {v : BitVec 64} {r s asked : α}
    (h : (IsSmallInt i ∧ v = boxInt i) ∧ r = s ∨ IsObject v ∧ r = asked) (hs : IsSmallInt i → v = boxInt i → small = some s) :
    (if (band v (iconst 64 0x1) != 0) = true then small else some asked) = some r := by
  rcases h with ⟨⟨hm, rfl⟩, rfl⟩ | ⟨h, rfl⟩
  · rw [boxInt_last]; exact hs hm rfl
  · rw [object_last h]; rfl

/-- The box of a word of 32 bits is that of the integer that it says. -/
theorem box_word (v : BitVec 32) : bor (ishl (uextend 64 v) (iconst 64 0x1)) (iconst 64 0x1) = boxInt v.toInt := by
  rw [box_small (by decide), boxInt]
  congr 1
  have := toInt_mod v
  omega

/-- A word that holds `i`, or `i`'s 64 bits given to the runtime where it isn't small. -/
theorem word_or_big {big : BitVec 64 → BitVec 64} {i : Int} {v : BitVec 32} {o : BitVec 8} {x : BitVec 64} (ho : o = bit (decide ¬ IsSmallInt i))
    (hv : IsSmallInt i → v.toInt = i) (hx : x = BitVec.ofInt 64 i) :
    (if (o != 0) = true then some (big x) else some (bor (ishl (uextend 64 v) (iconst 64 0x1)) (iconst 64 0x1))) = some (asInt big i) := by
  rw [ho, bit_ne, asInt, hx]
  by_cases h : IsSmallInt i
  · simp only [h, not_true, decide_false, Bool.false_eq_true, ↓reduceIte, box_word, hv h]
  · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]

theorem no_room (i : Int) (over : Bool) (h : over = (decide (i ≥ 2 ^ 31) || decide (i < -2 ^ 31))) : bit over = bit (decide ¬ IsSmallInt i) := by
  rw [h]; congr 1
  rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, IsSmallInt]; omega

theorem widened {i : Int} (h : IsSmallInt i) : sextend 64 (BitVec.ofInt 32 i) = BitVec.ofInt 64 i := by
  rw [sextend, BitVec.signExtend, small_toInt h]

theorem add_word {i j : Int} (h : IsSmallInt (i + j)) : (BitVec.ofInt 32 i + BitVec.ofInt 32 j).toInt = i + j := by
  rw [← BitVec.ofInt_add]; exact small_toInt h
theorem mul_word {i j : Int} (h : IsSmallInt (i * j)) : (BitVec.ofInt 32 i * BitVec.ofInt 32 j).toInt = i * j := by
  rw [← BitVec.ofInt_mul]; exact small_toInt h
theorem ofInt_sub (w : Nat) (i j : Int) : BitVec.ofInt w (i - j) = BitVec.ofInt w i - BitVec.ofInt w j := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
theorem sub_word {i j : Int} (h : IsSmallInt (i - j)) : (BitVec.ofInt 32 i - BitVec.ofInt 32 j).toInt = i - j := by
  rw [← ofInt_sub]; exact small_toInt h

theorem lean_int_add_right (big : BitVec 64 → BitVec 64) (ask : BitVec 64 → BitVec 64 → BitVec 64) (i j : Int) (v w r : BitVec 64)
    (h : IntsAt i j v w r (asInt big (Int.add i j)) (ask v w)) : lean_int_add big ask v w = some r :=
  of_two_ints h fun hi hj hv hw => by
    subst hv; subst hw
    simp only [word_of]
    refine word_or_big (i := i + j) (no_room _ _ ?_) add_word ?_
    · simp only [BitVec.saddOverflow, small_toInt hi, small_toInt hj]
    · rw [widened hi, widened hj]; exact (BitVec.ofInt_add ..).symm
theorem lean_int_sub_right (big : BitVec 64 → BitVec 64) (ask : BitVec 64 → BitVec 64 → BitVec 64) (i j : Int) (v w r : BitVec 64)
    (h : IntsAt i j v w r (asInt big (Int.sub i j)) (ask v w)) : lean_int_sub big ask v w = some r :=
  of_two_ints h fun hi hj hv hw => by
    subst hv; subst hw
    simp only [word_of]
    refine word_or_big (i := i - j) (no_room _ _ ?_) sub_word ?_
    · simp only [BitVec.ssubOverflow, small_toInt hi, small_toInt hj]
    · rw [widened hi, widened hj]; exact (ofInt_sub ..).symm
theorem lean_int_mul_right (big : BitVec 64 → BitVec 64) (ask : BitVec 64 → BitVec 64 → BitVec 64) (i j : Int) (v w r : BitVec 64)
    (h : IntsAt i j v w r (asInt big (Int.mul i j)) (ask v w)) : lean_int_mul big ask v w = some r :=
  of_two_ints h fun hi hj hv hw => by
    subst hv; subst hw
    simp only [word_of]
    refine word_or_big (i := i * j) (no_room _ _ ?_) mul_word ?_
    · simp only [BitVec.smulOverflow, small_toInt hi, small_toInt hj]
    · rw [widened hi, widened hj]; exact (BitVec.ofInt_mul ..).symm
theorem lean_int_neg_right (big ask : BitVec 64 → BitVec 64) (i : Int) (v r : BitVec 64)
    (h : (IsSmallInt i ∧ v = boxInt i) ∧ r = asInt big (Int.neg i) ∨ IsObject v ∧ r = ask v) : lean_int_neg big ask v = some r :=
  of_one_int h fun hi hv => by
    subst hv
    have h0 : IsSmallInt 0 := by decide
    have hz : iconst 32 0x0 = BitVec.ofInt 32 0 := rfl
    have e : Int.neg i = 0 - i := (Int.zero_sub i).symm
    simp only [word_of]
    rw [e, hz]
    refine word_or_big (i := 0 - i) (no_room _ _ ?_) sub_word ?_
    · simp only [BitVec.ssubOverflow, small_toInt hi, small_toInt h0]
    · rw [widened hi, widened h0]; exact (ofInt_sub ..).symm

/-! ### Comparisons -/

/-- A small integer has one box. -/
theorem boxes_eq {i j : Int} (hi : IsSmallInt i) (hj : IsSmallInt j) : (boxInt i == boxInt j) = decide (i = j) := by
  have h1 : (i % 2 ^ 32).toNat < 2 ^ 63 := by omega
  have h2 : (j % 2 ^ 32).toNat < 2 ^ 63 := by omega
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, boxInt, boxInt, box_toNat h1, box_toNat h2]
  obtain ⟨a1, a2⟩ := hi
  obtain ⟨b1, b2⟩ := hj
  omega

theorem bits_eq {i j : Int} (hi : IsSmallInt i) (hj : IsSmallInt j) : (BitVec.ofInt 32 i == BitVec.ofInt 32 j) = decide (i = j) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toInt_inj, small_toInt hi, small_toInt hj]

theorem lean_int_dec_eq_right (ask : BitVec 64 → BitVec 64 → BitVec 8) (i j : Int) (v w : BitVec 64) (r : BitVec 8)
    (h : (IsSmallInt i ∧ v = boxInt i) ∧ (IsSmallInt j ∧ w = boxInt j) ∧ r = bit (@decide _ (Int.decEq i j)) ∨
      (IsObject v ∨ IsObject w) ∧ r = ask v w) : lean_int_dec_eq ask v w = some r :=
  of_two_ints h fun hi hj hv hw => by
    subst hv; subst hw
    exact congrArg (fun b => some (bit b)) (boxes_eq hi hj)
theorem lean_int_dec_lt_right (ask : BitVec 64 → BitVec 64 → BitVec 8) (i j : Int) (v w : BitVec 64) (r : BitVec 8)
    (h : (IsSmallInt i ∧ v = boxInt i) ∧ (IsSmallInt j ∧ w = boxInt j) ∧ r = bit (@decide _ (Int.decLt i j)) ∨
      (IsObject v ∨ IsObject w) ∧ r = ask v w) : lean_int_dec_lt ask v w = some r :=
  of_two_ints h fun hi hj hv hw => by
    subst hv; subst hw
    simp only [word_of]
    refine congrArg (fun b => some (bit b)) ?_
    rw [BitVec.slt, small_toInt hi, small_toInt hj]
theorem lean_int_dec_le_right (ask : BitVec 64 → BitVec 64 → BitVec 8) (i j : Int) (v w : BitVec 64) (r : BitVec 8)
    (h : (IsSmallInt i ∧ v = boxInt i) ∧ (IsSmallInt j ∧ w = boxInt j) ∧ r = bit (@decide _ (Int.decLe i j)) ∨
      (IsObject v ∨ IsObject w) ∧ r = ask v w) : lean_int_dec_le ask v w = some r :=
  of_two_ints h fun hi hj hv hw => by
    subst hv; subst hw
    simp only [word_of]
    refine congrArg (fun b => some (bit b)) ?_
    rw [BitVec.sle, small_toInt hi, small_toInt hj]
theorem lean_int_dec_nonneg_right (ask : BitVec 64 → BitVec 8) (i : Int) (v : BitVec 64) (r : BitVec 8)
    (h : (IsSmallInt i ∧ v = boxInt i) ∧ r = bit (@decide (Int.NonNeg i) (Int.decNonneg i)) ∨ IsObject v ∧ r = ask v) :
    lean_int_dec_nonneg ask v = some r :=
  of_one_int h fun hi hv => by
    subst hv
    simp only [word_of]
    refine congrArg (fun b => some (bit b)) ?_
    rw [BitVec.sle, small_toInt hi, show (iconst 32 0x0).toInt = 0 by decide]
    clear hi h
    cases i with
    | ofNat n => rw [@decide_eq_true _ (Int.decNonneg _) (.mk n)]; exact decide_eq_true (Int.natCast_nonneg n)
    | negSucc n => rw [@decide_eq_false _ (Int.decNonneg _) (fun e => by cases e)]; exact decide_eq_false (by omega)

/-! ### From a natural number, and to one -/

/-- A number that's small and more than a small integer can be goes to the runtime, as a word; any other one is the integer as it is. -/
theorem lean_nat_to_int_right (big : BitVec 64 → BitVec 64) (n : Nat) (v r : BitVec 64)
    (h : (n < 2 ^ 63 ∧ v = box n) ∧ r = (if IsSmallInt (Int.ofNat n) then boxInt (Int.ofNat n) else big (BitVec.ofNat 64 n)) ∨ IsObject v ∧ r = v) :
    lean_nat_to_int big v = some r := by
  have hm : (iconst 64 0xffffffff).toNat = 4294967295 := rfl
  rw [lean_nat_to_int]
  rcases h with ⟨⟨hn, hv⟩, hr⟩ | ⟨ho, hr⟩ <;> rw [hr]
  · rw [hv]
    have hc : (icmp_ule (box n) (iconst 64 0xffffffff) != 0) = decide (IsSmallInt (Int.ofNat n)) := by
      rw [icmp_ule, bit_ne, Bool.eq_iff_iff, BitVec.ule_iff_toNat_le, decide_eq_true_eq, box_toNat hn]
      generalize iconst 64 0xffffffff = most at hm ⊢
      rw [hm, Int.ofNat_eq_natCast]
      constructor
      · intro e; exact ⟨by omega, by omega⟩
      · intro e; have := e.2; omega
    simp only [hc, box_last hn, unbox hn, ↓reduceIte]
    by_cases hs : IsSmallInt (Int.ofNat n)
    · simp only [hs, decide_true, ↓reduceIte]
      refine congrArg some (congrArg box ?_)
      rw [Int.ofNat_eq_natCast] at hs ⊢
      obtain ⟨_, h2⟩ := hs
      omega
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [object_last ho, Bool.false_eq_true, ↓reduceIte, ite_self]
    rfl

/-- What the bits of a small integer say without a sign, and its highest one. -/
theorem word_nat {i : Int} (h : IsSmallInt i) : (BitVec.ofInt 32 i).toNat = (if i < 0 then 2 ^ 32 - i.natAbs else i.natAbs) := by
  rw [BitVec.toNat_ofInt]
  obtain ⟨h1, h2⟩ := h
  split <;> omega
theorem word_msb {i : Int} (h : IsSmallInt i) : (BitVec.ofInt 32 i).msb = decide (i < 0) := by
  rw [BitVec.msb_eq_toInt, small_toInt h]

theorem abs_word {i : Int} (h : IsSmallInt i) : (iabs (BitVec.ofInt 32 i)).toNat = i.natAbs := by
  rw [iabs, BitVec.toNat_abs, word_msb h, word_nat h]
  obtain ⟨h1, h2⟩ := h
  by_cases hs : i < 0
  · simp only [hs, decide_true, ↓reduceIte]; omega
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- `lean_inc_ref_n`: `n` holders more where one thread counts the object, `n` less where several do (their counts are below 0), and nothing where
nobody counts it or the count can go no further (`LEAN_RC_STICKY`). -/
def countedBy (m : Mem) (v : BitVec 64) (n : BitVec 32) : Mem :=
  if 0 < (load 32 m v 0).toInt then store m (load 32 m v 0 + n) v 0
  else if 0x90000000 < (load 32 m v 0).toNat then store m (load 32 m v 0 - n) v 0
  else m
/-- `lean_inc` of an object. -/
def counted (m : Mem) (v : BitVec 64) : Mem := countedBy m v 1#32

/-- What the code asks of a count `c`: whether it's 0, whether it's below that, whether it can go further, whether it's more than 1. -/
theorem count_zero (c : BitVec 32) : (icmp_eq c (iconst 32 0x0) != 0) = decide (c = 0#32) := by
  rw [icmp_eq, bit_ne]
  by_cases h : c = 0#32
  · rw [decide_eq_true h]; exact beq_iff_eq.mpr h
  · rw [decide_eq_false h]; exact beq_eq_false_iff_ne.mpr h
theorem count_shared (c : BitVec 32) : (icmp_slt c (iconst 32 0x0) != 0) = decide (c.toInt < 0) := by rw [icmp_slt, bit_ne, BitVec.slt]; rfl
theorem count_goes_on (c : BitVec 32) : (icmp_ugt c (iconst 32 0x90000000) != 0) = decide (0x90000000 < c.toNat) := by
  rw [icmp_ugt, bit_ne, BitVec.ult]; rfl
theorem count_last (c : BitVec 32) : (icmp_sle c (iconst 32 0x1) != 0) = decide (c.toInt ≤ 1) := by rw [icmp_sle, bit_ne, BitVec.sle]; rfl
theorem count_none {c : BitVec 32} (h : c = 0#32) : c.toInt = 0 := by rw [h]; rfl
theorem count_some {c : BitVec 32} (h : c ≠ 0#32) : c.toInt ≠ 0 := fun e => h (BitVec.eq_of_toInt_eq (e.trans rfl))

/-- **`lean_inc_ref_n` as the code has it,** in which a persistent object's count, 0, is asked for first (spec 015 FR62), and then what's behind it, `k`. -/
theorem counts_right (m : Mem) (v : BitVec 64) (n : BitVec 32) (k : Mem → α) :
    (if icmp_eq (load 32 m v 0) (iconst 32 0x0) != 0 then k m
    else if icmp_slt (load 32 m v 0) (iconst 32 0x0) != 0 then
      if icmp_ugt (load 32 m v 0) (iconst 32 0x90000000) != 0 then k (atomic_rmw_sub m v n) else k m
    else k (store m (iadd (load 32 m v 0) n) v 0)) = k (countedBy m v n) := by
  simp only [count_zero, count_shared, count_goes_on, decide_eq_true_eq, countedBy]
  generalize hc : load 32 m v 0 = c
  by_cases c0 : c = 0#32
  · rw [if_pos c0, if_neg (show ¬ 0 < c.toInt by rw [count_none c0]; decide), if_neg (show ¬ 0x90000000 < c.toNat by rw [c0]; decide)]
  · rw [if_neg c0]
    have := count_some c0
    by_cases c1 : c.toInt < 0
    · rw [if_pos c1, if_neg (show ¬ 0 < c.toInt by omega)]
      by_cases c2 : 0x90000000 < c.toNat
      · rw [if_pos c2, if_pos c2, atomic_rmw_sub, hc]
      · rw [if_neg c2, if_neg c2]
    · rw [if_neg c1, if_pos (show 0 < c.toInt by omega), iadd]

/-- Of an object it's what `lean.h` writes there: the runtime is asked whether the number is below 0. If so it's negated, and is the answer where that
is small; if not it's counted once more. What's an object goes to the function that makes a natural number of it, which takes it. -/
theorem abs_of_an_object (toNat neg : Mem → BitVec 64 → Mem × BitVec 64) (lt : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 8) (m : Mem) (v : BitVec 64)
    (hv : IsObject v) : lean_nat_abs toNat lt neg m v = some (
      let asked := lt m v (box 0)
      if asked.2 != 0 then
        let n := neg asked.1 v
        if band n.2 (iconst 64 0x1) != 0 then n else toNat n.1 n.2
      else toNat (counted asked.1 v) v) := by
  have h1 : iconst 64 0x1 = box 0 := rfl
  rw [lean_nat_abs]
  simp only [object_last hv, Bool.false_eq_true, ↓reduceIte]
  rw [← h1]
  by_cases hb : ((lt m v (iconst 64 0x1)).2 != 0) = true
  · rw [if_pos hb, if_pos hb]
    by_cases c : (band (neg (lt m v (iconst 64 0x1)).1 v).2 (iconst 64 0x1) != 0) = true
    · rw [if_pos c, if_pos c]; rfl
    · rw [if_neg c, if_neg c]; rfl
  · rw [if_neg hb, if_neg hb]
    exact counts_right (lt m v (iconst 64 0x1)).1 v 1#32 fun m => some (toNat m v)

/-- The number without its sign. -/
theorem lean_nat_abs_right (toNat neg : Mem → BitVec 64 → Mem × BitVec 64) (lt : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 8) (m : Mem) (i : Int)
    (hi : IsSmallInt i) : lean_nat_abs toNat lt neg m (boxInt i) = some (m, box (Int.natAbs i)) := by
  rw [lean_nat_abs]
  simp only [boxInt_last, ↓reduceIte, word_of, box_small (show 32 ≤ 32 by decide), abs_word hi]
  rfl

/-- Of an object it's what Lean's own code asks the runtime: whether the number is below 0, for which it's 0; and if it isn't, for the natural number of it,
which takes one holder more. -/
theorem to_nat_of_an_object (toNat : Mem → BitVec 64 → Mem × BitVec 64) (lt : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 8) (m : Mem) (v : BitVec 64)
    (hv : IsObject v) : l_Int_toNat toNat lt m v = some (
      let asked := lt m v (box 0)
      if asked.2 != 0 then (asked.1, box 0) else toNat (counted asked.1 v) v) := by
  have h1 : iconst 64 0x1 = box 0 := rfl
  rw [l_Int_toNat]
  simp only [object_last hv, Bool.false_eq_true, ↓reduceIte]
  rw [← h1]
  by_cases hb : ((lt m v (iconst 64 0x1)).2 != 0) = true
  · rw [if_pos hb, if_pos hb]; rfl
  · rw [if_neg hb, if_neg hb]
    exact counts_right (lt m v (iconst 64 0x1)).1 v 1#32 fun m => some (toNat m v)

/-- The number itself, whose box is the natural number's, or 0 where it's below that. -/
theorem l_Int_toNat_right (toNat : Mem → BitVec 64 → Mem × BitVec 64) (lt : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 8) (m : Mem) (i : Int)
    (hi : IsSmallInt i) : l_Int_toNat toNat lt m (boxInt i) = some (m, box (Int.toNat i)) := by
  have below : (icmp_slt (BitVec.ofInt 32 i) (iconst 32 0x0) != 0) = decide (i < 0) := by
    rw [icmp_slt, bit_ne, BitVec.slt, small_toInt hi]; rfl
  rw [l_Int_toNat]
  simp only [boxInt_last, ↓reduceIte, word_of, select, below, decide_eq_true_eq]
  obtain ⟨_, h2⟩ := hi
  by_cases hs : i < 0
  · simp only [hs, ↓reduceIte, Int.toNat_of_nonpos (Int.le_of_lt hs)]; rfl
  · simp only [hs, ↓reduceIte, boxInt, Int.emod_eq_of_lt (show 0 ≤ i by omega) (show i < 2 ^ 32 by omega)]; rfl

/-! ### Quotients and remainders

`sign`, the highest bit spread over the word, is -1 where the number is below 0 and 0 where it isn't. So `bxor v sign` is `-1 - v` or `v`. -/

/-- All ones, or nothing. -/
def spread (below : Bool) : BitVec 32 := if below then BitVec.allOnes 32 else 0#32

theorem sign_word {i : Int} (h : IsSmallInt i) : sshr (BitVec.ofInt 32 i) (iconst 32 0x1f) = spread (decide (i < 0)) := by
  have ht := small_toInt h
  apply BitVec.eq_of_toInt_eq
  rw [sshr, BitVec.toInt_sshiftRight, ht, show (iconst 32 0x1f).toNat % 32 = 31 by decide, Int.shiftRight_eq_div_pow, spread]
  obtain ⟨h1, h2⟩ := h
  by_cases hs : i < 0
  · simp only [hs, decide_true, ↓reduceIte]
    rw [show (BitVec.allOnes 32).toInt = -1 by decide]; omega
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show (0#32 : BitVec 32).toInt = 0 by decide]; omega

/-- The word turned round where `below`, as a number without a sign. -/
theorem turned (v : BitVec 32) (below : Bool) : (bxor v (spread below)).toNat = if below then 2 ^ 32 - 1 - v.toNat else v.toNat := by
  cases below
  · simp only [spread, bxor, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
  · simp only [spread, bxor, ↓reduceIte, BitVec.xor_allOnes, BitVec.toNat_not]

theorem masked (v : BitVec 32) (below : Bool) : (band v (spread below)).toNat = if below then v.toNat else 0 := by
  cases below
  · simp only [spread, band, Bool.false_eq_true, ↓reduceIte, BitVec.and_zero]; rfl
  · simp only [spread, band, ↓reduceIte, BitVec.and_allOnes]

theorem not_zero {j : Int} (hj : IsSmallInt j) : (BitVec.ofInt 32 j != 0) = decide (j ≠ 0) := by
  have := bits_eq hj (show IsSmallInt 0 by decide)
  rw [show BitVec.ofInt 32 0 = 0 by rfl] at this
  rw [bne, this, decide_not]

/-- The way that all four take: by 0 there's an answer at once, else one division by the divisor without its sign. -/
theorem by_int {α : Type} {j : Int} (hj : IsSmallInt j) {at_once r : α} {divided : Option α} (h0 : j = 0 → at_once = r)
    (h1 : j ≠ 0 → divided = some r) : (if (BitVec.ofInt 32 j != 0) = true then divided else some at_once) = some r := by
  rw [not_zero hj]
  by_cases h : j = 0
  · simp only [h, ne_eq, not_true, decide_false, Bool.false_eq_true, ↓reduceIte, h0 h]
  · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, h1 h]

theorem divides {n : BitVec 32} {j : Int} (hj : IsSmallInt j) (h : j ≠ 0) :
    udiv n (iabs (BitVec.ofInt 32 j)) = some (BitVec.ofNat 32 (n.toNat / j.natAbs)) ∧
      urem n (iabs (BitVec.ofInt 32 j)) = some (BitVec.ofNat 32 (n.toNat % j.natAbs)) := by
  have hz : iabs (BitVec.ofInt 32 j) ≠ 0#32 := fun e => h (by
    have := congrArg BitVec.toNat e
    rw [abs_word hj] at this
    exact Int.natAbs_eq_zero.mp this)
  have hl := n.isLt
  constructor
  · rw [udiv, if_neg hz]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    show (n / iabs (BitVec.ofInt 32 j)).toNat = _
    rw [BitVec.toNat_udiv, abs_word hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hl)]
  · rw [urem, if_neg hz]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    show (n % iabs (BitVec.ofInt 32 j)).toNat = _
    rw [BitVec.toNat_umod, abs_word hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hl)]

/-- What's divided for the remainder that isn't below 0: `i`, or `-1 - i` where that's below 0. -/
def turnedNat (i : Int) : Nat := if i < 0 then i.natAbs - 1 else i.natAbs
theorem turned_word {i : Int} (h : IsSmallInt i) : (bxor (BitVec.ofInt 32 i) (spread (decide (i < 0)))).toNat = turnedNat i := by
  rw [turned, word_nat h, turnedNat]
  obtain ⟨h1, h2⟩ := h
  by_cases hs : i < 0
  · simp only [hs, decide_true, ↓reduceIte]; omega
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Lean's remainder and quotient by the turned number's. -/
theorem emod_turned (i j : Int) : i % j = (if i < 0 then (j.natAbs : Int) - 1 - (turnedNat i % j.natAbs : Nat) else (turnedNat i % j.natAbs : Nat)) := by
  cases i with
  | ofNat m => simp only [turnedNat, Int.ofNat_eq_natCast, show ¬ (m : Int) < 0 by omega, ↓reduceIte, Int.natAbs_natCast]; rfl
  | negSucc m =>
    have hs : Int.negSucc m < 0 := Int.negSucc_lt_zero m
    simp only [turnedNat, hs, ↓reduceIte, Int.natAbs_negSucc, Nat.succ_sub_one]
    show Int.subNatNat _ _ = _
    rw [Int.subNatNat_eq_coe]; omega
theorem ediv_turned (i j : Int) (h : j ≠ 0) :
    i / j = (if j < 0 then -(if i < 0 then (-1 : Int) - (turnedNat i / j.natAbs : Nat) else ((turnedNat i / j.natAbs : Nat) : Int))
      else (if i < 0 then (-1 : Int) - (turnedNat i / j.natAbs : Nat) else ((turnedNat i / j.natAbs : Nat) : Int))) := by
  cases i with
  | ofNat m =>
    simp only [turnedNat, Int.ofNat_eq_natCast, show ¬ (m : Int) < 0 by omega, ↓reduceIte, Int.natAbs_natCast]
    cases j with
    | ofNat n => simp only [Int.ofNat_eq_natCast, show ¬ (n : Int) < 0 by omega, ↓reduceIte, Int.natAbs_natCast]; rfl
    | negSucc n => simp only [Int.negSucc_lt_zero, ↓reduceIte, Int.natAbs_negSucc]; rfl
  | negSucc m =>
    simp only [turnedNat, Int.negSucc_lt_zero, ↓reduceIte, Int.natAbs_negSucc, Nat.succ_sub_one]
    cases j with
    | ofNat n =>
      cases n with
      | zero => exact absurd rfl h
      | succ n =>
        simp only [Int.ofNat_eq_natCast, show ¬ ((n + 1 : Nat) : Int) < 0 by omega, ↓reduceIte, Int.natAbs_natCast]
        show Int.negSucc (m / (n + 1)) = _
        rw [Int.negSucc_eq]; omega
    | negSucc n =>
      simp only [Int.negSucc_lt_zero, ↓reduceIte, Int.natAbs_negSucc]
      show Int.ofNat (m / n.succ + 1) = _
      rw [Int.ofNat_eq_natCast]; omega

theorem box_int {n : Nat} {i : Int} (hi : (n : Int) = i) (hn : n < 2 ^ 31) : box n = boxInt i := by
  subst hi; rw [boxInt]; congr 1; omega

theorem lean_int_emod_right (ask : BitVec 64 → BitVec 64 → BitVec 64) (i j : Int) (v w r : BitVec 64)
    (h : IntsAt i j v w r (boxInt (Int.emod i j)) (ask v w)) : lean_int_emod ask v w = some r :=
  of_two_ints h fun hi hj hv hw => by
    subst hv; subst hw
    simp only [word_of, sign_word hi]
    refine by_int hj (fun h0 => by rw [h0, show Int.emod i 0 = i from Int.emod_zero i]) fun h0 => ?_
    rw [(divides hj h0).2]
    refine congrArg some ?_
    rw [box_small (by decide)]
    have hd := abs_word hj
    have hp : 0 < j.natAbs := Int.natAbs_pos.mpr h0
    have hm := Nat.mod_lt (turnedNat i) hp
    have hb : j.natAbs ≤ 2 ^ 31 := by obtain ⟨h1, h2⟩ := hj; omega
    have e := emod_turned i j
    rw [turned_word hi]
    refine box_int ?_ ?_
    all_goals
      rw [iadd, BitVec.toNat_add, turned, masked, hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show turnedNat i % j.natAbs < 2 ^ 32 by omega)]
      by_cases hs : i < 0
    · simp only [hs, decide_true, ↓reduceIte] at e ⊢
      show _ = i % j
      rw [e]; omega
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte] at e ⊢
      show _ = i % j
      rw [e]; omega
    · simp only [hs, decide_true, ↓reduceIte]; omega
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- The remainder that has the dividend's sign. -/
theorem tmod_abs (i j : Int) : Int.tmod i j = (if i < 0 then -((i.natAbs % j.natAbs : Nat) : Int) else ((i.natAbs % j.natAbs : Nat) : Int)) := by
  cases i with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, show ¬ (m : Int) < 0 by omega, ↓reduceIte, Int.natAbs_natCast]
    cases j <;> rfl
  | negSucc m =>
    simp only [Int.negSucc_lt_zero, ↓reduceIte]
    cases j <;> rfl
theorem tdiv_abs (i j : Int) : Int.tdiv i j =
    (if decide (i < 0) != decide (j < 0) then -((i.natAbs / j.natAbs : Nat) : Int) else ((i.natAbs / j.natAbs : Nat) : Int)) := by
  cases i with
  | ofNat m =>
    cases j with
    | ofNat n => simp only [Int.ofNat_eq_natCast, show ¬ (m : Int) < 0 by omega, show ¬ (n : Int) < 0 by omega, Int.natAbs_natCast]; rfl
    | negSucc n => simp only [Int.ofNat_eq_natCast, show ¬ (m : Int) < 0 by omega, Int.negSucc_lt_zero, Int.natAbs_natCast, Int.natAbs_negSucc]; rfl
  | negSucc m =>
    cases j with
    | ofNat n => simp only [Int.ofNat_eq_natCast, show ¬ (n : Int) < 0 by omega, Int.negSucc_lt_zero, Int.natAbs_natCast, Int.natAbs_negSucc]; rfl
    | negSucc n => simp only [Int.negSucc_lt_zero, Int.natAbs_negSucc]; rfl

theorem lean_int_mod_right (ask : BitVec 64 → BitVec 64 → BitVec 64) (i j : Int) (v w r : BitVec 64)
    (h : IntsAt i j v w r (boxInt (Int.tmod i j)) (ask v w)) : lean_int_mod ask v w = some r :=
  of_two_ints h fun hi hj hv hw => by
    subst hv; subst hw
    simp only [word_of, sign_word hi]
    refine by_int hj (fun h0 => by rw [h0, Int.tmod_zero]) fun h0 => ?_
    rw [(divides hj h0).2, abs_word hi]
    refine congrArg some ?_
    have hm : i.natAbs % j.natAbs ≤ i.natAbs := Nat.mod_le _ _
    have hs : IsSmallInt (Int.tmod i j) := by
      rw [tmod_abs]; obtain ⟨h1, h2⟩ := hi; constructor <;> split <;> omega
    rw [show boxInt (Int.tmod i j) = boxInt (BitVec.ofInt 32 (Int.tmod i j)).toInt by rw [small_toInt hs], ← box_word]
    refine congrArg (fun v => bor (ishl (uextend 64 v) (iconst 64 0x1)) (iconst 64 0x1)) (BitVec.eq_of_toNat_eq ?_)
    have hb : i.natAbs ≤ 2 ^ 31 := by obtain ⟨h1, h2⟩ := hi; omega
    rw [isub, BitVec.toNat_sub, turned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i.natAbs % j.natAbs < 2 ^ 32 by omega), word_nat hs]
    have e := tmod_abs i j
    by_cases hn : i < 0
    · simp only [hn, decide_true, ↓reduceIte, spread] at e ⊢
      rw [show (BitVec.allOnes 32).toNat = 2 ^ 32 - 1 by decide, e]
      split <;> omega
    · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, spread] at e ⊢
      rw [show (0#32 : BitVec 32).toNat = 0 by decide, e]
      split <;> omega

/-- The quotient of 64 bits, its sign put on, is boxed or given to the runtime. -/
theorem signed_quotient {big : BitVec 64 → BitVec 64} {q : BitVec 64} {n k : Int} {below : BitVec 8} {b : Bool} (hq : q = BitVec.ofInt 64 n)
    (hb : below = bit b) (hk : k = if b then -n else n) (hs : -2 ^ 63 ≤ k ∧ k < 2 ^ 63) :
    (if (icmp_eq (sextend 64 (ireduce 32 (select below (ineg q) q))) (select below (ineg q) q) != 0) = true then
      some (bor (ishl (uextend 64 (ireduce 32 (select below (ineg q) q))) (iconst 64 0x1)) (iconst 64 0x1))
    else some (big (select below (ineg q) q))) = some (asInt big k) := by
  have e : select below (ineg q) q = BitVec.ofInt 64 k := by
    rw [hb, select_bit, hq, hk]
    cases b
    · rfl
    · exact (BitVec.ofInt_neg ..).symm
  rw [e]
  exact to_int _ k (BitVec.toInt_ofInt_eq_self (by decide) hs.1 hs.2) fun _ => rfl

theorem lean_int_div_right (big : BitVec 64 → BitVec 64) (ask : BitVec 64 → BitVec 64 → BitVec 64) (i j : Int) (v w r : BitVec 64)
    (h : IntsAt i j v w r (asInt big (Int.tdiv i j)) (ask v w)) : lean_int_div big ask v w = some r :=
  of_two_ints h fun hi hj hv hw => by
    subst hv; subst hw
    simp only [word_of]
    refine by_int hj (fun h0 => by rw [h0, Int.tdiv_zero]; rfl) fun h0 => ?_
    rw [(divides hj h0).1, abs_word hi]
    have hd : i.natAbs / j.natAbs ≤ i.natAbs := Nat.div_le_self _ _
    have hb : i.natAbs ≤ 2 ^ 31 := by obtain ⟨h1, h2⟩ := hi; omega
    have e := tdiv_abs i j
    refine signed_quotient (n := (i.natAbs / j.natAbs : Nat)) (b := decide (i < 0) != decide (j < 0)) ?_ ?_ e ?_
    · generalize i.natAbs / j.natAbs = q at hd ⊢
      apply BitVec.eq_of_toNat_eq
      rw [uextend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
    · rw [icmp_slt, BitVec.slt, show (iconst 32 0x0).toInt = 0 by decide, ← BitVec.msb_eq_toInt, bxor, BitVec.msb_xor, word_msb hi, word_msb hj]
    · generalize i.natAbs / j.natAbs = q at hd e
      rw [e]; split <;> omega

theorem lean_int_ediv_right (big : BitVec 64 → BitVec 64) (ask : BitVec 64 → BitVec 64 → BitVec 64) (i j : Int) (v w r : BitVec 64)
    (h : IntsAt i j v w r (asInt big (Int.ediv i j)) (ask v w)) : lean_int_ediv big ask v w = some r :=
  of_two_ints h fun hi hj hv hw => by
    subst hv; subst hw
    simp only [word_of, sign_word hi]
    refine by_int hj (fun h0 => by rw [h0, show Int.ediv i 0 = 0 from Int.ediv_zero i]; rfl) fun h0 => ?_
    rw [(divides hj h0).1, turned_word hi]
    have hd : turnedNat i / j.natAbs ≤ turnedNat i := Nat.div_le_self _ _
    have hb : turnedNat i < 2 ^ 31 := by rw [turnedNat]; obtain ⟨h1, h2⟩ := hi; split <;> omega
    have e := ediv_turned i j h0
    refine signed_quotient (n := if i < 0 then (-1 : Int) - (turnedNat i / j.natAbs : Nat) else ((turnedNat i / j.natAbs : Nat) : Int)) (b := decide (j < 0))
      ?_ ?_ ?_ ?_
    · rw [sextend, BitVec.signExtend]
      congr 1
      rw [BitVec.toInt_eq_toNat_cond, turned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show turnedNat i / j.natAbs < 2 ^ 32 by omega)]
      by_cases hs : i < 0
      · simp only [hs, decide_true, ↓reduceIte]; split <;> omega
      · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]; split <;> omega
    · rw [icmp_slt, BitVec.slt, small_toInt hj, show (iconst 32 0x0).toInt = 0 by decide]
    · by_cases hs : j < 0
      · simp only [hs, decide_true, ↓reduceIte] at e ⊢; exact e
      · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte] at e ⊢; exact e
    · show -2 ^ 63 ≤ i / j ∧ i / j < 2 ^ 63
      generalize turnedNat i / j.natAbs = q at hd e
      rw [e]; split <;> split <;> omega

/-- What the runtime is taken to give for the remainder of a number that is an object, by a small one: that remainder, which is small. -/
def Divides (mod : BitVec 64 → BitVec 64 → BitVec 64) (n d : Nat) (v : BitVec 64) : Prop := IsObject v → mod v (box d) = box (n % d)

theorem leaves.lean_nat_mod_right (mod : BitVec 64 → BitVec 64 → BitVec 64) (n d c : Nat) (hd : d < 2 ^ 63) (v : BitVec 64)
    (h : Leaves d c rest inverse twos times) (hv : n < 2 ^ 63 ∧ v = box n ∨ IsObject v) (hm : Divides mod n d v) :
    leaves.lean_nat_mod mod v (box d) rest inverse twos times = some (bit (@decide _ (Nat.decEq (Nat.mod n d) c))) := by
  have hc := h.less
  have hd0 : 0 < d := by omega
  rw [leaves.lean_nat_mod]
  rcases hv with ⟨hn, rfl⟩ | ho
  · simp only [box_last hn, unbox hn, ↓reduceIte]
    refine congrArg some ((leaves h _).trans ?_)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    rfl
  · simp only [object_last ho, hm ho]
    refine congrArg some ?_
    have hr : rest = BitVec.ofNat 64 c := by rw [← h.rest, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hb : bor (ishl rest (iconst 64 0x1)) (iconst 64 0x1) = box c := by
      rw [hr]
      exact (box_of _).trans (congrArg box (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
    rw [hb, icmp_eq]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [toNat_box (by have := Nat.mod_lt n hd0; omega), toNat_box (by omega)] at this
      show n % d = c
      omega
    · intro e
      rw [show n % d = c from e]
theorem ofSmall.leaves.lean_nat_mod_right (n d c : Nat) (hn : n < 2 ^ 63) (h : Leaves d c rest inverse twos times) :
    ofSmall.leaves.lean_nat_mod (box n) rest inverse twos times = some (bit (@decide _ (Nat.decEq (Nat.mod n d) c))) := by
  rw [ofSmall.leaves.lean_nat_mod]
  simp only [unbox hn]
  refine congrArg some ((leaves h _).trans ?_)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  rfl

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

/-! ### Floating-point numbers

Lean says what a `Float` is by a model of its own (`Float.Model`): the bits, of which one pattern is no number. What follows is what the model
computes, by the bits alone as the instructions have it, for a number of any format. -/

section
open Float.Model Float.Model.UnpackedFloat
namespace Bits
/-- Two bits of exponent or more, as both formats have. (Lean's `Format` asks for them itself since v4.34.0.) -/
class Wide (s : Format) : Prop where
  he : 2 ≤ s.exponentBits
instance : Wide F64 := ⟨by decide⟩
instance : Wide F32 := ⟨by decide⟩

variable {s : Format} [Wide s]
set_option linter.unusedSectionVars false

theorem bits_lt (b : BitVec s.numBits) : b.toNat < 2 * top s := by
  have := b.isLt
  have e : 2 ^ s.numBits = 2 * top s := by
    show 2 ^ (1 + s.exponentBits + s.mantissaBitsWithoutImplicit) = _
    rw [top, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc, Nat.mul_comm (2 ^ s.exponentBits)]
  omega

theorem mant (b : BitVec s.numBits) : (unpackMantissa b).toNat = b.toNat % 2 ^ s.mantissaBitsWithoutImplicit := by
  simp [unpackMantissa, Nat.sub_add_cancel s.hm]
theorem expo (b : BitVec s.numBits) : (unpackExponent b).toNat = b.toNat / 2 ^ s.mantissaBitsWithoutImplicit % 2 ^ s.exponentBits := by
  have h : s.mantissaBitsWithoutImplicit + s.exponentBits - 1 - s.mantissaBitsWithoutImplicit + 1 = s.exponentBits := by have := s.he; omega
  simp [unpackExponent, Nat.shiftRight_eq_div_pow, h]
theorem mag_eq (b : BitVec s.numBits) :
    mag s b = 2 ^ s.mantissaBitsWithoutImplicit * (unpackExponent b).toNat + (unpackMantissa b).toNat := by
  rw [mag, top, Nat.mod_mul, mant, expo, Nat.add_comm]
theorem sign (b : BitVec s.numBits) : Sign.ofBitVec (unpackSign b) = if isNeg s b then .negative else .positive := by
  have h := bits_lt b
  have hp : 0 < top s := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have e : (unpackSign b).toNat = b.toNat / top s % 2 := by
    simp [unpackSign, Nat.shiftRight_eq_div_pow, top, Nat.pow_add]
  have hd : b.toNat / top s = if top s ≤ b.toNat then 1 else 0 := by
    split
    · next h1 => rw [Nat.div_eq_iff hp]; omega
    · next h1 => exact Nat.div_eq_of_lt (by omega)
  rw [hd] at e
  rw [Sign.ofBitVec, isNeg]
  by_cases h1 : top s ≤ b.toNat
  · rw [if_pos h1] at e
    have : unpackSign b ≠ 0#1 := by intro h2; rw [h2] at e; simp at e
    simp [h1, this]
  · rw [if_neg h1] at e
    have : unpackSign b = 0#1 := BitVec.eq_of_toNat_eq (by simpa using e)
    simp [h1, this]

theorem hall : (-1#s.exponentBits).toNat = 2 ^ s.exponentBits - 1 := by rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
theorem two_le : 4 ≤ 2 ^ s.exponentBits := Nat.pow_le_pow_right (n := 2) (by decide) Wide.he

/-- The sign, as Lean's model has it. -/
def sgn (b : BitVec s.numBits) : Sign := if isNeg s b then .negative else .positive

theorem mag_div (b : BitVec s.numBits) : mag s b / 2 ^ s.mantissaBitsWithoutImplicit = (unpackExponent b).toNat := by
  rw [mag_eq, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (unpackMantissa b).isLt, Nat.add_zero]
theorem mag_mod (b : BitVec s.numBits) : mag s b % 2 ^ s.mantissaBitsWithoutImplicit = (unpackMantissa b).toNat := by
  rw [mag_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (unpackMantissa b).isLt]

theorem le_mag {b : BitVec s.numBits} {x : Nat} : 2 ^ s.mantissaBitsWithoutImplicit * x ≤ mag s b ↔ x ≤ (unpackExponent b).toNat := by
  rw [← mag_div, Nat.le_div_iff_mul_le (Nat.two_pow_pos _), Nat.mul_comm]

theorem mag_lt_one {b : BitVec s.numBits} : mag s b < 2 ^ s.mantissaBitsWithoutImplicit ↔ (unpackExponent b).toNat = 0 := by
  have := le_mag (b := b) (x := 1)
  rw [Nat.mul_one] at this
  omega

theorem man_pos {b : BitVec s.numBits} (h : mag s b ≠ 0) : 0 < manOf b := by
  rw [manOf]
  split
  · next h1 => rw [Nat.mod_eq_of_lt h1]; omega
  · have := Nat.two_pow_pos s.mantissaBitsWithoutImplicit; omega

/-- What Lean's model says of a number, by its bits. -/
theorem unpack_eq (b : BitVec s.numBits) : UnpackedFloat.unpack s b =
    if isNone s b then .notANumber
    else if mag s b = inf s then .infinity (sgn b)
    else if h : mag s b = 0 then .zero (sgn b)
    else .finite (sgn b) (manOf b) ((expOf b : Int) - (s.exponentBias + s.mantissaBitsWithoutImplicit)) (man_pos h) := by
  have he := (unpackExponent b).isLt
  have hm := (unpackMantissa b).isLt
  have h2 := two_le (s := s)
  have hM : 0 < 2 ^ s.mantissaBitsWithoutImplicit := Nat.two_pow_pos _
  have hg := mag_eq b
  have hs : Sign.ofBitVec (unpackSign b) = sgn b := sign b
  unfold UnpackedFloat.unpack
  simp only [hs]
  by_cases hx : unpackExponent b = -1#_
  · have hx' : (unpackExponent b).toNat = 2 ^ s.exponentBits - 1 := by rw [hx, hall]
    rw [if_pos hx]
    by_cases h0 : unpackMantissa b = 0#_
    · have h0' : (unpackMantissa b).toNat = 0 := by rw [h0]; rfl
      have : mag s b = inf s := by rw [hg, hx', h0', inf, Nat.add_zero]
      rw [if_pos h0, if_neg (by rw [isNone, this]; simp), if_pos this]
    · have h0' : (unpackMantissa b).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      have : isNone s b = true := decide_eq_true (by rw [hg, hx', inf]; omega)
      rw [if_neg h0, if_pos this]
  · have hx' : (unpackExponent b).toNat ≠ 2 ^ s.exponentBits - 1 := fun h => hx (BitVec.eq_of_toNat_eq (h.trans hall.symm))
    have hlt : mag s b < inf s := by
      have := (not_congr (le_mag (b := b) (x := 2 ^ s.exponentBits - 1))).mpr (by omega)
      exact Nat.lt_of_not_le this
    have hn : isNone s b = false := decide_eq_false (by omega)
    simp only [hx, hn, Nat.ne_of_lt hlt, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : unpackExponent b = 0#_
    · have hz' : (unpackExponent b).toNat = 0 := by rw [hz]; rfl
      rw [if_pos hz]
      by_cases h0 : unpackMantissa b = 0#_
      · have h0' : (unpackMantissa b).toNat = 0 := by rw [h0]; rfl
        have : mag s b = 0 := by rw [hg, hz', h0']; rfl
        rw [dif_pos h0, dif_pos this]
      · have h0' : (unpackMantissa b).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
        have hn : mag s b ≠ 0 := by rw [hg]; omega
        rw [dif_neg h0, dif_neg hn]
        have e1 : (unpackMantissa b).toNat = manOf b := by rw [manOf, mag_mod, if_pos (mag_lt_one.mpr hz')]; rfl
        have e2 : expOf b = 1 := by rw [expOf, mag_div, hz']; rfl
        congr 1
        rw [e2, hz']; simp; omega
    · have hz' : (unpackExponent b).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
      have hge : ¬ mag s b < 2 ^ s.mantissaBitsWithoutImplicit := fun h => hz' (mag_lt_one.mp h)
      rw [if_neg hz, dif_neg (by omega)]
      have e1 : (1#1 ++ unpackMantissa b).toNat = manOf b := by
        rw [manOf, mag_mod, if_neg hge, BitVec.toNat_append]
        show 1 <<< _ ||| _ = _
        rw [← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.one_shiftLeft, Nat.add_comm]
      have e2 : expOf b = (unpackExponent b).toNat := by rw [expOf, mag_div]; omega
      congr 1
      rw [e2]

/-- Of two numbers that aren't 0 the greater exponent, and else the greater mantissa, is that of the greater magnitude. -/
theorem order (a b : BitVec s.numBits) (x : Int) :
    (compare ((expOf a : Int) - x) ((expOf b : Int) - x)).then (compare (manOf a) (manOf b)) = compare (mag s a) (mag s b) := by
  have hM : 0 < 2 ^ s.mantissaBitsWithoutImplicit := Nat.two_pow_pos _
  have da := Nat.div_add_mod (mag s a) (2 ^ s.mantissaBitsWithoutImplicit)
  have db := Nat.div_add_mod (mag s b) (2 ^ s.mantissaBitsWithoutImplicit)
  have ma := Nat.mod_lt (mag s a) hM
  have mb := Nat.mod_lt (mag s b) hM
  have la := Nat.div_eq_zero_iff_lt (x := mag s a) hM
  have lb := Nat.div_eq_zero_iff_lt (x := mag s b) hM
  -- a step of the exponent is more than any mantissa
  have step : ∀ p q : Nat, p < q → 2 ^ s.mantissaBitsWithoutImplicit * p + 2 ^ s.mantissaBitsWithoutImplicit ≤ 2 ^ s.mantissaBitsWithoutImplicit * q := by
    intro p q h; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  simp only [expOf, manOf]
  generalize mag s a / 2 ^ s.mantissaBitsWithoutImplicit = ea at *
  generalize mag s b / 2 ^ s.mantissaBitsWithoutImplicit = eb at *
  generalize mag s a % 2 ^ s.mantissaBitsWithoutImplicit = xa at *
  generalize mag s b % 2 ^ s.mantissaBitsWithoutImplicit = xb at *
  have sab := step ea eb
  have sba := step eb ea
  generalize hka : 2 ^ s.mantissaBitsWithoutImplicit * ea = ka at *
  generalize hkb : 2 ^ s.mantissaBitsWithoutImplicit * eb = kb at *
  have eab : ea = eb → ka = kb := fun h => by rw [← hka, ← hkb, h]
  have za : ea = 0 → ka = 0 := fun h => by rw [← hka, h, Nat.mul_zero]
  have zb : eb = 0 → kb = 0 := fun h => by rw [← hkb, h, Nat.mul_zero]
  have oa : ea = 1 → ka = 2 ^ s.mantissaBitsWithoutImplicit := fun h => by rw [← hka, h, Nat.mul_one]
  have ob : eb = 1 → kb = 2 ^ s.mantissaBitsWithoutImplicit := fun h => by rw [← hkb, h, Nat.mul_one]
  rcases Nat.lt_trichotomy (mag s a) (mag s b) with h | h | h
  · rw [Nat.compare_eq_lt.mpr h]
    by_cases he : max ea 1 = max eb 1
    · rw [he, Int.compare_eq_eq.mpr rfl, Ordering.eq_then, Nat.compare_eq_lt]
      split <;> split <;> omega
    · rw [Int.compare_eq_lt.mpr (by omega)]; rfl
  · rw [Nat.compare_eq_eq.mpr h]
    have he : ea = eb := by omega
    rw [he, Int.compare_eq_eq.mpr rfl, Ordering.eq_then, Nat.compare_eq_eq]
    split <;> split <;> omega
  · rw [Nat.compare_eq_gt.mpr h]
    by_cases he : max ea 1 = max eb 1
    · rw [he, Int.compare_eq_eq.mpr rfl, Ordering.eq_then, Nat.compare_eq_gt]
      split <;> split <;> omega
    · rw [Int.compare_eq_gt.mpr (by omega)]; rfl

/-- What a number is. -/
inductive Is (b : BitVec s.numBits) : Prop where
  | none (h : isNone s b = true) (e : UnpackedFloat.unpack s b = .notANumber)
  | inf (h : isNone s b = false) (m : mag s b = MachineCode.inf s) (e : UnpackedFloat.unpack s b = .infinity (sgn b))
  | zero (h : isNone s b = false) (m : mag s b = 0) (e : UnpackedFloat.unpack s b = .zero (sgn b))
  | finite (h : isNone s b = false) (m : 0 < mag s b) (l : mag s b < MachineCode.inf s) (p : 0 < manOf b)
      (e : UnpackedFloat.unpack s b = .finite (sgn b) (manOf b) ((expOf b : Int) - (s.exponentBias + s.mantissaBitsWithoutImplicit)) p)

theorem inf_pos : 0 < inf s := Nat.mul_pos (Nat.two_pow_pos _) (by have := two_le (s := s); omega)

theorem is (b : BitVec s.numBits) : Is b := by
  have e := unpack_eq b
  have hi := inf_pos (s := s)
  by_cases n : isNone s b = true
  · exact .none n (by rw [e]; simp only [n, ↓reduceIte])
  have n : isNone s b = false := by simpa using n
  have l : mag s b ≤ inf s := by simpa [isNone] using n
  simp only [n, Bool.false_eq_true, ↓reduceIte] at e
  by_cases i : mag s b = inf s
  · exact .inf n i (by rw [e]; simp only [i, ↓reduceIte])
  simp only [i, ↓reduceIte] at e
  by_cases z : mag s b = 0
  · exact .zero n z (by rw [e]; simp only [z, ↓reduceDIte])
  · exact .finite n (by omega) (by omega) (man_pos z) (by rw [e]; simp only [z, ↓reduceDIte])

theorem swap_compare (a b : Nat) : (compare a b).swap = compare (-(a : Int)) (-(b : Int)) := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, Int.compare_eq_gt.mpr (by omega)]; rfl
  · rw [Nat.compare_eq_eq.mpr h, Int.compare_eq_eq.mpr (by omega)]; rfl
  · rw [Nat.compare_eq_gt.mpr h, Int.compare_eq_lt.mpr (by omega)]; rfl
theorem cast_compare (a b : Nat) : compare a b = compare (a : Int) (b : Int) := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, Int.compare_eq_lt.mpr (by omega)]
  · rw [Nat.compare_eq_eq.mpr h, Int.compare_eq_eq.mpr (by omega)]
  · rw [Nat.compare_eq_gt.mpr h, Int.compare_eq_gt.mpr (by omega)]

/-- IEEE's comparison is that of the keys, but for what's no number. -/
theorem compare_eq (a b : BitVec s.numBits) : (UnpackedFloat.unpack s a).compare (UnpackedFloat.unpack s b) =
    if isNone s a || isNone s b then none else some (compare (key s a) (key s b)) := by
  have hi := inf_pos (s := s)
  have lt {x y : Int} (h : x < y) : some Ordering.lt = some (compare x y) := by rw [Int.compare_eq_lt.mpr h]
  have gt {x y : Int} (h : y < x) : some Ordering.gt = some (compare x y) := by rw [Int.compare_eq_gt.mpr h]
  have eq {x y : Int} (h : x = y) : some Ordering.eq = some (compare x y) := by rw [Int.compare_eq_eq.mpr h]
  rcases is a with ⟨na, ea⟩ | ⟨na, ma, ea⟩ | ⟨na, ma, ea⟩ | ⟨na, ma, la, pa, ea⟩ <;>
    rcases is b with ⟨nb, eb⟩ | ⟨nb, mb, eb⟩ | ⟨nb, mb, eb⟩ | ⟨nb, mb, lb, pb, eb⟩ <;>
    rw [ea, eb, na, nb] <;> try simp only [Bool.or_self, Bool.or_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  all_goals
    cases ha : isNeg s a <;> cases hb : isNeg s b <;>
    simp only [sgn, key, ha, hb, Bool.false_eq_true, ↓reduceIte, UnpackedFloat.compare] <;>
    first
    | rfl
    | exact lt (by omega) | exact gt (by omega) | exact eq (by omega)
    | exact congrArg some ((order a b _).trans (cast_compare _ _))
    | exact congrArg some ((congrArg Ordering.swap (order a b _)).trans (swap_compare _ _))

theorem le_eq (a b : BitVec s.numBits) (na : isNone s a = false) (nb : isNone s b = false) :
    (UnpackedFloat.unpack s a).le (UnpackedFloat.unpack s b) = decide (key s a ≤ key s b) := by
  rw [UnpackedFloat.le, compare_eq, na, nb]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.any_some]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact Int.isLE_compare

theorem unpack_none {b : BitVec s.numBits} (h : isNone s b = true) : UnpackedFloat.unpack s b = .notANumber := by
  rw [unpack_eq, h]; rfl

theorem compare_none (x : UnpackedFloat) : x.compare .notANumber = none := by
  rcases x with s | _ | s | ⟨s, _, _, _⟩ <;> first | rfl | (cases s <;> rfl)
theorem minimum_none (x : UnpackedFloat) : UnpackedFloat.minimum x .notANumber = .notANumber := by cases x <;> rfl
theorem maximum_none (x : UnpackedFloat) : UnpackedFloat.maximum x .notANumber = .notANumber := by cases x <;> rfl

theorem of_sign_mag {a b : BitVec s.numBits} (h : isNeg s a = isNeg s b) (h' : mag s a = mag s b) : a = b := by
  have la := bits_lt a
  have lb := bits_lt b
  have ta : a.toNat = mag s a + if isNeg s a then top s else 0 := by
    rw [mag, isNeg]
    by_cases h : top s ≤ a.toNat
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; simp [h]
    · rw [Nat.mod_eq_of_lt (by omega)]; simp [h]
  have tb : b.toNat = mag s b + if isNeg s b then top s else 0 := by
    rw [mag, isNeg]
    by_cases h : top s ≤ b.toNat
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; simp [h]
    · rw [Nat.mod_eq_of_lt (by omega)]; simp [h]
  apply BitVec.eq_of_toNat_eq
  rw [ta, tb, h, h']

/-- Two numbers of one key are one, or both are 0. -/
theorem of_key {a b : BitVec s.numBits} (h : key s a = key s b) : a = b ∨ mag s a = 0 ∧ mag s b = 0 := by
  rw [key, key] at h
  cases ha : isNeg s a <;> cases hb : isNeg s b <;> simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at h
  · exact .inl (of_sign_mag (ha.trans hb.symm) (by omega))
  · exact .inr (by omega)
  · exact .inr (by omega)
  · exact .inl (of_sign_mag (ha.trans hb.symm) (by omega))

def isZero : UnpackedFloat → Bool
  | .zero _ => true
  | _ => false

theorem minimum_ite {x y : UnpackedFloat} (hx : x ≠ .notANumber) (hy : y ≠ .notANumber) (h : isZero x = false ∨ isZero y = false) :
    x.minimum y = if x.le y then x else y := by
  rcases x with s | _ | s | _ <;> rcases y with t | _ | t | _ <;> first | rfl | exact absurd rfl hx | exact absurd rfl hy | skip
  all_goals first | rfl | (cases s <;> first | rfl | (simp [isZero] at h))
theorem maximum_ite {x y : UnpackedFloat} (hx : x ≠ .notANumber) (hy : y ≠ .notANumber) (h : isZero x = false ∨ isZero y = false) :
    x.maximum y = if x.le y then y else x := by
  rcases x with s | _ | s | _ <;> rcases y with t | _ | t | _ <;> first | rfl | exact absurd rfl hx | exact absurd rfl hy | skip
  all_goals first | rfl | (cases s <;> first | rfl | (simp [isZero] at h))

theorem unpack_zero {b : BitVec s.numBits} (h : mag s b = 0) : UnpackedFloat.unpack s b = .zero (sgn b) := by
  rcases is b with ⟨n, _⟩ | ⟨_, m, _⟩ | ⟨_, _, e⟩ | ⟨_, m, _, _, _⟩
  · rw [isNone, h] at n; simp at n
  · have := inf_pos (s := s); omega
  · exact e
  · omega
theorem isZero_unpack {b : BitVec s.numBits} (h : mag s b ≠ 0) : isZero (UnpackedFloat.unpack s b) = false := by
  rcases is b with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, m, _⟩ | ⟨_, _, _, _, e⟩
  · rw [e]; rfl
  · rw [e]; rfl
  · exact absurd m h
  · rw [e]; rfl
theorem unpack_some {b : BitVec s.numBits} (h : isNone s b = false) : UnpackedFloat.unpack s b ≠ .notANumber := by
  rcases is b with ⟨n, _⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩
  · rw [h] at n; cases n
  all_goals rw [e]; exact fun h => by cases h

theorem key_zero {b : BitVec s.numBits} (h : mag s b = 0) : key s b = 0 := by rw [key, h]; split <;> rfl

theorem minimum_eq (a b : BitVec s.numBits) : (UnpackedFloat.unpack s a).minimum (UnpackedFloat.unpack s b) =
    if isNone s a || isNone s b then .notANumber else UnpackedFloat.unpack s (least a b) := by
  cases na : isNone s a
  · cases nb : isNone s b
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases z : mag s a = 0 ∧ mag s b = 0
      · rw [least, key_zero z.1, key_zero z.2]
        cases ha : isNeg s a <;> simp only [Int.lt_irrefl, false_or, true_and, Bool.false_eq_true, ↓reduceIte] <;>
          rw [unpack_zero z.1, unpack_zero z.2, sgn, sgn, ha] <;> rfl
      · rw [minimum_ite (unpack_some na) (unpack_some nb), le_eq a b na nb, least]
        · rcases Int.lt_trichotomy (key s a) (key s b) with h | h | h
          · simp [h, Int.le_of_lt h]
          · rcases of_key h with rfl | h
            · simp
            · exact absurd h z
          · have h1 : ¬ key s a ≤ key s b := by omega
            have h2 : ¬ (key s a < key s b ∨ key s a = key s b ∧ isNeg s a = true) := by omega
            simp [h1, h2]
        · by_cases h : mag s a = 0
          · exact .inr (isZero_unpack fun h' => z ⟨h, h'⟩)
          · exact .inl (isZero_unpack h)
    · rw [unpack_none nb, minimum_none]; simp
  · rw [unpack_none na]; simp; rfl

theorem maximum_eq (a b : BitVec s.numBits) : (UnpackedFloat.unpack s a).maximum (UnpackedFloat.unpack s b) =
    if isNone s a || isNone s b then .notANumber else UnpackedFloat.unpack s (most a b) := by
  cases na : isNone s a
  · cases nb : isNone s b
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases z : mag s a = 0 ∧ mag s b = 0
      · rw [most, key_zero z.1, key_zero z.2]
        cases ha : isNeg s a <;> cases hb : isNeg s b <;>
          simp only [Int.lt_irrefl, false_or, true_and, Bool.false_eq_true, ↓reduceIte] <;>
          rw [unpack_zero z.1, unpack_zero z.2, sgn, sgn, ha, hb] <;> rfl
      · rw [maximum_ite (unpack_some na) (unpack_some nb), le_eq a b na nb, most]
        · rcases Int.lt_trichotomy (key s a) (key s b) with h | h | h
          · have h2 : ¬ (key s b < key s a ∨ key s a = key s b ∧ isNeg s b = true) := by omega
            simp [h2, Int.le_of_lt h]
          · rcases of_key h with rfl | h
            · simp
            · exact absurd h z
          · have h1 : ¬ key s a ≤ key s b := by omega
            simp [h1, h]
        · by_cases h : mag s a = 0
          · exact .inr (isZero_unpack fun h' => z ⟨h, h'⟩)
          · exact .inl (isZero_unpack h)
    · rw [unpack_none nb, maximum_none]; simp
  · rw [unpack_none na]; simp; rfl

/-! ### To whole numbers -/

theorem repeat_shift (n : Nat) (em : ExtendedMantissa) : (n.repeat ExtendedMantissa.shiftRightOne em).mantissa = em.mantissa / 2 ^ n := by
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih => rw [Nat.repeat, ExtendedMantissa.shiftRightOne]; simp only [ih]; rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem roundToInt_eq (g : Sign) (m : Nat) (e : Int) : roundToInt g m e = g.apply (whole m e) := by
  rw [roundToInt, whole]
  simp only [decreaseExponent, shiftToExponent, HShiftRight.hShiftRight, ExtendedMantissa.ofMantissaAndAccuracy, repeat_shift]
  rw [Nat.shiftLeft_eq, Int.sub_zero]
  congr 4
  omega

/-- `toInt`: 0 for what's no number, and what an infinity stands for. -/
def truncated (lo hi : Int) (b : BitVec s.numBits) : Int :=
  if isNone s b then 0 else if mag s b = inf s then if isNeg s b then lo else hi
  else if isNeg s b then -(wholeOf b : Int) else wholeOf b

theorem whole_zero {b : BitVec s.numBits} (h : mag s b = 0) : wholeOf b = 0 := by
  have hm := Nat.two_pow_pos s.mantissaBitsWithoutImplicit
  have : manOf b = 0 := by rw [manOf, h]; simp [hm]
  rw [wholeOf, whole, this, Nat.zero_mul, Nat.zero_div]

theorem toInt_eq (lo hi : Int) (b : BitVec s.numBits) : (UnpackedFloat.unpack s b).toInt lo hi = truncated lo hi b := by
  have hi' := inf_pos (s := s)
  rcases is b with ⟨n, e⟩ | ⟨n, m, e⟩ | ⟨n, m, e⟩ | ⟨n, m, l, p, e⟩
  · rw [e, truncated, n]; rfl
  · rw [e, truncated, n]
    simp only [m, sgn, Bool.false_eq_true, ↓reduceIte]
    cases isNeg s b <;> rfl
  · have h : mag s b ≠ inf s := by omega
    rw [e, truncated, n]
    simp only [h, whole_zero m, Bool.false_eq_true, ↓reduceIte]
    cases isNeg s b <;> rfl
  · have h : mag s b ≠ inf s := by omega
    rw [e, truncated, n]
    simp only [h, sgn, Bool.false_eq_true, ↓reduceIte, UnpackedFloat.toInt, roundToInt_eq]
    cases isNeg s b <;> rfl

/-! ### From whole numbers -/

/-- What the two bits that are kept of all that's shifted out say of the remainder. -/
theorem repeat_bits (m k : Nat) : k.repeat ExtendedMantissa.shiftRightOne ⟨m, false, false⟩ =
    ⟨m / 2 ^ k, decide (2 ^ k ≤ 2 * (m % 2 ^ k)), decide (2 * (m % 2 ^ k) ≠ 0 ∧ 2 * (m % 2 ^ k) ≠ 2 ^ k)⟩ := by
  induction k with
  | zero => simp [Nat.repeat, Nat.mod_one]
  | succ k ih =>
    rw [Nat.repeat, ih, ExtendedMantissa.shiftRightOne]
    clear ih
    have hp := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    generalize 2 ^ k = p at *
    have hr := Nat.mod_lt m hp
    have e : m % (p * 2) = m % p + p * (m / p % 2) := Nat.mod_mul
    simp only [Nat.div_div_eq_div_mul, e]
    rcases Nat.mod_two_eq_zero_or_one (m / p) with h | h <;>
      simp only [h, Nat.mul_zero, Nat.mul_one, Nat.add_zero, ExtendedMantissa.mk.injEq, true_and] <;>
      constructor <;> rw [Bool.eq_iff_iff] <;> simp <;> omega

theorem rounded_near (m k : Nat) : (k.repeat ExtendedMantissa.shiftRightOne ⟨m, false, false⟩).roundedMantissa = near m (2 ^ k) := by
  rw [repeat_bits, near, ExtendedMantissa.roundedMantissa]
  have hp := Nat.two_pow_pos k
  generalize m % 2 ^ k = r
  generalize m / 2 ^ k = q
  generalize 2 ^ k = p at *
  cases h1 : decide (p ≤ 2 * r) <;> cases h2 : decide (2 * r ≠ 0 ∧ 2 * r ≠ p)
  all_goals
    simp only [decide_eq_true_iff, decide_eq_false_iff_not] at h1 h2
    simp only [ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]
  · rw [if_pos (by omega)]
  · rw [if_pos (by omega)]
  · by_cases h4 : q % 2 = 0
    · rw [if_pos (by omega)]; omega
    · rw [if_neg (by omega)]; omega
  · rw [if_neg (by omega)]

theorem near_bounds {n l M : Nat} (h1 : 2 ^ l ≤ n) (h2 : n < 2 ^ (l + 1)) :
    2 ^ M ≤ near (n * 2 ^ (M - l)) (2 ^ (l - M)) ∧ near (n * 2 ^ (M - l)) (2 ^ (l - M)) ≤ 2 ^ (M + 1) := by
  have hd := Nat.two_pow_pos (l - M)
  have e1 : 2 ^ M * 2 ^ (l - M) = 2 ^ l * 2 ^ (M - l) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have e2 : 2 ^ (M + 1) * 2 ^ (l - M) = 2 ^ (l + 1) * 2 ^ (M - l) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have lo : 2 ^ M ≤ n * 2 ^ (M - l) / 2 ^ (l - M) := by
    rw [Nat.le_div_iff_mul_le hd, e1]; exact Nat.mul_le_mul_right _ h1
  have hi : n * 2 ^ (M - l) / 2 ^ (l - M) < 2 ^ (M + 1) := by
    rw [Nat.div_lt_iff_lt_mul hd, e2]; exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
  rw [near]; split <;> omega

theorem bias : (s.exponentBias : Int) = 2 ^ (s.exponentBits - 1) - 1 := by
  have := Nat.two_pow_pos (s.exponentBits - 1)
  have : ((2 ^ (s.exponentBits - 1) : Nat) : Int) = 2 ^ (s.exponentBits - 1) := by simp
  rw [Format.exponentBias]; omega
theorem bias_nat : 2 * (s.exponentBias + 1) = 2 ^ s.exponentBits := by
  have := Wide.he (s := s)
  have hp := Nat.two_pow_pos (s.exponentBits - 1)
  rw [Format.exponentBias, Nat.sub_add_cancel hp, ← Nat.pow_succ']; congr 1; omega

/-- What's made of the two shifts. -/
def ofShifts (g : Sign) (x : ExtendedMantissa × Int) : UnpackedFloat :=
  if h : x.1.mantissa = 0 then .zero g else .finite g x.1.mantissa x.2 (Nat.pos_of_ne_zero h)

theorem roundWithAccuracy_eq (g : Sign) (m : Nat) (e : Int) (acc : Accuracy) : roundWithAccuracy s g m e acc =
    ofShifts g (shiftToTargetExponent s (shiftToTargetExponent s m e acc).1.roundedMantissa (shiftToTargetExponent s m e acc).2 .exact) := rfl

/-- Lean's rounding of a number below what the format has room for. -/
theorem round_eq (g : Sign) (n l M r : Nat) (h0 : 0 < n) (hln : l = n.log2) (hMs : M = s.mantissaBitsWithoutImplicit)
    (hrn : r = near (n * 2 ^ (M - l)) (2 ^ (l - M))) :
    round s g n 0 = if r = 2 ^ (M + 1) then ofShifts g (⟨2 ^ M, false, false⟩, (l - M : Int) + 1)
      else ofShifts g (⟨r, false, false⟩, (l - M : Int)) := by
  have hl : 2 ^ l ≤ n := by rw [hln]; exact Nat.log2_self_le (n := n) (by omega)
  have hl' : n < 2 ^ (l + 1) := by rw [hln]; exact Nat.lt_log2_self
  have hb := near_bounds (M := M) hl hl'
  rw [← hrn] at hb
  have hbias := bias (s := s)
  have hbn := bias_nat (s := s)
  have h4 := two_le (s := s)
  -- the exponent that the format wants of numbers from 1 on
  have target : ∀ (m k : Nat) (e : Int), m.log2 = k → 0 ≤ (k : Int) + e → s.targetExponent (totalExponent m e) = k + e - M := by
    intro m k e hk h
    rw [Format.targetExponent, Format.minExponent, Format.mantissaBits, totalExponent, hk, ← hMs]
    have : (2 : Int) ^ (s.exponentBits - 1) = s.exponentBias + 1 := by omega
    rw [this]
    have : 1 ≤ s.exponentBias := by omega
    omega
  have t0 : s.targetExponent (totalExponent n 0) = l - M := by rw [target n l 0 hln.symm (by omega)]; omega
  -- the first shift, up where the number has too few digits
  have e1 : decreaseExponent n 0 (l - M : Int) = (n * 2 ^ (M - l), min (l - M : Int) 0) := by
    have h1 : ((0 : Int) - (l - M)).toNat = M - l := by omega
    show (n <<< ((0 : Int) - (l - M)).toNat, (0 : Int) - ((0 : Int) - (l - M)).toNat) = _
    rw [h1, Nat.shiftLeft_eq]; congr 1; omega
  have hlog : (n * 2 ^ (M - l)).log2 = l + (M - l) := by
    rw [Nat.log2_eq_iff (by have := Nat.mul_pos h0 (Nat.two_pow_pos (M - l)); omega)]
    have p1 : 2 ^ (l + (M - l)) = 2 ^ l * 2 ^ (M - l) := Nat.pow_add ..
    have p2 : 2 ^ (l + (M - l) + 1) = 2 ^ (l + 1) * 2 ^ (M - l) := by rw [← Nat.pow_add]; congr 1; omega
    rw [p1, p2]
    exact ⟨Nat.mul_le_mul_right _ hl, Nat.mul_lt_mul_of_pos_right hl' (Nat.two_pow_pos _)⟩
  -- and down where it has too many
  have t1 : s.targetExponent (totalExponent (n * 2 ^ (M - l)) (min (l - M : Int) 0)) = l - M := by
    rw [target _ _ _ hlog (by omega)]; omega
  have s1 : shiftToTargetExponent s (n * 2 ^ (M - l)) (min (l - M : Int) 0) .exact =
      ((l - M).repeat ExtendedMantissa.shiftRightOne ⟨n * 2 ^ (M - l), false, false⟩, (l - M : Int)) := by
    rw [shiftToTargetExponent, t1, shiftToExponent]
    have : ((l - M : Int) - min (l - M : Int) 0).toNat = l - M := by omega
    simp only [this, HShiftRight.hShiftRight, ExtendedMantissa.ofMantissaAndAccuracy]
    congr 1; omega
  -- once more where rounding has made a digit more
  have hM := Nat.two_pow_pos M
  have hr0 : r ≠ 0 := by omega
  have p1 : 2 ^ (M + 1) = 2 * 2 ^ M := Nat.pow_succ' ..
  have e2 : round s g n 0 = roundWithAccuracy s g (decreaseExponent n 0 (s.targetExponent (totalExponent n 0))).1
      (decreaseExponent n 0 (s.targetExponent (totalExponent n 0))).2 .exact := rfl
  rw [e2, t0, e1, roundWithAccuracy_eq, s1]
  simp only [rounded_near, ← hrn]
  split
  · next h =>
    have hlr : r.log2 = M + 1 := by rw [h, Nat.log2_two_pow]
    have ht : s.targetExponent (totalExponent r (l - M : Int)) = l - M + 1 := by rw [target _ _ _ hlr (by omega)]; omega
    rw [shiftToTargetExponent, ht, shiftToExponent]
    have : ((l - M + 1 : Int) - (l - M : Int)).toNat = 1 := by omega
    simp only [this, HShiftRight.hShiftRight, ExtendedMantissa.ofMantissaAndAccuracy, Nat.repeat, ExtendedMantissa.shiftRightOne]
    have q : r / 2 = 2 ^ M := by omega
    have q' : r % 2 = 0 := by omega
    simp [q, q']
  · next h =>
    have hlr : r.log2 = M := (Nat.log2_eq_iff hr0).mpr ⟨hb.1, by omega⟩
    have ht : s.targetExponent (totalExponent r (l - M : Int)) = l - M := by rw [target _ _ _ hlr (by omega)]; omega
    rw [shiftToTargetExponent, ht, shiftToExponent]
    simp [HShiftRight.hShiftRight, ExtendedMantissa.ofMantissaAndAccuracy, Nat.repeat]

theorem toNat_pack (g : Sign) (e : BitVec s.exponentBits) (m : BitVec s.mantissaBitsWithoutImplicit) :
    (packComponents s g e m).toNat = (if g = .negative then top s else 0) + e.toNat * 2 ^ s.mantissaBitsWithoutImplicit + m.toNat := by
  rw [packComponents, BitVec.toNat_append, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt m.isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt e.isLt, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ s.exponentBits)]
  cases g <;> simp [Sign.toBitVec, top]

/-- What's rounded so, packed: one more in the last place of the exponent is what a full mantissa carries over. -/
theorem round_bits (g : Sign) (n : Nat) (h0 : 0 < n) (hs : n.log2 + 1 < s.exponentBias) :
    (UnpackedFloat.pack s (round s g n 0)).toNat = (if g = .negative then top s else 0) + natBits s n := by
  have hb := near_bounds (M := s.mantissaBitsWithoutImplicit) (Nat.log2_self_le (n := n) (by omega)) (Nat.lt_log2_self (n := n))
  have hbn := bias_nat (s := s)
  have hn : n ≠ 0 := by omega
  rw [round_eq g n n.log2 s.mantissaBitsWithoutImplicit _ h0 rfl rfl rfl, natBits]
  simp only [hn, ↓reduceIte]
  generalize near (n * 2 ^ (s.mantissaBitsWithoutImplicit - n.log2)) (2 ^ (n.log2 - s.mantissaBitsWithoutImplicit)) = r at *
  have hM := Nat.two_pow_pos s.mantissaBitsWithoutImplicit
  have p1 : 2 ^ (s.mantissaBitsWithoutImplicit + 1) = 2 * 2 ^ s.mantissaBitsWithoutImplicit := Nat.pow_succ' ..
  have h4 : s.mantissaBitsWithoutImplicit + 1 = s.mantissaBits := by rw [Format.mantissaBits]; omega
  -- a normal number of the mantissa `x` and the exponent `k` that's written
  have key : ∀ (x k : Nat) (e : Int), 2 ^ s.mantissaBitsWithoutImplicit ≤ x → x < 2 ^ (s.mantissaBitsWithoutImplicit + 1) →
      e = k - (s.exponentBias + s.mantissaBitsWithoutImplicit : Int) → k + 1 < 2 ^ s.exponentBits →
      (UnpackedFloat.pack s (ofShifts g (⟨x, false, false⟩, e))).toNat =
        (if g = .negative then top s else 0) + k * 2 ^ s.mantissaBitsWithoutImplicit + (x - 2 ^ s.mantissaBitsWithoutImplicit) := by
    intro x k e h1 h2 he hk
    have hx : x ≠ 0 := by omega
    have hlx : x.log2 = s.mantissaBitsWithoutImplicit := (Nat.log2_eq_iff hx).mpr ⟨h1, h2⟩
    have hke : (e + s.exponentBias + s.mantissaBitsWithoutImplicit).toNat = k := by omega
    simp only [ofShifts, hx, ↓reduceDIte, UnpackedFloat.pack, hke, hlx]
    have h5 : ¬ 2 ^ s.exponentBits ≤ k + 1 := by omega
    simp only [h4, h5, ↓reduceIte]
    rw [toNat_pack, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  by_cases h : r = 2 ^ (s.mantissaBitsWithoutImplicit + 1)
  · simp only [h, ↓reduceIte]
    rw [key _ (n.log2 + s.exponentBias + 1) _ (Nat.le_refl _) (by omega) (by omega) (by omega), p1]
    have e : n.log2 + s.exponentBias + 1 = n.log2 + s.exponentBias - 1 + 2 := by omega
    rw [e, Nat.add_mul, Nat.sub_self]
    omega
  · simp only [h, ↓reduceIte]
    rw [key _ (n.log2 + s.exponentBias) _ hb.1 (by omega) (by omega) (by omega)]
    have e : n.log2 + s.exponentBias = n.log2 + s.exponentBias - 1 + 1 := by omega
    conv => lhs; rw [e, Nat.add_mul]
    omega

/-- A natural number and an integer as a floating-point number, by the bits. -/
theorem ofInt_bits (i : Int) (hs : i.natAbs.log2 + 1 < s.exponentBias) :
    (UnpackedFloat.pack s (UnpackedFloat.ofInt s i)).toNat = (if i < 0 then top s else 0) + natBits s i.natAbs := by
  rw [UnpackedFloat.ofInt, normalize]
  rcases Int.lt_trichotomy i 0 with h | h | h
  · rw [Int.compare_eq_lt.mpr h]
    have e : (-i).toNat = i.natAbs := by omega
    simp only [e]
    rw [round_bits _ _ (by omega) hs]
    simp [h]
  · subst h
    rw [Int.compare_eq_eq.mpr rfl]
    simp only [UnpackedFloat.pack, packedZero]
    rw [toNat_pack]
    simp [natBits]
  · rw [Int.compare_eq_gt.mpr h]
    have e : i.toNat = i.natAbs := by omega
    simp only [e]
    rw [round_bits _ _ (by omega) hs]
    simp; omega
theorem ofNat_bits (n : Nat) (hs : n.log2 + 1 < s.exponentBias) : (UnpackedFloat.pack s (UnpackedFloat.ofNat s n)).toNat = natBits s n := by
  rw [UnpackedFloat.ofNat, ofInt_bits _ (by simpa using hs)]
  simp; omega

/-! ### There and back -/

/-- What's no number, by its parts. -/
def isNoneByParts (b : BitVec s.numBits) : Bool := unpackExponent b == -1#_ && unpackMantissa b != 0#_

theorem isNone_parts (b : BitVec s.numBits) : isNone s b = isNoneByParts b := by
  have he := (unpackExponent b).isLt
  have hm := (unpackMantissa b).isLt
  have hg := mag_eq b
  have hl := le_mag (b := b) (x := 2 ^ s.exponentBits - 1)
  rw [isNone, isNoneByParts, Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  show inf s < mag s b ↔ _
  have hi : inf s = 2 ^ s.mantissaBitsWithoutImplicit * (2 ^ s.exponentBits - 1) := rfl
  rw [← hi] at hl
  constructor
  · intro h
    have h1 : (unpackExponent b).toNat = 2 ^ s.exponentBits - 1 := by have := hl.mp (by omega); omega
    refine ⟨BitVec.eq_of_toNat_eq (h1.trans hall.symm), fun h0 => ?_⟩
    rw [h1, h0, ← hi] at hg
    simp at hg; omega
  · rintro ⟨h1, h2⟩
    have h3 : (unpackMantissa b).toNat ≠ 0 := fun h => h2 (BitVec.eq_of_toNat_eq (by simpa using h))
    rw [h1, hall, ← hi] at hg
    omega

theorem parts (b : BitVec s.numBits) : packComponents s (Sign.ofBitVec (unpackSign b)) (unpackExponent b) (unpackMantissa b) = b := by
  have hs : (Sign.ofBitVec (unpackSign b)).toBitVec = unpackSign b := by
    have : unpackSign b = 0#1 ∨ unpackSign b = 1#1 := by
      have := (unpackSign b).isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp this with h | h
      · left; apply BitVec.eq_of_toNat_eq; simp; omega
      · right; apply BitVec.eq_of_toNat_eq; simp; omega
    rcases this with h | h <;> rw [h] <;> rfl
  rw [packComponents, hs]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [unpackSign, unpackExponent, unpackMantissa, BitVec.getLsbD_append]
  have : s.numBits = 1 + s.exponentBits + s.mantissaBitsWithoutImplicit := rfl
  by_cases h1 : i < s.mantissaBitsWithoutImplicit
  · simp [h1]
  · by_cases h2 : i - s.mantissaBitsWithoutImplicit < s.exponentBits
    · simp [h1, h2]; congr 1; omega
    · have : i - s.mantissaBitsWithoutImplicit - s.exponentBits < 1 := by omega
      simp [h1, h2, this]; congr 1; omega

/-- What's unpacked and packed again is what it was, but for what's no number, of which there is one. -/
theorem pack_unpack_parts (b : BitVec s.numBits) :
    UnpackedFloat.pack s (UnpackedFloat.unpack s b) = if isNoneByParts b then packedNaN s else b := by
  have he := (unpackExponent b).isLt
  have hm := (unpackMantissa b).isLt
  have hp := parts b
  have h2 : 4 ≤ 2 ^ s.exponentBits := Nat.pow_le_pow_right (n := 2) (by decide) Wide.he
  have hM : 0 < 2 ^ s.mantissaBitsWithoutImplicit := Nat.two_pow_pos _
  have hall : (-1#s.exponentBits).toNat = 2 ^ s.exponentBits - 1 := by rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
  unfold UnpackedFloat.unpack isNoneByParts
  by_cases hx : unpackExponent b = -1#_
  · by_cases h0 : unpackMantissa b = 0#_
    · simp only [hx, h0, ↓reduceIte, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, UnpackedFloat.pack, packedInfinity]
      conv => rhs; rw [← hp, hx, h0]
      rfl
    · simp [hx, h0, UnpackedFloat.pack]
  · have hx' : (unpackExponent b).toNat ≠ 2 ^ s.exponentBits - 1 := fun h => hx (BitVec.eq_of_toNat_eq (h.trans hall.symm))
    have hf : (unpackExponent b == -1#_) = false := by simpa using hx
    by_cases hz : unpackExponent b = 0#_
    · have h01 : ¬ (0#s.exponentBits = -1#_) := by rw [← hz]; exact hx
      by_cases h0 : unpackMantissa b = 0#_
      · simp only [hz, h0, h01, ↓reduceIte, ↓reduceDIte, UnpackedFloat.pack, packedZero]
        have : ((0#s.exponentBits == -1#_) : Bool) = false := by simpa using h01
        simp only [this, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        conv => rhs; rw [← hp, hz, h0]
        rfl
      · -- below the normal numbers: the mantissa has too few bits for one
        have hpos : 0 < (unpackMantissa b).toNat := by
          rcases Nat.eq_zero_or_pos (unpackMantissa b).toNat with h | h
          · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
          · exact h
        have hl : (unpackMantissa b).toNat.log2 < s.mantissaBitsWithoutImplicit := (Nat.log2_lt (by omega)).mpr hm
        simp only [hz, h0, h01, ↓reduceIte, ↓reduceDIte, UnpackedFloat.pack]
        have e1 : ((0#s.exponentBits).toNat : Int) - (s.exponentBias + s.mantissaBitsWithoutImplicit : Int) + 1 + s.exponentBias +
            s.mantissaBitsWithoutImplicit = 1 := by simp; omega
        rw [e1]
        have h3 : ¬ 2 ^ s.exponentBits ≤ (1 : Int).toNat + 1 := by show ¬ 2 ^ s.exponentBits ≤ 1 + 1; omega
        have h4 : ¬ (unpackMantissa b).toNat.log2 + 1 = s.mantissaBits := by rw [Format.mantissaBits]; omega
        simp only [h3, h4, ↓reduceIte]
        have : ((0#s.exponentBits == -1#_) : Bool) = false := by simpa using h01
        simp only [this, Bool.false_and, Bool.false_eq_true, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        conv => rhs; rw [← hp, hz]
    · -- a normal number, whose first digit isn't written
      have hn0 : (unpackExponent b).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
      have hv : (1#1 ++ unpackMantissa b).toNat = 2 ^ s.mantissaBitsWithoutImplicit + (unpackMantissa b).toNat := by
        rw [BitVec.toNat_append]
        show 1 <<< _ ||| _ = _
        rw [← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.one_shiftLeft]
      have hl : (1#1 ++ unpackMantissa b).toNat.log2 = s.mantissaBitsWithoutImplicit := by
        rw [Nat.log2_eq_iff (by omega), hv]
        have : 2 ^ (s.mantissaBitsWithoutImplicit + 1) = 2 * 2 ^ s.mantissaBitsWithoutImplicit := by rw [Nat.pow_succ]; omega
        omega
      simp only [hx, hz, hf, ↓reduceIte, UnpackedFloat.pack, Bool.false_and, Bool.false_eq_true]
      have e1 : ((unpackExponent b).toNat : Int) - (s.exponentBias + s.mantissaBitsWithoutImplicit : Int) + s.exponentBias +
          s.mantissaBitsWithoutImplicit = (unpackExponent b).toNat := by omega
      rw [e1, hl]
      have h3 : ¬ 2 ^ s.exponentBits ≤ (unpackExponent b).toNat + 1 := by omega
      have h4 : s.mantissaBitsWithoutImplicit + 1 = s.mantissaBits := by rw [Format.mantissaBits]; omega
      have h5 : BitVec.ofNat s.mantissaBitsWithoutImplicit (1#1 ++ unpackMantissa b).toNat = unpackMantissa b := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hv, Nat.add_mod_left, Nat.mod_eq_of_lt hm]
      rw [Int.toNat_natCast, if_neg h3, if_pos h4, BitVec.ofNat_toNat, BitVec.setWidth_eq, h5]
      exact hp

theorem isNone_pack (x : UnpackedFloat) : isNone s (UnpackedFloat.pack s x) = true → UnpackedFloat.pack s x = packedNaN s := by
  intro h
  rw [isNone_parts, isNoneByParts, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact (valid_pack (spec := s) (f := x)).eq_packedNaN h.1 h.2

theorem pack_unpack (b : BitVec s.numBits) : UnpackedFloat.pack s (UnpackedFloat.unpack s b) = if isNone s b then packedNaN s else b := by
  rw [isNone_parts]; exact pack_unpack_parts b

theorem isNone_packed : isNone s (packedNaN s) = true := by
  have hp : 0 < s.mantissaBitsWithoutImplicit := s.hm
  rw [isNone_parts, isNoneByParts, packedNaN, unpackExponent_packComponents, unpackMantissa_packComponents]
  simp only [beq_self_eq_true, Bool.true_and, bne_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega)), Nat.one_shiftLeft,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at this
  have h2 := Nat.two_pow_pos (s.mantissaBitsWithoutImplicit - 1)
  simp at this

/-- Bits that are no number, of whichever pattern, are the model's one. -/
theorem same_none {a b : BitVec s.numBits} (ha : isNone s a = true) (hb : isNone s b = true) :
    UnpackedFloat.unpack s a = UnpackedFloat.unpack s b := by rw [unpack_none ha, unpack_none hb]

theorem unpack_pack_unpack (b : BitVec s.numBits) :
    UnpackedFloat.unpack s (UnpackedFloat.pack s (UnpackedFloat.unpack s b)) = UnpackedFloat.unpack s b := by
  rw [pack_unpack]
  split
  · next h => exact same_none isNone_packed h
  · rfl

/-- And packed they are the same. -/
theorem pack_of (cpu : Cpu) (op : String) (a b : BitVec s.numBits) (x : UnpackedFloat) :
    UnpackedFloat.pack s (UnpackedFloat.unpack s (ieee s cpu op a b x)) = UnpackedFloat.pack s x := by
  rw [ieee]
  split
  · next h => rw [pack_unpack, cpu.is_none, isNone_pack x h]; rfl
  · next h => rw [pack_unpack]; simp only [h, Bool.false_eq_true, ↓reduceIte]
theorem pack_unpack_pack (x : UnpackedFloat) :
    UnpackedFloat.pack s (UnpackedFloat.unpack s (UnpackedFloat.pack s x)) = UnpackedFloat.pack s x := by
  rw [pack_unpack]
  split
  · next h => exact (isNone_pack x h).symm
  · rfl

/-! ### Each instruction -/

theorem min_right (cpu : Cpu) (a b : BitVec s.numBits) :
    UnpackedFloat.unpack s (fminOf s cpu a b) = (UnpackedFloat.unpack s a).minimum (UnpackedFloat.unpack s b) := by
  rw [minimum_eq, fminOf]
  split
  · exact unpack_none (cpu.is_none ..)
  · rfl
theorem max_right (cpu : Cpu) (a b : BitVec s.numBits) :
    UnpackedFloat.unpack s (fmaxOf s cpu a b) = (UnpackedFloat.unpack s a).maximum (UnpackedFloat.unpack s b) := by
  rw [maximum_eq, fmaxOf]
  split
  · exact unpack_none (cpu.is_none ..)
  · rfl

theorem minimumNumber_ite (x y : UnpackedFloat) : x.minimumNumber y =
    if x matches .notANumber then y else if y matches .notANumber then x else x.minimum y := by
  rcases x with g | _ | g | _ <;> rcases y with g' | _ | g' | _ <;> first | rfl | (cases g <;> rfl)
theorem maximumNumber_ite (x y : UnpackedFloat) : x.maximumNumber y =
    if x matches .notANumber then y else if y matches .notANumber then x else x.maximum y := by
  rcases x with g | _ | g | _ <;> rcases y with g' | _ | g' | _ <;> first | rfl | (cases g <;> rfl)
theorem matches_none (b : BitVec s.numBits) : (UnpackedFloat.unpack s b matches .notANumber) = isNone s b := by
  cases h : isNone s b
  · have := unpack_some h
    generalize UnpackedFloat.unpack s b = x at *
    cases x <;> first | rfl | exact absurd rfl this
  · rw [unpack_none h]

theorem uno (b : BitVec s.numBits) (x y : BitVec s.numBits) : select (fcmpUno s b b) x y = if isNone s b then x else y := by
  rw [fcmpUno, select_bit, Bool.or_self]
theorem minNumber_right (cpu : Cpu) (a b : BitVec s.numBits) :
    UnpackedFloat.unpack s (select (fcmpUno s a a) b (select (fcmpUno s b b) a (fminOf s cpu a b))) =
      (UnpackedFloat.unpack s a).minimumNumber (UnpackedFloat.unpack s b) := by
  rw [uno, uno, minimumNumber_ite, matches_none, matches_none, ← min_right cpu]
  split <;> first | rfl | (split <;> rfl)
theorem maxNumber_right (cpu : Cpu) (a b : BitVec s.numBits) :
    UnpackedFloat.unpack s (select (fcmpUno s a a) b (select (fcmpUno s b b) a (fmaxOf s cpu a b))) =
      (UnpackedFloat.unpack s a).maximumNumber (UnpackedFloat.unpack s b) := by
  rw [uno, uno, maximumNumber_ite, matches_none, matches_none, ← max_right cpu]
  split <;> first | rfl | (split <;> rfl)

theorem mag_lt (b : BitVec s.numBits) : mag s b < top s := Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
theorem two_top : 2 ^ s.numBits = 2 * top s := by
  show 2 ^ (1 + s.exponentBits + s.mantissaBitsWithoutImplicit) = _
  rw [top, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc, Nat.mul_comm (2 ^ s.exponentBits)]

theorem neg_right (b : BitVec s.numBits) : UnpackedFloat.unpack s (fnegOf s b) = (UnpackedFloat.unpack s b).neg := by
  have hl := mag_lt b
  have h2 := two_top (s := s)
  have hn : (fnegOf s b).toNat = if isNeg s b then mag s b else top s + mag s b := by
    rw [fnegOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; split <;> omega
  have hm : mag s (fnegOf s b) = mag s b := by
    rw [mag, hn]
    split
    · exact Nat.mod_eq_of_lt hl
    · rw [Nat.add_mod_left, Nat.mod_eq_of_lt hl]
  have hs : isNeg s (fnegOf s b) = !isNeg s b := by
    rw [isNeg, hn]
    cases isNeg s b <;> simp <;> omega
  have hg : sgn (fnegOf s b) = -sgn b := by rw [sgn, sgn, hs]; cases isNeg s b <;> rfl
  have hN : isNone s (fnegOf s b) = isNone s b := by rw [isNone, isNone, hm]
  have hM : manOf (fnegOf s b) = manOf b := by rw [manOf, manOf, hm]
  have hE : expOf (fnegOf s b) = expOf b := by rw [expOf, expOf, hm]
  rw [unpack_eq, unpack_eq b]
  simp only [hN, hm, hg, hM, hE]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem beq_right (a b : BitVec s.numBits) : fcmpEq s a b = bit ((UnpackedFloat.unpack s a).beq (UnpackedFloat.unpack s b)) := by
  rw [fcmpEq, UnpackedFloat.beq, compare_eq]
  refine congrArg bit ?_
  cases isNone s a <;> cases isNone s b <;> simp only [Bool.or_self, Bool.or_true, Bool.true_or, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;> try rfl
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Option.some.injEq, Int.compare_eq_eq]
theorem lt_right (a b : BitVec s.numBits) : fcmpLt s a b = bit ((UnpackedFloat.unpack s a).lt (UnpackedFloat.unpack s b)) := by
  rw [fcmpLt, UnpackedFloat.lt, compare_eq]
  refine congrArg bit ?_
  cases isNone s a <;> cases isNone s b <;> simp only [Bool.or_self, Bool.or_true, Bool.true_or, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;> try rfl
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Option.some.injEq, Int.compare_eq_lt]
theorem le_right (a b : BitVec s.numBits) : fcmpLe s a b = bit ((UnpackedFloat.unpack s a).le (UnpackedFloat.unpack s b)) := by
  rw [fcmpLe]
  refine congrArg bit ?_
  cases na : isNone s a
  · cases nb : isNone s b
    · rw [le_eq a b na nb]; rfl
    · rw [unpack_none nb, UnpackedFloat.le, compare_none]; rfl
  · rw [unpack_none na]; rfl

/-! ### To and from words -/

theorem ofNatClamp_eq (w n : Nat) : BitVec.ofNatClamp w n = BitVec.ofNat w (min n (2 ^ w - 1)) := by
  have hp := Nat.two_pow_pos w
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ofNatClamp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split
  · rw [BitVec.toNat_ofNatLT]; omega
  · rw [BitVec.toNat_ofNatLT]; omega

theorem toU_right (w : Nat) (b : BitVec s.numBits) :
    toUint s w b = BitVec.ofNatClamp w ((UnpackedFloat.unpack s b).toInt 0 (((2 ^ w : Nat) : Int) - 1)).toNat := by
  have hp := Nat.two_pow_pos w
  rw [toInt_eq, truncated, toUint, ofNatClamp_eq]
  cases isNone s b
  · cases isNeg s b
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      split
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_allOnes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Int.toNat_natCast]
    · simp only [Bool.or_true, Bool.false_eq_true, ↓reduceIte]
      split
      · simp
      · have : (-(wholeOf b : Int)).toNat = 0 := by omega
        rw [this]; simp
  · simp

/-- A signed word of `w` bits as Lean clamps an integer to one. -/
def clamped (w : Nat) (i : Int) : BitVec w :=
  if -2 ^ (w - 1) ≤ i then if i ≤ 2 ^ (w - 1) - 1 then BitVec.ofInt w i else BitVec.intMax w else BitVec.intMin w

theorem two_pow_int (n : Nat) : (0 : Int) < 2 ^ n := by
  have := Nat.two_pow_pos n
  have e : ((2 ^ n : Nat) : Int) = 2 ^ n := by simp
  omega

theorem toS_right (w : Nat) (hw : 0 < w) (b : BitVec s.numBits) :
    toSint s w b = clamped w ((UnpackedFloat.unpack s b).toInt (-2 ^ (w - 1)) (2 ^ (w - 1) - 1)) := by
  have hp := two_pow_int (w - 1)
  rw [toInt_eq, truncated, toSint, clamped]
  cases isNone s b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hi : mag s b = inf s
    · simp only [hi, ↓reduceIte]
      cases isNeg s b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [if_pos (by omega), if_pos (by omega)]
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_intMax, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      · simp only [↓reduceIte]
        rw [if_pos (by omega), if_pos (by omega)]
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_intMin_of_pos hw, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    · simp only [hi, ↓reduceIte]
      generalize (if isNeg s b = true then -(wholeOf b : Int) else (wholeOf b : Int)) = t
      split
      · split
        · congr 1; omega
        · have e : max (-2 ^ (w - 1)) (min t (2 ^ (w - 1) - 1)) = 2 ^ (w - 1) - 1 := by omega
          rw [e]
          apply BitVec.eq_of_toInt_eq
          rw [BitVec.toInt_intMax, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      · have e : max (-2 ^ (w - 1)) (min t (2 ^ (w - 1) - 1)) = -2 ^ (w - 1) := by omega
        rw [e]
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_intMin_of_pos hw, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  · simp only [↓reduceIte]
    rw [if_pos (by omega), if_pos (by omega)]
    simp

theorem ofU_right (hs : 65 < s.exponentBias) {w : Nat} (hw : w ≤ 64) (a : BitVec w) :
    ofUint s a = UnpackedFloat.pack s (UnpackedFloat.ofNat s a.toNat) := by
  have hl : a.toNat.log2 + 1 < s.exponentBias := by
    by_cases h : a.toNat = 0
    · rw [h]; simp; omega
    · have := (Nat.log2_lt h).mpr a.isLt; omega
  rw [ofUint, ← ofNat_bits _ hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem ofS_right (hs : 65 < s.exponentBias) {w : Nat} (hw : w ≤ 64) (a : BitVec w) :
    ofSint s a = UnpackedFloat.pack s (UnpackedFloat.ofInt s a.toInt) := by
  have hl : a.toInt.natAbs.log2 + 1 < s.exponentBias := by
    by_cases h : a.toInt.natAbs = 0
    · rw [h]; simp; omega
    · have h1 := BitVec.toInt_lt (x := a)
      have h2 := BitVec.le_toInt (x := a)
      have h3 : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
      have h4 : (2 : Int) * 2 ^ (w - 1) ≤ 2 * 2 ^ w := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show w - 1 ≤ w by omega)
        have e : ((2 ^ (w - 1) : Nat) : Int) = 2 ^ (w - 1) := by simp
        omega
      have := (Nat.log2_lt h).mpr (show a.toInt.natAbs < 2 ^ (w + 1) by rw [Nat.pow_succ]; omega)
      omega
  rw [ofSint, ← ofInt_bits _ hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
end Bits

/-! ### Each function on floating-point numbers

`f64 v` is the `Float` that a register with the bits `v` holds, and `f32 v` the `Float32`. -/

def f64 (v : BitVec 64) : Float := Float.ofBits (UInt64.ofBitVec v)
def f32 (v : BitVec 32) : Float32 := Float32.ofBits (UInt32.ofBitVec v)

theorem unpack64 (v : BitVec 64) : (f64 v).toModel.unpack = UnpackedFloat.unpack F64 v := Bits.unpack_pack_unpack (s := F64) v
theorem unpack32 (v : BitVec 32) : (f32 v).toModel.unpack = UnpackedFloat.unpack F32 v := Bits.unpack_pack_unpack (s := F32) v

/-- The number of a packed one. -/
theorem f64_is {r : BitVec 64} {x : UnpackedFloat} (h : UnpackedFloat.pack F64 (UnpackedFloat.unpack F64 r) = UnpackedFloat.pack F64 x) :
    f64 r = .ofModel (Float.Model.pack x) := by
  show Float.ofModel (Float.Model.pack (UnpackedFloat.unpack F64 r)) = _
  have : Float.Model.pack (UnpackedFloat.unpack F64 r) = Float.Model.pack x := by
    show Float.Model.mk (UInt64.ofBitVec _) _ = Float.Model.mk (UInt64.ofBitVec _) _
    congr 2
  rw [this]
theorem f32_is {r : BitVec 32} {x : UnpackedFloat} (h : UnpackedFloat.pack F32 (UnpackedFloat.unpack F32 r) = UnpackedFloat.pack F32 x) :
    f32 r = .ofModel (Float32.Model.pack x) := by
  show Float32.ofModel (Float32.Model.pack (UnpackedFloat.unpack F32 r)) = _
  have : Float32.Model.pack (UnpackedFloat.unpack F32 r) = Float32.Model.pack x := by
    show Float32.Model.mk (UInt32.ofBitVec _) _ = Float32.Model.mk (UInt32.ofBitVec _) _
    congr 2
  rw [this]

theorem is_true (b : Bool) : b = @decide (b = true) (instDecidableEqBool b true) := by cases b <;> rfl
/-- (Lean v4.33.1 decides `<` on a `Float` by what decides it on its model.) -/
theorem is_true_there {b : Bool} {d : Decidable (b = true)} : b = @decide (@decide (b = true) d = true) (instDecidableEqBool _ true) := by
  rw [← is_true]
  cases b
  · exact (decide_eq_false Bool.false_ne_true).symm
  · exact (decide_eq_true rfl).symm

theorem lean_float_add_right (cpu : Cpu) (a b : BitVec 64) :
    ∃ r, lean_float_add cpu a b = some r ∧ f64 r = Float.add (f64 a) (f64 b) :=
  ⟨_, rfl, (f64_is (Bits.pack_of ..)).trans (by rw [← unpack64, ← unpack64]; rfl)⟩
theorem lean_float_sub_right (cpu : Cpu) (a b : BitVec 64) :
    ∃ r, lean_float_sub cpu a b = some r ∧ f64 r = Float.sub (f64 a) (f64 b) :=
  ⟨_, rfl, (f64_is (Bits.pack_of ..)).trans (by rw [← unpack64, ← unpack64]; rfl)⟩
theorem lean_float_mul_right (cpu : Cpu) (a b : BitVec 64) :
    ∃ r, lean_float_mul cpu a b = some r ∧ f64 r = Float.mul (f64 a) (f64 b) :=
  ⟨_, rfl, (f64_is (Bits.pack_of ..)).trans (by rw [← unpack64, ← unpack64]; rfl)⟩
theorem lean_float_div_right (cpu : Cpu) (a b : BitVec 64) :
    ∃ r, lean_float_div cpu a b = some r ∧ f64 r = Float.div (f64 a) (f64 b) :=
  ⟨_, rfl, (f64_is (Bits.pack_of ..)).trans (by rw [← unpack64, ← unpack64]; rfl)⟩
theorem lean_float_negate_right (a : BitVec 64) : ∃ r, lean_float_negate a = some r ∧ f64 r = Float.neg (f64 a) :=
  ⟨_, rfl, (f64_is (congrArg _ (Bits.neg_right (s := F64) a))).trans (by rw [← unpack64]; rfl)⟩
theorem lean_float_beq_right (a b : BitVec 64) : lean_float_beq a b = some (bit (Float.beq (f64 a) (f64 b))) :=
  congrArg some ((Bits.beq_right (s := F64) a b).trans (by rw [← unpack64, ← unpack64]; rfl))
theorem lean_float_decLt_right (a b : BitVec 64) : lean_float_decLt a b = some (bit (@decide _ (Float.decLt (f64 a) (f64 b)))) :=
  congrArg some ((Bits.lt_right (s := F64) a b).trans (by rw [← unpack64, ← unpack64]; exact congrArg bit is_true_there))
theorem lean_float_decLe_right (a b : BitVec 64) : lean_float_decLe a b = some (bit (@decide _ (Float.decLe (f64 a) (f64 b)))) :=
  congrArg some ((Bits.le_right (s := F64) a b).trans (by rw [← unpack64, ← unpack64]; exact congrArg bit is_true_there))
theorem lean_float_minimum_right (cpu : Cpu) (a b : BitVec 64) :
    ∃ r, lean_float_minimum cpu a b = some r ∧ f64 r = Float.minimum (f64 a) (f64 b) :=
  ⟨_, rfl, (f64_is (congrArg _ (Bits.min_right (s := F64) cpu a b))).trans (by rw [← unpack64, ← unpack64]; rfl)⟩
theorem lean_float_maximum_right (cpu : Cpu) (a b : BitVec 64) :
    ∃ r, lean_float_maximum cpu a b = some r ∧ f64 r = Float.maximum (f64 a) (f64 b) :=
  ⟨_, rfl, (f64_is (congrArg _ (Bits.max_right (s := F64) cpu a b))).trans (by rw [← unpack64, ← unpack64]; rfl)⟩
theorem lean_float_minimum_number_right (cpu : Cpu) (a b : BitVec 64) :
    ∃ r, lean_float_minimum_number cpu a b = some r ∧ f64 r = Float.minimumNumber (f64 a) (f64 b) :=
  ⟨_, rfl, (f64_is (congrArg _ (Bits.minNumber_right (s := F64) cpu a b))).trans (by rw [← unpack64, ← unpack64]; rfl)⟩
theorem lean_float_maximum_number_right (cpu : Cpu) (a b : BitVec 64) :
    ∃ r, lean_float_maximum_number cpu a b = some r ∧ f64 r = Float.maximumNumber (f64 a) (f64 b) :=
  ⟨_, rfl, (f64_is (congrArg _ (Bits.maxNumber_right (s := F64) cpu a b))).trans (by rw [← unpack64, ← unpack64]; rfl)⟩
theorem lean_float_to_bits_right (a : BitVec 64) : lean_float_to_bits a = some (Float.toBits (f64 a)).toBitVec :=
  congrArg some ((Bits.uno (s := F64) a _ _).trans (Bits.pack_unpack (s := F64) a).symm)
theorem lean_float_of_bits_right (a : UInt64) : ∃ r, lean_float_of_bits a.toBitVec = some r ∧ f64 r = Float.ofBits a := by
  refine ⟨_, rfl, ?_⟩
  show f64 (select (fcmpUno F64 a.toBitVec a.toBitVec) (packedNaN F64) a.toBitVec) = f64 a.toBitVec
  rw [Bits.uno (s := F64)]
  split
  · next h => exact f64_is (x := UnpackedFloat.unpack F64 a.toBitVec) (by rw [Bits.same_none (s := F64) Bits.isNone_packed h])
  · rfl
theorem lean_float32_add_right (cpu : Cpu) (a b : BitVec 32) :
    ∃ r, lean_float32_add cpu a b = some r ∧ f32 r = Float32.add (f32 a) (f32 b) :=
  ⟨_, rfl, (f32_is (Bits.pack_of ..)).trans (by rw [← unpack32, ← unpack32]; rfl)⟩
theorem lean_float32_sub_right (cpu : Cpu) (a b : BitVec 32) :
    ∃ r, lean_float32_sub cpu a b = some r ∧ f32 r = Float32.sub (f32 a) (f32 b) :=
  ⟨_, rfl, (f32_is (Bits.pack_of ..)).trans (by rw [← unpack32, ← unpack32]; rfl)⟩
theorem lean_float32_mul_right (cpu : Cpu) (a b : BitVec 32) :
    ∃ r, lean_float32_mul cpu a b = some r ∧ f32 r = Float32.mul (f32 a) (f32 b) :=
  ⟨_, rfl, (f32_is (Bits.pack_of ..)).trans (by rw [← unpack32, ← unpack32]; rfl)⟩
theorem lean_float32_div_right (cpu : Cpu) (a b : BitVec 32) :
    ∃ r, lean_float32_div cpu a b = some r ∧ f32 r = Float32.div (f32 a) (f32 b) :=
  ⟨_, rfl, (f32_is (Bits.pack_of ..)).trans (by rw [← unpack32, ← unpack32]; rfl)⟩
theorem lean_float32_negate_right (a : BitVec 32) : ∃ r, lean_float32_negate a = some r ∧ f32 r = Float32.neg (f32 a) :=
  ⟨_, rfl, (f32_is (congrArg _ (Bits.neg_right (s := F32) a))).trans (by rw [← unpack32]; rfl)⟩
theorem lean_float32_beq_right (a b : BitVec 32) : lean_float32_beq a b = some (bit (Float32.beq (f32 a) (f32 b))) :=
  congrArg some ((Bits.beq_right (s := F32) a b).trans (by rw [← unpack32, ← unpack32]; rfl))
theorem lean_float32_decLt_right (a b : BitVec 32) : lean_float32_decLt a b = some (bit (@decide _ (Float32.decLt (f32 a) (f32 b)))) :=
  congrArg some ((Bits.lt_right (s := F32) a b).trans (by rw [← unpack32, ← unpack32]; exact congrArg bit is_true_there))
theorem lean_float32_decLe_right (a b : BitVec 32) : lean_float32_decLe a b = some (bit (@decide _ (Float32.decLe (f32 a) (f32 b)))) :=
  congrArg some ((Bits.le_right (s := F32) a b).trans (by rw [← unpack32, ← unpack32]; exact congrArg bit is_true_there))
theorem lean_float32_minimum_right (cpu : Cpu) (a b : BitVec 32) :
    ∃ r, lean_float32_minimum cpu a b = some r ∧ f32 r = Float32.minimum (f32 a) (f32 b) :=
  ⟨_, rfl, (f32_is (congrArg _ (Bits.min_right (s := F32) cpu a b))).trans (by rw [← unpack32, ← unpack32]; rfl)⟩
theorem lean_float32_maximum_right (cpu : Cpu) (a b : BitVec 32) :
    ∃ r, lean_float32_maximum cpu a b = some r ∧ f32 r = Float32.maximum (f32 a) (f32 b) :=
  ⟨_, rfl, (f32_is (congrArg _ (Bits.max_right (s := F32) cpu a b))).trans (by rw [← unpack32, ← unpack32]; rfl)⟩
theorem lean_float32_minimum_number_right (cpu : Cpu) (a b : BitVec 32) :
    ∃ r, lean_float32_minimum_number cpu a b = some r ∧ f32 r = Float32.minimumNumber (f32 a) (f32 b) :=
  ⟨_, rfl, (f32_is (congrArg _ (Bits.minNumber_right (s := F32) cpu a b))).trans (by rw [← unpack32, ← unpack32]; rfl)⟩
theorem lean_float32_maximum_number_right (cpu : Cpu) (a b : BitVec 32) :
    ∃ r, lean_float32_maximum_number cpu a b = some r ∧ f32 r = Float32.maximumNumber (f32 a) (f32 b) :=
  ⟨_, rfl, (f32_is (congrArg _ (Bits.maxNumber_right (s := F32) cpu a b))).trans (by rw [← unpack32, ← unpack32]; rfl)⟩
theorem lean_float32_to_bits_right (a : BitVec 32) : lean_float32_to_bits a = some (Float32.toBits (f32 a)).toBitVec :=
  congrArg some ((Bits.uno (s := F32) a _ _).trans (Bits.pack_unpack (s := F32) a).symm)
theorem lean_float32_of_bits_right (a : UInt32) : ∃ r, lean_float32_of_bits a.toBitVec = some r ∧ f32 r = Float32.ofBits a := by
  refine ⟨_, rfl, ?_⟩
  show f32 (select (fcmpUno F32 a.toBitVec a.toBitVec) (packedNaN F32) a.toBitVec) = f32 a.toBitVec
  rw [Bits.uno (s := F32)]
  split
  · next h => exact f32_is (x := UnpackedFloat.unpack F32 a.toBitVec) (by rw [Bits.same_none (s := F32) Bits.isNone_packed h])
  · rfl

/-- To the other format: the number of that one nearest to it, as C's cast has it. (Lean has no definition of these two.) -/
def nearest32 (x : Float) : Float32 := match x.toModel.unpack with
  | .notANumber => .nan
  | .finite g m e _ => .ofModel (.pack (round F32 g m e))
  | y => .ofModel (.pack y)
def nearest64 (x : Float32) : Float := match x.toModel.unpack with
  | .notANumber => .nan
  | .finite g m e _ => .ofModel (.pack (round F64 g m e))
  | y => .ofModel (.pack y)

theorem lean_float_to_float32_right (cpu : Cpu) (a : BitVec 64) : ∃ r, lean_float_to_float32 cpu a = some r ∧ f32 r = nearest32 (f64 a) := by
  refine ⟨_, rfl, ?_⟩
  show f32 (toFormat F64 F32 cpu "fdemote" a) = _
  rw [nearest32, unpack64, toFormat]
  cases UnpackedFloat.unpack F64 a with
  | notANumber => exact f32_is (x := .notANumber) (by rw [Bits.unpack_none (s := F32) (cpu.is_none ..)])
  | infinity g => exact f32_is (Bits.pack_unpack_pack (s := F32) _)
  | zero g => exact f32_is (Bits.pack_unpack_pack (s := F32) _)
  | finite g m e p => exact f32_is (Bits.pack_unpack_pack (s := F32) _)
theorem lean_float32_to_float_right (cpu : Cpu) (a : BitVec 32) : ∃ r, lean_float32_to_float cpu a = some r ∧ f64 r = nearest64 (f32 a) := by
  refine ⟨_, rfl, ?_⟩
  show f64 (toFormat F32 F64 cpu "fpromote" a) = _
  rw [nearest64, unpack32, toFormat]
  cases UnpackedFloat.unpack F32 a with
  | notANumber => exact f64_is (x := .notANumber) (by rw [Bits.unpack_none (s := F64) (cpu.is_none ..)])
  | infinity g => exact f64_is (Bits.pack_unpack_pack (s := F64) _)
  | zero g => exact f64_is (Bits.pack_unpack_pack (s := F64) _)
  | finite g m e p => exact f64_is (Bits.pack_unpack_pack (s := F64) _)

/-! ### Between floating-point numbers and words -/

theorem bias64 : 65 < F64.exponentBias := by decide
theorem bias32 : 65 < F32.exponentBias := by decide

theorem clamp_int8 (x : UnpackedFloat) : (UnpackedFloat.toInt8 x).toBitVec = Bits.clamped 8 (x.toInt (-2 ^ (8 - 1)) (2 ^ (8 - 1) - 1)) := by
  have : ∀ i, (Int8.ofIntClamp i).toBitVec = Bits.clamped 8 i := fun i => by
    have h1 : Int8.minValue.toInt = -2 ^ (8 - 1) := Int8.toInt_minValue
    have h2 : Int8.maxValue.toInt = 2 ^ (8 - 1) - 1 := Int8.toInt_maxValue
    rw [Int8.ofIntClamp, Bits.clamped]
    split
    · next h3 =>
      rw [h1] at h3
      rw [if_pos h3]
      split
      · next h4 => rw [h2] at h4; rw [if_pos h4]; rfl
      · next h4 => rw [h2] at h4; rw [if_neg h4]; rfl
    · next h3 => rw [h1] at h3; rw [if_neg h3]; rfl
  exact this _
theorem clamp_int16 (x : UnpackedFloat) : (UnpackedFloat.toInt16 x).toBitVec = Bits.clamped 16 (x.toInt (-2 ^ (16 - 1)) (2 ^ (16 - 1) - 1)) := by
  have : ∀ i, (Int16.ofIntClamp i).toBitVec = Bits.clamped 16 i := fun i => by
    have h1 : Int16.minValue.toInt = -2 ^ (16 - 1) := Int16.toInt_minValue
    have h2 : Int16.maxValue.toInt = 2 ^ (16 - 1) - 1 := Int16.toInt_maxValue
    rw [Int16.ofIntClamp, Bits.clamped]
    split
    · next h3 =>
      rw [h1] at h3
      rw [if_pos h3]
      split
      · next h4 => rw [h2] at h4; rw [if_pos h4]; rfl
      · next h4 => rw [h2] at h4; rw [if_neg h4]; rfl
    · next h3 => rw [h1] at h3; rw [if_neg h3]; rfl
  exact this _
theorem clamp_int32 (x : UnpackedFloat) : (UnpackedFloat.toInt32 x).toBitVec = Bits.clamped 32 (x.toInt (-2 ^ (32 - 1)) (2 ^ (32 - 1) - 1)) := by
  have : ∀ i, (Int32.ofIntClamp i).toBitVec = Bits.clamped 32 i := fun i => by
    have h1 : Int32.minValue.toInt = -2 ^ (32 - 1) := Int32.toInt_minValue
    have h2 : Int32.maxValue.toInt = 2 ^ (32 - 1) - 1 := Int32.toInt_maxValue
    rw [Int32.ofIntClamp, Bits.clamped]
    split
    · next h3 =>
      rw [h1] at h3
      rw [if_pos h3]
      split
      · next h4 => rw [h2] at h4; rw [if_pos h4]; rfl
      · next h4 => rw [h2] at h4; rw [if_neg h4]; rfl
    · next h3 => rw [h1] at h3; rw [if_neg h3]; rfl
  exact this _
theorem clamp_int64 (x : UnpackedFloat) : (UnpackedFloat.toInt64 x).toBitVec = Bits.clamped 64 (x.toInt (-2 ^ (64 - 1)) (2 ^ (64 - 1) - 1)) := by
  have : ∀ i, (Int64.ofIntClamp i).toBitVec = Bits.clamped 64 i := fun i => by
    have h1 : Int64.minValue.toInt = -2 ^ (64 - 1) := Int64.toInt_minValue
    have h2 : Int64.maxValue.toInt = 2 ^ (64 - 1) - 1 := Int64.toInt_maxValue
    rw [Int64.ofIntClamp, Bits.clamped]
    split
    · next h3 =>
      rw [h1] at h3
      rw [if_pos h3]
      split
      · next h4 => rw [h2] at h4; rw [if_pos h4]; rfl
      · next h4 => rw [h2] at h4; rw [if_neg h4]; rfl
    · next h3 => rw [h1] at h3; rw [if_neg h3]; rfl
  exact this _
theorem clamp_isize (h : System.Platform.numBits = 64) (x : UnpackedFloat) :
    (UnpackedFloat.toISize x).toBitVec.cast h = Bits.clamped 64 (x.toInt (-2 ^ (64 - 1)) (2 ^ (64 - 1) - 1)) := by
  have hb : ∀ i, (ISize.ofIntClamp i).toBitVec = Bits.clamped System.Platform.numBits i := fun i => by
    have h1 := ISize.toInt_minValue
    have h2 := ISize.toInt_maxValue
    rw [ISize.ofIntClamp, Bits.clamped]
    split
    · next h3 =>
      rw [h1] at h3
      rw [if_pos h3]
      split
      · next h4 => rw [h2] at h4; rw [if_pos h4]; rfl
      · next h4 => rw [h2] at h4; rw [if_neg h4]; exact ISize.toBitVec_maxValue
    · next h3 => rw [h1] at h3; rw [if_neg h3]; exact ISize.toBitVec_minValue
  show (ISize.ofIntClamp (x.toInt ISize.minValue.toInt ISize.maxValue.toInt)).toBitVec.cast h = _
  rw [hb, ISize.toInt_minValue, ISize.toInt_maxValue]
  exact (width0 (fun w => Bits.clamped w (x.toInt (-2 ^ (w - 1)) (2 ^ (w - 1) - 1))) h).symm
/-- (Lean v4.33.1's `UInt8.ofNatClamp` chooses between two words, and not `BitVec.ofNatClamp` for it.) -/
theorem clamp8 (n : Nat) : (UInt8.ofNatClamp n).toBitVec = BitVec.ofNatClamp 8 n := by
  rw [UInt8.ofNatClamp, BitVec.ofNatClamp]
  by_cases h : n < 2 ^ 8
  · rw [dif_pos h, dif_pos (show n < UInt8.size from h)]; rfl
  · rw [dif_neg h, dif_neg (show ¬ n < UInt8.size from h)]; rfl
theorem clamp16 (n : Nat) : (UInt16.ofNatClamp n).toBitVec = BitVec.ofNatClamp 16 n := by
  rw [UInt16.ofNatClamp, BitVec.ofNatClamp]
  by_cases h : n < 2 ^ 16
  · rw [dif_pos h, dif_pos (show n < UInt16.size from h)]; rfl
  · rw [dif_neg h, dif_neg (show ¬ n < UInt16.size from h)]; rfl
theorem clamp32 (n : Nat) : (UInt32.ofNatClamp n).toBitVec = BitVec.ofNatClamp 32 n := by
  rw [UInt32.ofNatClamp, BitVec.ofNatClamp]
  by_cases h : n < 2 ^ 32
  · rw [dif_pos h, dif_pos (show n < UInt32.size from h)]; rfl
  · rw [dif_neg h, dif_neg (show ¬ n < UInt32.size from h)]; rfl
theorem clamp64 (n : Nat) : (UInt64.ofNatClamp n).toBitVec = BitVec.ofNatClamp 64 n := by
  rw [UInt64.ofNatClamp, BitVec.ofNatClamp]
  by_cases h : n < 2 ^ 64
  · rw [dif_pos h, dif_pos (show n < UInt64.size from h)]; rfl
  · rw [dif_neg h, dif_neg (show ¬ n < UInt64.size from h)]; rfl
theorem clampSize (n : Nat) : (USize.ofNatClamp n).toBitVec = BitVec.ofNatClamp System.Platform.numBits n := by
  rw [USize.ofNatClamp, BitVec.ofNatClamp]
  by_cases h : n < 2 ^ System.Platform.numBits
  · rw [dif_pos h, dif_pos (show n < USize.size from h)]; rfl
  · rw [dif_neg h, dif_neg (show ¬ n < USize.size from h)]; rfl

theorem clamp_usize (h : System.Platform.numBits = 64) (x : UnpackedFloat) :
    (UnpackedFloat.toUSize x).toBitVec.cast h = BitVec.ofNatClamp 64 (x.toInt 0 (((2 ^ 64 : Nat) : Int) - 1)).toNat := by
  rw [UnpackedFloat.toUSize, clampSize]
  exact (width0 (fun w => BitVec.ofNatClamp w (x.toInt 0 (((2 ^ w : Nat) : Int) - 1)).toNat) h).symm
theorem word_usize (h : System.Platform.numBits = 64) (a : USize) : (a.toBitVec.cast h).toNat = a.toNat := by rw [BitVec.toNat_cast]; rfl
theorem word_isize (h : System.Platform.numBits = 64) (a : ISize) : (a.toBitVec.cast h).toInt = a.toInt :=
  width1' (fun _ a => a.toInt) h a.toBitVec
theorem index_usize (h : System.Platform.numBits = 64) (i : USize) : BitVec.ofNat 64 i.toNat = i.toBitVec.cast h := by
  rw [← word_usize h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lean_float_to_uint8_right (v : BitVec 64) :
    lean_float_to_uint8 v = some ((Float.toUInt8 (f64 v)).toBitVec) := by
  rw [lean_float_to_uint8]
  refine congrArg some ?_
  show toUint F64 8 v = _
  rw [Bits.toU_right (s := F64), ← unpack64]
  exact (clamp8 _).symm
theorem lean_uint8_to_float_right (a : UInt8) :
    ∃ r, lean_uint8_to_float (a.toBitVec) = some r ∧ f64 r = UInt8.toFloat a := by
  refine ⟨_, rfl, (f64_is ((congrArg _ (congrArg _ (Bits.ofU_right (s := F64) bias64 (by decide) _))).trans (Bits.pack_unpack_pack (s := F64) _))).trans ?_⟩
  rfl
theorem lean_float_to_uint16_right (v : BitVec 64) :
    lean_float_to_uint16 v = some ((Float.toUInt16 (f64 v)).toBitVec) := by
  rw [lean_float_to_uint16]
  refine congrArg some ?_
  show toUint F64 16 v = _
  rw [Bits.toU_right (s := F64), ← unpack64]
  exact (clamp16 _).symm
theorem lean_uint16_to_float_right (a : UInt16) :
    ∃ r, lean_uint16_to_float (a.toBitVec) = some r ∧ f64 r = UInt16.toFloat a := by
  refine ⟨_, rfl, (f64_is ((congrArg _ (congrArg _ (Bits.ofU_right (s := F64) bias64 (by decide) _))).trans (Bits.pack_unpack_pack (s := F64) _))).trans ?_⟩
  rfl
theorem lean_float_to_uint32_right (v : BitVec 64) :
    lean_float_to_uint32 v = some ((Float.toUInt32 (f64 v)).toBitVec) := by
  rw [lean_float_to_uint32]
  refine congrArg some ?_
  show toUint F64 32 v = _
  rw [Bits.toU_right (s := F64), ← unpack64]
  exact (clamp32 _).symm
theorem lean_uint32_to_float_right (a : UInt32) :
    ∃ r, lean_uint32_to_float (a.toBitVec) = some r ∧ f64 r = UInt32.toFloat a := by
  refine ⟨_, rfl, (f64_is ((congrArg _ (congrArg _ (Bits.ofU_right (s := F64) bias64 (by decide) _))).trans (Bits.pack_unpack_pack (s := F64) _))).trans ?_⟩
  rfl
theorem lean_float_to_uint64_right (v : BitVec 64) :
    lean_float_to_uint64 v = some ((Float.toUInt64 (f64 v)).toBitVec) := by
  rw [lean_float_to_uint64]
  refine congrArg some ?_
  show toUint F64 64 v = _
  rw [Bits.toU_right (s := F64), ← unpack64]
  exact (clamp64 _).symm
theorem lean_uint64_to_float_right (a : UInt64) :
    ∃ r, lean_uint64_to_float (a.toBitVec) = some r ∧ f64 r = UInt64.toFloat a := by
  refine ⟨_, rfl, (f64_is ((congrArg _ (congrArg _ (Bits.ofU_right (s := F64) bias64 (Nat.le_refl _) _))).trans (Bits.pack_unpack_pack (s := F64) _))).trans ?_⟩
  rfl
theorem lean_float_to_usize_right (h : System.Platform.numBits = 64) (v : BitVec 64) :
    lean_float_to_usize v = some ((Float.toUSize (f64 v)).toBitVec.cast h) := by
  rw [lean_float_to_usize]
  refine congrArg some ?_
  show toUint F64 64 v = _
  rw [Bits.toU_right (s := F64), ← unpack64]
  exact (clamp_usize h _).symm
theorem lean_usize_to_float_right (h : System.Platform.numBits = 64) (a : USize) :
    ∃ r, lean_usize_to_float (a.toBitVec.cast h) = some r ∧ f64 r = USize.toFloat a := by
  refine ⟨_, rfl, (f64_is ((congrArg _ (congrArg _ (Bits.ofU_right (s := F64) bias64 (Nat.le_refl _) _))).trans (Bits.pack_unpack_pack (s := F64) _))).trans ?_⟩
  rw [word_usize h a]; rfl
theorem lean_float_to_int8_right (v : BitVec 64) :
    lean_float_to_int8 v = some ((f64 v).toModel.toInt8.toBitVec) := by
  rw [lean_float_to_int8]
  refine congrArg some ?_
  show toSint F64 8 v = _
  rw [Bits.toS_right (s := F64) 8 (by decide), ← unpack64]
  exact (clamp_int8 _).symm
theorem lean_int8_to_float_right (a : Int8) :
    ∃ r, lean_int8_to_float (a.toBitVec) = some r ∧ f64 r = .ofModel (.ofInt8 a) := by
  refine ⟨_, rfl, (f64_is ((congrArg _ (congrArg _ (Bits.ofS_right (s := F64) bias64 (by decide) _))).trans (Bits.pack_unpack_pack (s := F64) _))).trans ?_⟩
  rfl
theorem lean_float_to_int16_right (v : BitVec 64) :
    lean_float_to_int16 v = some ((f64 v).toModel.toInt16.toBitVec) := by
  rw [lean_float_to_int16]
  refine congrArg some ?_
  show toSint F64 16 v = _
  rw [Bits.toS_right (s := F64) 16 (by decide), ← unpack64]
  exact (clamp_int16 _).symm
theorem lean_int16_to_float_right (a : Int16) :
    ∃ r, lean_int16_to_float (a.toBitVec) = some r ∧ f64 r = .ofModel (.ofInt16 a) := by
  refine ⟨_, rfl, (f64_is ((congrArg _ (congrArg _ (Bits.ofS_right (s := F64) bias64 (by decide) _))).trans (Bits.pack_unpack_pack (s := F64) _))).trans ?_⟩
  rfl
theorem lean_float_to_int32_right (v : BitVec 64) :
    lean_float_to_int32 v = some ((f64 v).toModel.toInt32.toBitVec) := by
  rw [lean_float_to_int32]
  refine congrArg some ?_
  show toSint F64 32 v = _
  rw [Bits.toS_right (s := F64) 32 (by decide), ← unpack64]
  exact (clamp_int32 _).symm
theorem lean_int32_to_float_right (a : Int32) :
    ∃ r, lean_int32_to_float (a.toBitVec) = some r ∧ f64 r = .ofModel (.ofInt32 a) := by
  refine ⟨_, rfl, (f64_is ((congrArg _ (congrArg _ (Bits.ofS_right (s := F64) bias64 (by decide) _))).trans (Bits.pack_unpack_pack (s := F64) _))).trans ?_⟩
  rfl
theorem lean_float_to_int64_right (v : BitVec 64) :
    lean_float_to_int64 v = some ((f64 v).toModel.toInt64.toBitVec) := by
  rw [lean_float_to_int64]
  refine congrArg some ?_
  show toSint F64 64 v = _
  rw [Bits.toS_right (s := F64) 64 (by decide), ← unpack64]
  exact (clamp_int64 _).symm
theorem lean_int64_to_float_right (a : Int64) :
    ∃ r, lean_int64_to_float (a.toBitVec) = some r ∧ f64 r = .ofModel (.ofInt64 a) := by
  refine ⟨_, rfl, (f64_is ((congrArg _ (congrArg _ (Bits.ofS_right (s := F64) bias64 (Nat.le_refl _) _))).trans (Bits.pack_unpack_pack (s := F64) _))).trans ?_⟩
  rfl
theorem lean_float_to_isize_right (h : System.Platform.numBits = 64) (v : BitVec 64) :
    lean_float_to_isize v = some ((f64 v).toModel.toISize.toBitVec.cast h) := by
  rw [lean_float_to_isize]
  refine congrArg some ?_
  show toSint F64 64 v = _
  rw [Bits.toS_right (s := F64) 64 (by decide), ← unpack64]
  exact (clamp_isize h _).symm
theorem lean_isize_to_float_right (h : System.Platform.numBits = 64) (a : ISize) :
    ∃ r, lean_isize_to_float (a.toBitVec.cast h) = some r ∧ f64 r = .ofModel (.ofISize a) := by
  refine ⟨_, rfl, (f64_is ((congrArg _ (congrArg _ (Bits.ofS_right (s := F64) bias64 (Nat.le_refl _) _))).trans (Bits.pack_unpack_pack (s := F64) _))).trans ?_⟩
  rw [word_isize h a]; rfl
theorem lean_float32_to_uint8_right (v : BitVec 32) :
    lean_float32_to_uint8 v = some ((Float32.toUInt8 (f32 v)).toBitVec) := by
  rw [lean_float32_to_uint8]
  refine congrArg some ?_
  show toUint F32 8 v = _
  rw [Bits.toU_right (s := F32), ← unpack32]
  exact (clamp8 _).symm
theorem lean_uint8_to_float32_right (a : UInt8) :
    ∃ r, lean_uint8_to_float32 (a.toBitVec) = some r ∧ f32 r = UInt8.toFloat32 a := by
  refine ⟨_, rfl, (f32_is ((congrArg _ (congrArg _ (Bits.ofU_right (s := F32) bias32 (by decide) _))).trans (Bits.pack_unpack_pack (s := F32) _))).trans ?_⟩
  rfl
theorem lean_float32_to_uint16_right (v : BitVec 32) :
    lean_float32_to_uint16 v = some ((Float32.toUInt16 (f32 v)).toBitVec) := by
  rw [lean_float32_to_uint16]
  refine congrArg some ?_
  show toUint F32 16 v = _
  rw [Bits.toU_right (s := F32), ← unpack32]
  exact (clamp16 _).symm
theorem lean_uint16_to_float32_right (a : UInt16) :
    ∃ r, lean_uint16_to_float32 (a.toBitVec) = some r ∧ f32 r = UInt16.toFloat32 a := by
  refine ⟨_, rfl, (f32_is ((congrArg _ (congrArg _ (Bits.ofU_right (s := F32) bias32 (by decide) _))).trans (Bits.pack_unpack_pack (s := F32) _))).trans ?_⟩
  rfl
theorem lean_float32_to_uint32_right (v : BitVec 32) :
    lean_float32_to_uint32 v = some ((Float32.toUInt32 (f32 v)).toBitVec) := by
  rw [lean_float32_to_uint32]
  refine congrArg some ?_
  show toUint F32 32 v = _
  rw [Bits.toU_right (s := F32), ← unpack32]
  exact (clamp32 _).symm
theorem lean_uint32_to_float32_right (a : UInt32) :
    ∃ r, lean_uint32_to_float32 (a.toBitVec) = some r ∧ f32 r = UInt32.toFloat32 a := by
  refine ⟨_, rfl, (f32_is ((congrArg _ (congrArg _ (Bits.ofU_right (s := F32) bias32 (by decide) _))).trans (Bits.pack_unpack_pack (s := F32) _))).trans ?_⟩
  rfl
theorem lean_float32_to_uint64_right (v : BitVec 32) :
    lean_float32_to_uint64 v = some ((Float32.toUInt64 (f32 v)).toBitVec) := by
  rw [lean_float32_to_uint64]
  refine congrArg some ?_
  show toUint F32 64 v = _
  rw [Bits.toU_right (s := F32), ← unpack32]
  exact (clamp64 _).symm
theorem lean_uint64_to_float32_right (a : UInt64) :
    ∃ r, lean_uint64_to_float32 (a.toBitVec) = some r ∧ f32 r = UInt64.toFloat32 a := by
  refine ⟨_, rfl, (f32_is ((congrArg _ (congrArg _ (Bits.ofU_right (s := F32) bias32 (Nat.le_refl _) _))).trans (Bits.pack_unpack_pack (s := F32) _))).trans ?_⟩
  rfl
theorem lean_float32_to_usize_right (h : System.Platform.numBits = 64) (v : BitVec 32) :
    lean_float32_to_usize v = some ((Float32.toUSize (f32 v)).toBitVec.cast h) := by
  rw [lean_float32_to_usize]
  refine congrArg some ?_
  show toUint F32 64 v = _
  rw [Bits.toU_right (s := F32), ← unpack32]
  exact (clamp_usize h _).symm
theorem lean_usize_to_float32_right (h : System.Platform.numBits = 64) (a : USize) :
    ∃ r, lean_usize_to_float32 (a.toBitVec.cast h) = some r ∧ f32 r = USize.toFloat32 a := by
  refine ⟨_, rfl, (f32_is ((congrArg _ (congrArg _ (Bits.ofU_right (s := F32) bias32 (Nat.le_refl _) _))).trans (Bits.pack_unpack_pack (s := F32) _))).trans ?_⟩
  rw [word_usize h a]; rfl
theorem lean_float32_to_int8_right (v : BitVec 32) :
    lean_float32_to_int8 v = some ((f32 v).toModel.toInt8.toBitVec) := by
  rw [lean_float32_to_int8]
  refine congrArg some ?_
  show toSint F32 8 v = _
  rw [Bits.toS_right (s := F32) 8 (by decide), ← unpack32]
  exact (clamp_int8 _).symm
theorem lean_int8_to_float32_right (a : Int8) :
    ∃ r, lean_int8_to_float32 (a.toBitVec) = some r ∧ f32 r = .ofModel (.ofInt8 a) := by
  refine ⟨_, rfl, (f32_is ((congrArg _ (congrArg _ (Bits.ofS_right (s := F32) bias32 (by decide) _))).trans (Bits.pack_unpack_pack (s := F32) _))).trans ?_⟩
  rfl
theorem lean_float32_to_int16_right (v : BitVec 32) :
    lean_float32_to_int16 v = some ((f32 v).toModel.toInt16.toBitVec) := by
  rw [lean_float32_to_int16]
  refine congrArg some ?_
  show toSint F32 16 v = _
  rw [Bits.toS_right (s := F32) 16 (by decide), ← unpack32]
  exact (clamp_int16 _).symm
theorem lean_int16_to_float32_right (a : Int16) :
    ∃ r, lean_int16_to_float32 (a.toBitVec) = some r ∧ f32 r = .ofModel (.ofInt16 a) := by
  refine ⟨_, rfl, (f32_is ((congrArg _ (congrArg _ (Bits.ofS_right (s := F32) bias32 (by decide) _))).trans (Bits.pack_unpack_pack (s := F32) _))).trans ?_⟩
  rfl
theorem lean_float32_to_int32_right (v : BitVec 32) :
    lean_float32_to_int32 v = some ((f32 v).toModel.toInt32.toBitVec) := by
  rw [lean_float32_to_int32]
  refine congrArg some ?_
  show toSint F32 32 v = _
  rw [Bits.toS_right (s := F32) 32 (by decide), ← unpack32]
  exact (clamp_int32 _).symm
theorem lean_int32_to_float32_right (a : Int32) :
    ∃ r, lean_int32_to_float32 (a.toBitVec) = some r ∧ f32 r = .ofModel (.ofInt32 a) := by
  refine ⟨_, rfl, (f32_is ((congrArg _ (congrArg _ (Bits.ofS_right (s := F32) bias32 (by decide) _))).trans (Bits.pack_unpack_pack (s := F32) _))).trans ?_⟩
  rfl
theorem lean_float32_to_int64_right (v : BitVec 32) :
    lean_float32_to_int64 v = some ((f32 v).toModel.toInt64.toBitVec) := by
  rw [lean_float32_to_int64]
  refine congrArg some ?_
  show toSint F32 64 v = _
  rw [Bits.toS_right (s := F32) 64 (by decide), ← unpack32]
  exact (clamp_int64 _).symm
theorem lean_int64_to_float32_right (a : Int64) :
    ∃ r, lean_int64_to_float32 (a.toBitVec) = some r ∧ f32 r = .ofModel (.ofInt64 a) := by
  refine ⟨_, rfl, (f32_is ((congrArg _ (congrArg _ (Bits.ofS_right (s := F32) bias32 (Nat.le_refl _) _))).trans (Bits.pack_unpack_pack (s := F32) _))).trans ?_⟩
  rfl
theorem lean_float32_to_isize_right (h : System.Platform.numBits = 64) (v : BitVec 32) :
    lean_float32_to_isize v = some ((f32 v).toModel.toISize.toBitVec.cast h) := by
  rw [lean_float32_to_isize]
  refine congrArg some ?_
  show toSint F32 64 v = _
  rw [Bits.toS_right (s := F32) 64 (by decide), ← unpack32]
  exact (clamp_isize h _).symm
theorem lean_isize_to_float32_right (h : System.Platform.numBits = 64) (a : ISize) :
    ∃ r, lean_isize_to_float32 (a.toBitVec.cast h) = some r ∧ f32 r = .ofModel (.ofISize a) := by
  refine ⟨_, rfl, (f32_is ((congrArg _ (congrArg _ (Bits.ofS_right (s := F32) bias32 (Nat.le_refl _) _))).trans (Bits.pack_unpack_pack (s := F32) _))).trans ?_⟩
  rw [word_isize h a]; rfl

end

/-! ### Arrays of bytes and of floating-point numbers

`IsBytes m a xs` says that the object at `a` is the byte array `xs`, `IsFloats` the same of an array of `Float`s. A function that changes one
gives another object only where somebody else holds it, and then as the runtime's functions, which copy it or grow it, say: these are
parameters here. What else is in memory stays as it is (`Only`). -/

section
theorem loadN_same {m m' : Mem} {p : Nat} : ∀ {n : Nat}, (∀ q, p ≤ q → q < p + n → m' q = m q) → loadN m' p n = loadN m p n
  | 0, _ => rfl
  | n + 1, h => by
    rw [loadN, loadN, h p (Nat.le_refl _) (by omega), loadN_same (n := n) (p := p + 1) (fun q h1 h2 => h q (by omega) (by omega))]

theorem loadN_lt (m : Mem) (p : Nat) : ∀ n, loadN m p n < 256 ^ n
  | 0 => by simp [loadN]
  | n + 1 => by
    have := loadN_lt m (p + 1) n
    have := (m p).isLt
    rw [loadN, Nat.pow_succ]; omega

theorem loadN_storeN (m : Mem) (p n v : Nat) : ∀ j i, i + j = n → loadN (storeN m p n v) (p + i) j = v / 256 ^ i % 256 ^ j
  | 0, i, _ => by simp [loadN, Nat.mod_one]
  | j + 1, i, h => by
    rw [loadN, show p + i + 1 = p + (i + 1) by omega, loadN_storeN m p n v j (i + 1) (by omega)]
    have : storeN m p n v (p + i) = BitVec.ofNat 8 (v / 256 ^ i) := by
      rw [storeN, if_pos (by omega), show p + i - p = i by omega]
    rw [this, BitVec.toNat_ofNat, Nat.pow_succ 256 i, ← Nat.div_div_eq_div_mul, Nat.pow_succ 256 j, Nat.mul_comm (256 ^ j) 256, Nat.mod_mul]

theorem loadN_stored (m : Mem) (p n v : Nat) : loadN (storeN m p n v) p n = v % 256 ^ n := by
  have := loadN_storeN m p n v n 0 (by omega)
  simpa using this

theorem storeN_away {m : Mem} {p n v q : Nat} (h : q < p ∨ p + n ≤ q) : storeN m p n v q = m q := by
  rw [storeN, if_neg (by omega)]

/-- An array of scalars of `k` bytes each at `a`, which `is` says are `xs`: how many at 8, room for how many at 16, and they from 24 on
(`lean_sarray_object`). It lies below 2^63, as all that a process has. -/
structure IsScalars (k : Nat) (is : BitVec (8 * k) → α) (m : Mem) (a : BitVec 64) (xs : Array α) : Prop where
  size : loadN m (a.toNat + 8) 8 = xs.size
  room : xs.size ≤ loadN m (a.toNat + 16) 8
  low : a.toNat + 24 + k * loadN m (a.toNat + 16) 8 ≤ 2 ^ 63
  elems : ∀ i (h : i < xs.size), is (BitVec.ofNat (8 * k) (loadN m (a.toNat + 24 + k * i) k)) = xs[i]

variable {k : Nat} {is : BitVec (8 * k) → α} {m : Mem} {a : BitVec 64} {xs : Array α}

/-- Nothing in memory is changed but the array's size and its elements: not its count, not how many it has room for, and nothing of
anybody else's. -/
def Only (k : Nat) (m m' : Mem) (a : BitVec 64) : Prop :=
  ∀ q, q < a.toNat + 8 ∨ a.toNat + 16 ≤ q ∧ q < a.toNat + 24 ∨ a.toNat + 24 + k * loadN m (a.toNat + 16) 8 ≤ q → m' q = m q

theorem at_head (h : IsScalars k is m a xs) {o : Nat} (ho : o ≤ 24) : (a.toNat + o) % 2 ^ 64 = a.toNat + o := by
  have := h.low
  rw [Nat.mod_eq_of_lt (by omega)]

theorem IsScalars.small (hk : 0 < k) (h : IsScalars k is m a xs) : xs.size < 2 ^ 63 := by
  have h1 := h.low
  have h2 := h.room
  have : loadN m (a.toNat + 16) 8 ≤ k * loadN m (a.toNat + 16) 8 := Nat.le_mul_of_pos_left _ hk
  omega

theorem load_size (h : IsScalars k is m a xs) : load 64 m a 8 = BitVec.ofNat 64 xs.size := by
  rw [load, at_head h (by decide), h.size]

theorem elem_low (h : IsScalars k is m a xs) {i : Nat} (hi : i < loadN m (a.toNat + 16) 8) : a.toNat + 24 + k * i + k ≤ 2 ^ 63 := by
  have h1 := h.low
  have : k * i + k ≤ k * loadN m (a.toNat + 16) 8 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hi
  omega

/-- The address of an element, as the code works it out. -/
def IsAt (k : Nat) (p a : BitVec 64) (i : Nat) : Prop := p.toNat = a.toNat + k * i

theorem get_right (h : IsScalars k is m a xs) {i : Nat} (hi : i < xs.size) {p : BitVec 64} (hp : IsAt k p a i) :
    is (load (8 * k) m p 24) = xs[i] := by
  have h1 := elem_low h (Nat.lt_of_lt_of_le hi h.room)
  rw [← h.elems i hi, load, hp, Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (by decide)]
  congr 3
  omega

/-- An element is what was stored there. -/
theorem elem_new (m : Mem) (p : Nat) (v : BitVec (8 * k)) : BitVec.ofNat (8 * k) (loadN (storeN m p k v.toNat) p k) = v := by
  have hv : v.toNat < 256 ^ k := by have := v.isLt; rwa [Nat.pow_mul] at this
  rw [loadN_stored, Nat.mod_eq_of_lt hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Any other one is what it was. -/
theorem elem_old (m : Mem) (p i j v : Nat) (hij : i ≠ j) : loadN (storeN m (p + k * i) k v) (p + k * j) k = loadN m (p + k * j) k := by
  refine loadN_same fun q h1 h2 => storeN_away ?_
  rcases Nat.lt_or_gt_of_ne hij with hl | hl
  · have : k * i + k ≤ k * j := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hl
    omega
  · have : k * j + k ≤ k * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hl
    omega

theorem stored (h : IsScalars k is m a xs) {i : Nat} (hr : i < loadN m (a.toNat + 16) 8) {p : BitVec 64} (hp : IsAt k p a i)
    (v : BitVec (8 * k)) : store m v p 24 = storeN m (a.toNat + 24 + k * i) k v.toNat := by
  have h1 := elem_low h hr
  rw [store, hp, Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (by decide)]
  congr 1; omega

theorem head_same (p i v o : Nat) (m : Mem) (ho : o + 8 ≤ 24) : loadN (storeN m (p + 24 + k * i) k v) (p + o) 8 = loadN m (p + o) 8 :=
  loadN_same fun q _ _ => storeN_away (by omega)

theorem room_of (hr : i < loadN m (a.toNat + 16) 8) : k * i + k ≤ k * loadN m (a.toNat + 16) 8 := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hr

theorem set_right (h : IsScalars k is m a xs) {i : Nat} (hi : i < xs.size) {p : BitVec 64} (hp : IsAt k p a i) (v : BitVec (8 * k)) :
    IsScalars k is (store m v p 24) a (xs.set i (is v) hi) ∧ Only k m (store m v p 24) a := by
  have hr := Nat.lt_of_lt_of_le hi h.room
  have hik := room_of (k := k) hr
  rw [stored h hr hp]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun q hq => storeN_away (by omega)⟩
  · rw [head_same _ _ _ 8 m (by decide), h.size, Array.size_set]
  · rw [head_same _ _ _ 16 m (by decide), Array.size_set]; exact h.room
  · rw [head_same _ _ _ 16 m (by decide)]; exact h.low
  · intro j hj
    have hj' : j < xs.size := by rwa [Array.size_set] at hj
    by_cases hij : i = j
    · subst hij
      rw [elem_new, Array.getElem_set_self]
    · rw [elem_old m _ i j _ hij, Array.getElem_set_ne hi hj' hij, h.elems j hj']

theorem push_right (h : IsScalars k is m a xs) (hr : xs.size < loadN m (a.toNat + 16) 8) {p : BitVec 64} (hp : IsAt k p a xs.size)
    (v : BitVec (8 * k)) :
    let m' := store (store m v p 24) (BitVec.ofNat 64 (xs.size + 1)) a 8
    IsScalars k is m' a (xs.push (is v)) ∧ Only k m m' a := by
  have hik := room_of (k := k) hr
  have hl := h.low
  have hc : loadN m (a.toNat + 16) 8 < 2 ^ 64 := loadN_lt m _ 8
  have hsz : (BitVec.ofNat 64 (xs.size + 1)).toNat = xs.size + 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha : (a.toNat + 8) % 2 ^ 64 = a.toNat + 8 := Nat.mod_eq_of_lt (by omega)
  simp only []
  rw [stored h hr hp, store, hsz, ha]
  show IsScalars k is (storeN _ (a.toNat + 8) 8 (xs.size + 1)) a _ ∧ _
  have room : loadN (storeN (storeN m (a.toNat + 24 + k * xs.size) k v.toNat) (a.toNat + 8) 8 (xs.size + 1)) (a.toNat + 16) 8 =
      loadN m (a.toNat + 16) 8 :=
    loadN_same fun q h2 h3 => by rw [storeN_away (by omega), storeN_away (by omega)]
  have elem : ∀ j, loadN (storeN (storeN m (a.toNat + 24 + k * xs.size) k v.toNat) (a.toNat + 8) 8 (xs.size + 1)) (a.toNat + 24 + k * j) k =
      loadN (storeN m (a.toNat + 24 + k * xs.size) k v.toNat) (a.toNat + 24 + k * j) k :=
    fun j => loadN_same fun q h2 _ => storeN_away (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun q hq => ?_⟩
  · rw [loadN_stored, Array.size_push, Nat.mod_eq_of_lt]
    show _ < 2 ^ 64
    omega
  · rw [room, Array.size_push]; omega
  · rw [room]; exact hl
  · intro j hj
    rw [elem, Array.getElem_push]
    split
    · next hlt => rw [elem_old m _ _ j _ (by omega), h.elems j hlt]
    · next hge =>
      have : j = xs.size := by rw [Array.size_push] at hj; omega
      subst this
      rw [elem_new]
  · rw [storeN_away (by omega), storeN_away (by omega)]

end

def byteOf (v : BitVec (8 * 1)) : UInt8 := UInt8.ofBitVec v
def IsBytes (m : Mem) (a : BitVec 64) (xs : ByteArray) : Prop := IsScalars 1 byteOf m a xs.data
def IsFloats (m : Mem) (a : BitVec 64) (xs : FloatArray) : Prop := IsScalars 8 f64 m a xs.data

/-- Nobody else holds the object at `a`: its count, the first four bytes, is 1. -/
def IsAlone (m : Mem) (a : BitVec 64) : Prop := load 32 m a 0 = 1#32

/-- `i` in `v`, as a natural number is in a register: a small number's word, or an object's address where it's larger. -/
def IsAnIndex (i : Nat) (v : BitVec 64) : Prop := i < 2 ^ 63 ∧ v = box i ∨ IsObject v ∧ 2 ^ 63 ≤ i

/-- What the runtime's copy of an array is taken to be: the same array. -/
def Copies (k : Nat) (is : BitVec (8 * k) → α) (copy : Mem → BitVec 64 → Mem × BitVec 64) : Prop :=
  ∀ m a xs, IsScalars k is m a xs → IsScalars k is (copy m a).1 (copy m a).2 xs

/-- What the runtime's `push` is taken to give: the array with one more. -/
def Pushes (k : Nat) (is : BitVec (8 * k) → α) (push : Mem → BitVec 64 → BitVec (8 * k) → Mem × BitVec 64) : Prop :=
  ∀ m a xs v, IsScalars k is m a xs → IsScalars k is (push m a v).1 (push m a v).2 (xs.push (is v))

/-- `r` is a memory in which the array is `xs`: in the object at `a` itself, or, but only where somebody else holds that one, in the runtime's copy of it.
Nothing else is changed. -/
def Changed (k : Nat) (is : BitVec (8 * k) → α) (copy : Mem → BitVec 64 → Mem × BitVec 64) (m : Mem) (a : BitVec 64) (xs : Array α)
    (r : Option (Mem × BitVec 64)) : Prop :=
  ∃ m' a', r = some (m', a') ∧ IsScalars k is m' a' xs ∧
    (a' = a ∧ Only k m m' a ∨ ¬ IsAlone m a ∧ ∃ m1, copy m a = (m1, a') ∧ Only k m1 m' a')

/-- The same after a `push`, which the runtime does where the object has no room, too. -/
def Pushed (k : Nat) (is : BitVec (8 * k) → α) (push : Mem → BitVec 64 → BitVec (8 * k) → Mem × BitVec 64) (m : Mem) (a : BitVec 64) (xs : Array α)
    (v : BitVec (8 * k)) (r : Option (Mem × BitVec 64)) : Prop :=
  ∃ m' a', r = some (m', a') ∧ IsScalars k is m' a' xs ∧
    (a' = a ∧ Only k m m' a ∨ (¬ IsAlone m a ∨ loadN m (a.toNat + 16) 8 < xs.size) ∧ push m a v = (m', a'))

section
variable {k : Nat} {is : BitVec (8 * k) → α} {m : Mem} {a : BitVec 64} {xs : Array α}

theorem word_lt {n i : Nat} (hn : n < 2 ^ 64) (hi : i < 2 ^ 64) :
    icmp_ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = bit (decide (i < n)) := by
  rw [icmp_ult, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hn]

theorem below (h : IsScalars k is m a xs) (hk : 0 < k) {i : Nat} (hi : i < 2 ^ 64) :
    icmp_ult (BitVec.ofNat 64 i) (load 64 m a 8) = bit (decide (i < xs.size)) := by
  have := h.small hk
  rw [load_size h, word_lt (by omega) hi]

theorem below_word (h : IsScalars k is m a xs) (hk : 0 < k) (v : BitVec 64) : icmp_ult v (load 64 m a 8) = bit (decide (v.toNat < xs.size)) := by
  have := below h hk v.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- A word's last bit and another one. -/
theorem both (v : BitVec 64) (c : Bool) :
    (band (band v (iconst 64 0x1)) (uextend 64 (bit c)) != 0) = ((band v (iconst 64 0x1) != 0) && c) := by
  have hn : (band v (iconst 64 0x1)).toNat = v.toNat % 2 := by
    simp only [band, iconst, BitVec.toNat_and]
    exact Nat.and_one_is_mod _
  rcases Nat.mod_two_eq_zero_or_one v.toNat with h | h
  · have e : band v (iconst 64 0x1) = 0#64 := BitVec.eq_of_toNat_eq (hn.trans h)
    rw [e]; cases c <;> rfl
  · have e : band v (iconst 64 0x1) = 1#64 := BitVec.eq_of_toNat_eq (hn.trans h)
    rw [e]; cases c <;> rfl

/-- The test of an index that may be an object: only a small number is one. -/
theorem in_bounds (h : IsScalars k is m a xs) (hk : 0 < k) {i : Nat} {v : BitVec 64} (hv : IsAnIndex i v) :
    (band (band v (iconst 64 0x1)) (uextend 64 (icmp_ult (ushr v (iconst 64 0x1)) (load 64 m a 8))) != 0) = decide (i < xs.size) := by
  have hs := h.small hk
  rcases hv with ⟨hi, rfl⟩ | ⟨ho, hi⟩
  · rw [unbox hi, below h hk (by omega), both, box_last hi, Bool.true_and]
  · rw [below_word h hk, both, object_last ho, Bool.false_and, decide_eq_false (by omega)]

theorem in_bounds_boxed (h : IsScalars k is m a xs) (hk : 0 < k) (v : BitVec 64) :
    (band (band (boxed v) (iconst 64 0x1)) (uextend 64 (icmp_ult v (load 64 m a 8))) != 0) = decide (v.toNat < xs.size) := by
  rw [below_word h hk, both, boxed_last, Bool.true_and]

theorem index_of (h : IsScalars k is m a xs) (hk : 0 < k) {i : Nat} {v : BitVec 64} (hv : IsAnIndex i v) (hi : i < xs.size) : v = box i := by
  have := h.small hk
  rcases hv with ⟨_, rfl⟩ | ⟨_, h2⟩
  · rfl
  · omega

/-- Where an element is, as the code works it out for those of one byte and of eight. -/
structure Place (k : Nat) (place : BitVec 64 → BitVec 64 → BitVec 64) : Prop where
  is_at : ∀ {α : Type} {is : BitVec (8 * k) → α} {m a} {xs : Array α}, IsScalars k is m a xs → ∀ {i}, i < loadN m (a.toNat + 16) 8 →
    IsAt k (place a (BitVec.ofNat 64 i)) a i
def place8 (a i : BitVec 64) : BitVec 64 := iadd a (ishl i (iconst 64 0x3))
theorem places1 : Place 1 iadd := ⟨by
  intro α is m a xs h i hi
  have := elem_low h hi
  show (a + BitVec.ofNat 64 i).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega⟩
theorem places8 : Place 8 place8 := ⟨by
  intro α is m a xs h i hi
  have := elem_low h hi
  have hs : (ishl (BitVec.ofNat 64 i) (iconst 64 0x3)).toNat = 8 * i := by
    show ((BitVec.ofNat 64 i) <<< 3).toNat = _
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  show (a + ishl (BitVec.ofNat 64 i) (iconst 64 0x3)).toNat = _
  rw [BitVec.toNat_add, hs, Nat.mod_eq_of_lt (by omega)]⟩
end

section
variable {α : Type} {k : Nat} {is : BitVec (8 * k) → α} {m : Mem} {a : BitVec 64} {xs : Array α} {place : BitVec 64 → BitVec 64 → BitVec 64}
  {copy : Mem → BitVec 64 → Mem × BitVec 64}

theorem read (hp : Place k place) (h : IsScalars k is m a xs) {i : Nat} (hi : i < xs.size) :
    is (load (8 * k) m (place a (BitVec.ofNat 64 i)) 24) = xs[i] := get_right h hi (hp.is_at h (Nat.lt_of_lt_of_le hi h.room))

theorem write (hp : Place k place) (hc : Copies k is copy) (h : IsScalars k is m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec (8 * k)) :
    Changed k is copy m a (xs.set i (is v) hi)
      (if icmp_eq (load 32 m a 0) (iconst 32 0x1) != 0 then some (store m v (place a (BitVec.ofNat 64 i)) 24, a)
      else some (store (copy m a).1 v (place (copy m a).2 (BitVec.ofNat 64 i)) 24,
        (copy m a).2)) := by
  rw [icmp_eq, bit_ne]
  split
  · have := set_right h hi (hp.is_at h (Nat.lt_of_lt_of_le hi h.room)) v
    exact ⟨_, _, rfl, this.1, .inl ⟨rfl, this.2⟩⟩
  · next h1 =>
    have h2 := hc m a xs h
    have := set_right h2 hi (hp.is_at h2 (Nat.lt_of_lt_of_le hi h2.room)) v
    exact ⟨_, _, rfl, this.1, .inr ⟨fun h3 => h1 (beq_iff_eq.mpr h3), _, rfl, this.2⟩⟩

theorem write_if (hp : Place k place) (hc : Copies k is copy) (h : IsScalars k is m a xs) (i : Nat) (v : BitVec (8 * k)) :
    Changed k is copy m a (xs.set! i (is v))
      (if decide (i < xs.size) = true then
        if icmp_eq (load 32 m a 0) (iconst 32 0x1) != 0 then some (store m v (place a (BitVec.ofNat 64 i)) 24, a)
        else some (store (copy m a).1 v (place (copy m a).2 (BitVec.ofNat 64 i)) 24,
          (copy m a).2)
      else some (m, a)) := by
  split
  · next hi =>
    have hi := of_decide_eq_true hi
    have e : xs.set! i (is v) = xs.set i (is v) hi := by simp [Array.set!, Array.setIfInBounds, hi]
    rw [e]
    exact write hp hc h hi v
  · next hi =>
    have hi := of_decide_eq_false (Bool.not_eq_true _ ▸ hi)
    have e : xs.set! i (is v) = xs := by simp [Array.set!, Array.setIfInBounds, hi]
    rw [e]
    exact ⟨_, _, rfl, h, .inl ⟨rfl, fun _ _ => rfl⟩⟩

theorem append {push : Mem → BitVec 64 → BitVec (8 * k) → Mem × BitVec 64} (hp : Place k place) (hk : 0 < k) (hr : Pushes k is push)
    (h : IsScalars k is m a xs) (v : BitVec (8 * k)) :
    Pushed k is push m a (xs.push (is v)) v
      (if band (icmp_eq (load 32 m a 0) (iconst 32 0x1)) (icmp_ult (load 64 m a 8) (load 64 m a 16)) != 0 then
        some (store (store m v (place a (load 64 m a 8)) 24) (iadd (load 64 m a 8) (iconst 64 0x1)) a 8, a)
      else some ((push m a v).1, (push m a v).2)) := by
  have hs := h.small hk
  have hroom : load 64 m a 16 = BitVec.ofNat 64 (loadN m (a.toNat + 16) 8) := by rw [load, at_head h (by decide)]
  have h1 : (band (icmp_eq (load 32 m a 0) (iconst 32 0x1)) (icmp_ult (load 64 m a 8) (load 64 m a 16)) != 0) =
      ((load 32 m a 0 == iconst 32 0x1) && decide (xs.size < loadN m (a.toNat + 16) 8)) := by
    rw [hroom, load_size h, word_lt (loadN_lt m _ 8) (by omega), icmp_eq]
    cases (load 32 m a 0 == iconst 32 0x1) <;> cases decide (xs.size < loadN m (a.toNat + 16) 8) <;> rfl
  rw [h1]
  split
  · next h2 =>
    rw [Bool.and_eq_true, decide_eq_true_iff] at h2
    have := push_right h h2.2 (hp.is_at h h2.2) v
    have e : iadd (load 64 m a 8) (iconst 64 0x1) = BitVec.ofNat 64 (xs.size + 1) := by rw [load_size h, iadd, iconst, ← BitVec.ofNat_add]
    rw [e, load_size h]
    exact ⟨_, _, rfl, this.1, .inl ⟨rfl, this.2⟩⟩
  · next h2 =>
    refine ⟨_, _, rfl, hr m a xs v h, .inr ⟨?_, rfl⟩⟩
    rw [Bool.and_eq_true, decide_eq_true_iff] at h2
    by_cases h3 : IsAlone m a
    · exact .inr (by rw [Array.size_push]; exact Nat.lt_succ_of_le (Nat.le_of_not_lt fun h4 => h2 ⟨beq_iff_eq.mpr h3, h4⟩))
    · exact .inl h3
end

section
variable {m : Mem} {a : BitVec 64} {copy : Mem → BitVec 64 → Mem × BitVec 64}
theorem k1 : 0 < 1 := by decide
theorem k8 : 0 < 8 := by decide

theorem lean_sarray_size_right (h : System.Platform.numBits = 64) :
    (∀ {xs : ByteArray}, IsBytes m a xs → lean_sarray_size m a = some (xs.usize.toBitVec.cast h)) ∧
    (∀ {xs : FloatArray}, IsFloats m a xs → lean_sarray_size m a = some (xs.usize.toBitVec.cast h)) := by
  constructor <;> rintro ⟨xs⟩ hx <;> refine congrArg some ((load_size hx).trans ?_) <;>
    exact width0 (fun w => BitVec.ofNat w xs.size) h
theorem lean_byte_array_size_right {xs : ByteArray} (hx : IsBytes m a xs) : lean_byte_array_size m a = some (box xs.size) := by
  rcases xs with ⟨xs⟩
  have hs := hx.small k1
  refine congrArg some ((box_of _).trans ?_)
  rw [load_size hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl
theorem lean_float_array_size_right {xs : FloatArray} (hx : IsFloats m a xs) : lean_float_array_size m a = some (box xs.size) := by
  rcases xs with ⟨xs⟩
  have hs := hx.small k8
  refine congrArg some ((box_of _).trans ?_)
  rw [load_size hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

theorem default_float : f64 (f64const 0x0) = default :=
  (f64_is (x := .zero .positive) (congrArg _ (Bits.unpack_zero (s := F64) (b := f64const 0x0) (by decide)))).trans rfl

/-- What's read is one of the array's, or the one that stands for none. -/
theorem read_if {α : Type} [Inhabited α] {k : Nat} {is : BitVec (8 * k) → α} {m : Mem} {a : BitVec 64} {xs : Array α}
    {place : BitVec 64 → BitVec 64 → BitVec 64} (hp : Place k place) (h : IsScalars k is m a xs) (i : Nat) {z : BitVec (8 * k)} (hz : is z = default) :
    ∃ r, (if decide (i < xs.size) = true then some (load (8 * k) m (place a (BitVec.ofNat 64 i)) 24) else some z) = some r ∧ is r = xs[i]! := by
  split
  · next hi =>
    have hi := of_decide_eq_true hi
    exact ⟨_, rfl, (read hp h hi).trans (getElem!_pos xs i hi).symm⟩
  · next hi => exact ⟨_, rfl, hz.trans (getElem!_neg xs i (fun h => hi (decide_eq_true h))).symm⟩

theorem default_byte : byteOf (iconst 8 0x0) = default := rfl

theorem lean_byte_array_fget_right {xs : ByteArray} (hx : IsBytes m a xs) {i : Nat} (hi : i < xs.size) :
    ∃ r, lean_byte_array_fget m a (box i) = some r ∧ byteOf r = xs.get i hi := by
  rcases xs with ⟨xs⟩
  have hs : i < 2 ^ 63 := Nat.lt_trans hi (hx.small k1)
  rw [lean_byte_array_fget]
  simp only [unbox hs]
  exact ⟨_, rfl, read places1 hx hi⟩
theorem atBoxed.lean_byte_array_fget_right {xs : ByteArray} (hx : IsBytes m a xs) {i : Nat} (hi : i < xs.size) :
    ∃ r, atBoxed.lean_byte_array_fget m a (BitVec.ofNat 64 i) = some r ∧ byteOf r = xs.get i hi := by
  rcases xs with ⟨xs⟩
  exact ⟨_, rfl, read places1 hx hi⟩
theorem lean_byte_array_uget_right (h : System.Platform.numBits = 64) {xs : ByteArray} (hx : IsBytes m a xs) (i : USize) (hi : i.toNat < xs.size) :
    ∃ r, lean_byte_array_uget m a (i.toBitVec.cast h) = some r ∧ byteOf r = xs.uget i hi := by
  rcases xs with ⟨xs⟩
  rw [← index_usize h]
  exact ⟨_, rfl, read places1 hx hi⟩

theorem lean_float_array_fget_right {xs : FloatArray} (hx : IsFloats m a xs) {i : Nat} (hi : i < xs.size) :
    ∃ r, lean_float_array_fget m a (box i) = some r ∧ f64 r = xs.get i hi := by
  rcases xs with ⟨xs⟩
  have hs : i < 2 ^ 63 := Nat.lt_trans hi (hx.small k8)
  rw [lean_float_array_fget]
  simp only [unbox hs]
  exact ⟨_, rfl, read places8 hx hi⟩
theorem atBoxed.lean_float_array_fget_right {xs : FloatArray} (hx : IsFloats m a xs) {i : Nat} (hi : i < xs.size) :
    ∃ r, atBoxed.lean_float_array_fget m a (BitVec.ofNat 64 i) = some r ∧ f64 r = xs.get i hi := by
  rcases xs with ⟨xs⟩
  exact ⟨_, rfl, read places8 hx hi⟩
theorem lean_float_array_uget_right (h : System.Platform.numBits = 64) {xs : FloatArray} (hx : IsFloats m a xs) (i : USize) (hi : i.toNat < xs.size) :
    ∃ r, lean_float_array_uget m a (i.toBitVec.cast h) = some r ∧ f64 r = xs.uget i hi := by
  rcases xs with ⟨xs⟩
  rw [← index_usize h]
  exact ⟨_, rfl, read places8 hx hi⟩

theorem lean_byte_array_get_right {xs : ByteArray} (hx : IsBytes m a xs) {i : Nat} {v : BitVec 64} (hv : IsAnIndex i v) :
    ∃ r, lean_byte_array_get m a v = some r ∧ byteOf r = xs.get! i := by
  rcases xs with ⟨xs⟩
  have := read_if places1 hx i default_byte
  rw [← in_bounds hx k1 hv] at this
  by_cases hi : i < xs.size
  · rw [index_of hx k1 hv hi] at this ⊢
    rw [unbox (Nat.lt_trans hi (hx.small k1))] at this
    rw [lean_byte_array_get]
    simp only [unbox (Nat.lt_trans hi (hx.small k1))]
    exact this
  · have h1 := in_bounds hx k1 hv
    rw [decide_eq_false hi] at h1
    rw [h1] at this
    rw [lean_byte_array_get]
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at this ⊢
    exact this
theorem atSmall.lean_byte_array_get_right {xs : ByteArray} (hx : IsBytes m a xs) {i : Nat} (hi : i < 2 ^ 63) :
    ∃ r, atSmall.lean_byte_array_get m a (box i) = some r ∧ byteOf r = xs.get! i := by
  rcases xs with ⟨xs⟩
  rw [atSmall.lean_byte_array_get]
  simp only [unbox hi, below hx k1 (show i < 2 ^ 64 by omega), bit_ne]
  exact read_if places1 hx i default_byte
theorem atBoxed.lean_byte_array_get_right {xs : ByteArray} (hx : IsBytes m a xs) (v : BitVec 64) :
    ∃ r, atBoxed.lean_byte_array_get m a v = some r ∧ byteOf r = xs.get! v.toNat := by
  rcases xs with ⟨xs⟩
  have := read_if places1 hx v.toNat default_byte
  rw [← in_bounds_boxed hx k1, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  exact this

theorem lean_float_array_get_right {xs : FloatArray} (hx : IsFloats m a xs) {i : Nat} {v : BitVec 64} (hv : IsAnIndex i v) :
    ∃ r, lean_float_array_get m a v = some r ∧ f64 r = xs.get! i := by
  rcases xs with ⟨xs⟩
  have := read_if places8 hx i default_float
  rw [← in_bounds hx k8 hv] at this
  by_cases hi : i < xs.size
  · rw [index_of hx k8 hv hi] at this ⊢
    rw [unbox (Nat.lt_trans hi (hx.small k8))] at this
    rw [lean_float_array_get]
    simp only [unbox (Nat.lt_trans hi (hx.small k8))]
    exact this
  · have h1 := in_bounds hx k8 hv
    rw [decide_eq_false hi] at h1
    rw [h1] at this
    rw [lean_float_array_get]
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at this ⊢
    exact this
theorem atSmall.lean_float_array_get_right {xs : FloatArray} (hx : IsFloats m a xs) {i : Nat} (hi : i < 2 ^ 63) :
    ∃ r, atSmall.lean_float_array_get m a (box i) = some r ∧ f64 r = xs.get! i := by
  rcases xs with ⟨xs⟩
  rw [atSmall.lean_float_array_get]
  simp only [unbox hi, below hx k8 (show i < 2 ^ 64 by omega), bit_ne]
  exact read_if places8 hx i default_float
theorem atBoxed.lean_float_array_get_right {xs : FloatArray} (hx : IsFloats m a xs) (v : BitVec 64) :
    ∃ r, atBoxed.lean_float_array_get m a v = some r ∧ f64 r = xs.get! v.toNat := by
  rcases xs with ⟨xs⟩
  have := read_if places8 hx v.toNat default_float
  rw [← in_bounds_boxed hx k8, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  exact this

theorem lean_byte_array_fset_right (hc : Copies 1 byteOf copy) {xs : ByteArray} (hx : IsBytes m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 8) :
    Changed 1 byteOf copy m a (xs.set i (byteOf v) hi).data (lean_byte_array_fset copy m a (box i) v) := by
  rcases xs with ⟨xs⟩
  have hs : i < 2 ^ 63 := Nat.lt_trans hi (hx.small k1)
  rw [lean_byte_array_fset]
  simp only [unbox hs]
  exact write places1 hc hx hi v
theorem atBoxed.lean_byte_array_fset_right (hc : Copies 1 byteOf copy) {xs : ByteArray} (hx : IsBytes m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 8) :
    Changed 1 byteOf copy m a (xs.set i (byteOf v) hi).data (atBoxed.lean_byte_array_fset copy m a (BitVec.ofNat 64 i) v) := by
  rcases xs with ⟨xs⟩
  exact write places1 hc hx hi v
theorem lean_byte_array_uset_right (h : System.Platform.numBits = 64) (hc : Copies 1 byteOf copy) {xs : ByteArray} (hx : IsBytes m a xs) (i : USize)
    (hi : i.toNat < xs.size) (v : BitVec 8) :
    Changed 1 byteOf copy m a (xs.uset i (byteOf v) hi).data (lean_byte_array_uset copy m a (i.toBitVec.cast h) v) := by
  rcases xs with ⟨xs⟩
  rw [← index_usize h]
  exact write places1 hc hx hi v

theorem lean_byte_array_set_right (hc : Copies 1 byteOf copy) {xs : ByteArray} (hx : IsBytes m a xs) {i : Nat} {w : BitVec 64} (hw : IsAnIndex i w)
    (v : BitVec 8) : Changed 1 byteOf copy m a (xs.set! i (byteOf v)).data (lean_byte_array_set copy m a w v) := by
  rcases xs with ⟨xs⟩
  have := write_if places1 hc hx i v
  rw [← in_bounds hx k1 hw] at this
  by_cases hi : i < xs.size
  · rw [index_of hx k1 hw hi] at this ⊢
    rw [lean_byte_array_set]
    simp only [unbox (Nat.lt_trans hi (hx.small k1))] at this ⊢
    exact this
  · have h1 := in_bounds hx k1 hw
    rw [decide_eq_false hi] at h1
    rw [h1] at this
    rw [lean_byte_array_set]
    simp only [h1]
    exact this
theorem atSmall.lean_byte_array_set_right (hc : Copies 1 byteOf copy) {xs : ByteArray} (hx : IsBytes m a xs) {i : Nat} (hi : i < 2 ^ 63)
    (v : BitVec 8) : Changed 1 byteOf copy m a (xs.set! i (byteOf v)).data (atSmall.lean_byte_array_set copy m a (box i) v) := by
  rcases xs with ⟨xs⟩
  rw [atSmall.lean_byte_array_set]
  simp only [unbox hi, below hx k1 (show i < 2 ^ 64 by omega), bit_ne]
  exact write_if places1 hc hx i v
theorem atBoxed.lean_byte_array_set_right (hc : Copies 1 byteOf copy) {xs : ByteArray} (hx : IsBytes m a xs) (w : BitVec 64) (v : BitVec 8) :
    Changed 1 byteOf copy m a (xs.set! w.toNat (byteOf v)).data (atBoxed.lean_byte_array_set copy m a w v) := by
  rcases xs with ⟨xs⟩
  have := write_if places1 hc hx w.toNat v
  rw [← in_bounds_boxed hx k1, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  exact this

theorem lean_byte_array_push_right {push : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64} (hp : Pushes 1 byteOf push) {xs : ByteArray}
    (hx : IsBytes m a xs) (v : BitVec 8) :
    Pushed 1 byteOf push m a (xs.push (byteOf v)).data v (lean_byte_array_push push m a v) := by
  rcases xs with ⟨xs⟩
  exact append places1 k1 hp hx v

theorem lean_float_array_fset_right (hc : Copies 8 f64 copy) {xs : FloatArray} (hx : IsFloats m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 64) :
    Changed 8 f64 copy m a (xs.set i (f64 v) hi).data (lean_float_array_fset copy m a (box i) v) := by
  rcases xs with ⟨xs⟩
  have hs : i < 2 ^ 63 := Nat.lt_trans hi (hx.small k8)
  rw [lean_float_array_fset]
  simp only [unbox hs]
  exact write places8 hc hx hi v
theorem atBoxed.lean_float_array_fset_right (hc : Copies 8 f64 copy) {xs : FloatArray} (hx : IsFloats m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 64) :
    Changed 8 f64 copy m a (xs.set i (f64 v) hi).data (atBoxed.lean_float_array_fset copy m a (BitVec.ofNat 64 i) v) := by
  rcases xs with ⟨xs⟩
  exact write places8 hc hx hi v
theorem lean_float_array_uset_right (h : System.Platform.numBits = 64) (hc : Copies 8 f64 copy) {xs : FloatArray} (hx : IsFloats m a xs) (i : USize)
    (hi : i.toNat < xs.size) (v : BitVec 64) :
    Changed 8 f64 copy m a (xs.uset i (f64 v) hi).data (lean_float_array_uset copy m a (i.toBitVec.cast h) v) := by
  rcases xs with ⟨xs⟩
  rw [← index_usize h]
  exact write places8 hc hx hi v

theorem lean_float_array_set_right (hc : Copies 8 f64 copy) {xs : FloatArray} (hx : IsFloats m a xs) {i : Nat} {w : BitVec 64} (hw : IsAnIndex i w)
    (v : BitVec 64) : Changed 8 f64 copy m a (xs.set! i (f64 v)).data (lean_float_array_set copy m a w v) := by
  rcases xs with ⟨xs⟩
  have := write_if places8 hc hx i v
  rw [← in_bounds hx k8 hw] at this
  by_cases hi : i < xs.size
  · rw [index_of hx k8 hw hi] at this ⊢
    rw [lean_float_array_set]
    simp only [unbox (Nat.lt_trans hi (hx.small k8))] at this ⊢
    exact this
  · have h1 := in_bounds hx k8 hw
    rw [decide_eq_false hi] at h1
    rw [h1] at this
    rw [lean_float_array_set]
    simp only [h1]
    exact this
theorem atSmall.lean_float_array_set_right (hc : Copies 8 f64 copy) {xs : FloatArray} (hx : IsFloats m a xs) {i : Nat} (hi : i < 2 ^ 63)
    (v : BitVec 64) : Changed 8 f64 copy m a (xs.set! i (f64 v)).data (atSmall.lean_float_array_set copy m a (box i) v) := by
  rcases xs with ⟨xs⟩
  rw [atSmall.lean_float_array_set]
  simp only [unbox hi, below hx k8 (show i < 2 ^ 64 by omega), bit_ne]
  exact write_if places8 hc hx i v
theorem atBoxed.lean_float_array_set_right (hc : Copies 8 f64 copy) {xs : FloatArray} (hx : IsFloats m a xs) (w : BitVec 64) (v : BitVec 64) :
    Changed 8 f64 copy m a (xs.set! w.toNat (f64 v)).data (atBoxed.lean_float_array_set copy m a w v) := by
  rcases xs with ⟨xs⟩
  have := write_if places8 hc hx w.toNat v
  rw [← in_bounds_boxed hx k8, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  exact this

theorem lean_float_array_push_right {push : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64} (hp : Pushes 8 f64 push) {xs : FloatArray}
    (hx : IsFloats m a xs) (v : BitVec 64) :
    Pushed 8 f64 push m a (xs.push (f64 v)).data v (lean_float_array_push push m a v) := by
  rcases xs with ⟨xs⟩
  exact append places8 k8 hp hx v

end

/-! ## What nothing else holds

A form that doesn't ask whether anything else holds the array (`heldOnce`) runs only where the first check of a function's code knows that nothing
does (spec 048 FR18; `proofs/ir-ownership`, `Own.once_ok`): the array has a count of 1 there, `IsAlone`. It does what the form does that asks, for
whatever lies in memory and whatever the runtime's functions do (`…_asks`), so the array is changed where it is, as Lean's definition says. -/

section
variable {m : Mem} {a : BitVec 64}

theorem alone (h : IsAlone m a) : (icmp_eq (load 32 m a 0) (iconst 32 0x1) != 0) = true := by
  rw [icmp_eq, bit_ne]; exact beq_iff_eq.mpr h
theorem alone_and (h : IsAlone m a) (b : Bool) : (band (icmp_eq (load 32 m a 0) (iconst 32 0x1)) (bit b) != 0) = (bit b != 0) := by
  have h1 : icmp_eq (load 32 m a 0) (iconst 32 0x1) = bit true := by rw [icmp_eq]; congr 1; exact beq_iff_eq.mpr h
  rw [h1, bit_and, Bool.true_and]

/-- `r` is a memory in which the object at `a` has the array `xs`, and nothing else is changed. -/
def InPlace (k : Nat) (is : BitVec (8 * k) → α) (m : Mem) (a : BitVec 64) (xs : Array α) (r : Option (Mem × BitVec 64)) : Prop :=
  ∃ m', r = some (m', a) ∧ IsScalars k is m' a xs ∧ Only k m m' a

/-- (There is a copy that `Copies` allows: the array itself.) -/
def itself (m : Mem) (a : BitVec 64) : Mem × BitVec 64 := (m, a)
theorem itself_copies {k : Nat} {is : BitVec (8 * k) → α} : Copies k is itself := fun _ _ _ h => h

theorem in_place {k : Nat} {is : BitVec (8 * k) → α} {copy xs r} (h : IsAlone m a) (hc : Changed k is copy m a xs r) : InPlace k is m a xs r := by
  obtain ⟨m', a', h1, h2, h3⟩ := hc
  rcases h3 with ⟨rfl, h3⟩ | ⟨h3, _⟩
  · exact ⟨m', h1, h2, h3⟩
  · exact absurd h h3

theorem heldOnce.lean_byte_array_fset_asks (copy : Mem → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (i : BitVec 64) (v : BitVec 8) :
    heldOnce.lean_byte_array_fset m a i v = MachineCode.lean_byte_array_fset copy m a i v := by
  rw [heldOnce.lean_byte_array_fset, MachineCode.lean_byte_array_fset]
  simp only [alone h, ↓reduceIte]
theorem heldOnce.lean_byte_array_fset_right (h : IsAlone m a) {xs : ByteArray} (hx : IsBytes m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 8) :
    InPlace 1 byteOf m a (xs.set i (byteOf v) hi).data (heldOnce.lean_byte_array_fset m a (box i) v) := by
  rw [heldOnce.lean_byte_array_fset_asks itself h]
  exact in_place h (MachineCode.lean_byte_array_fset_right itself_copies hx hi v)
theorem atBoxed.heldOnce.lean_byte_array_fset_asks (copy : Mem → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (i : BitVec 64) (v : BitVec 8) :
    atBoxed.heldOnce.lean_byte_array_fset m a i v = MachineCode.atBoxed.lean_byte_array_fset copy m a i v := by
  rw [atBoxed.heldOnce.lean_byte_array_fset, MachineCode.atBoxed.lean_byte_array_fset]
  simp only [alone h, ↓reduceIte]
theorem atBoxed.heldOnce.lean_byte_array_fset_right (h : IsAlone m a) {xs : ByteArray} (hx : IsBytes m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 8) :
    InPlace 1 byteOf m a (xs.set i (byteOf v) hi).data (atBoxed.heldOnce.lean_byte_array_fset m a (BitVec.ofNat 64 i) v) := by
  rw [atBoxed.heldOnce.lean_byte_array_fset_asks itself h]
  exact in_place h (MachineCode.atBoxed.lean_byte_array_fset_right itself_copies hx hi v)
theorem heldOnce.lean_byte_array_uset_asks (copy : Mem → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (i : BitVec 64) (v : BitVec 8) :
    heldOnce.lean_byte_array_uset m a i v = MachineCode.lean_byte_array_uset copy m a i v := by
  rw [heldOnce.lean_byte_array_uset, MachineCode.lean_byte_array_uset]
  simp only [alone h, ↓reduceIte]
theorem heldOnce.lean_byte_array_uset_right (hw : System.Platform.numBits = 64) (h : IsAlone m a) {xs : ByteArray} (hx : IsBytes m a xs) (i : USize)
    (hi : i.toNat < xs.size) (v : BitVec 8) :
    InPlace 1 byteOf m a (xs.uset i (byteOf v) hi).data (heldOnce.lean_byte_array_uset m a (i.toBitVec.cast hw) v) := by
  rw [heldOnce.lean_byte_array_uset_asks itself h]
  exact in_place h (MachineCode.lean_byte_array_uset_right hw itself_copies hx i hi v)
theorem heldOnce.lean_byte_array_set_asks (copy : Mem → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (i : BitVec 64) (v : BitVec 8) :
    heldOnce.lean_byte_array_set m a i v = MachineCode.lean_byte_array_set copy m a i v := by
  rw [heldOnce.lean_byte_array_set, MachineCode.lean_byte_array_set]
  simp only [alone h, ↓reduceIte]
theorem heldOnce.lean_byte_array_set_right (h : IsAlone m a) {xs : ByteArray} (hx : IsBytes m a xs) {i : Nat} {w : BitVec 64} (hw : IsAnIndex i w) (v : BitVec 8) :
    InPlace 1 byteOf m a (xs.set! i (byteOf v)).data (heldOnce.lean_byte_array_set m a w v) := by
  rw [heldOnce.lean_byte_array_set_asks itself h]
  exact in_place h (MachineCode.lean_byte_array_set_right itself_copies hx hw v)
theorem atSmall.heldOnce.lean_byte_array_set_asks (copy : Mem → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (i : BitVec 64) (v : BitVec 8) :
    atSmall.heldOnce.lean_byte_array_set m a i v = MachineCode.atSmall.lean_byte_array_set copy m a i v := by
  rw [atSmall.heldOnce.lean_byte_array_set, MachineCode.atSmall.lean_byte_array_set]
  simp only [alone h, ↓reduceIte]
theorem atSmall.heldOnce.lean_byte_array_set_right (h : IsAlone m a) {xs : ByteArray} (hx : IsBytes m a xs) {i : Nat} (hi : i < 2 ^ 63) (v : BitVec 8) :
    InPlace 1 byteOf m a (xs.set! i (byteOf v)).data (atSmall.heldOnce.lean_byte_array_set m a (box i) v) := by
  rw [atSmall.heldOnce.lean_byte_array_set_asks itself h]
  exact in_place h (MachineCode.atSmall.lean_byte_array_set_right itself_copies hx hi v)
theorem atBoxed.heldOnce.lean_byte_array_set_asks (copy : Mem → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (i : BitVec 64) (v : BitVec 8) :
    atBoxed.heldOnce.lean_byte_array_set m a i v = MachineCode.atBoxed.lean_byte_array_set copy m a i v := by
  rw [atBoxed.heldOnce.lean_byte_array_set, MachineCode.atBoxed.lean_byte_array_set]
  simp only [alone h, ↓reduceIte]
theorem atBoxed.heldOnce.lean_byte_array_set_right (h : IsAlone m a) {xs : ByteArray} (hx : IsBytes m a xs) (w : BitVec 64) (v : BitVec 8) :
    InPlace 1 byteOf m a (xs.set! w.toNat (byteOf v)).data (atBoxed.heldOnce.lean_byte_array_set m a w v) := by
  rw [atBoxed.heldOnce.lean_byte_array_set_asks itself h]
  exact in_place h (MachineCode.atBoxed.lean_byte_array_set_right itself_copies hx w v)
theorem heldOnce.lean_byte_array_push_asks (push : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (h : IsAlone m a) (v : BitVec 8) :
    heldOnce.lean_byte_array_push push m a v = MachineCode.lean_byte_array_push push m a v := by
  rw [heldOnce.lean_byte_array_push, MachineCode.lean_byte_array_push]
  have e := alone_and h ((load 64 m a 8).ult (load 64 m a 16))
  by_cases hb : (bit ((load 64 m a 8).ult (load 64 m a 16)) != 0) = true
  · simp only [icmp_ult, e, hb, ↓reduceIte]
  · simp only [icmp_ult, e, hb, Bool.false_eq_true, ↓reduceIte]
/-- (Where it has no room the runtime's function makes one that has, as before.) -/
theorem heldOnce.lean_byte_array_push_right {push : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64} (hp : Pushes 1 byteOf push) (h : IsAlone m a)
    {xs : ByteArray} (hx : IsBytes m a xs) (v : BitVec 8) :
    Pushed 1 byteOf push m a (xs.push (byteOf v)).data v (heldOnce.lean_byte_array_push push m a v) := by
  rw [heldOnce.lean_byte_array_push_asks push h]
  exact MachineCode.lean_byte_array_push_right hp hx v

theorem heldOnce.lean_float_array_fset_asks (copy : Mem → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (i : BitVec 64) (v : BitVec 64) :
    heldOnce.lean_float_array_fset m a i v = MachineCode.lean_float_array_fset copy m a i v := by
  rw [heldOnce.lean_float_array_fset, MachineCode.lean_float_array_fset]
  simp only [alone h, ↓reduceIte]
theorem heldOnce.lean_float_array_fset_right (h : IsAlone m a) {xs : FloatArray} (hx : IsFloats m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 64) :
    InPlace 8 f64 m a (xs.set i (f64 v) hi).data (heldOnce.lean_float_array_fset m a (box i) v) := by
  rw [heldOnce.lean_float_array_fset_asks itself h]
  exact in_place h (MachineCode.lean_float_array_fset_right itself_copies hx hi v)
theorem atBoxed.heldOnce.lean_float_array_fset_asks (copy : Mem → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (i : BitVec 64) (v : BitVec 64) :
    atBoxed.heldOnce.lean_float_array_fset m a i v = MachineCode.atBoxed.lean_float_array_fset copy m a i v := by
  rw [atBoxed.heldOnce.lean_float_array_fset, MachineCode.atBoxed.lean_float_array_fset]
  simp only [alone h, ↓reduceIte]
theorem atBoxed.heldOnce.lean_float_array_fset_right (h : IsAlone m a) {xs : FloatArray} (hx : IsFloats m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 64) :
    InPlace 8 f64 m a (xs.set i (f64 v) hi).data (atBoxed.heldOnce.lean_float_array_fset m a (BitVec.ofNat 64 i) v) := by
  rw [atBoxed.heldOnce.lean_float_array_fset_asks itself h]
  exact in_place h (MachineCode.atBoxed.lean_float_array_fset_right itself_copies hx hi v)
theorem heldOnce.lean_float_array_uset_asks (copy : Mem → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (i : BitVec 64) (v : BitVec 64) :
    heldOnce.lean_float_array_uset m a i v = MachineCode.lean_float_array_uset copy m a i v := by
  rw [heldOnce.lean_float_array_uset, MachineCode.lean_float_array_uset]
  simp only [alone h, ↓reduceIte]
theorem heldOnce.lean_float_array_uset_right (hw : System.Platform.numBits = 64) (h : IsAlone m a) {xs : FloatArray} (hx : IsFloats m a xs) (i : USize)
    (hi : i.toNat < xs.size) (v : BitVec 64) :
    InPlace 8 f64 m a (xs.uset i (f64 v) hi).data (heldOnce.lean_float_array_uset m a (i.toBitVec.cast hw) v) := by
  rw [heldOnce.lean_float_array_uset_asks itself h]
  exact in_place h (MachineCode.lean_float_array_uset_right hw itself_copies hx i hi v)
theorem heldOnce.lean_float_array_set_asks (copy : Mem → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (i : BitVec 64) (v : BitVec 64) :
    heldOnce.lean_float_array_set m a i v = MachineCode.lean_float_array_set copy m a i v := by
  rw [heldOnce.lean_float_array_set, MachineCode.lean_float_array_set]
  simp only [alone h, ↓reduceIte]
theorem heldOnce.lean_float_array_set_right (h : IsAlone m a) {xs : FloatArray} (hx : IsFloats m a xs) {i : Nat} {w : BitVec 64} (hw : IsAnIndex i w) (v : BitVec 64) :
    InPlace 8 f64 m a (xs.set! i (f64 v)).data (heldOnce.lean_float_array_set m a w v) := by
  rw [heldOnce.lean_float_array_set_asks itself h]
  exact in_place h (MachineCode.lean_float_array_set_right itself_copies hx hw v)
theorem atSmall.heldOnce.lean_float_array_set_asks (copy : Mem → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (i : BitVec 64) (v : BitVec 64) :
    atSmall.heldOnce.lean_float_array_set m a i v = MachineCode.atSmall.lean_float_array_set copy m a i v := by
  rw [atSmall.heldOnce.lean_float_array_set, MachineCode.atSmall.lean_float_array_set]
  simp only [alone h, ↓reduceIte]
theorem atSmall.heldOnce.lean_float_array_set_right (h : IsAlone m a) {xs : FloatArray} (hx : IsFloats m a xs) {i : Nat} (hi : i < 2 ^ 63) (v : BitVec 64) :
    InPlace 8 f64 m a (xs.set! i (f64 v)).data (atSmall.heldOnce.lean_float_array_set m a (box i) v) := by
  rw [atSmall.heldOnce.lean_float_array_set_asks itself h]
  exact in_place h (MachineCode.atSmall.lean_float_array_set_right itself_copies hx hi v)
theorem atBoxed.heldOnce.lean_float_array_set_asks (copy : Mem → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (i : BitVec 64) (v : BitVec 64) :
    atBoxed.heldOnce.lean_float_array_set m a i v = MachineCode.atBoxed.lean_float_array_set copy m a i v := by
  rw [atBoxed.heldOnce.lean_float_array_set, MachineCode.atBoxed.lean_float_array_set]
  simp only [alone h, ↓reduceIte]
theorem atBoxed.heldOnce.lean_float_array_set_right (h : IsAlone m a) {xs : FloatArray} (hx : IsFloats m a xs) (w : BitVec 64) (v : BitVec 64) :
    InPlace 8 f64 m a (xs.set! w.toNat (f64 v)).data (atBoxed.heldOnce.lean_float_array_set m a w v) := by
  rw [atBoxed.heldOnce.lean_float_array_set_asks itself h]
  exact in_place h (MachineCode.atBoxed.lean_float_array_set_right itself_copies hx w v)
theorem heldOnce.lean_float_array_push_asks (push : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64) (h : IsAlone m a) (v : BitVec 64) :
    heldOnce.lean_float_array_push push m a v = MachineCode.lean_float_array_push push m a v := by
  rw [heldOnce.lean_float_array_push, MachineCode.lean_float_array_push]
  have e := alone_and h ((load 64 m a 8).ult (load 64 m a 16))
  by_cases hb : (bit ((load 64 m a 8).ult (load 64 m a 16)) != 0) = true
  · simp only [icmp_ult, e, hb, ↓reduceIte]
  · simp only [icmp_ult, e, hb, Bool.false_eq_true, ↓reduceIte]
/-- (Where it has no room the runtime's function makes one that has, as before.) -/
theorem heldOnce.lean_float_array_push_right {push : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64} (hp : Pushes 8 f64 push) (h : IsAlone m a)
    {xs : FloatArray} (hx : IsFloats m a xs) (v : BitVec 64) :
    Pushed 8 f64 push m a (xs.push (f64 v)).data v (heldOnce.lean_float_array_push push m a v) := by
  rw [heldOnce.lean_float_array_push_asks push h]
  exact MachineCode.lean_float_array_push_right hp hx v

end

/-! ## Arrays of objects

An `Array` is laid out as an array of floating-point numbers is, and its elements are words: an object's address, or a small number with its tag.
So `xs` below are the words of its elements, and Lean's `set` and `swap` are said of them. An element that another one takes the place of is
released (`release`, `lean.h`'s `lean_dec`), after the new one is there; an array that's copied has the runtime count its elements once more. -/

section
variable {m : Mem} {a : BitVec 64} {xs : Array (BitVec 64)} {copy : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64} {cold : Mem → BitVec 64 → Mem}
  {panic : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64}

def word (v : BitVec 64) : BitVec 64 := v
def IsObjects (m : Mem) (a : BitVec 64) (xs : Array (BitVec 64)) : Prop := IsScalars 8 word m a xs

/-- The runtime's copy of an array of objects, with no more room than that has. -/
def nonlinear (copy : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (m : Mem) (a : BitVec 64) : Mem × BitVec 64 := copy m a (iconst 8 0x0)

/-- `lean_dec`: nothing for a small number, nor for an object that nobody counts (its count is 0); one holder less where there are more; and the
runtime's function for the last one, or where several threads have it (a count below 0). -/
def release (cold : Mem → BitVec 64 → Mem) (m : Mem) (v : BitVec 64) : Mem :=
  if v.toNat % 2 = 1 then m
  else if 1 < (load 32 m v 0).toInt then store m (load 32 m v 0 - 1#32) v 0
  else if load 32 m v 0 = 0#32 then m
  else cold m v

/-- `r` is a memory as `is` says, and then `old` released in it. -/
def ThenReleased (cold : Mem → BitVec 64 → Mem) (old : BitVec 64) (is : Option (Mem × BitVec 64) → Prop) (r : Option (Mem × BitVec 64)) : Prop :=
  ∃ m' a', is (some (m', a')) ∧ r = some (release cold m' old, a')

/-- What the runtime does where there is no such element is taken to give the array as it was. (It releases the element that it was given, too,
which no other element of the array hangs on: each is counted by itself.) -/
def Keeps (panic : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64) : Prop :=
  ∀ m a xs v, IsObjects m a xs → IsObjects (panic m a v).1 (panic m a v).2 xs

/-- `r` is a memory as `is` says, with `old`, the element that was there, released; or, where there was none, what the runtime gives: `xs`. -/
def SetOrKept (panic : Mem → BitVec 64 → BitVec 64 → Mem × BitVec 64) (cold : Mem → BitVec 64 → Mem) (m : Mem) (a v : BitVec 64)
    (old : Option (BitVec 64)) (xs : Array (BitVec 64)) (is : Option (Mem × BitVec 64) → Prop) (r : Option (Mem × BitVec 64)) : Prop :=
  match old with
  | some old => ThenReleased cold old is r
  | none => r = some (panic m a v) ∧ IsObjects (panic m a v).1 (panic m a v).2 xs

/-- The code of `release`, and then `k`: whether there is a count is asked first (spec 015 FR62). -/
def releases (cold : Mem → BitVec 64 → Mem) (m : Mem) (v : BitVec 64) (k : Mem → α) : α :=
  if band (ireduce 8 v) (iconst 8 0x1) != 0 then k m
  else if icmp_eq (load 32 m v 0) (iconst 32 0x0) != 0 then k m
  else if icmp_sle (load 32 m v 0) (iconst 32 0x1) != 0 then k (cold m v)
  else k (store m (isub (load 32 m v 0) (iconst 32 0x1)) v 0)

/-- A box has its tag in its lowest byte. -/
theorem last_of_byte (v : BitVec 64) : (band (ireduce 8 v) (iconst 8 0x1) != 0) = decide (v.toNat % 2 = 1) := by
  have : (band (ireduce 8 v) (iconst 8 0x1)).toNat = v.toNat % 2 := by
    simp only [band, ireduce, iconst, BitVec.toNat_and, BitVec.toNat_setWidth]
    rw [show (BitVec.ofNat 8 1).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega
  rw [bne, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
  rw [← BitVec.toNat_inj, this]
  show ¬ v.toNat % 2 = 0 ↔ _
  omega

theorem releases_right (m : Mem) (v : BitVec 64) (k : Mem → α) : releases cold m v k = k (release cold m v) := by
  simp only [releases, release, count_zero, count_last, last_of_byte, decide_eq_true_eq]
  by_cases c1 : v.toNat % 2 = 1
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1, if_neg c1]
  generalize load 32 m v 0 = c
  by_cases c2 : c = 0#32
  · rw [if_pos c2, if_neg (show ¬ 1 < c.toInt by rw [count_none c2]; decide), if_pos c2]
  rw [if_neg c2]
  by_cases c3 : c.toInt ≤ 1
  · rw [if_pos c3, if_neg (show ¬ 1 < c.toInt by omega), if_neg c2]
  · rw [if_neg c3, if_pos (show 1 < c.toInt by omega)]; rfl

/-- The code of `set` at `i`, where that's an index. -/
theorem put (hc : Copies 8 word (nonlinear copy)) (h : IsObjects m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 64) :
    ThenReleased cold xs[i] (Changed 8 word (nonlinear copy) m a (xs.set i v hi))
      (if icmp_eq (load 32 m a 0) (iconst 32 0x1) != 0 then
        releases cold (store m v (place8 a (BitVec.ofNat 64 i)) 24) (load 64 m (place8 a (BitVec.ofNat 64 i)) 24) fun m => some (m, a)
      else releases cold (store (copy m a (iconst 8 0x0)).1 v (place8 (copy m a (iconst 8 0x0)).2 (BitVec.ofNat 64 i)) 24)
        (load 64 (copy m a (iconst 8 0x0)).1 (place8 (copy m a (iconst 8 0x0)).2 (BitVec.ofNat 64 i)) 24)
        fun m' => some (m', (copy m a (iconst 8 0x0)).2)) := by
  have h1 := write places8 hc h hi v
  by_cases ha : (icmp_eq (load 32 m a 0) (iconst 32 0x1) != 0) = true
  · rw [if_pos ha] at h1 ⊢
    have h2 : load 64 m (place8 a (BitVec.ofNat 64 i)) 24 = xs[i] := read places8 h hi
    rw [h2, releases_right]
    exact ⟨_, _, h1, rfl⟩
  · rw [if_neg ha] at h1 ⊢
    have h2 : load 64 (copy m a (iconst 8 0x0)).1 (place8 (copy m a (iconst 8 0x0)).2 (BitVec.ofNat 64 i)) 24 = xs[i] := read places8 (hc m a xs h) hi
    rw [h2, releases_right]
    exact ⟨_, _, h1, rfl⟩

/-- The code of `swap`. -/
theorem swapped (h : IsObjects m a xs) {i j : Nat} (hi : i < xs.size) (hj : j < xs.size) :
    let p := place8 a (BitVec.ofNat 64 i)
    let q := place8 a (BitVec.ofNat 64 j)
    IsObjects (store (store m (load 64 m q 24) p 24) (load 64 m p 24) q 24) a (xs.swap i j hi hj) ∧
      Only 8 m (store (store m (load 64 m q 24) p 24) (load 64 m p 24) q 24) a := by
  intro p q
  have e1 : load 64 m p 24 = xs[i] := read places8 h hi
  have e2 : load 64 m q 24 = xs[j] := read places8 h hj
  rw [e1, e2]
  have h1 := set_right h hi (places8.is_at h (Nat.lt_of_lt_of_le hi h.room)) xs[j]
  have hj' : j < (xs.set i (word xs[j]) hi).size := by rw [Array.size_set]; exact hj
  have h2 := set_right h1.1 hj' (places8.is_at h1.1 (Nat.lt_of_lt_of_le hj' h1.1.room)) xs[i]
  refine ⟨h2.1, fun r hr => ?_⟩
  have hroom : loadN (store m xs[j] p 24) (a.toNat + 16) 8 = loadN m (a.toNat + 16) 8 :=
    loadN_same fun r h3 h4 => h1.2 r (by omega)
  exact (h2.2 r (by rw [hroom]; exact hr)).trans (h1.2 r hr)

theorem swap_right (hc : Copies 8 word (nonlinear copy)) (h : IsObjects m a xs) {i j : Nat} (hi : i < xs.size) (hj : j < xs.size) :
    Changed 8 word (nonlinear copy) m a (xs.swap i j hi hj)
      (let p a := place8 a (BitVec.ofNat 64 i)
       let q a := place8 a (BitVec.ofNat 64 j)
       if icmp_eq (load 32 m a 0) (iconst 32 0x1) != 0 then
         some (store (store m (load 64 m (q a) 24) (p a) 24) (load 64 m (p a) 24) (q a) 24, a)
       else
         let (m', a') := copy m a (iconst 8 0x0)
         some (store (store m' (load 64 m' (q a') 24) (p a') 24) (load 64 m' (p a') 24) (q a') 24, a')) := by
  simp only [icmp_eq, bit_ne]
  split
  · have := swapped h hi hj
    exact ⟨_, _, rfl, this.1, .inl ⟨rfl, this.2⟩⟩
  · next h1 =>
    have := swapped (hc m a xs h) hi hj
    exact ⟨_, _, rfl, this.1, .inr ⟨fun h3 => h1 (beq_iff_eq.mpr h3), _, rfl, this.2⟩⟩

theorem kept (h : IsObjects m a xs) : Changed 8 word (nonlinear copy) m a xs (some (m, a)) := ⟨m, a, rfl, h, .inl ⟨rfl, fun _ _ => rfl⟩⟩

theorem small_of (h : IsObjects m a xs) {i : Nat} (hi : i < xs.size) : i < 2 ^ 63 := Nat.lt_trans hi (h.small k8)

theorem lean_array_fset_right (hc : Copies 8 word (nonlinear copy)) (h : IsObjects m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 64) :
    ThenReleased cold xs[i] (Changed 8 word (nonlinear copy) m a (xs.set i v hi)) (lean_array_fset copy cold m a (box i) v) := by
  rw [lean_array_fset]
  simp only [unbox (small_of h hi)]
  exact put hc h hi v
theorem atBoxed.lean_array_fset_right (hc : Copies 8 word (nonlinear copy)) (h : IsObjects m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 64) :
    ThenReleased cold xs[i] (Changed 8 word (nonlinear copy) m a (xs.set i v hi)) (atBoxed.lean_array_fset copy cold m a (BitVec.ofNat 64 i) v) :=
  put hc h hi v
theorem lean_array_uset_right (hw : System.Platform.numBits = 64) (hc : Copies 8 word (nonlinear copy)) (h : IsObjects m a xs) (i : USize)
    (hi : i.toNat < xs.size) (v : BitVec 64) :
    ThenReleased cold xs[i.toNat] (Changed 8 word (nonlinear copy) m a (xs.uset i v hi)) (lean_array_uset copy cold m a (i.toBitVec.cast hw) v) := by
  rw [← index_usize hw]
  exact put hc h hi v

/-- `set!` where the index is one, and where it's none. -/
theorem set_or_kept {is : Array (BitVec 64) → Option (Mem × BitVec 64) → Prop} (hp : Keeps panic) (h : IsObjects m a xs) {i : Nat} {v : BitVec 64}
    {r r' : Option (Mem × BitVec 64)} (hr : ∀ hi : i < xs.size, r = r' ∧ ThenReleased cold xs[i] (is (xs.set i v hi)) r')
    (ho : ¬ i < xs.size → r = some (panic m a v)) : SetOrKept panic cold m a v xs[i]? (xs.set! i v) (is (xs.set! i v)) r := by
  by_cases hi : i < xs.size
  · have e : xs.set! i v = xs.set i v hi := by simp [Array.set!, Array.setIfInBounds, hi]
    obtain ⟨h1, h2⟩ := hr hi
    rw [Array.getElem?_eq_getElem hi, e, h1]
    exact h2
  · have e : xs.set! i v = xs := by simp [Array.set!, Array.setIfInBounds, hi]
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi), e]
    exact ⟨ho hi, hp m a xs v h⟩

theorem lean_array_set_right (hc : Copies 8 word (nonlinear copy)) (hp : Keeps panic) (h : IsObjects m a xs) {i : Nat} {w : BitVec 64}
    (hw : IsAnIndex i w) (v : BitVec 64) :
    SetOrKept panic cold m a v xs[i]? (xs.set! i v) (Changed 8 word (nonlinear copy) m a (xs.set! i v)) (lean_array_set panic copy cold m a w v) := by
  refine set_or_kept (is := Changed 8 word (nonlinear copy) m a) hp h (fun hi => ⟨?_, put hc h hi v⟩) fun hi => ?_
  · have hs := small_of h hi
    rw [index_of h k8 hw hi, lean_array_set]
    simp only [box_last hs, unbox hs, below h k8 (show i < 2 ^ 64 by omega), bit_ne, hi, decide_true, ↓reduceIte]
    rfl
  · rw [lean_array_set]
    rcases hw with ⟨hs, rfl⟩ | ⟨ho, _⟩
    · simp only [box_last hs, unbox hs, below h k8 (show i < 2 ^ 64 by omega), bit_ne, hi, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [object_last ho, Bool.false_eq_true, ↓reduceIte]
      rfl
theorem atSmall.lean_array_set_right (hc : Copies 8 word (nonlinear copy)) (hp : Keeps panic) (h : IsObjects m a xs) {i : Nat} (hs : i < 2 ^ 63)
    (v : BitVec 64) :
    SetOrKept panic cold m a v xs[i]? (xs.set! i v) (Changed 8 word (nonlinear copy) m a (xs.set! i v))
      (atSmall.lean_array_set panic copy cold m a (box i) v) := by
  refine set_or_kept (is := Changed 8 word (nonlinear copy) m a) hp h (fun hi => ⟨?_, put hc h hi v⟩) fun hi => ?_
  · rw [atSmall.lean_array_set]
    simp only [unbox hs, below h k8 (show i < 2 ^ 64 by omega), bit_ne, hi, decide_true, ↓reduceIte]
    rfl
  · rw [atSmall.lean_array_set]
    simp only [unbox hs, below h k8 (show i < 2 ^ 64 by omega), bit_ne, hi, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl
theorem atBoxed.lean_array_set_right (hc : Copies 8 word (nonlinear copy)) (hp : Keeps panic) (h : IsObjects m a xs) (w v : BitVec 64) :
    SetOrKept panic cold m a v xs[w.toNat]? (xs.set! w.toNat v) (Changed 8 word (nonlinear copy) m a (xs.set! w.toNat v))
      (atBoxed.lean_array_set panic copy cold m a w v) := by
  have hb : (band (bor (ishl w (iconst 64 0x1)) (iconst 64 0x1)) (iconst 64 0x1) != 0) = true := boxed_last w
  refine set_or_kept (is := Changed 8 word (nonlinear copy) m a) hp h (fun hi => ⟨?_, put hc h hi v⟩) fun hi => ?_
  · rw [atBoxed.lean_array_set]
    simp only [hb, below_word h k8, bit_ne, hi, decide_true, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · rw [atBoxed.lean_array_set]
    simp only [hb, below_word h k8, bit_ne, hi, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem lean_array_fswap_right (hc : Copies 8 word (nonlinear copy)) (h : IsObjects m a xs) {i j : Nat} (hi : i < xs.size) (hj : j < xs.size) :
    Changed 8 word (nonlinear copy) m a (xs.swap i j hi hj) (lean_array_fswap copy m a (box i) (box j)) := by
  rw [lean_array_fswap]
  simp only [unbox (small_of h hi), unbox (small_of h hj)]
  exact swap_right hc h hi hj
/-- (No declaration of Lean's names this one, which `lean_array_fswap` is made of.) -/
theorem lean_array_uswap_right (hc : Copies 8 word (nonlinear copy)) (h : IsObjects m a xs) {i j : Nat} (hi : i < xs.size) (hj : j < xs.size) :
    Changed 8 word (nonlinear copy) m a (xs.swap i j hi hj) (lean_array_uswap copy m a (BitVec.ofNat 64 i) (BitVec.ofNat 64 j)) :=
  swap_right hc h hi hj

/-- `swapIfInBounds` where both are indices, and where one is none. -/
theorem swap_or_kept {is : Array (BitVec 64) → Option (Mem × BitVec 64) → Prop} {i j : Nat} {r r' : Option (Mem × BitVec 64)}
    (hr : ∀ (hi : i < xs.size) (hj : j < xs.size), r = r' ∧ is (xs.swap i j hi hj) r') (ho : ¬ (i < xs.size ∧ j < xs.size) → r = some (m, a))
    (hk : is xs (some (m, a))) : is (xs.swapIfInBounds i j) r := by
  by_cases hi : i < xs.size
  · by_cases hj : j < xs.size
    · have e : xs.swapIfInBounds i j = xs.swap i j hi hj := by simp [Array.swapIfInBounds, hi, hj]
      rw [e, (hr hi hj).1]; exact (hr hi hj).2
    · have e : xs.swapIfInBounds i j = xs := by simp [Array.swapIfInBounds, hj]
      rw [e, ho (fun h => hj h.2)]; exact hk
  · have e : xs.swapIfInBounds i j = xs := by simp [Array.swapIfInBounds, hi]
    rw [e, ho (fun h => hi h.1)]; exact hk

theorem lean_array_swap_right (hc : Copies 8 word (nonlinear copy)) (h : IsObjects m a xs) {i j : Nat} {w z : BitVec 64} (hw : IsAnIndex i w)
    (hz : IsAnIndex j z) : Changed 8 word (nonlinear copy) m a (xs.swapIfInBounds i j) (lean_array_swap copy m a w z) := by
  refine swap_or_kept (is := Changed 8 word (nonlinear copy) m a) (fun hi hj => ⟨?_, swap_right hc h hi hj⟩) (fun hn => ?_) (kept h)
  · have hs := small_of h hi
    have ht := small_of h hj
    rw [index_of h k8 hw hi, index_of h k8 hz hj, lean_array_swap]
    simp only [both_last, box_last hs, box_last ht, unbox hs, unbox ht, below h k8 (show i < 2 ^ 64 by omega), below h k8 (show j < 2 ^ 64 by omega),
      bit_and, bit_ne, hi, hj, decide_true, Bool.and_self, ↓reduceIte]
    rfl
  · rw [lean_array_swap]
    rcases hw with ⟨hs, rfl⟩ | ⟨ho, _⟩
    · rcases hz with ⟨ht, rfl⟩ | ⟨ho, _⟩
      · simp only [both_last, box_last hs, box_last ht, unbox hs, unbox ht, below h k8 (show i < 2 ^ 64 by omega),
          below h k8 (show j < 2 ^ 64 by omega), bit_and, bit_ne, ← Bool.decide_and, hn, decide_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        rfl
      · simp only [both_last, object_last ho, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rfl
    · simp only [both_last, object_last ho, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rfl
theorem atSmall.lean_array_swap_right (hc : Copies 8 word (nonlinear copy)) (h : IsObjects m a xs) {i j : Nat} (hs : i < 2 ^ 63) (ht : j < 2 ^ 63) :
    Changed 8 word (nonlinear copy) m a (xs.swapIfInBounds i j) (atSmall.lean_array_swap copy m a (box i) (box j)) := by
  refine swap_or_kept (is := Changed 8 word (nonlinear copy) m a) (fun hi hj => ⟨?_, swap_right hc h hi hj⟩) (fun hn => ?_) (kept h)
  · rw [atSmall.lean_array_swap]
    simp only [unbox hs, unbox ht, below h k8 (show i < 2 ^ 64 by omega), below h k8 (show j < 2 ^ 64 by omega),
      bit_and, bit_ne, hi, hj, decide_true, Bool.and_self, ↓reduceIte]
    rfl
  · rw [atSmall.lean_array_swap]
    simp only [unbox hs, unbox ht, below h k8 (show i < 2 ^ 64 by omega), below h k8 (show j < 2 ^ 64 by omega),
      bit_and, bit_ne, ← Bool.decide_and, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

/-! ### Held by nothing else -/

def itselfToo (m : Mem) (a : BitVec 64) (_ : BitVec 8) : Mem × BitVec 64 := (m, a)
theorem itselfToo_copies : Copies 8 word (nonlinear itselfToo) := fun _ _ _ h => h

theorem released_in_place {old ys r} (ha : IsAlone m a) (h : ThenReleased cold old (Changed 8 word (nonlinear copy) m a ys) r) :
    ThenReleased cold old (InPlace 8 word m a ys) r := by
  obtain ⟨m', a', h1, h2⟩ := h; exact ⟨m', a', in_place ha h1, h2⟩
theorem set_or_kept_in_place {v old ys r} (ha : IsAlone m a) (h : SetOrKept panic cold m a v old ys (Changed 8 word (nonlinear copy) m a ys) r) :
    SetOrKept panic cold m a v old ys (InPlace 8 word m a ys) r := by
  cases old with
  | some old => exact released_in_place ha h
  | none => exact h

theorem heldOnce.lean_array_fset_asks (copy : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (ha : IsAlone m a) (i v : BitVec 64) :
    heldOnce.lean_array_fset cold m a i v = MachineCode.lean_array_fset copy cold m a i v := by
  rw [heldOnce.lean_array_fset, MachineCode.lean_array_fset]
  simp only [alone ha, ↓reduceIte]
theorem heldOnce.lean_array_fset_right (ha : IsAlone m a) (h : IsObjects m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 64) :
    ThenReleased cold xs[i] (InPlace 8 word m a (xs.set i v hi)) (heldOnce.lean_array_fset cold m a (box i) v) := by
  rw [heldOnce.lean_array_fset_asks itselfToo ha]
  exact released_in_place ha (MachineCode.lean_array_fset_right itselfToo_copies h hi v)
theorem atBoxed.heldOnce.lean_array_fset_asks (copy : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (ha : IsAlone m a) (i v : BitVec 64) :
    atBoxed.heldOnce.lean_array_fset cold m a i v = MachineCode.atBoxed.lean_array_fset copy cold m a i v := by
  rw [atBoxed.heldOnce.lean_array_fset, MachineCode.atBoxed.lean_array_fset]
  simp only [alone ha, ↓reduceIte]
theorem atBoxed.heldOnce.lean_array_fset_right (ha : IsAlone m a) (h : IsObjects m a xs) {i : Nat} (hi : i < xs.size) (v : BitVec 64) :
    ThenReleased cold xs[i] (InPlace 8 word m a (xs.set i v hi)) (atBoxed.heldOnce.lean_array_fset cold m a (BitVec.ofNat 64 i) v) := by
  rw [atBoxed.heldOnce.lean_array_fset_asks itselfToo ha]
  exact released_in_place ha (MachineCode.atBoxed.lean_array_fset_right itselfToo_copies h hi v)
theorem heldOnce.lean_array_uset_asks (copy : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (ha : IsAlone m a) (i v : BitVec 64) :
    heldOnce.lean_array_uset cold m a i v = MachineCode.lean_array_uset copy cold m a i v := by
  rw [heldOnce.lean_array_uset, MachineCode.lean_array_uset]
  simp only [alone ha, ↓reduceIte]
theorem heldOnce.lean_array_uset_right (hw : System.Platform.numBits = 64) (ha : IsAlone m a) (h : IsObjects m a xs) (i : USize)
    (hi : i.toNat < xs.size) (v : BitVec 64) :
    ThenReleased cold xs[i.toNat] (InPlace 8 word m a (xs.uset i v hi)) (heldOnce.lean_array_uset cold m a (i.toBitVec.cast hw) v) := by
  rw [heldOnce.lean_array_uset_asks itselfToo ha]
  exact released_in_place ha (MachineCode.lean_array_uset_right hw itselfToo_copies h i hi v)
theorem heldOnce.lean_array_set_asks (copy : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (ha : IsAlone m a) (i v : BitVec 64) :
    heldOnce.lean_array_set panic cold m a i v = MachineCode.lean_array_set panic copy cold m a i v := by
  rw [heldOnce.lean_array_set, MachineCode.lean_array_set]
  simp only [alone ha, ↓reduceIte]
theorem heldOnce.lean_array_set_right (hp : Keeps panic) (ha : IsAlone m a) (h : IsObjects m a xs) {i : Nat} {w : BitVec 64} (hw : IsAnIndex i w)
    (v : BitVec 64) :
    SetOrKept panic cold m a v xs[i]? (xs.set! i v) (InPlace 8 word m a (xs.set! i v))
      (heldOnce.lean_array_set panic cold m a w v) := by
  rw [heldOnce.lean_array_set_asks itselfToo ha]
  exact set_or_kept_in_place ha (MachineCode.lean_array_set_right itselfToo_copies hp h hw v)
theorem atSmall.heldOnce.lean_array_set_asks (copy : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (ha : IsAlone m a) (i v : BitVec 64) :
    atSmall.heldOnce.lean_array_set panic cold m a i v = MachineCode.atSmall.lean_array_set panic copy cold m a i v := by
  rw [atSmall.heldOnce.lean_array_set, MachineCode.atSmall.lean_array_set]
  simp only [alone ha, ↓reduceIte]
theorem atSmall.heldOnce.lean_array_set_right (hp : Keeps panic) (ha : IsAlone m a) (h : IsObjects m a xs) {i : Nat} (hs : i < 2 ^ 63)
    (v : BitVec 64) :
    SetOrKept panic cold m a v xs[i]? (xs.set! i v) (InPlace 8 word m a (xs.set! i v))
      (atSmall.heldOnce.lean_array_set panic cold m a (box i) v) := by
  rw [atSmall.heldOnce.lean_array_set_asks itselfToo ha]
  exact set_or_kept_in_place ha (MachineCode.atSmall.lean_array_set_right itselfToo_copies hp h hs v)
theorem atBoxed.heldOnce.lean_array_set_asks (copy : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (ha : IsAlone m a) (i v : BitVec 64) :
    atBoxed.heldOnce.lean_array_set panic cold m a i v = MachineCode.atBoxed.lean_array_set panic copy cold m a i v := by
  rw [atBoxed.heldOnce.lean_array_set, MachineCode.atBoxed.lean_array_set]
  simp only [alone ha, ↓reduceIte]
theorem atBoxed.heldOnce.lean_array_set_right (hp : Keeps panic) (ha : IsAlone m a) (h : IsObjects m a xs) (w : BitVec 64)
    (v : BitVec 64) :
    SetOrKept panic cold m a v xs[w.toNat]? (xs.set! w.toNat v) (InPlace 8 word m a (xs.set! w.toNat v))
      (atBoxed.heldOnce.lean_array_set panic cold m a w v) := by
  rw [atBoxed.heldOnce.lean_array_set_asks itselfToo ha]
  exact set_or_kept_in_place ha (MachineCode.atBoxed.lean_array_set_right itselfToo_copies hp h w v)
theorem heldOnce.lean_array_fswap_asks (copy : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (ha : IsAlone m a) (i j : BitVec 64) :
    heldOnce.lean_array_fswap m a i j = MachineCode.lean_array_fswap copy m a i j := by
  rw [heldOnce.lean_array_fswap, MachineCode.lean_array_fswap]
  simp only [alone ha, ↓reduceIte]
theorem heldOnce.lean_array_fswap_right (ha : IsAlone m a) (h : IsObjects m a xs) {i j : Nat} (hi : i < xs.size) (hj : j < xs.size) :
    InPlace 8 word m a (xs.swap i j hi hj) (heldOnce.lean_array_fswap m a (box i) (box j)) := by
  rw [heldOnce.lean_array_fswap_asks itselfToo ha]
  exact in_place ha (MachineCode.lean_array_fswap_right itselfToo_copies h hi hj)
theorem heldOnce.lean_array_uswap_asks (copy : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (ha : IsAlone m a) (i j : BitVec 64) :
    heldOnce.lean_array_uswap m a i j = MachineCode.lean_array_uswap copy m a i j := by
  rw [heldOnce.lean_array_uswap, MachineCode.lean_array_uswap]
  simp only [alone ha, ↓reduceIte]
theorem heldOnce.lean_array_uswap_right (ha : IsAlone m a) (h : IsObjects m a xs) {i j : Nat} (hi : i < xs.size) (hj : j < xs.size) :
    InPlace 8 word m a (xs.swap i j hi hj) (heldOnce.lean_array_uswap m a (BitVec.ofNat 64 i) (BitVec.ofNat 64 j)) := by
  rw [heldOnce.lean_array_uswap_asks itselfToo ha]
  exact in_place ha (MachineCode.lean_array_uswap_right itselfToo_copies h hi hj)
theorem heldOnce.lean_array_swap_asks (copy : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (ha : IsAlone m a) (i j : BitVec 64) :
    heldOnce.lean_array_swap m a i j = MachineCode.lean_array_swap copy m a i j := by
  rw [heldOnce.lean_array_swap, MachineCode.lean_array_swap]
  simp only [alone ha, ↓reduceIte]
theorem heldOnce.lean_array_swap_right (ha : IsAlone m a) (h : IsObjects m a xs) {i j : Nat} {w z : BitVec 64} (hw : IsAnIndex i w) (hz : IsAnIndex j z) :
    InPlace 8 word m a (xs.swapIfInBounds i j) (heldOnce.lean_array_swap m a w z) := by
  rw [heldOnce.lean_array_swap_asks itselfToo ha]
  exact in_place ha (MachineCode.lean_array_swap_right itselfToo_copies h hw hz)
theorem atSmall.heldOnce.lean_array_swap_asks (copy : Mem → BitVec 64 → BitVec 8 → Mem × BitVec 64) (ha : IsAlone m a) (i j : BitVec 64) :
    atSmall.heldOnce.lean_array_swap m a i j = MachineCode.atSmall.lean_array_swap copy m a i j := by
  rw [atSmall.heldOnce.lean_array_swap, MachineCode.atSmall.lean_array_swap]
  simp only [alone ha, ↓reduceIte]
theorem atSmall.heldOnce.lean_array_swap_right (ha : IsAlone m a) (h : IsObjects m a xs) {i j : Nat} (hs : i < 2 ^ 63) (ht : j < 2 ^ 63) :
    InPlace 8 word m a (xs.swapIfInBounds i j) (atSmall.heldOnce.lean_array_swap m a (box i) (box j)) := by
  rw [atSmall.heldOnce.lean_array_swap_asks itselfToo ha]
  exact in_place ha (MachineCode.atSmall.lean_array_swap_right itselfToo_copies h hs ht)

end

/-! ## Reference counts

What `inc` and `dec` of Lean's IR are in compiled code, `lean.h`'s `lean_inc_n`, `lean_dec` and `lean_dec_ref_known`. The code asks in another order than
`lean.h` does: for a persistent object first, whose count is 0 (spec 015 FR62). The theorems say that it does what `lean.h`'s functions do, for every
count that an object can have. -/

section
variable {m : Mem} {cold free : Mem → BitVec 64 → Mem}

/-- `lean_inc_n`: nothing for a small number, and an object is held `n` times more. (`n` is never more than 65,536: spec 015 FR102.) -/
def moreOf (m : Mem) (v : BitVec 64) (n : BitVec 32) : Mem := if v.toNat % 2 = 1 then m else countedBy m v n

theorem lean_inc_n_right (v : BitVec 64) (n : BitVec 32) : lean_inc_n m v n = some (moreOf m v n) := by
  rw [lean_inc_n, moreOf]
  simp only [last_of_byte, decide_eq_true_eq]
  by_cases h : v.toNat % 2 = 1
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]
    exact counts_right m v n some
theorem byLiteral.lean_inc_n_right (v : BitVec 64) (n : BitVec 32) : byLiteral.lean_inc_n m v n = some (moreOf m v n) :=
  MachineCode.lean_inc_n_right v n

theorem lean_dec_right (v : BitVec 64) : lean_dec cold m v = some (release cold m v) := releases_right m v some

/-- `lean_dec_ref_known`, of what may be a small number: of an object that nothing else holds the fields `at_` are released, one after the other, and then it's
freed; any other one is held once less. -/
def releaseKnown (cold free : Mem → BitVec 64 → Mem) (m : Mem) (v : BitVec 64) (at_ : List Nat) : Mem :=
  if v.toNat % 2 = 1 then m
  else if load 32 m v 0 = 1#32 then free (at_.foldl (fun m i => release cold m (load 64 m v i)) m) v
  else release cold m v

/-- The code of it: that of `release`, but for the last holder. -/
theorem known_right (v : BitVec 64) (at_ : List Nat) (r : Option Mem)
    (hr : r = some (free (at_.foldl (fun m i => release cold m (load 64 m v i)) m) v)) :
    (if band (ireduce 8 v) (iconst 8 0x1) != 0 then some m
    else if icmp_eq (load 32 m v 0) (iconst 32 0x0) != 0 then some m
    else if icmp_sle (load 32 m v 0) (iconst 32 0x1) != 0 then
      if icmp_eq (load 32 m v 0) (iconst 32 0x1) != 0 then r else some (cold m v)
    else some (store m (isub (load 32 m v 0) (iconst 32 0x1)) v 0)) = some (releaseKnown cold free m v at_) := by
  have he := releases_right (cold := cold) m v some
  simp only [releases] at he
  have h1 : (icmp_eq (load 32 m v 0) (iconst 32 0x1) != 0) = decide (load 32 m v 0 = 1#32) := by
    rw [icmp_eq, bit_ne]
    by_cases h : load 32 m v 0 = 1#32
    · rw [decide_eq_true h]; exact beq_iff_eq.mpr h
    · rw [decide_eq_false h]; exact beq_eq_false_iff_ne.mpr h
  simp only [last_of_byte, decide_eq_true_eq] at he ⊢
  rw [releaseKnown, h1]
  by_cases c1 : v.toNat % 2 = 1
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1] at he ⊢
  rw [if_neg c1]
  by_cases c2 : load 32 m v 0 = 1#32
  · rw [if_pos c2, c2, ← hr]; rfl
  · rw [if_neg c2, ← he]
    simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem ofNone.lean_dec_ref_known_right (v : BitVec 64) : ofNone.lean_dec_ref_known cold free m v = some (releaseKnown cold free m v []) :=
  known_right v [] _ rfl
theorem ofOne.lean_dec_ref_known_right (v : BitVec 64) : ofOne.lean_dec_ref_known cold free m v = some (releaseKnown cold free m v [8]) := by
  have h := known_right (cold := cold) (free := free) (m := m) v [8] (releases cold m (load 64 m v 8) fun m => some (free m v)) (by
    rw [releases_right]; simp only [List.foldl])
  rw [ofOne.lean_dec_ref_known]
  exact h
/-- (An object with more fields has the same code for each.) -/
theorem ofTwo.lean_dec_ref_known_right (v : BitVec 64) : ofTwo.lean_dec_ref_known cold free m v = some (releaseKnown cold free m v [8, 16]) := by
  have h := known_right (cold := cold) (free := free) (m := m) v [8, 16]
    (releases cold m (load 64 m v 8) fun m => releases cold m (load 64 m v 16) fun m => some (free m v)) (by
      rw [releases_right, releases_right]; simp only [List.foldl])
  rw [ofTwo.lean_dec_ref_known]
  exact h

/-! ### Fields that change hands

Where a function counts fields of an object right before it releases that (`lean_inc_n` of each, and then `lean_dec_ref`), compiled code asks first whether the object is held once
(spec 015 FR130). If it is, one reference of each field that's counted is the object's own, which goes over to the function; the other fields are released, and the object is freed.
Else the fields are counted and the object is released, as the function has it. `proofs/ir-ownership/Own/Hands.lean` proves of Lean's IR that this comes to the same as the counts and
the release one after the other; here is that the instructions do it. -/

/-- `release` of what is an object. -/
def releaseObject (cold : Mem → BitVec 64 → Mem) (m : Mem) (v : BitVec 64) : Mem :=
  if load 32 m v 0 = 0#32 then m else if (load 32 m v 0).toInt ≤ 1 then cold m v else store m (load 32 m v 0 - 1#32) v 0

theorem object_right (m : Mem) (v : BitVec 64) :
    (if icmp_eq (load 32 m v 0) (iconst 32 0x0) != 0 then some m
    else if icmp_sle (load 32 m v 0) (iconst 32 0x1) != 0 then some (cold m v)
    else some (store m (isub (load 32 m v 0) (iconst 32 0x1)) v 0)) = some (releaseObject cold m v) := by
  simp only [count_zero, count_last, decide_eq_true_eq, releaseObject]
  split
  · rfl
  · split <;> rfl

theorem count_one (c : BitVec 32) : (icmp_eq c (iconst 32 0x1) != 0) = decide (c = 1#32) := by
  rw [icmp_eq, bit_ne]
  by_cases h : c = 1#32
  · rw [decide_eq_true h]; exact beq_iff_eq.mpr h
  · rw [decide_eq_false h]; exact beq_eq_false_iff_ne.mpr h

/-- `lean_inc_n`, and what's behind it. -/
def mores (m : Mem) (v : BitVec 64) (n : BitVec 32) (k : Mem → Option Mem) : Option Mem :=
  if band (ireduce 8 v) (iconst 8 0x1) != 0 then k m
  else if icmp_eq (load 32 m v 0) (iconst 32 0x0) != 0 then k m
  else if icmp_slt (load 32 m v 0) (iconst 32 0x0) != 0 then
    if icmp_ugt (load 32 m v 0) (iconst 32 0x90000000) != 0 then k (atomic_rmw_sub m v n) else k m
  else k (store m (iadd (load 32 m v 0) n) v 0)

theorem mores_right (m : Mem) (v : BitVec 64) (n : BitVec 32) (k : Mem → Option Mem) : mores m v n k = k (moreOf m v n) := by
  rw [mores, moreOf]
  simp only [last_of_byte, decide_eq_true_eq]
  by_cases h : v.toNat % 2 = 1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    exact counts_right m v n k

/-- What's done: `alone` where the object `v` is held once, `else_` where it isn't. -/
def handsOver (m : Mem) (v : BitVec 64) (alone else_ : Mem) : Mem := if load 32 m v 0 = 1#32 then alone else else_

theorem hands_right (v : BitVec 64) {alone else_ : Mem} {a e : Option Mem} (ha : a = some alone) (he : e = some else_) :
    (if icmp_eq (load 32 m v 0) (iconst 32 0x1) != 0 then a else e) = some (handsOver m v alone else_) := by
  subst ha; subst he
  simp only [count_one, decide_eq_true_eq, handsOver]
  split <;> rfl

/-- One reference of the first field, `f`: that's the object's own. -/
theorem firstOver.lean_dec_ref_right (v f : BitVec 64) : firstOver.lean_dec_ref cold free m v f = some (handsOver m v
    (free (release cold m (load 64 m v 16)) v)
    (releaseObject cold (moreOf m f 1#32) v)) := by
  have h := hands_right (m := m) v (a := releases cold m (load 64 m v 16) fun m => some (free m v)) (e := mores m f (iconst 32 0x1) fun m =>
      if icmp_eq (load 32 m v 0) (iconst 32 0x0) != 0 then some m
      else if icmp_sle (load 32 m v 0) (iconst 32 0x1) != 0 then some (cold m v)
      else some (store m (isub (load 32 m v 0) (iconst 32 0x1)) v 0)) (releases_right ..)
    ((mores_right ..).trans (object_right ..))
  rw [firstOver.lean_dec_ref]
  exact h
/-- One of the second. -/
theorem secondOver.lean_dec_ref_right (v f : BitVec 64) : secondOver.lean_dec_ref cold free m v f = some (handsOver m v
    (free (release cold m (load 64 m v 8)) v)
    (releaseObject cold (moreOf m f 1#32) v)) := by
  have h := hands_right (m := m) v (a := releases cold m (load 64 m v 8) fun m => some (free m v)) (e := mores m f (iconst 32 0x1) fun m =>
      if icmp_eq (load 32 m v 0) (iconst 32 0x0) != 0 then some m
      else if icmp_sle (load 32 m v 0) (iconst 32 0x1) != 0 then some (cold m v)
      else some (store m (isub (load 32 m v 0) (iconst 32 0x1)) v 0)) (releases_right ..)
    ((mores_right ..).trans (object_right ..))
  rw [secondOver.lean_dec_ref]
  exact h
/-- One of the first, `f`, and two of the second, `g`: one of these is taken still. (Of more fields, and of more references, the code has the same for each.) -/
theorem bothOver.lean_dec_ref_right (v f g : BitVec 64) : bothOver.lean_dec_ref cold free m v f g = some (handsOver m v
    (free (moreOf m g 1#32) v)
    (releaseObject cold (moreOf (moreOf m f 1#32) g 2#32) v)) := by
  have h := hands_right (m := m) v (a := mores m g (iconst 32 0x1) fun m => some (free m v)) (e := mores m f (iconst 32 0x1) fun m => mores m g (iconst 32 0x2) fun m =>
      if icmp_eq (load 32 m v 0) (iconst 32 0x0) != 0 then some m
      else if icmp_sle (load 32 m v 0) (iconst 32 0x1) != 0 then some (cold m v)
      else some (store m (isub (load 32 m v 0) (iconst 32 0x1)) v 0)) (mores_right ..)
    ((mores_right ..).trans ((mores_right ..).trans (object_right ..)))
  rw [bothOver.lean_dec_ref]
  exact h

end

/-! ## Nothing left out

Each definition of the generator's has a theorem of its name, about it and about the declaration of Lean's that names the C function (`@[extern
"lean_uint8_add"]` stands at `UInt8.add`) or whose own name in C it is (`Int.toNat` is `l_Int_toNat`), and no theorem rests on more than Lean's own axioms. (`mixHash`, `Float.toFloat32` and
`Float32.toFloat` have no definition in Lean, and nor have the reference counts, and `minimum`, `maximum` and their `…Number` and the conversions from and to
numbers with a sign none in this version: there what the C function does is written down above, and for these last by Lean's own model, which v4.34.0 made their
definition.) -/

open Lean Elab Command in
run_cmd
  let env ← getEnv
  let undefined := ["lean_uint64_mix_hash", "lean_float_to_float32", "lean_float32_to_float", "lean_array_uswap", "lean_inc_n", "lean_dec",
    "lean_dec_ref_known", "lean_dec_ref"]
  let undefined := undefined ++ ["int8", "int16", "int32", "int64", "isize"].flatMap fun s =>
    ["lean_float_to_" ++ s, "lean_float32_to_" ++ s, "lean_" ++ s ++ "_to_float", "lean_" ++ s ++ "_to_float32"]
  let undefined := undefined ++ ["minimum", "minimum_number", "maximum", "maximum_number"].flatMap fun s => ["lean_float_" ++ s, "lean_float32_" ++ s]
  let written := env.constants.foldStage2 (fun (all : Array (Name × String)) n c =>
    match n, c with
    | .str p s, .defnInfo _ => if (s.startsWith "lean_" || s.startsWith "l_") && p.getRoot == `MachineCode then all.push (n, s) else all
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
    let ofLean := about.any fun d => d.mangle == s
    unless undefined.contains s || ofLean || (named.getD s []).any about.contains do throwError "{proof} isn't about {named.getD s []}"
    logInfo m!"'{proof}' depends on axioms: {(← collectAxioms proof).toList}"
  unless written.size > 541 do throwError "{written.size} functions"

end MachineCode
