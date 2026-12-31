import BigNumbers.Limbs
import BigNumbers.Sums
import BigNumbers.Shifts
import BigNumbers.Signs
import BigNumbers.Products
import BigNumbers.Karatsuba
import BigNumbers.OneLength
import BigNumbers.Toom
import BigNumbers.ByOne
import BigNumbers.Folded
import BigNumbers.ByTwo
import BigNumbers.Division
import BigNumbers.LongDivision
import BigNumbers.Quotients
import BigNumbers.Exact
import BigNumbers.Fermat
import BigNumbers.Transform
import BigNumbers.Schonhage
import BigNumbers.Whole
import BigNumbers.Inverse
import BigNumbers.Halves
import BigNumbers.Gcd
import BigNumbers.Lehmer
import BigNumbers.HalfGcd
import BigNumbers.Powers
import BigNumbers.Decimal
import BigNumbers.Root
import BigNumbers.Library
import BigNumbers.Bits
import BigNumbers.Vectors
import BigNumbers.Integers

/-!
# Arithmetic on numbers of any length

What `engines/slean-base/src/mag` and the runtime compute is what Lean defines, for numbers of any length and whatever their limbs are: each function
of the code is written here as it stands there, on lists of limbs, and a theorem says which number comes out. The tables in the parts' headers name the
functions and hold them to the code (`cargo xtask proof-check`, spec 003 FR35). `Tie.lean` computes with the functions here what the code computed in
`numbers_are_the_proved_ones`, limb for limb (spec 006 FR19).

* `Limbs`: a number as limbs, without zeros above them.
* `Sums`: sums and differences.
* `Shifts`: shifts, a single bit, `&&&`, `|||`, `^^^`, and the order.
* `Signs`: the runtime's natural numbers and integers.
* `Products`: products by hand, and squares.
* `Karatsuba`: Karatsuba's product, a longer number by pieces, and which way a product takes.
* `Toom`: Toom and Cook's products in three and in four pieces, and their squares.
* `Fermat`, `Transform`, `Schonhage`: Schönhage and Strassen's transform, from the numbers modulo `β^n + 1` to the product.
* `Whole`: every product, with all of these ways one in the other.
* `Halves`: the lower half of a product, by rows and by Mulders' way.
* `Inverse`: very long divisions, by the divisor's inverse; and with it every quotient and remainder that the code finds.
* `ByOne`: quotients and remainders by one limb.
* `ByTwo`: by two limbs, and which way is taken.
* `Division`, `LongDivision`, `Quotients`: by more limbs, one after the other, by halves, and from the highest limbs alone.
* `Exact`: quotients of multiples, from the lowest limb up.
* `Lehmer`: Lehmer's steps of the greatest common divisor.
* `HalfGcd`: its half-gcds, for long numbers.
* `Gcd`: the greatest common divisor's twos.
* `Powers`: powers, and division by a power of two.
* `Decimal`: printing and reading.
* `Root`: the square root.
* `Bits`, `Vectors`, `Integers`: numbers of so many bits, `BitVec`'s functions, and `Int`'s and `Nat`'s of bits.
* `Library`: functions that Lean defines in Lean, for which compiled code calls the runtime.
-/

#print axioms BigNumbers.addMag_right
#print axioms BigNumbers.addMag_normal
#print axioms BigNumbers.subMag_right
#print axioms BigNumbers.sum_right
#print axioms BigNumbers.difference_right
#print axioms BigNumbers.negate_right
#print axioms BigNumbers.rowInTurns_eq
#print axioms BigNumbers.shlMag_right
#print axioms BigNumbers.shlMag_normal
#print axioms BigNumbers.shlMag_length
#print axioms BigNumbers.shrMag_right
#print axioms BigNumbers.bit_right
#print axioms BigNumbers.andMag_right
#print axioms BigNumbers.orMag_right
#print axioms BigNumbers.xorMag_right
#print axioms BigNumbers.cmpMag_right
#print axioms BigNumbers.natSub_right
#print axioms BigNumbers.natSub_below
#print axioms BigNumbers.intSum_right
#print axioms BigNumbers.intNeg_right
#print axioms BigNumbers.intMul_right
#print axioms BigNumbers.intCmp_right
#print axioms BigNumbers.intCmpByLength_right
#print axioms BigNumbers.bigEq_right
#print axioms BigNumbers.div2by1_right
#print axioms BigNumbers.reciprocalOfPairs_right
#print axioms BigNumbers.div3by1_right
#print axioms BigNumbers.byLimb_right
#print axioms BigNumbers.byLimb_digits
#print axioms BigNumbers.leftOf_right
#print axioms BigNumbers.folded_right
#print axioms BigNumbers.remLimb_right
#print axioms BigNumbers.byLimb_rest
#print axioms BigNumbers.reciprocal3by2_right
#print axioms BigNumbers.div3by2_right
#print axioms BigNumbers.byTwo_right
#print axioms BigNumbers.divMag_right
#print axioms BigNumbers.divMag_normal
#print axioms BigNumbers.subMul_right
#print axioms BigNumbers.byDigits_right
#print axioms BigNumbers.byDigits_cut
#print axioms BigNumbers.Near.right
#print axioms BigNumbers.divideBy_right
#print axioms BigNumbers.needs_right
#print axioms BigNumbers.quotientBy_right
#print axioms BigNumbers.estimate_right
#print axioms BigNumbers.leave_right
#print axioms BigNumbers.divideInPlace_right
#print axioms BigNumbers.quotients_and_remainders
#print axioms BigNumbers.oddInverse_right
#print axioms BigNumbers.fromBelow_right
#print axioms BigNumbers.belowByLimb_right
#print axioms BigNumbers.exactMag_right
#print axioms BigNumbers.int_exact_right
#print axioms BigNumbers.settle_right
#print axioms BigNumbers.negateF_right
#print axioms BigNumbers.addF_right
#print axioms BigNumbers.subF_right
#print axioms BigNumbers.shiftF_right
#print axioms BigNumbers.fold_sum
#print axioms BigNumbers.fold_difference
#print axioms BigNumbers.twist_right
#print axioms BigNumbers.transforms_convolve
#print axioms BigNumbers.negacyclic_product
#print axioms BigNumbers.forwardF_right
#print axioms BigNumbers.backwardF_right
#print axioms BigNumbers.fftF_right
#print axioms BigNumbers.fermatF_right
#print axioms BigNumbers.wrappedF_right
#print axioms BigNumbers.productF_right
#print axioms BigNumbers.shapeF_shapes
#print axioms BigNumbers.piecesF_right
#print axioms BigNumbers.product_right
#print axioms BigNumbers.everyProduct_right
#print axioms BigNumbers.putRight_right
#print axioms BigNumbers.invert_right
#print axioms BigNumbers.block_right
#print axioms BigNumbers.byInverse_right
#print axioms BigNumbers.quotientByInverse_right
#print axioms BigNumbers.divisions_right
#print axioms BigNumbers.byRows_right
#print axioms BigNumbers.mulLow_right
#print axioms BigNumbers.gcdMag_right
#print axioms BigNumbers.quotient_below
#print axioms BigNumbers.gcdByLimb_right
#print axioms BigNumbers.restByLimb_right
#print axioms BigNumbers.trailing_wrapping
#print axioms BigNumbers.gcd_twos
#print axioms BigNumbers.toDecimal_right
#print axioms BigNumbers.powers_right
#print axioms BigNumbers.divide_right
#print axioms BigNumbers.writePart_right
#print axioms BigNumbers.read_right
#print axioms BigNumbers.test_bit_right
#print axioms BigNumbers.repr_right
#print axioms BigNumbers.slice_to_nat_right
#print axioms BigNumbers.slice_to_nat_opt_right
#print axioms BigNumbers.tdiv_right
#print axioms BigNumbers.ediv_right
#print axioms BigNumbers.by_zero
#print axioms BigNumbers.powMag_right
#print axioms BigNumbers.pow_room_right
#print axioms BigNumbers.log2Exact_right
#print axioms BigNumbers.shr_div
#print axioms BigNumbers.low_limb_mod
#print axioms BigNumbers.shl_mul
#print axioms BigNumbers.rootStep_right
#print axioms BigNumbers.root_right
#print axioms BigNumbers.sqrtMag_right
#print axioms BigNumbers.sqrt_right
#print axioms BigNumbers.lowMag_right
#print axioms BigNumbers.of_nat_right
#print axioms BigNumbers.add_right
#print axioms BigNumbers.sub_right
#print axioms BigNumbers.mul_right
#print axioms BigNumbers.neg_right
#print axioms BigNumbers.not_right
#print axioms BigNumbers.all_ones_right
#print axioms BigNumbers.msb_right
#print axioms BigNumbers.to_int_right
#print axioms BigNumbers.of_int_right
#print axioms BigNumbers.slt_right
#print axioms BigNumbers.sle_right
#print axioms BigNumbers.shift_left_right
#print axioms BigNumbers.extract_right'
#print axioms BigNumbers.append_right'
#print axioms BigNumbers.sign_extend_right
#print axioms BigNumbers.sshift_right_right
#print axioms BigNumbers.rotate_left_right
#print axioms BigNumbers.rotate_right_right
#print axioms BigNumbers.reverse_right'
#print axioms BigNumbers.clz_right
#print axioms BigNumbers.ctz_right
#print axioms BigNumbers.cpop_right
#print axioms BigNumbers.hash_right
#print axioms BigNumbers.adc_right
#print axioms BigNumbers.int_shift_left_right
#print axioms BigNumbers.int_shift_right_right
#print axioms BigNumbers.int_not_right
#print axioms BigNumbers.int_sign_right
#print axioms BigNumbers.int_zeros_right
#print axioms BigNumbers.to_digits_right
#print axioms BigNumbers.next_power_of_two_right
#print axioms BigNumbers.rowAsWritten_eq
#print axioms BigNumbers.byHand_right
#print axioms BigNumbers.schoolFrom_right
#print axioms BigNumbers.school_right
#print axioms BigNumbers.pairs_right
#print axioms BigNumbers.squareFew_right
#print axioms BigNumbers.mulMag_right
#print axioms BigNumbers.signedStep_right
#print axioms BigNumbers.signedLoop_right
#print axioms BigNumbers.bothLoop_eq
#print axioms BigNumbers.applyInto_right
#print axioms BigNumbers.start_det
#print axioms BigNumbers.lehmerStep_right
#print axioms BigNumbers.gcdBy_right
#print axioms BigNumbers.gcdMag_lehmer
#print axioms BigNumbers.addMul_right
#print axioms BigNumbers.sparse_right
#print axioms BigNumbers.piecesFrom_right
#print axioms BigNumbers.squarePieces_right
#print axioms BigNumbers.distance_right
#print axioms BigNumbers.karatsuba_right
#print axioms BigNumbers.ofLength_right
#print axioms BigNumbers.byPieces_right
#print axioms BigNumbers.multiply_right
#print axioms BigNumbers.mulMag_multiply_right
#print axioms BigNumbers.ofOneLength_right
#print axioms BigNumbers.combined_right
#print axioms BigNumbers.exact_right
#print axioms BigNumbers.sign_right
#print axioms BigNumbers.exec_right
#print axioms BigNumbers.toom3Steps_right
#print axioms BigNumbers.toom4Steps_right
#print axioms BigNumbers.values3_right
#print axioms BigNumbers.values4_right
#print axioms BigNumbers.toom3_right
#print axioms BigNumbers.toom4_right
#print axioms BigNumbers.toom6Steps_right
#print axioms BigNumbers.horner_right
#print axioms BigNumbers.evenOdd_right
#print axioms BigNumbers.values6_right
#print axioms BigNumbers.toom6Products_right
#print axioms BigNumbers.recompose6_right
#print axioms BigNumbers.toom6_right
#print axioms BigNumbers.toom32Steps_right
#print axioms BigNumbers.toom32Products_right
#print axioms BigNumbers.recompose32_right
#print axioms BigNumbers.toom32_right
#print axioms BigNumbers.evenOddOf_right
#print axioms BigNumbers.toom43Steps_right
#print axioms BigNumbers.toom43Products_right
#print axioms BigNumbers.recompose43_right
#print axioms BigNumbers.toom43_right
#print axioms BigNumbers.toom53Products_right
#print axioms BigNumbers.toom53_right
#print axioms BigNumbers.toom8Steps_right
#print axioms BigNumbers.recompose8_right
#print axioms BigNumbers.toom63Products_right
#print axioms BigNumbers.toom63_right
#print axioms BigNumbers.toom54Products_right
#print axioms BigNumbers.toom54_right
#print axioms BigNumbers.mulMag_toom_right
#print axioms BigNumbers.timesLimb_right
#print axioms BigNumbers.halves2_right
#print axioms BigNumbers.toom42Products_right
#print axioms BigNumbers.toom42_right
#print axioms BigNumbers.reduceByTop_takes
#print axioms BigNumbers.halfGcd_right
#print axioms BigNumbers.halfGcds_right
#print axioms BigNumbers.sumOf_right
#print axioms BigNumbers.gcdMag_proved
