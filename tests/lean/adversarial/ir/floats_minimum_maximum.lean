-- min-lean: 4.36.0 (`Float.minimum`, `maximum`, `minimumNumber` and `maximumNumber`, and Lean's model of a `Float`, are new there)
/-!
Adversarial IR test (spec 006 FR16, spec 015 FR114): IEEE's `minimum` and `maximum`, no number where one of the two is none, and -0 below 0; and
`minimumNumber` and `maximumNumber`, the other one there: as compiled code has them, with operands that are literals, too, and beside what
Lean's model of a `Float` says of the same numbers.
-/

@[noinline] def both (a b : Float) : List UInt64 :=
  [min a b, max a b, a.minimum b, a.maximum b, a.minimumNumber b, a.maximumNumber b, min a 0, max a 0, max 0 a, min (-0.0) a, max (-0.0) a,
   a.minimumNumber 1.5, a.maximumNumber (0 / 0)].map Float.toBits
@[noinline] def both32 (a b : Float32) : List UInt32 :=
  [min a b, max a b, a.minimum b, a.maximum b, a.minimumNumber b, a.maximumNumber b, min a 0, max a 0, max 0 a, min (-0.0) a, max (-0.0) a,
   a.minimumNumber 1.5, a.maximumNumber (0 / 0)].map Float32.toBits

def smaller_and_greater : IO Unit := do
  let some' := [0, -0.0, 1, -1.5, 5e-324, -1e-40, 1e300, 1 / 0, -1 / 0, 0 / 0]
  for a in some' do
    for b in some' do
      IO.println s!"{a} {b}: {both a b} {both32 a.toFloat32 b.toFloat32}"

/-! What the kernel says by Lean's model, and compiled code by the machine's instructions. -/

theorem as_the_model : (Float.maximum (-0.0) 0).toBits = 0 ∧ (Float.minimum 0 (-0.0)).toBits = 0x8000000000000000 ∧
    (Float.maximum 1 (0 / 0)).toBits = 0x7ff8000000000000 ∧ (Float.maximumNumber 1 (0 / 0)).toBits = 0x3ff0000000000000 ∧
    (Float.ofBits 0xfff0000000000001).toBits = 0x7ff8000000000000 ∧ (300.7 : Float).toUInt8 = 255 ∧ (-0.9 : Float).toInt8 = 0 ∧
    (-129.0 : Float).toInt8 = -128 ∧ (0 / 0 : Float).toInt32 = 0 ∧ (1 / 0 : Float).toUInt16 = 65535 ∧ (9223372036854775807 : Int64).toFloat.toBits = 0x43e0000000000000 ∧
    (9007199254740993 : UInt64).toFloat.toBits = 0x4340000000000000 ∧ (9007199254740995 : UInt64).toFloat.toBits = 0x4340000000000002 := by
  native_decide
theorem and_by_the_kernel : (Float.maximum (-0.0) 0).toBits = 0 ∧ (Float.maximumNumber 1 (0 / 0)).toBits = 0x3ff0000000000000 ∧
    (300.75 : Float).toUInt8 = 255 ∧ (-129.0 : Float).toInt8 = -128 ∧ (9007199254740993 : UInt64).toFloat.toBits = 0x4340000000000000 := by
  decide +kernel

def main : IO Unit := smaller_and_greater

#eval main
