/-!
spec 036 FR5 Layer 2 (v4.33–v4.35): v4.36 added `reduceAnd`, `reduceOr`, `reduceXor`,
`reduceShiftLeft`, `reduceShiftRight` and `reduceNot` to the simprocs `declare_uint_simprocs` and
`declare_sint_simprocs` declare for `UInt8`…`UInt64` and `Int8`…`Int64`
(Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean, SInt.lean). Up to v4.35 `simp` does not
evaluate those operations on literals and makes no progress here; slean registered v4.36's
simprocs on every version. Byte-identical against stock v4.33.1, v4.34.1 and v4.35.0, and
against stock v4.36.0, where the first three examples succeed.
-/

example : (12 : UInt8) &&& 10 = 8 := by simp
example : (12 : Int16) ||| 3 = 15 := by simp
example : (1 : UInt32) <<< 4 = 16 := by simp
example : ~~~(0 : UInt8) = 255 := by simp
