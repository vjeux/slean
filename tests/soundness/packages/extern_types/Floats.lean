/-- `lean_uint64_to_float` takes 64 bits. -/
@[extern "lean_uint64_to_float"] def Floats.of (n : UInt32) : Float := n.toUInt64.toFloat
