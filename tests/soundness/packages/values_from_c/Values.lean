import Say

instance : Inhabited Pick := ⟨.neither⟩
@[extern "values_flag"] opaque flag (n : UInt32) : Bool
@[extern "values_order"] opaque order (n : UInt32) : Ordering
@[extern "values_half"] opaque half (n : UInt32) : Option Nat
@[extern "values_pick"] opaque pick (n : UInt32) : Pick
