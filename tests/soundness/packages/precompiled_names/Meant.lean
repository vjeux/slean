import Named
/-! A precompiled module that calls the constant whose name `Own`, which it doesn't import, has for a helper. -/
@[noinline] def Meant.g (n : Nat) : Nat := Own.fs._lam_0 n
theorem Meant.g_eq : Meant.g 0 = 100 := rfl
