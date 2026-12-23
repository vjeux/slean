module
public import M.Named
public import M.Helper
/-- The function of `M.Named` is the one that is meant, and it is the first; `M.Helper` has a helper of that name. -/
@[expose, noinline] public def L.uses (n : Nat) : Nat := L.fs._lam_0 n
public theorem L.uses_eq : L.uses 0 = 100 := rfl
