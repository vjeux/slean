/-! spec 023 FR114: `withSynthesize` and `withSynthesizeLight` set aside the instances left pending
before them, so the `synthesizeSyntheticMVars` calls inside see only those made inside.
- `binrel%` runs under `withSynthesizeLight`: the `1` of `Fin (as.size + 1)` (stuck at its own
  operator tree) is not synthesized at `lo.1 ≤ hi.1`'s trees, but at the definition's end.
- `(e : T)` elaborates `T` under `withSynthesize (postpone := .yes)`: the `1` of `Fin (k + 1)` is
  synthesized before the `0` is elaborated against the type. -/

set_option pp.explicit true

def binSearchTy (as : Array Nat) (β : Type) :=
  (lo : Fin (as.size + 1)) → (hi : Fin as.size) → (lo.1 ≤ hi.1) → β

#print binSearchTy

#check fun (n : Nat) => have k := n + 0; (0 : Fin (k + 1))
