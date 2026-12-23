/-! Exported names that slean's own program defines and stock Lean's does not. -/
@[noinline, export blake3_hasher_init] def moved (n : Nat) : Nat := n + 5
@[noinline, export slean_abi_hook_original] def grown (n : Nat) : Nat := n * 3
@[noinline] def both (n : Nat) : Nat := moved n + grown n
