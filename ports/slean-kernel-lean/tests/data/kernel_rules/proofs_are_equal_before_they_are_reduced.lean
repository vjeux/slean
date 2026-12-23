import Lean
open Lean Meta
set_option linter.all false

/-! Two proofs of one proposition: Lean v4.37 looks at their types first; Lean up to v4.36 first reduces both, here
in millions of steps (`is_def_eq_core`, src/kernel/type_checker.cpp). -/

opaque P : True → Nat
/-- `Nat.rec trivial (fun _ h => h) n`, a proof that takes `n` steps to reduce. -/
def long (n : Nat) : Expr :=
  mkApp4 (mkConst ``Nat.rec [0]) (.lam `n (mkConst ``Nat) (mkConst ``True) .default) (mkConst ``trivial)
    (.lam `n (mkConst ``Nat) (.lam `h (mkConst ``True) (.bvar 0) .default) .default) (mkRawNatLit n)
run_meta do
  let nat := mkConst ``Nat
  let p := mkApp (mkConst ``P)
  for (what, a, b) in [("a short proof", long 3, mkConst ``trivial), ("a long one", long 30000000, mkConst ``trivial), ("two long ones", long 30000000, long 30000001)] do
    let answer := match (← getEnv).toKernelEnv.addDecl (maxHeartbeats.set {} 20000) (.thmDecl {
        name := `X, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) nat (p a) (p b)
        value := mkApp2 (mkConst ``Eq.refl [1]) nat (p b) }) with
      | .ok _ => "accept"
      | .error .deterministicTimeout | .error .deepRecursion => "too long"
      | .error _ => "refuse"
    IO.println s!"{what}: {answer}"
