-- check-output
import Lean
/-! spec 027 FR77: as caches_and_places.lean, for walks whose cache shows only in how many names they take: two functions that differ in the
place of a syntax alone. (By elaborator core.) -/
open Lean Meta
def at_ (pos : Nat) (e : Expr) : Expr :=
  let info := SourceInfo.synthetic ⟨pos⟩ ⟨pos + 6⟩
  .mdata (KVMap.insert {} `_patWithRef (.ofSyntax (.node info ``Parser.Term.hole #[.atom info "_"]))) e
def nat := mkConst ``Nat
opaque both : (Nat → Nat) → (Nat → Nat) → Prop
def fn (p : Nat) : Expr := .lam `n nat (.lam `k nat (mkApp2 (mkConst ``Nat.add) (at_ p (.bvar 0)) (.bvar 1)) .default) .default
opaque both2 : (Nat → Nat → Nat) → (Nat → Nat → Nat) → Prop
def names (x : MetaM α) : MetaM Nat := do
  let before := (← getNGen).idx
  discard x
  return (← getNGen).idx - before
run_meta do
  for (p, q) in [(1, 1), (1, 2)] do
    let e := mkApp2 (mkConst ``both2) (fn p) (fn q)
    let l (e : Expr) := mkLet `w nat (mkRawNatLit 1) (mkApp2 (mkConst ``Nat.add) e (.bvar 0))
    let two := mkApp2 (mkConst ``both2) (.lam `n nat (.lam `k nat (l (at_ p (.bvar 0))) .default) .default) (.lam `n nat (.lam `k nat (l (at_ q (.bvar 0))) .default) .default)
    IO.println s!"{p} {q}: check {← names (check e)}, check of `let`s {← names (check two)}, letToHave {← names (letToHave two)}, \
      dsimp {← names (dsimp e (← Simp.mkContext {}))}, simp {← names (simp e (← Simp.mkContext {}))}, reduce {← names (reduce e)}, \
      zetaReduce {← names (zetaReduce two)}, isTypeCorrect {← names (isTypeCorrect two)}, inferType {← names (inferType two)}"
