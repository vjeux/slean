import Lean
/-!
spec 027 FR27: `simp` of a `have` telescope keeps a value or a body it does not change as it is, its
binder names included: `MonadSimp.simp`'s `r.expr == e` is `Expr.eqv`, which sets binder names
aside, and the result may be another term `==` to `e`, one the cache answered for an earlier
occurrence. Well-founded recursion's preprocessing shows it: `Lean.ConstTrie.ofArrays.go`'s second
`names[i]` lost its own proof, so its function had one auxiliary theorem fewer than stock Lean's.
-/
open Lean Meta

axiom P : Prop
axiom mk : (P → P) → P
opaque f : P → Nat
structure C where
  v : Nat
instance : Inhabited C := ⟨⟨0⟩⟩
def C.add (b : C) (_n : Nat) : C := b
opaque D.add (b : Nat) (_n : Nat) : Nat
opaque r : Nat → C → C
opaque q : Nat → Nat → Nat

/-- The preprocessing's result, its binder names printed. -/
def report (s : String) (e : Expr) : MetaM Unit := do
  check e
  let r ← Lean.Elab.WF.preprocess e
  IO.println s!"{s}: {r.expr}"

run_meta do
  -- `f (mk fun n => n)`: `p `x` and `p `y` are `==`, and not the same term.
  let p (n : Name) := mkApp (mkConst ``f) (mkApp (mkConst ``mk) (.lam n (mkConst ``P) (.bvar 0) .default))
  let c (x : Expr) := mkApp (mkConst ``C.mk) x
  let add (x y : Expr) := mkApp2 (mkConst ``C.add) x y
  let addD (x y : Expr) := mkApp2 (mkConst ``D.add) x y
  let nat := mkConst ``Nat
  let C := mkConst ``C
  report "a structure" (.lam `i nat (.letE `b C (c (p `x)) (add (.bvar 0) (p `y)) false) .default)
  report "a number" (.lam `i nat (.letE `b nat (p `x) (addD (.bvar 0) (p `y)) false) .default)
  report "no let" (.lam `i nat (add (c (p `x)) (p `y)) .default)
  report "a deeper body" (.lam `i nat (.letE `b C (c (p `x)) (mkApp2 (mkConst ``r) (.bvar 1) (add (.bvar 0) (p `y))) false) .default)
  report "a first argument" (.lam `i nat (.letE `b nat (p `x) (mkApp2 (mkConst ``q) (p `y) (.bvar 0)) false) .default)
  report "two lets" (.lam `i nat (.letE `a nat (p `x) (.letE `b nat (addD (.bvar 0) (p `y)) (addD (.bvar 0) (p `z)) false) false) .default)
  report "a changed value" (.lam `i C (.letE `b C (c (addD (mkApp (mkConst ``C.v) (.bvar 0)) (p `x))) (add (.bvar 0) (p `y)) false) .default)

/-- The recursion `Lean.ConstTrie.ofArrays` is written with. -/
def go (names vals : Array Nat) (i : Nat) (b : C) : C :=
  if h : i < names.size ∧ i < vals.size then
    let b : C := C.mk (b.v + names[i] + vals[i])
    go names vals (i + 1) (b.add names[i])
  else
    b
termination_by names.size - i

run_meta do
  let some (.defnInfo d) := (← getEnv).find? (.str ``go "_unary") | throwError "no go._unary"
  let proofs := d.value.foldConsts #[] fun c cs =>
    if (toString c).splitOn "._proof_" |>.length |> (· > 1) then cs.push c else cs
  IO.println s!"go._unary uses {proofs}"
