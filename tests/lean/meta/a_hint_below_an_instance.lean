import Lean
open Lean Meta
/-! spec 027 FR43: two terms that are one by a unification hint alone, in what `whnfCore`, `whnf` and `isDefEq` answer, and a hint
that needs an instance, which is there below one binder and not below another. `Meta` keeps no such reduction of a term with
variables, and one of a closed term by `whnf` alone. (Until Dec 28, 2026 a reduction of a term without variables never asked for a
hint, so `decide` failed on the first two examples; and one that was found where there's no instance was kept below one.) -/

class D (n : Nat) where
  val : Nat
def fd (_ _ : Nat) : Int := 0
def gd (_ _ : Nat) : Int := 0
def fn (_ _ : Nat) : Int := 0
def gn (_ _ : Nat) : Int := 0
unif_hint [D 5] where
  ⊢ fd 1 3 =?= gd 1 3
unif_hint where
  ⊢ fn 1 3 =?= gn 1 3
attribute [irreducible] fd gd fn gn
def zeroI : Int := 0

/-! ## By tactics -/

axiom same : (fn 1 3 ≤ zeroI) = (gn 1 3 ≤ zeroI)
/-- 7 behind a cast between two types that are one by the second hint. -/
noncomputable abbrev T : Nat := (Eq.rec (motive := fun _ _ => Nat × Nat) (7, 7) same : Nat × Nat).1
example : T = 7 := by decide
example : T ≤ 8 := by decide
example : T = 7 := by rfl
example : T = 7 := by simp [T]
example : T = 7 := by decide +kernel
#reduce T

axiom same' : (fd 1 3 ≤ zeroI) = (gd 1 3 ≤ zeroI)
noncomputable abbrev T' : Nat := (Eq.rec (motive := fun _ _ => Nat × Nat) (7, 7) same' : Nat × Nat).1
#reduce T'
section
local instance : D 5 := ⟨0⟩
#reduce T'
example : T' = 7 := by decide
end
#reduce T'

/-! ## By `Meta`, one after the other in one question -/

def lit (n : Nat) := mkNatLit n
/-- `(u = v ▸ (x, x)).1` for `u : l 1 3 ≤ i` and `v : r 1 3 ≤ i`: it's `x` if `u` and `v` are one, and stuck otherwise. -/
def stuck (l r : Name) (i x : Expr) : MetaM Expr := do
  let nat := mkConst ``Nat
  let of (c : Name) := mkApp2 (mkConst c) (lit 1) (lit 3)
  let (u, v) := (← mkAppM ``LE.le #[of l, i], ← mkAppM ``LE.le #[of r, i])
  let motive := mkLambda `x .default (mkSort 0) (mkApp2 (mkConst ``Prod [0, 0]) nat nat)
  let xx := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat x x
  let h ← mkSorry (← mkEq u v) true
  return .proj ``Prod 0 (mkAppN (mkConst ``Eq.ndrec [1, 1]) #[mkSort 0, u, motive, xx, v, h])
def d5 := mkApp (mkConst ``D) (lit 5)
/-- Below an instance, below a variable of its type that is none, below another instance, and below none. -/
def places : Array (String × (Expr → MetaM Expr)) := #[
  ("alone", pure),
  ("one", fun e => withLocalDecl `s .instImplicit d5 fun s => mkLambdaFVars #[s] e),
  ("a variable", fun e => withLocalDecl `s .default (mkConst ``Nat) fun s => mkLambdaFVars #[s] e),
  ("another", fun e => withLocalDecl `s .instImplicit (mkApp (mkConst ``D) (lit 6)) fun s => mkLambdaFVars #[s] e)]

def ask (x i : Expr) : MetaM Unit := do
  let t ← stuck ``fd ``gd i x
  let id' (e : Expr) := mkApp2 (mkConst ``id [1]) (mkConst ``Nat) e
  for (n, p) in places do
    let mut out := #[]
    for (_, q) in places do
      -- The same term at two places, the second time beside `x` itself.
      let l ← mkAppM ``PProd.mk #[← p t, ← q t]
      let r ← mkAppM ``PProd.mk #[← p (id' t), ← q x]
      out := out.push (← isDefEq l r)
    logInfo m!"{n}: {out}"
  let is (e : Expr) := return (← whnfCore e) == x
  let below (k : MetaM Bool) := withLocalDecl `s .instImplicit d5 fun _ => k
  logInfo m!"whnfCore: {← is t} {← below (is t)} {← is t} {← below (is t)}"
  logInfo m!"with the other hint: {← is (← stuck ``fn ``gn i x)}"
run_meta withLocalDeclD `i (mkConst ``Int) fun i => withLocalDeclD `x (mkConst ``Nat) fun x => ask x i
run_meta ask (lit 7) (mkConst ``zeroI)
