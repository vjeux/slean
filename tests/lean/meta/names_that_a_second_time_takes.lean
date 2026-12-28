import Lean
open Lean Meta
/-! spec 027 FR70: how many names a question takes that reduces a term with a variable more than once.

Of what such a reduction does, `Meta` keeps what a closed term in it reduces to and what a search for an instance finds, or that
there is none. The first time each of these asks `isDefEq`, which empties the caches of the `isDefEq` around it, so what was found
there before is found again, with new names. The next time they're known, nothing is emptied, and it's found once. So the first
time takes more names than each later one, and more than those of the search and the closed term alone. -/
def names (x : MetaM α) : MetaM (α × Nat) := do
  let g ← getNGen
  let r ← x
  return (r, (← getNGen).idx - g.idx)

/-! ## A closed term: a `match` on a number, which asks whether `0 = 0` is decided -/

def m (k : Int) : Int := match k with | 0 => (-3 : Int) | 1 => k | _ => (-1 : Int)
def m2 (k : Int) : Int := match k with | 5 => (-3 : Int) | 1 => k | 7 => (-1 : Int) | _ => 2

/-- `h`, a proof of `j + i ≤ m k`, by `Eq.ndrec` a proof `p` of `i + j + 3 ≤ 0`: `simp only [heq_eq_eq]` on `p ≍ h`, on both
`p ≍ h` and `h ≍ p`, and once more on each. -/
def closed (c : Name) (k : Option Int) : MetaM Unit :=
  withLocalDeclD `i (mkConst ``Int) fun i => withLocalDeclD `j (mkConst ``Int) fun j => do
    let le (a b : Expr) := mkAppM ``LE.le #[a, b]
    let add (a b : Expr) := mkAppM ``HAdd.hAdd #[a, b]
    let some e ← unfoldDefinition? (mkApp (mkConst c) (k.elim i toExpr)) | throwError "no value"
    let u ← le (← add j i) e
    let v ← le (← add (← add i j) (toExpr (3 : Int))) (toExpr (0 : Int))
    withLocalDeclD `h u fun h => do
      let motive := mkLambda `x .default (mkSort 0) (.bvar 0)
      let p := mkAppN (mkConst ``Eq.ndrec [0, 1]) #[mkSort 0, u, motive, h, v, ← mkSorry (← mkEq u v) true]
      let (l, r) := (mkApp4 (mkConst ``HEq [0]) v p u h, mkApp4 (mkConst ``HEq [0]) u h v p)
      let ctx ← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addConst ``heq_eq_eq])
      let mut out := #[]
      for e in [l, mkApp2 (mkConst ``And) l r, l, mkApp2 (mkConst ``Or) r l] do
        out := out.push (← names (return (← simp e ctx).1.expr == e))
      IO.println s!"{c} {k}: {out}"
run_meta closed ``m none
run_meta closed ``m (some 0)
run_meta closed ``m (some 1)
run_meta closed ``m (some 7)
run_meta closed ``m2 none
run_meta closed ``m2 (some 5)
run_meta closed ``m2 (some 8)

/-! ## A search: a unification hint's instance, which there isn't, or is -/

class D (n : Nat) where
  val : Nat
class E (n : Nat) where
  val : Nat
instance e0 : E 0 := ⟨0⟩
instance es (n : Nat) [E n] : E (n + 1) := ⟨E.val n⟩
def f (_ _ : Nat) : Int := 0
def g (_ _ : Nat) : Int := 0
def f' (_ _ : Nat) : Int := 0
def g' (_ _ : Nat) : Int := 0
unif_hint fg [D 5] where
  ⊢ f 1 3 =?= g 1 3
unif_hint fg' [E 5] where
  ⊢ f' 1 3 =?= g' 1 3
attribute [irreducible] f g f' g'

/-- `(u = v ▸ (x, x)).1`, stuck, since `f 1 3 ≤ i` isn't `g 1 3 ≤ i + 1`: `k` times, beside the same under `id`s, compared in one
question; twice. -/
def searched (f g : Name) (k : Nat) : MetaM Unit :=
  withLocalDeclD `i (mkConst ``Int) fun i => withLocalDeclD `x (mkConst ``Nat) fun x => do
    let nat := mkConst ``Nat
    let t (c : Name) := mkApp2 (mkConst c) (mkNatLit 1) (mkNatLit 3)
    let (u, v) := (← mkAppM ``LE.le #[t f, i], ← mkAppM ``LE.le #[t g, mkIntAdd i (toExpr (1 : Int))])
    let motive := mkLambda `x .default (mkSort 0) (mkApp2 (mkConst ``Prod [0, 0]) nat nat)
    let xx := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat x x
    let p := mkAppN (mkConst ``Eq.ndrec [1, 1]) #[mkSort 0, u, motive, xx, v, ← mkSorry (← mkEq u v) true]
    let e (n : Nat) := n.repeat (mkApp2 (mkConst ``id [1]) nat) (.proj ``Prod 0 p)
    let l ← mkListLit nat (List.replicate k (e 0))
    let r ← mkListLit nat ((List.range k).map fun i => e (i + 1))
    IO.println s!"{f} {k}: {← names (isDefEq l r)} {← names (isDefEq l r)} {(← names (whnf p)).2}"
run_meta searched ``f ``g 1
run_meta searched ``f ``g 2
run_meta searched ``f ``g 4
run_meta searched ``f' ``g' 1
run_meta searched ``f' ``g' 3
run_meta searched ``f' ``g' 5
