import Lean
open Lean Meta
/-! spec 027 FR70: `names_that_a_second_time_takes.lean` where the search or the closed reduction is under a binder of the
question's: a `let`, a `have`, a variable, a local instance, a `let` that is one, and two of these in each other. The next time
the binder is another variable, so what was found about it isn't known any more, and what doesn't name it is. (By tactics.) -/
def names (x : MetaM α) : MetaM (α × Nat) := do
  let g ← getNGen
  let r ← x
  return (r, (← getNGen).idx - g.idx)

class E (n : Nat) where
  val : Nat
instance e0 : E 0 := ⟨0⟩
instance es (n : Nat) [E n] : E (n + 1) := ⟨E.val n⟩
instance (priority := low) e7 : E 7 := ⟨7⟩
class D (n : Nat) where
  val : Nat
class P (α : Type) (β : outParam Type) where
  f : α → β
instance : P Nat Int := ⟨Int.ofNat⟩
instance [P α β] [P γ δ] : P (α × γ) (β × δ) := ⟨fun (a, b) => (P.f a, P.f b)⟩
instance [P α β] : P (List α) (List β) := ⟨List.map P.f⟩

def f (_ _ : Nat) : Int := 0
def g (_ _ : Nat) : Int := 0
def fd (_ _ : Nat) : Int := 0
def gd (_ _ : Nat) : Int := 0
def fn (_ : Nat) : Int := 0
def gn (_ : Nat) : Int := 0
def fp (α : Type) (_ : α) : Int := 0
def gp (α : Type) (_ : α) : Int := 0
unif_hint h1 [E 5] where
  ⊢ f 1 3 =?= g 1 3
unif_hint h2 [D 5] where
  ⊢ fd 1 3 =?= gd 1 3
unif_hint h3 (n : Nat) [E n] where
  ⊢ fn n =?= gn n
unif_hint h4 (α : Type) (a : α) [P α (List Int)] where
  ⊢ fp α a =?= gp α a
attribute [irreducible] f g fd gd fn gn fp gp

/-- `(u = v ▸ (x, x)).1`, stuck: `l ≤ i` isn't `r ≤ i + 1`. -/
def stuck (i x l r : Expr) : MetaM Expr := do
  let nat := mkConst ``Nat
  let (u, v) := (← mkAppM ``LE.le #[l, i], ← mkAppM ``LE.le #[r, mkIntAdd i (toExpr (1 : Int))])
  let motive := mkLambda `x .default (mkSort 0) (mkApp2 (mkConst ``Prod [0, 0]) nat nat)
  let xx := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat x x
  let h ← mkSorry (← mkEq u v) true
  return .proj ``Prod 0 (mkAppN (mkConst ``Eq.ndrec [1, 1]) #[mkSort 0, u, motive, xx, v, h])

def ids (n : Nat) (e : Expr) : Expr := n.repeat (mkApp2 (mkConst ``id [1]) (mkConst ``Nat)) e

/-- `k` terms each on both sides, those on the right under `id`s; `under` puts them below binders. Asked once and twice more. -/
def ask (what : String) (k : Nat) (under : (Expr → Expr → MetaM Expr) → MetaM Expr) (l r : Expr → Expr) : MetaM Unit :=
  withLocalDeclD `i (mkConst ``Int) fun i => withLocalDeclD `x (mkConst ``Nat) fun x => do
    let side (right : Bool) := do
      let es ← (List.range k).mapM fun j => under fun y _ => do
        let e ← stuck i x (l y) (r y)
        return ids (if right then j + 1 else 0) e
      let mut out := mkConst ``True.intro
      let mut ty := mkConst ``True
      for e in es do
        let t ← inferType e
        out := ← mkAppM ``PProd.mk #[e, out]
        ty := mkApp2 ty t (mkConst ``True)
      return out
    let (a, b) := (← side false, ← side true)
    let one ← names (withReducible (isDefEq a b))
    let two ← names (isDefEq a b)
    let three ← names (isDefEq a b)
    logInfo m!"{what} {k}: {one} {two} {three}"

def lit (n : Nat) := mkNatLit n
def none' (k : (Expr → Expr → MetaM Expr)) : MetaM Expr := do k (lit 5) (lit 0)
def oneVar (k : (Expr → Expr → MetaM Expr)) : MetaM Expr :=
  withLocalDeclD `y (mkConst ``Nat) fun y => do mkLambdaFVars #[y] (← k y y)
def inst (k : (Expr → Expr → MetaM Expr)) : MetaM Expr :=
  withLocalDeclD `y (mkConst ``Nat) fun y => withLocalDecl `s .instImplicit (mkApp (mkConst ``E) y) fun s => do
    mkLambdaFVars #[y, s] (← k y s)
def inst2 (k : (Expr → Expr → MetaM Expr)) : MetaM Expr :=
  withLocalDeclD `y (mkConst ``Nat) fun y => withLocalDecl `s .instImplicit (mkApp (mkConst ``E) y) fun s =>
  withLocalDeclD `z (mkConst ``Nat) fun z => withLocalDecl `t .instImplicit (mkApp (mkConst ``D) z) fun t => do
    mkLambdaFVars #[y, s, z, t] (← k y t)
def letVar (k : (Expr → Expr → MetaM Expr)) : MetaM Expr :=
  withLetDecl `y (mkConst ``Nat) (lit 3) fun y => do mkLambdaFVars #[y] (← k y y)
def letInst (k : (Expr → Expr → MetaM Expr)) : MetaM Expr :=
  withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDecl `s .instImplicit (mkApp (mkConst ``E) n) fun s =>
  withLetDecl `y (mkConst ``Nat) (mkNatAdd n (lit 1)) fun y => do mkLambdaFVars #[n, s, y] (← k y s)
def pi (k : (Expr → Expr → MetaM Expr)) : MetaM Expr :=
  withLocalDeclD `y (mkConst ``Nat) fun y => do
    let e ← k y y
    mkLambdaFVars #[y] e

def two (c : Name) : Expr → Expr := fun _ => mkApp2 (mkConst c) (lit 1) (lit 3)
def of (c : Name) (h : Expr → Expr := id) : Expr → Expr := fun y => mkApp (mkConst c) (h y)
def succ (y : Expr) := mkNatAdd y (lit 1)
def listOf (c : Name) : Expr → Expr := fun _ =>
  let t := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  mkApp2 (mkConst c) t (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
def pairOf (c : Name) : Expr → Expr := fun y =>
  let t := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
  mkApp2 (mkConst c) t (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) y y)

/-- `u` below `v`. -/
def both (u v : (Expr → Expr → MetaM Expr) → MetaM Expr) (k : Expr → Expr → MetaM Expr) : MetaM Expr :=
  u fun y s => v fun z t => do k (mkNatAdd y z) (if s == y then t else s)
def haveVar (k : (Expr → Expr → MetaM Expr)) : MetaM Expr :=
  withLocalDecl `y .default (mkConst ``Nat) fun y => do
    match ← mkLambdaFVars #[y] (← k y y) with
    | .lam n t b _ => return .letE n t (lit 4) b true
    | e => return e
def letOf (n : Nat) (k : (Expr → Expr → MetaM Expr)) : MetaM Expr :=
  withLetDecl `y (mkConst ``Nat) (lit n) fun y => do mkLambdaFVars #[y] (← k y y)
def instLet (k : (Expr → Expr → MetaM Expr)) : MetaM Expr :=
  withLetDecl `y (mkConst ``Nat) (lit 3) fun y => do
  withLetDecl `s (mkApp (mkConst ``E) y) (← mkAppOptM ``E.mk #[some y, some (lit 1)]) fun s => do mkLambdaFVars #[y, s] (← k y s)
def arrow (k : (Expr → Expr → MetaM Expr)) : MetaM Expr :=
  withLocalDeclD `y (mkConst ``Nat) fun y => do
    let t ← mkArrow (mkConst ``Nat) (mkApp (mkConst ``E) y)
    withLocalDecl `s .instImplicit t fun s => do mkLambdaFVars #[y, s] (← k y s)

run_meta for (w, u) in [("let", letVar), ("have", haveVar), ("have, let", both haveVar letVar), ("let 0", letOf 0),
    ("let 7", letOf 7), ("let, let", both letVar letVar), ("let, variable", both letVar oneVar),
    ("variable, let", both oneVar letVar),
    ("instance, let", both inst letVar), ("let, instance", both letVar inst), ("let with one", instLet),
    ("let, let of one", both letVar letInst), ("instance of a function", both arrow oneVar)] do
  for k in [1, 2, 3, 4] do
    ask s!"{w}: closed" k u (two ``f) (two ``g)
    ask s!"{w}: not there" k u (two ``fd) (two ``gd)
    ask s!"{w}: of it" k u (of ``fn) (of ``gn)
    ask s!"{w}: of its successor" k u (of ``fn succ) (of ``gn succ)
    ask s!"{w}: an output parameter" k u (listOf ``fp) (listOf ``gp)
