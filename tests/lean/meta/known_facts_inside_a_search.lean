import Lean
/-!
spec 027 FR43: what a reduction gives while an instance is searched for isn't what it gives outside. There two projections of one
field are equal only where they're of equal structures (`Meta.Context.inTypeClassResolution`), so an `Eq.rec` over such an equation
stays as it is. Meta keeps no `whnfCore`, so Lean works it out again on each side, in one question too.
-/
open Lean Meta

def c1 (x : Nat) : Nat × Nat := (x, 1)
def c2 (x : Nat) : Nat × Nat := (x, 2)

class K (n : Nat) where k : Nat
class D (a : Nat) [K a] where d : Nat
opaque f (n : Nat → Nat) : K 0 := ⟨n 0⟩
@[reducible] instance inst (b : Nat → Nat) : @D 0 (f (fun y => b y)) := @D.mk 0 (f (fun y => b y)) 5
def pair (_a : Nat → Nat) (_b : Nat) : Nat := 0
def pair' (_b : Nat) (_a : Nat → Nat) : Nat := 0

/-- The configuration of a search (`synthInstanceConfig`), where an instance's arguments are compared. -/
def asInASearch (x : MetaM α) : MetaM α :=
  withConfig (fun c => { c with
    foApprox := true, ctxApprox := true, constApprox := false, univApprox := false, isDefEqStuckEx := true, transparency := .implicit }) x

run_meta
  let nat := mkConst ``Nat
  let fn ← mkArrow nat nat
  withLocalDeclD `x nat fun x => withLocalDeclD `m fn fun m => do
    let l := Expr.proj ``Prod 0 (mkApp (mkConst ``c1) x)
    let r := Expr.proj ``Prod 0 (mkApp (mkConst ``c2) x)
    withLocalDeclD `h (mkApp3 (mkConst ``Eq [1]) nat l r) fun h => do
      -- `(fun _ => h ▸ m) 0`, which is `m` where `(c1 x).1` and `(c2 x).1` are equal
      let motive := .lam `y nat (.lam `h (mkApp3 (mkConst ``Eq [1]) nat l (.bvar 0)) fn .default) .default
      let cast := mkApp6 (mkConst ``Eq.rec [1, 1]) nat l motive m r h
      let e := mkApp (.lam `u nat cast .default) (mkRawNatLit 0)
      let zero := mkRawNatLit 0
      let fe := mkApp (mkConst ``f) e
      -- `d` of an instance that is still to be found, and `e =?= m`, one before the other
      let ask (e₁ e₂ : Expr → Expr → Expr) : MetaM MessageData := asInASearch do
        let i ← mkFreshExprMVar (mkApp2 (mkConst ``D) zero fe) .synthetic
        let d := mkApp3 (mkConst ``D.d) zero fe i
        let r ← isDefEq (e₁ e d) (e₂ m (mkRawNatLit 5))
        return m!"{r}, {← instantiateMVars i}"
      let first := fun a b => mkApp2 (mkConst ``pair) a b
      let last := fun a b => mkApp2 (mkConst ``pair') b a
      logInfo m!"outside first: {← ask first first}\ninside first: {← ask last last}\n\
        alone: {← asInASearch (isDefEq e m)}, {← asInASearch (synthInstance? (mkApp2 (mkConst ``D) zero fe))}"
