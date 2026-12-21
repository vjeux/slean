import Lean
open Lean Meta

/-!
spec 027 FR27: a constant's `FunInfo` is the one `realizeValue` works out (`checkFunInfoCache`),
in a fresh `Meta.Context`: neither the caller's custom `canUnfold` predicate (`withCanUnfoldPred`)
nor its transparency changes it. Under a predicate that blocks `MyDec`, the instance argument of
`g` is still a `Decidable` instance (`isDecInst`, through `MyDec`'s unfolding), so `simp`'s
congruence kinds for `g` hold a `subsingletonInst` and `mkCongrSimp?` realizes `g.congr_simp`, as
Lean's does (Mathlib's `to_dual` blocks `DecidableLT` so: Data.List.MinMax's auxiliary theorems).
-/

abbrev MyDec (α : Type) := (a b : α) → Decidable (a = b)

instance : MyDec Nat := inferInstanceAs (DecidableEq Nat)

def g {α : Type} [MyDec α] (_x : α) : Nat := 0

def h {α : Type} [MyDec α] (_x : α) : Nat := 0

def run (f : Name) (blocked : Bool) : MetaM Unit := do
  let e ← mkAppOptM f #[mkConst ``Nat, none, mkNatLit 1]
  let go : MetaM Simp.Result := withTransparency .all do
    let ctx ← Simp.mkContext { Simp.neutralConfig with instances := true }
    (Simp.simp e (Simp.Methods.toMethodsRef {}) ctx).run' {}
  let r ← if blocked then withCanUnfoldPred (fun _ i => return i.name != ``MyDec) go else go
  IO.println s!"blocked={blocked}: {← ppExpr r.expr}; \
    {f}.congr_simp realized: {(← getEnv).contains (f.str "congr_simp")}"

#eval run ``g true
#eval run ``h false
