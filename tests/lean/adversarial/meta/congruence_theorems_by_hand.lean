import Lean
import Lean.Server.Test.Runner
open Lean Meta
/-!
spec 027 FR27: `simp` with congruence theorems that a program has put into its cache: with kinds of arguments that `simp` never makes, and of a type that isn't theirs.
-/
def say (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try withoutModifyingEnv x catch e => pure s!"error: {repr (← e.toMessageData.toString)}"
  IO.println s!"{what}: {r}"
def f (n m : Nat) : Nat := n + m
def P (n : Nat) (_ : n = n) : Nat := n
run_meta do
  let nat := mkConst ``Nat
  let kindsOf : List (String × Array CongrArgKind) := [("heq, eq", #[.heq, .eq]), ("eq, heq", #[.eq, .heq]), ("fixedNoParam, eq", #[.fixedNoParam, .eq]), ("eq, fixedNoParam", #[.eq, .fixedNoParam]), ("heq, heq", #[.heq, .heq]), ("cast, eq", #[.cast, .eq]), ("fixed, eq", #[.fixed, .eq]), ("eq, subsingletonInst", #[.eq, .subsingletonInst]), ("cast, heq", #[.cast, .heq])]
  let some good ← mkCongrSimpCore? (mkConst ``f) (← getFunInfo (mkConst ``f)) #[.eq, .eq] | throwError "none"
  let types : List (String × Expr × Expr) := [("its own", good.type, good.proof), ("a number", mkNatLit 1, good.proof), ("Nat → Nat", ← mkArrow nat nat, good.proof), ("∀ a b, a = b", .forallE `a nat (.forallE `b nat (mkApp3 (mkConst ``Eq [1]) nat (.bvar 1) (.bvar 0)) .default) .default, good.proof), ("∀ a b c d, a = b", .forallE `a nat (.forallE `b nat (.forallE `c nat (.forallE `d nat (mkApp3 (mkConst ``Eq [1]) nat (.bvar 1) (.bvar 0)) .default) .default) .default) .default, good.proof)]
  let thms : SimpTheorems := ← ({} : SimpTheorems).addConst ``Nat.add_zero
  let e := mkApp2 (mkConst ``f) (← mkAppM ``HAdd.hAdd #[mkNatLit 3, mkRawNatLit 0 |> fun z => mkApp3 (mkConst ``OfNat.ofNat [0]) nat z (mkApp (mkConst ``instOfNatNat) z)]) (← mkAppM ``HAdd.hAdd #[mkNatLit 4, mkApp3 (mkConst ``OfNat.ofNat [0]) nat (mkRawNatLit 0) (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 0))])
  let e' := mkApp2 (mkConst ``f) (mkNatLit 3) (mkNatLit 4)
  for (k, kinds) in kindsOf do for (t, ty, pr) in types do for (w, e) in [("two sums", e), ("nothing to do", e')] do
    say s!"{k}; {t}; {w}" (do
      let ctx ← Simp.mkContext { ground := false } #[thms] {}
      let s : Simp.State := { congrCache := ({} : Std.HashMap _ _).insert (mkConst ``f) (some { type := ty, proof := pr, argKinds := kinds }) }
      let (r, _) ← Simp.SimpM.run ctx s (methods := Simp.mkDefaultMethodsCore #[]) (k := Simp.simp e)
      return s!"{← ppExpr r.expr} by {← r.proof?.mapM (ppExpr ·)}")
