import Lean
/-!
`canon` and its keys (Lean/Meta/Canonicalizer.lean): atoms identified up to definitional equality
at the `CanonM` transparency, the key cache filled only for `mdata` and instantiated
metavariables (Lean's early returns), and omega over canonicalized atoms (spec 001 FR1/FR3,
spec 004 FR9).
-/

open Lean Meta Canonicalizer

#eval show MetaM Unit from do
  let e1 := mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 2)
  let e2 := mkMData {} (mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 2))
  let e3 := mkApp2 (mkConst ``Nat.add) (mkNatLit 2) (mkNatLit 1)
  let lam := mkLambda `x .default (mkConst ``Nat) (mkBVar 0)
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let (r, s) ← (do
      let a ← canon e1
      let b ← canon e2
      let c ← canon lam
      let d ← canon e3
      m.mvarId!.assign e1
      let f ← canon m
      let g ← canon (mkApp2 (mkConst ``HAdd.hAdd [0, 0, 0] |>.app (mkConst ``Nat) |>.app (mkConst ``Nat) |>.app (mkConst ``Nat)
        |>.app (mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat))) (mkNatLit 1) (mkNatLit 2))
      return (a, b, c, d, f, g)).run
  IO.println s!"{s.cache.size} {s.keyToExprs.size}"
  IO.println s!"{r.1 == e1} {r.2.1 == e1} {r.2.2.1 == lam} {r.2.2.2.1 == e3} {r.2.2.2.2.1 == e1} {r.2.2.2.2.2 == e1}"
  let (_, s) ← (do discard <| canon e1; discard <| canon e1).run (transparency := .reducible)
  IO.println s!"{s.keyToExprs.size}"

example (x y : Nat) (h : x + y = 5) (h2 : y + x ≥ 6) : False := by omega

example (f : Nat → Nat) (a : Nat) (h : f (a + 0) < 3) : f a < 4 := by omega
