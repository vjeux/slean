import Lean
open Lean Meta

/-!
spec 001 FR1/FR3, spec 004 FR9: the recognizers of Lean.Meta.MatchUtil (`matchEq?`, `matchHEq?`,
`matchEqHEq?`, `matchFalse`, `matchNot?`, `matchNe?`, `matchConstructorApp?`, retrying after
`whnf`), `hasAssignableMVar`/`hasAssignableLevelMVar` (Lean.Meta.HasAssignableMVar) and `reduce`
(Lean.Meta.Reduce, through `#reduce`), ported in crates/slean-meta.
-/

def MyEq (a b : Nat) : Prop := a = b
def MyNe (a b : Nat) : Prop := ¬ (a = b)
def MyFalse : Prop := False

#eval show MetaM Unit from do
  let two := mkNatLit 2
  let three := mkNatLit 3
  let eq ← mkEq two three
  IO.println s!"{(← matchEq? eq).isSome} {(← matchEq? (mkApp2 (mkConst ``MyEq) two three)).isSome}"
  let heq ← mkHEq two three
  IO.println s!"{(← matchHEq? heq).isSome} {(← matchEqHEq? heq).isSome} {(← matchEqHEqLHS? heq).isSome}"
  IO.println s!"{← matchFalse (mkConst ``MyFalse)} {← matchFalse (mkConst ``True)}"
  let notEq := mkNot eq
  IO.println s!"{(← matchNot? notEq).isSome} {(← matchNot? (← mkArrow eq (mkConst ``MyFalse))).isSome}"
  IO.println s!"{(← matchNe? (mkApp2 (mkConst ``MyNe) two three)).isSome} {(← matchNe? (mkApp3 (mkConst ``Ne [1]) (mkConst ``Nat) two three)).isSome} {(← matchNe? eq).isSome}"
  IO.println s!"{(← matchConstructorApp? (mkApp (mkConst ``Nat.succ) two)).map (·.name)} {(← matchConstructorApp? (mkConst ``List.nil [0])).map (·.name)}"

#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let e := mkApp2 (mkConst ``Nat.add) m (mkNatLit 1)
  IO.println s!"{← hasAssignableMVar e}"
  let r ← withNewMCtxDepth (hasAssignableMVar e)
  IO.println s!"{r}"
  let u ← mkFreshLevelMVar
  IO.println s!"{← hasAssignableLevelMVar (.succ u)} {← hasAssignableLevelMVar (.max .zero (.succ u))}"
  IO.println s!"{← hasAssignableMVar (mkConst ``List [u])} {← hasAssignableMVar (mkConst ``Nat)}"

#reduce (fun x : Nat => x + 2) 3
#reduce fun (x : Nat) => 0 + x
#reduce ∀ (n : Nat), n + 0 = n
#reduce (⟨1, 2⟩ : Nat × Nat).2
#reduce [1, 2].map (· + 1)
#reduce (proofs := true) (rfl : 2 + 2 = 4)
#reduce (types := true) (Fin (1 + 1))
