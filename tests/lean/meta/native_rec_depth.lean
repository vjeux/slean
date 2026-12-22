import Lean

/-!
spec 027 FR20: a native question counts Meta's recursion as Lean does (`withIncRecDepth` in `whnf`,
`inferType`, `isDefEq` and `synthPending`), from the depth it is asked at: each question below
answers from the same `maxRecDepth` on, and throws Lean's error under it. The output is reference
Lean's.
-/

open Lean Meta

/-- The least `maxRecDepth` under which `x` answers, from a context of depth 0, and its answer. -/
def least (x : MetaM α) : MetaM (Option (Nat × α)) := do
  for n in [1:2000] do
    let s ← saveState
    let r ← tryCatchRuntimeEx
      (withTheReader Core.Context (fun c => { c with currRecDepth := 0, maxRecDepth := n }) do
        modify fun s => { s with cache := {} }
        some <$> x)
      fun ex => do
        unless (← ex.toMessageData.toString).contains "maximum recursion depth" do throw ex
        return none
    s.restore
    if let some r := r then return some (n, r)
  return none

def report [ToMessageData α] (what : String) (x : MetaM α) : MetaM Unit := do
  match ← least x with
  | some (n, r) => logInfo m!"{what}: {n}, {r}"
  | none => logInfo m!"{what}: never"

def f0 (x : Nat) := x + 1
def f1 (x : Nat) := f0 x
def f2 (x : Nat) := f1 x
def f3 (x : Nat) := f2 x
def f4 (x : Nat) := f3 x

structure S where
  a : Nat
  b : Nat

structure W (α : Type) where
  val : α

def g0 : S := ⟨1, 2⟩
def g1 : S := g0
def g2 : S := ⟨g1.a, g1.b⟩
def g3 (x : Nat) : S := if x = 0 then g1 else g2

run_meta
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `y (mkConst ``Nat) fun y => do
  let nat := mkConst ``Nat
  let app f (e : Expr) := mkApp (mkConst f) e
  let cons a l := mkApp3 (mkConst ``List.cons [0]) nat a l
  let nil := mkApp (mkConst ``List.nil [0]) nat
  let lst (n : Nat) (t : Expr) := (List.range n).foldl (init := t) fun t i => cons (mkNatLit i) t
  report "whnf f4 x" (whnf (app ``f4 x))
  report "whnf x" (whnf x)
  report "whnf g1.a" (whnf (mkProj ``S 0 (mkConst ``g1)))
  report "whnf (g3 0).a" (whnf (app ``S.a (app ``g3 (mkNatLit 0))))
  report "whnf decide" (whnf (← mkDecide (← mkEq (mkNatLit 3) (mkNatLit 4))))
  report "inferType x" (inferType x)
  report "inferType f4 x" (inferType (app ``f4 x))
  report "inferType list" (inferType (lst 5 nil))
  report "inferType cons x" (inferType (cons x nil))
  report "inferType proj" (inferType (mkProj ``S 0 (mkConst ``g1)))
  let lam ← mkLambdaFVars #[x, y] (← mkAdd x y)
  report "inferType fun" (inferType lam)
  let pi ← mkForallFVars #[x, y] (← mkEq x y)
  report "inferType forall" (inferType pi)
  report "inferType (fun) x" (inferType (mkApp lam x))
  report "isDefEq x x" (isDefEq x x)
  report "isDefEq x y" (isDefEq x y)
  report "isDefEq f4 x, f4 y" (isDefEq (app ``f4 x) (app ``f4 y))
  report "isDefEq f4 x, f3 x" (isDefEq (app ``f4 x) (app ``f3 x))
  report "isDefEq f4 x, x + 1" (isDefEq (app ``f4 x) (← mkAdd x (mkNatLit 1)))
  report "isDefEq lists" (isDefEq (lst 6 nil) (lst 6 nil))
  report "isDefEq lists, open" (isDefEq (lst 6 (cons x nil)) (lst 6 (cons y nil)))
  report "isDefEq lists, mvar" (do isDefEq (lst 6 (← mkFreshExprMVar (some (mkApp (mkConst ``List [0]) nat)))) (lst 6 nil))
  report "isDefEq fun, eta" (isDefEq (← mkLambdaFVars #[x] (app ``f4 x)) (mkConst ``f4))
  report "isDefEq forall" (isDefEq pi pi.headBeta)
  report "isDefEq eta struct" (isDefEq (mkConst ``g1) (mkApp2 (mkConst ``S.mk) (mkProj ``S 0 (mkConst ``g0)) (mkProj ``S 1 (mkConst ``g0))))
  report "isDefEq offset" (isDefEq (← mkAdd x (mkNatLit 3)) (← mkAdd (← mkAdd x (mkNatLit 1)) (mkNatLit 2)))
  report "isDefEq lits" (isDefEq (mkNatLit 3) (toExpr 3))
  report "isDefEq ground" (isDefEq (← mkAdd (mkNatLit 3) (mkNatLit 4)) (mkNatLit 7))
  report "isDefEq ?m := x" (do isDefEq (← mkFreshExprMVar nat) x)
  report "isDefEq ?m := f4 x" (do isDefEq (← mkFreshExprMVar nat) (app ``f4 x))
  report "isDefEq ?m x := f4 x" (do isDefEq (mkApp (← mkFreshExprMVar (← mkArrow nat nat)) x) (app ``f4 x))
  report "isDefEq ?m : W ?n := _" (do
    let n ← mkFreshExprMVar (mkSort 1)
    isDefEq (← mkFreshExprMVar (some (mkApp (mkConst ``W) n))) (mkApp2 (mkConst ``W.mk) nat x))
  report "isDefEq proofs" (do
    let h ← mkFreshExprMVar (← mkEq x x)
    isDefEq h (← mkEqRefl x))
  report "isDefEq inst" (do
    isDefEq (mkApp4 (mkConst ``Add.add [0]) nat (← mkFreshExprMVar (some (mkApp (mkConst ``Add [0]) nat)) .synthetic) x y) (← mkAdd x y))
  report "synthInstance" (synthInstance (← mkAppM ``Decidable #[← mkEq x y]))
  report "synthInstance BEq" (synthInstance (← mkAppM ``BEq #[mkApp (mkConst ``List [0]) nat]))
  report "check" (do check lam; return ())
  report "isTypeCorrect" (isTypeCorrect (app ``f4 (lst 2 nil)))
  report "isProp" (isProp pi)
  report "isProof" (do isProof (← mkEqRefl (app ``f4 x)))
  report "kabstract" (kabstract (← mkEq (app ``f4 x) y) (app ``f4 x))
