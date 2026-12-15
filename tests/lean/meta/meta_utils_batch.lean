import Lean
/-!
Meta utilities on the safe API, called directly: `mkRecursorInfo` (Lean/Meta/RecursorInfo.lean),
`getFunInfo` (Lean/Meta/FunInfo.lean), `getMVars` (Lean/Meta/CollectMVars.lean),
`mkHasNotBit` and `refutableHasNotBit?` (Lean/Meta/HasNotBit.lean), `mkNatLookupTable`
(Lean/Meta/NatTable.lean), `occursInCtorTypeMask` (Lean/Meta/SameCtorUtils.lean), the labeled
`sorry` readers (Lean/Meta/Sorry.lean), `ArgsPacker` (Lean/Meta/ArgsPacker.lean), the `Nat`/`Int`
instance testers (Lean/Meta/NatInstTesters.lean, IntInstTesters.lean) and
`resolveBinderNameHint` (Lean/Meta/BinderNameHint.lean) (spec 001 FR1/FR3, spec 004 FR9).
-/

open Lean Meta

def Nat.myRec {motive : Nat → Sort u} (zero : motive 0) (succ : ∀ n, motive n → motive (n+1)) :
    ∀ n, motive n
  | 0 => zero
  | n+1 => succ n (Nat.myRec zero succ n)

def notRec (n : Nat) : Nat := n

#eval show MetaM Unit from do
  IO.println (toString (← mkRecursorInfo ``Nat.rec))
  IO.println (toString (← mkRecursorInfo ``Nat.myRec (some 3)))
  IO.println (toString (← mkRecursorInfo ``List.recOn))
  IO.println (toString (← mkRecursorInfo ``Eq.rec))
  for (n, p) in [(``notRec, some 0), (``Nat.myRec, some 9), (``Nat.add, none)] do
    try discard <| mkRecursorInfo n p
    catch e => IO.println (← e.toMessageData.toString)

def showFunInfo (e : Expr) (n? : Option Nat := none) : MetaM Unit := do
  let i ← getFunInfo e n?
  IO.println s!"resultDeps {i.resultDeps}"
  for p in i.paramInfo do
    IO.println s!"  bi {repr p.binderInfo} fwd {p.hasFwdDeps} back {p.backDeps} prop {p.isProp} dec {p.isDecInst} inst {p.isInstance} hoop {p.higherOrderOutParam} dep {p.dependsOnHigherOrderOutParam}"

#eval show MetaM Unit from do
  showFunInfo (mkConst ``List.map [Level.zero, Level.zero])
  showFunInfo (mkConst ``ite [Level.one])
  showFunInfo (mkConst ``GetElem.getElem [Level.zero, Level.zero, Level.zero])
  showFunInfo (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (some 2)
  showFunInfo (mkConst ``Eq.mpr [Level.one])

#eval show MetaM Unit from do
  let m1 ← mkFreshExprMVar (mkConst ``Nat)
  let m2 ← mkFreshExprMVar (mkConst ``Nat)
  let e := mkApp2 (mkConst ``Nat.add) m1 (mkApp2 (mkConst ``Nat.add) m2 m1)
  IO.println (← getMVars e).size
  m1.mvarId!.assign (mkNatLit 3)
  IO.println (← getMVars e).size
  IO.println (← getMVarsNoDelayed e).size

#eval show MetaM Unit from do
  let e := mkHasNotBit (mkNatLit 5) #[0, 2, 7]
  IO.println (← ppExpr e)
  IO.println (← ppExpr (← inferType (← mkHasNotBitProof (mkNatLit 2) #[0, 2])))
  IO.println (isHasNotBit? e).isSome
  match ← refutableHasNotBit? (mkHasNotBit (mkNatLit 2) #[1]) with
  | some p => IO.println (← ppExpr (← inferType p))
  | none => IO.println "none"
  IO.println (← refutableHasNotBit? (mkHasNotBit (mkNatLit 1) #[1])).isSome

#eval show MetaM Unit from do
  let t ← mkNatLookupTable (mkNatLit 2) (mkConst ``String) #[toExpr "a", toExpr "b", toExpr "c", toExpr "d", toExpr "e"]
  IO.println (← ppExpr t)
  IO.println (← occursInCtorTypeMask ``List.cons)
  IO.println (← occursInCtorTypeMask ``Fin.mk)
  IO.println (← occursInCtorTypeMask ``Sigma.mk)

#eval show MetaM Unit from do
  let s ← mkLabeledSorry (mkConst ``Nat) (synthetic := false) (unique := true)
  IO.println (isLabeledSorry? s).isSome
  IO.println (← ppExpr ((s.getSorry?).getD (mkConst ``Unit)))
  let s2 ← mkSorry (mkConst ``Nat) (synthetic := true)
  IO.println (isLabeledSorry? s2).isSome
  IO.println (s2.getSorry?).isSome
  IO.println (SorryLabelView.decode? `x).isSome

#eval show MetaM Unit from do
  withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Bool) fun b => do
    let ty ← ArgsPacker.Unary.packType #[a, b]
    IO.println (← ppExpr ty)
    let packed := ArgsPacker.Unary.pack ty #[mkNatLit 1, mkConst ``Bool.true]
    IO.println (← ppExpr packed)
    IO.println ((ArgsPacker.Unary.unpack 2 packed).map (·.size))
    let st ← ArgsPacker.Mutual.packType #[mkConst ``Nat, mkConst ``Bool, mkConst ``String]
    IO.println (← ppExpr st)
    let p ← ArgsPacker.Mutual.pack 3 st 1 (mkConst ``Bool.false)
    IO.println (← ppExpr p)
    IO.println ((ArgsPacker.Mutual.unpack 3 p).map (·.1))

#eval show MetaM Unit from do
  let natAdd := mkApp2 (mkConst ``instHAdd [Level.zero]) (mkConst ``Nat) (mkConst ``instAddNat)
  IO.println (← Structural.isInstHAddNat natAdd)
  IO.println (← DefEq.isInstHAddNat natAdd)
  IO.println (← Structural.isInstHAddInt natAdd)
  IO.println (← DefEq.isInstAddInt (mkConst ``Int.instAdd))
  IO.println (← Structural.isInstOfNatNat (mkApp (mkConst ``instOfNatNat) (mkNatLit 3)))
  IO.println (← DefEq.isInstLENat (mkConst ``instLENat))

#eval show MetaM Unit from do
  let e ← withLocalDeclD `xs (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) fun xs => do
    let f := mkLambda `y .default (mkConst ``Nat) (mkBVar 0)
    let body := mkApp6 (mkConst ``binderNameHint [Level.one, Level.one, Level.zero]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
      (mkBVar 0) (mkLambda `z .default (mkConst ``Nat) (mkBVar 0)) (mkBVar 0)
    mkLambdaFVars #[xs] (mkLambda `x .default (mkConst ``Nat) body |>.app (mkApp f (mkNatLit 0)))
  IO.println e.hasBinderNameHint
  let e' ← e.resolveBinderNameHint
  IO.println e'.hasBinderNameHint
  IO.println (← ppExpr e')
