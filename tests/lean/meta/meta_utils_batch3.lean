import Lean
/-!
Meta utilities of the elaborator-core share (spec 001 FR1/FR3, spec 004 FR9): `reduceEval`,
`nativeEqTrue` (`native_decide`), `evalExpr`, `generalizeTelescope`, the pure discrimination-tree
folds, the coercion data of `@[coe]`, `Meta.Iterator`,
`allowCompletion`, the transparency modes, `compatibleCtors`, `#check_simp`'s goals and
`mkSumOfProducts`.
-/

open Lean Meta

-- ReduceEval
#eval show MetaM Unit from do
  let n : Nat ← reduceEval (mkNatLit 3)
  let s : String ← reduceEval (mkStrLit "hi")
  let b : Bool ← reduceEval (mkConst ``true)
  let nm : Name ← reduceEval (toExpr `a.b.c)
  let l : List Nat ← reduceEval (toExpr [1, 2, 3])
  let f : Fin 5 ← reduceEval (toExpr (3 : Fin 5))
  let bv : BitVec 8 ← reduceEval (toExpr (200#8))
  let bi : BinderInfo ← reduceEval (mkConst ``BinderInfo.instImplicit)
  let lit : Literal ← reduceEval (toExpr (Literal.natVal 7))
  IO.println s!"{n} {s} {b} {nm} {l} {f} {bv} {repr bi} {repr lit}"
  let o : Option Nat ← reduceEval (mkConst ``Option.none [0])
  IO.println s!"{o}"
  try
    let _ : Option Nat ← reduceEval (toExpr (some 4))
  catch e => IO.println (← e.toMessageData.toString)
  try
    let _ : Nat ← reduceEval (mkFVar ⟨`x⟩)
  catch e => IO.println (← e.toMessageData.toString)

-- nativeEqTrue
example : 10 < 20 := by native_decide
example : 30 < 20 := by native_decide

-- evalExpr
#eval show MetaM Unit from do
  let v ← unsafe evalExpr Nat (mkConst ``Nat) (mkNatLit 5)
  let w ← unsafe evalExpr' String ``String (mkStrLit "x")
  IO.println s!"{v} {w}"
  try
    let _ ← unsafe evalExpr Nat (mkConst ``Nat) (mkStrLit "x")
  catch e => IO.println (← e.toMessageData.toString)

-- generalizeTelescope
#eval show MetaM Unit from do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let e := mkApp2 (mkConst ``Nat.add) n (mkNatLit 1)
    let r ← generalizeTelescope #[e, n] fun xs => do
      let ts ← xs.mapM inferType
      return (← xs.mapM ppExpr, ← ts.mapM ppExpr)
    IO.println s!"{r.1} {r.2}"

-- DiscrTree.Util
#eval show MetaM Unit from do
  let t : DiscrTree Nat := {}
  let t ← t.insert (mkNatLit 1) 10
  let t ← t.insert (mkNatLit 2) 20
  let t ← t.insert (mkApp (mkConst ``Nat.succ) (mkNatLit 2)) 30
  IO.println s!"{t.size} {t.values} {t.toArray.size} {t.containsValueP (· == 20)} {t.fold (fun s _ v => s + v) 0}"

-- CoeAttr
structure Wrap where
  val : Nat
@[coe] def Wrap.toNat' (w : Wrap) : Nat := w.val
instance : CoeOut Wrap Nat := ⟨Wrap.toNat'⟩
#eval show MetaM Unit from do
  let i ← getCoeFnInfo? ``Wrap.toNat'
  IO.println s!"{repr i}"
  IO.println s!"{repr (← getCoeFnInfo? ``Nat.succ)}"

-- Iterator
#eval show MetaM Unit from do
  let it ← Meta.Iterator.ofList [1, 2, 3, 4]
  let r ← it.firstM fun n => return if n > 2 then some (n * 10) else none
  IO.println s!"{r}"

-- CompletionName, TransparencyMode, compatibleCtors
#eval show MetaM Unit from do
  let env ← getEnv
  IO.println s!"{allowCompletion env ``Nat.add} {allowCompletion env ``Nat.rec} {allowCompletion env `Nat._sizeOf_1}"
  IO.println s!"{TransparencyMode.instances.lt .default} {TransparencyMode.all.lt .default} {toString TransparencyMode.implicit} {hash TransparencyMode.reducible}"
  IO.println s!"{← compatibleCtors ``Nat.zero ``Nat.succ} {← compatibleCtors ``List.nil ``Option.none}"
  IO.println s!"{← isRecursiveDefinition ``List.length} {← isRecursiveDefinition ``Nat.add}"

-- CheckTactic
#check_simp (1 + 1 : Nat) ~> 2

-- mkSumOfProducts
inductive Even' : Nat → Prop
  | zero : Even' 0
  | plus2 (n : Nat) : Even' n → Even' (n + 2)
#eval show MetaM Unit from do
  mkSumOfProducts ``Even'
  IO.println s!"{← ppExpr (← inferType (mkConst `Even'.existential_equiv))}"
  IO.println s!"{← ppExpr ((← getConstInfo `Even'.existential).value!)}"
