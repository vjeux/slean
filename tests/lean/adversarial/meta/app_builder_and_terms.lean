import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 023 FR1): building terms and taking them apart. `mkAppM`,
`mkAppOptM`, `mkAppM'` and every `mk…` of the application builder on arguments that fit, need an
instance, a unifier, a coercion or fail, with the messages; then `Expr`'s own operations on terms with
loose bound variables, shadowed names, metadata and shared parts: `instantiate`, `abstract`, `lift`, `lower`,
`replace`, `find`, `headBeta`, `eta`, `beta`, `getAppArgs`'s kin, `Expr.lt` and `eqv`, hashes of equal terms,
`toExpr` round trips, and literals at the borders.
-/
open Lean Meta Elab Command Term

def nat : Expr := .const ``Nat []
def n (k : Nat) : Expr := mkNatLit k
def say (what : String) (k : MetaM Expr) : MetaM Unit := do
  let r ← try
      let e ← instantiateMVars (← k)
      let ty ← try (do pure m!"{← inferType e}") catch _ => pure m!"no type"
      let ok ← try Meta.check e; pure "" catch _ => pure " (ill typed)"
      pure m!"{e} : {ty}{ok}"
    catch ex => pure m!"refused: {ex.toMessageData}"
  logInfo m!"{what}: {r}"

axiom P : Nat → Prop
axiom p3 : P 3
class Cl (α : Type) where v : α
instance : Cl Nat := ⟨5⟩
def dep (k : Nat) (v : Fin k) (h : k > 0) : Nat := v
def poly.{u} (α : Type u) [Inhabited α] (a : α) (o : Option α := none) : α := o.getD a

run_meta do
  let s := Expr.lit (.strVal "a")
  let h1 ← mkEqRefl (n 1)
  let h ← mkFreshExprMVar (← mkEq (n 1) (n 2)) (userName := `h)
  say "mkAppM add" (mkAppM ``HAdd.hAdd #[n 1, n 2])
  say "mkAppM add, one argument" (mkAppM ``HAdd.hAdd #[n 1])
  say "mkAppM add, other types" (mkAppM ``HAdd.hAdd #[n 1, s])
  say "mkAppM too many" (mkAppM ``Nat.succ #[n 1, n 2])
  say "mkAppM none" (mkAppM ``Nat.succ #[])
  say "mkAppM wrong type" (mkAppM ``Nat.succ #[s])
  say "mkAppM unknown" (mkAppM `doesNotExist #[])
  say "mkAppM no instance" (mkAppM ``Add.add #[s, s])
  say "mkAppM dependent" (mkAppM ``dep #[n 3])
  say "mkAppM type first" (mkAppM ``poly #[nat, n 1])
  say "mkAppM optional" (mkAppM ``poly #[nat, n 1, ← mkAppOptM ``Option.none #[nat]])
  say "mkAppM universe" (mkAppM ``List.cons #[mkSort .zero, ← mkAppOptM ``List.nil #[mkSort .zero |> fun _ => mkSort (.succ .zero)]])
  say "mkAppM And.intro" (mkAppM ``And.intro #[h1, h])
  say "mkAppM Eq.trans" (mkAppM ``Eq.trans #[h1, h])
  say "mkAppM Eq.trans, not chaining" (mkAppM ``Eq.trans #[h, h])
  say "mkAppM' lambda" (mkAppM' (.lam `x nat (.app (.const ``Nat.succ []) (.bvar 0)) .default) #[n 1])
  say "mkAppOptM explicit" (mkAppOptM ``poly #[none, none, n 1, none])
  say "mkAppOptM instance given" (mkAppOptM ``Cl.v #[nat, none])
  say "mkAppOptM nothing" (mkAppOptM ``Cl.v #[])
  say "mkAppOptM hole left" (mkAppOptM ``List.nil #[none])
  say "mkEq" (mkEq (n 1) s)
  say "mkHEq" (mkHEq (n 1) s)
  say "mkEqSymm" (mkEqSymm h); say "mkEqSymm refl" (mkEqSymm h1); say "mkEqSymm not eq" (mkEqSymm (.const ``p3 []))
  say "mkEqTrans refl" (mkEqTrans h1 h); say "mkEqTrans" (mkEqTrans h h)
  say "mkCongrArg" (mkCongrArg (.const ``Nat.succ []) h); say "mkCongrArg refl" (mkCongrArg (.const ``Nat.succ []) h1); say "mkCongrArg not a function" (mkCongrArg (n 1) h)
  say "mkCongrFun" (mkCongrFun (← mkEqRefl (.const ``Nat.add [])) (n 1)); say "mkCongr" (mkCongr (← mkEqRefl (.const ``Nat.succ [])) h)
  say "mkEqMP" (mkEqMP (← mkCongrArg (.const ``P []) (← mkEqRefl (n 3))) (.const ``p3 [])); say "mkEqMPR" (mkEqMPR (← mkEqRefl (.const ``True [])) (.const ``True.intro []))
  say "mkEqNDRec" (mkEqNDRec (.lam `x nat (.app (.const ``P []) (.bvar 0)) .default) (.const ``p3 []) (← mkFreshExprMVar (← mkEq (n 3) (n 4)) (userName := `h34)))
  say "mkEqNDRec wrong motive" (mkEqNDRec (n 1) (.const ``p3 []) h)
  say "mkFunExt" (do mkFunExt (.lam `x nat (← mkEqRefl (.bvar 0)) .default)); say "mkPropExt" (mkPropExt (← mkAppM ``Iff.refl #[.const ``True []]))
  say "mkOfEqTrue" (mkOfEqTrue (← mkEqTrue (.const ``p3 []))); say "mkOfEqFalse" (do mkOfEqFalse (← mkFreshExprMVar (← mkEq (.const ``True []) (.const ``False []))))
  say "mkDecide" (mkDecide (← mkEq (n 1) (n 2))); say "mkDecide undecidable" (mkDecide (.app (.const ``P []) (n 1))); say "mkDecideProof" (mkDecideProof (← mkEq (n 1) (n 1))); say "mkDecideProof false" (mkDecideProof (← mkEq (n 1) (n 2)))
  say "mkAbsurd" (mkAbsurd nat (.const ``p3 []) (← mkFreshExprMVar (mkNot (mkApp (.const ``P []) (n 3))))); say "mkFalseElim" (mkFalseElim nat (← mkFreshExprMVar (mkConst ``False))); say "mkAdd" (mkAdd (n 1) (n 2)); say "mkSub strings" (mkSub s s)
  say "mkLe" (mkLe (n 1) (n 2)); say "mkLT" (mkLt (n 1) (n 2)); say "mkNumeral" (mkNumeral (.const ``Int []) 5); say "mkNumeral no instance" (mkNumeral (.const ``String []) 5); say "mkDefault" (mkDefault nat); say "mkDefault none" (mkDefault (.app (.const ``Fin []) (n 0)))
  say "mkListLit" (mkListLit nat [n 1, n 2]); say "mkArrayLit" (mkArrayLit nat []); say "mkSome" (mkSome nat (n 1)); say "mkPure" (do mkAppOptM ``pure #[mkConst ``Option [0], none, none, n 1]); say "mkProjection" (mkProjection (← mkAppM ``Prod.mk #[n 1, s]) `snd); say "mkProjection missing" (mkProjection (← mkAppM ``Prod.mk #[n 1, s]) `third)
  say "mkSorry" (mkSorry nat false); say "mkArrow" (mkArrow nat (mkSort .zero)); say "mkImpCongr" (mkImpCongr (← mkEqRefl (.const ``True [])) (← mkEqRefl (.const ``False [])))
  say "mkIffOfEq" (mkIffOfEq (← mkEqRefl (.const ``True []))); say "mkEqOfHEq" (mkEqOfHEq (← mkHEqRefl (n 1))); say "mkHEqOfEq" (mkHEqOfEq h); say "mkProjections" (do return mkNatLit (← inferType (.const ``p3 [])).getAppNumArgs)

/-! Operations on terms, none of which look at the environment. -/
def b (i : Nat) : Expr := .bvar i
def lam (t : Expr) : Expr := .lam `x nat t .default
def x : Expr := .fvar ⟨`x⟩
def y : Expr := .fvar ⟨`y⟩
def g (as : Array Expr) : Expr := mkAppN (.const `g []) as
partial def raw : Expr → String
  | .bvar i => s!"#{i}" | .fvar x => s!"{x.name}" | .mvar x => s!"?{x.name}" | .sort l => s!"Sort {l}" | .const c us => if us.isEmpty then s!"{c}" else s!"{c}.{us}" | .app f a => s!"({raw f} {raw a})"
  | .lam n t b bi => s!"λ{(repr bi).pretty.toList.drop 18 |>.take 1}{n}:{raw t}.{raw b}" | .forallE n t b _ => s!"Π{n}:{raw t}.{raw b}" | .letE n t v b nd => s!"let{if nd then "!" else ""} {n}:{raw t}={raw v} in {raw b}"
  | .lit (.natVal n) => s!"{n}" | .lit (.strVal s) => s!"{repr s}" | .mdata _ e => s!"[{raw e}]" | .proj s i e => s!"{raw e}.{s}.{i}"
run_cmd do
  let ts : List (String × Expr) := [("b0", b 0), ("b2", b 2), ("g b0 b1", g #[b 0, b 1]), ("λ g b0 b1", lam (g #[b 0, b 1])), ("λλ g b2 b0", lam (lam (g #[b 2, b 0]))), ("g x y x", g #[x, y, x]), ("λ g x b0", lam (g #[x, b 0])), ("let", .letE `z nat (b 1) (g #[b 0, b 2]) false),
    ("meta", .mdata {} (g #[b 0])), ("proj", .proj ``Prod 1 (b 0)), ("beta", .app (lam (g #[b 0, b 1])) y), ("beta 2", mkApp2 (lam (lam (g #[b 0, b 1]))) x y), ("beta over", mkApp2 (lam (b 0)) x y), ("eta", lam (.app (g #[x]) (b 0))), ("eta not", lam (.app (g #[b 0]) (b 0))), ("eta 2", lam (lam (mkApp2 (g #[]) (b 1) (b 0)))), ("closed", g #[.lit (.natVal 5)])]
  for (name, e) in ts do
    let mut out := #[s!"{raw e} depth {e.approxDepth}, loose {e.looseBVarRange}, closed {!e.hasLooseBVars}, fvar {e.hasFVar}"]
    out := out ++ #[s!"instantiate1 y {raw (e.instantiate1 y)}", s!"instantiate xy {raw (e.instantiate #[x, y])}", s!"rev {raw (e.instantiateRev #[x, y])}", s!"range {raw (e.instantiateRange 1 2 #[x, y])}", s!"abstract x {raw (e.abstract #[x])}", s!"abstract yx {raw (e.abstract #[y, x])}", s!"abstractRange {raw (e.abstractRange 1 #[y, x])}"]
    out := out ++ #[s!"lift 0 2 {raw (e.liftLooseBVars 0 2)}", s!"lift 1 2 {raw (e.liftLooseBVars 1 2)}", s!"lower 1 1 {raw (e.lowerLooseBVars 1 1)}", s!"has 0 {e.hasLooseBVar 0}, 1 {e.hasLooseBVar 1}", s!"headBeta {raw e.headBeta}", s!"eta {raw e.eta}", s!"betaRev {raw (e.betaRev #[x, y])}", s!"beta {raw (e.beta #[x, y])}"]
    out := out ++ #[s!"fn {raw e.getAppFn} {e.getAppNumArgs} {e.getAppArgs.map raw}", s!"consume {raw e.consumeMData}", s!"replace {raw (e.replace fun | .fvar _ => some (b 7) | _ => none)}", s!"find {(e.find? (·.isFVar)).map raw}", s!"occurs {x.occurs e}", s!"abstract back {(e.abstract #[x, y]).instantiateRev #[x, y] == e}", s!"replaceFVar {raw (e.replaceFVar x (b 0))}", s!"lambdaBody {raw (e.getLambdaBody)}"]
    logInfo m!"{name}: {"; ".intercalate out.toList}"
  let es := ts.map (·.2)
  let lt := es.map fun a => String.join (es.map fun b => if a.lt b then "1" else ".")
  let quick := es.map fun a => String.join (es.map fun b => if a.quickLt b == b.quickLt a then "=" else "x")
  logInfo m!"lt\n{"\n".intercalate lt}\nquickLt is one way\n{"\n".intercalate quick}"
  let same := #[(lam (b 0), .lam `other nat (b 0) .default), (lam (b 0), .lam `x nat (b 0) .implicit), (.mdata {} (n 1), n 1), (n 1, .lit (.natVal 1)), (.const ``List [(.succ .zero)], .const ``List [(.zero)])]
  logInfo m!"{same.map fun (a, b) => (a == b, a.equal b, a.hash == b.hash, a.eqv b)}"

run_cmd do
  let shows {α : Type} [ToExpr α] (a : α) := logInfo m!"{toExpr a} : {toTypeExpr α}"
  shows 0; shows (18446744073709551616 : Nat); shows (-5 : Int); shows (0 : Int); shows 'x'; shows "é\n"; shows [1, 2]; shows (#[] : Array Nat); shows (some (1, true)); shows (none : Option Nat); shows (); shows (5 : Fin 7); shows (0xff : UInt8); shows (5#8); shows `a.b; shows (Name.anonymous); shows (`a.b).toString; shows (.num `a 3 : Name)
