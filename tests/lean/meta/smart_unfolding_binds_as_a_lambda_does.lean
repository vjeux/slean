import Lean
open Lean Meta
/-!
spec 027 FR42: `smartUnfoldingReduce?` goes under a definition's binders and binds the variables again with `mkLambdaFVars` and
`mkLetFVars`, which put the assigned metavariables' values into what they bind. So an argument with such a metavariable is
instantiated in the answer where the definition is a `fun` below its last variable, or has a `let` or a `have`, and stays as it is elsewhere.
-/
opaque ap : (Nat → Nat) → Nat → Nat
def plain (f : Nat → Nat) : Nat → Nat | 0 => f 0 | n + 1 => ap f (plain f n)
def aFun (f : Nat → Nat) : Nat → Nat := fun n => ap f (match n with | 0 => 0 | n + 1 => aFun f n)
def aLet (f : Nat → Nat) : Nat → Nat := fun n => let k := f 1; ap f (k + match n with | 0 => 0 | n + 1 => aLet f n)
def aHave (f : Nat → Nat) (n : Nat) : Nat := have k := f 1; ap f (k + match n with | 0 => 0 | n + 1 => aHave f n)
def unused (f : Nat → Nat) (n : Nat) : Nat := let _k := f 1; ap f (match n with | 0 => 0 | n + 1 => unused f n)
def twoFuns (f : Nat → Nat) : Nat → Nat → Nat := fun n k => ap f (k + match n with | 0 => 0 | n + 1 => twoFuns f n k)
def under (f : Nat → Nat) (n : Nat) : Nat → Nat := match n with | 0 => f | n + 1 => fun k => ap f (under f n k)

/-- `e` as it is, a metavariable by its name. -/
partial def raw (e : Expr) : MetaM String := do
  match e with
  | .mvar m => return s!"?{(← m.getDecl).userName}"
  | .app .. => return s!"({" ".intercalate ((← raw e.getAppFn) :: (← (e.getAppArgs.filter (!·.isAppOf ``instOfNatNat)).toList.mapM raw))})"
  | .lam n t b _ => return s!"(fun {n} : {← raw t} => {← raw b})"
  | .letE n t v b d => return s!"({if d then "have" else "let"} {n} : {← raw t} := {← raw v}; {← raw b})"
  | .const n _ => return s!"{n}"
  | .bvar i => return s!"#{i}"
  | .mdata _ e => return s!"[{← raw e}]"
  | .fvar f => return s!"{← f.getUserName}"
  | .lit (.natVal n) => return s!"{n}"
  | e => return s!"{e}"

run_meta
  let nat := mkConst ``Nat
  withLocalDeclD `a nat fun a => do
    let m ← mkFreshExprMVar nat (userName := `m)
    m.mvarId!.assign (mkNatSucc a)
    let ty ← mkFreshExprMVar (mkSort 1) (userName := `T)
    ty.mvarId!.assign nat
    let u ← mkFreshExprMVar nat (userName := `u)
    let f := .lam `x ty (mkApp2 (mkConst ``Nat.mul) m (.bvar 0)) .default
    let g := .lam `x nat (mkApp2 (mkConst ``Nat.mul) u (.bvar 0)) .default
    for c in [``plain, ``aFun, ``aLet, ``aHave, ``unused, ``twoFuns, ``under] do
      for (h, n) in [(f, 0), (f, 2), (g, 2)] do
        let e := mkApp2 (mkConst c) h (mkRawNatLit n)
        let e := if c == ``twoFuns || c == ``under then mkApp e m else e
        let says (x : MetaM (Option Expr)) : MetaM String := do
          try return (← (← x).mapM raw).getD "none" catch ex => return s!"throws {← ex.toMessageData.toString}"
        IO.println s!"{← raw e}"
        IO.println s!"  unfoldDefinition?: {← says (unfoldDefinition? e)}"
        IO.println s!"  whnf: {← says (some <$> whnf e)}"
        let names ← getMCtx
        IO.println s!"  {(names.decls.toList.length)} metavariables"
