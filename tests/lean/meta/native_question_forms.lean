import Lean
open Lean Meta

/-!
spec 027 FR52: every native question of `Meta` (what `whnf`, `isDefEq`, `inferType`, … ask of
slean-meta-arena), `simp` and `dsimp` see through metadata and assigned metavariables exactly where
Lean's functions do, and leave in their answers the metadata Lean's leave.

Each question is asked on each term as it is, under metadata, and as the value of a metavariable,
at the head and at the arguments too, at three transparencies.
-/

/-- `e`'s structure: its metadata shown as brackets. -/
partial def shape : Expr → String
  | .mdata _ e => s!"[{shape e}]"
  | .app f a => s!"({shape f} {shape a})"
  | .const n _ => toString n
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => s!"{repr s}"
  | .mvar _ => "?"
  | .fvar _ => "x"
  | .bvar i => s!"#{i}"
  | .lam _ t b _ => s!"(fun {shape t} => {shape b})"
  | .forallE _ t b _ => s!"({shape t} -> {shape b})"
  | .letE _ t v b _ => s!"(let {shape t} := {shape v}; {shape b})"
  | .proj _ i e => s!"{shape e}.{i}"
  | .sort l => if l.hasMVar then "Sort ?" else s!"Sort {l}"

/-- The ways `e` can reach a `Meta` function. -/
def forms (e : Expr) : MetaM (Array (String × Expr)) := do
  let md := mkMData {}
  let assigned (x : Expr) : MetaM Expr := do
    let m ← mkFreshExprMVar (← inferType x)
    m.mvarId!.assign x
    return m
  let mut r := #[("plain", e), ("mdata", md e), ("mdata mdata", md (md e)), ("mvar", ← assigned e),
    ("mdata mvar", md (← assigned e)), ("mvar mdata", ← assigned (md e))]
  let (f, as) := (e.getAppFn, e.getAppArgs)
  unless as.isEmpty do
    r := r ++ #[("head mdata", mkAppN (md f) as), ("head mvar", mkAppN (← assigned f) as),
      ("args mdata", mkAppN f (as.map md)), ("args mvar", mkAppN f (← as.mapM assigned)),
      ("inner mdata", mkApp (md e.appFn!) e.appArg!)]
  return r

def optShape : Option Expr → String
  | some e => s!"some {shape e}"
  | none => "none"

def matcherShape : ReduceMatcherResult → String
  | .reduced e => s!"reduced {shape e}"
  | .stuck e => s!"stuck {shape e}"
  | .notMatcher => "notMatcher"
  | .partialApp => "partialApp"

/-- The questions on one term. -/
def questions : List (String × (Expr → MetaM String)) := [
  ("whnf", fun e => return shape (← whnf e)),
  ("whnfCore", fun e => return shape (← whnfCore e)),
  ("inferType", fun e => return shape (← inferType e)),
  ("getLevel", fun e => return toString (← getLevel e)),
  ("isProp", fun e => return toString (← isProp e)),
  ("isProof", fun e => return toString (← isProof e)),
  ("isType", fun e => return toString (← isType e)),
  ("isTypeFormer", fun e => return toString (← isTypeFormer e)),
  ("isTypeFormerType", fun e => return toString (← isTypeFormerType e)),
  ("typeFormerTypeLevel", fun e => return toString (← typeFormerTypeLevel e)),
  ("unfoldDefinition?", fun e => return optShape (← unfoldDefinition? e)),
  ("unfoldDefinition? all", fun e => return optShape (← unfoldDefinition? e (ignoreTransparency := true))),
  ("reduceRecMatcher?", fun e => return optShape (← reduceRecMatcher? e)),
  ("reduceMatcher?", fun e => return matcherShape (← reduceMatcher? e)),
  ("reduceProj?", fun e => return optShape (← reduceProj? e)),
  ("unfoldProjInst?", fun e => return optShape (← unfoldProjInst? e)),
  ("reduceNat?", fun e => return optShape (← reduceNat? e)),
  ("check", fun e => do check e; return "ok"),
  ("instantiateMVars", fun e => return shape (← instantiateMVars e)),
  ("abstractMVars", fun e => return shape (← abstractMVars e).expr),
  ("kabstract in it", fun e => return shape (← kabstract e (mkNatLit 5))),
  ("kabstract of it", fun e => return shape (← kabstract (← mkEq e e) e)),
  ("isDefEq whnf", fun e => return toString (← isDefEq e (← whnf (← instantiateMVars e)))),
  ("isDefEq mvar", fun e => do
    let m ← mkFreshExprMVar none
    let r ← isDefEq m e
    return s!"{r} {shape (← instantiateMVars m)}"),
  ("checkedAssign", fun e => do
    let m ← mkFreshExprMVar (← inferType e)
    let r ← m.mvarId!.checkedAssign e
    return s!"{r} {shape (← instantiateMVars m)}"),
  ("synthInstance?", fun e => return optShape (← synthInstance? e)),
  ("isClass?", fun e => return toString (← isClass? e)),
  ("rewrite", fun e => do
    let h ← mkFreshExprMVar (← mkEq e e)
    let g ← mkFreshExprMVar (mkConst ``True)
    let r ← g.mvarId!.rewrite (← mkEq e e) h
    return shape r.eNew),
  ("simp", fun e => do
    let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
    return shape (← simp e ctx #[← Simp.getSimprocs]).1.expr),
  ("dsimp", fun e => do
    let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
    return shape (← dsimp e ctx #[← Simp.getSimprocs]).1)]

def ask (what : String) (e : Expr) : MetaM Unit := do
  let mut out := s!"## {what}\n"
  for (tn, t) in [("reducible", TransparencyMode.reducible), ("instances", .instances), ("default", .default)] do
    for (q, f) in questions do
      -- The forms whose answer is not the plain term's, and what it is.
      let mut answers : Array (String × Array String) := #[]
      for (form, e) in ← forms e do
        let saved ← saveState
        let a ← try withTransparency t (f e) catch ex =>
          pure s!"error: {((← ex.toMessageData.toString).splitOn "\n").head!}"
        saved.restore
        match answers.findIdx? (·.1 == a) with
        | some i => answers := answers.modify i fun (a, fs) => (a, fs.push form)
        | none => answers := answers.push (a, #[form])
      for (a, fs) in answers do
        out := out ++ s!"{tn} {q} ({", ".intercalate fs.toList}): {a}\n"
  IO.println out

def f (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => n
def len : List Nat → Nat
  | [] => 0
  | _ :: xs => len xs + 1
def five : Nat := 5
abbrev six : Nat := 6

/-- `d`'s value applied to `args`. -/
def body (d : Name) (args : Array Expr) : MetaM Expr :=
  return (← getConstInfo d).value!.beta args

#eval show MetaM Unit from do ask "a matcher" (← body ``f #[mkRawNatLit 5])
#eval show MetaM Unit from do
  withLocalDeclD `n (mkConst ``Nat) fun n => do ask "a stuck matcher" (← body ``f #[n])
#eval show MetaM Unit from do ask "a partial matcher" (← body ``f #[mkRawNatLit 5]).appFn!
#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  ask "a recursor" <| mkApp4 (mkConst ``Nat.rec [1]) (.lam `n nat nat .default) (mkRawNatLit 7)
    (.lam `n nat (.lam `ih nat (.bvar 1) .default) .default) (mkRawNatLit 3)
#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  ask "a projection" <| .proj ``Prod 0 (← mkAppM ``Prod.mk #[mkRawNatLit 1, nat])
#eval show MetaM Unit from do ask "a class projection" (← mkAdd (mkNatLit 1) (mkNatLit 2))
#eval show MetaM Unit from do ask "a class projection, a relation" (← mkLE (mkNatLit 1) (mkNatLit 2))
#eval show MetaM Unit from do ask "a definition" (mkApp (mkConst ``f) (mkRawNatLit 5))
#eval show MetaM Unit from do ask "a recursive definition" (mkApp (mkConst ``len) (toExpr [1, 2]))
#eval show MetaM Unit from do ask "a constant" (mkConst ``five)
#eval show MetaM Unit from do ask "a reducible constant" (mkConst ``six)
#eval show MetaM Unit from do ask "a literal" (mkRawNatLit 5)
#eval show MetaM Unit from do ask "an instance problem" (mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat))
#eval show MetaM Unit from do ask "a proposition" (← mkEq (mkNatLit 1) (mkNatLit 1))
#eval show MetaM Unit from do ask "a proof" (← mkEqRefl (mkNatLit 1))
#eval show MetaM Unit from do ask "a type former" (mkConst ``List [0])

/-! Definitions whose values are a redex, a `let`, or under metadata: `deltaBetaDefinition` is
`Expr.betaRev` of the value, which stops at an application and at a `let`, and goes through
metadata; a constant alone is `deltaDefinition`, its value as it is. -/

axiom ax : Nat → Nat
theorem th (n : Nat) : n = n := rfl
opaque op (n : Nat) : Nat := n
@[irreducible] def irr (n : Nat) : Nat := n
@[reducible] def red (n : Nat) : Nat := n

/-- `def d : Nat → Nat := v`, `v` as it is. -/
def define (d : Name) (v : Expr) : CoreM Unit := do
  addDecl <| .defnDecl {
    name := d, levelParams := [], type := .forallE `n (mkConst ``Nat) (mkConst ``Nat) .default
    value := v, hints := .abbrev, safety := .safe }

#eval show CoreM Unit from do
  let nat := mkConst ``Nat
  let k : Expr := .lam `x nat (.lam `y nat (.app (.const ``Nat.succ []) (.bvar 1)) .default) .default
  let id : Expr := .lam `x nat (.bvar 0) .default
  define `valRedex (.app k (mkRawNatLit 1))
  define `valLet (.letE `x nat (mkRawNatLit 1) (.lam `y nat (.app (.const ``Nat.succ []) (.bvar 1)) .default) false)
  define `valHave (.letE `x nat (mkRawNatLit 1) (.lam `y nat (.app (.const ``Nat.succ []) (.bvar 1)) .default) true)
  define `valMData (mkMData {} id)
  define `valMDataRedex (.app (mkMData {} k) (mkRawNatLit 1))
  define `valConst (.const ``Nat.succ [])

#eval show MetaM Unit from do
  for d in [`valRedex, `valLet, `valHave, `valMData, `valMDataRedex, `valConst, ``ax, ``op, ``irr, ``red, ``th] do
    ask s!"{d}, alone" (mkConst d)
    ask s!"{d}, applied" (.app (mkConst d) (mkRawNatLit 2))

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let id : Expr := .lam `x nat (.bvar 0) .default
  ask "a redex" (.app id (mkRawNatLit 2))
  ask "a let" (.letE `x nat (mkRawNatLit 1) (.app (.const ``Nat.succ []) (.bvar 0)) false)
  ask "a have" (.letE `x nat (mkRawNatLit 1) (.app (.const ``Nat.succ []) (.bvar 0)) true)
  ask "an unused let" (.letE `x nat (mkRawNatLit 1) (mkRawNatLit 3) false)
  ask "a let of a function, applied" (.app (.letE `x nat (mkRawNatLit 1) id false) (mkRawNatLit 2))
  ask "a function" id
  ask "a function type" (← mkArrow nat nat)
  ask "the matcher alone" (mkConst ``f.match_1 [1])
  ask "casesOn" <| mkApp4 (mkConst ``Nat.casesOn [1]) (.lam `n nat nat .default) (mkRawNatLit 3)
    (mkRawNatLit 7) id
  ask "a string projection" (.proj ``String 0 (mkStrLit "ab"))
  ask "a projection of a pair, applied" <| .app (.proj ``Prod 0 (← mkAppM ``Prod.mk #[id, nat])) (mkRawNatLit 2)
  withLocalDeclD `x nat fun x => ask "a free variable" x
  withLetDecl `x nat (mkRawNatLit 2) fun x => ask "a let variable" x
