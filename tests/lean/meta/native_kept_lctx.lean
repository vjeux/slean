import Lean

/-!
spec 027 FR20, FR41: the same questions about variables `x` and `y` in local contexts that declare
them differently under the same internal names (the name generator goes back between them, as when
a saved state is restored in full): nothing found about one context's variables answers in another.
The output is reference Lean's.
-/

open Lean Meta

class C (α : Type) where c : Nat
instance : C Nat := ⟨5⟩
def F : Nat → Type | 0 => Nat | _ + 1 => Bool
opaque f : Nat → Nat
@[simp] axiom f0 : f 0 = 0
opaque Tr : Nat → Prop
theorem two_mul' (n : Nat) : n + n = 2 * n := (Nat.two_mul n).symm

/-- What each question about the variables `x` and `y` answers, one line each. -/
def ask (x y : Expr) : MetaM MessageData := do
  let show' (what : String) (q : MetaM MessageData) : MetaM MessageData := do
    let mctx ← getMCtx
    let r ← try q catch ex => pure m!"throws {ex.toMessageData}"
    let r ← withOptions (·.setBool `pp.explicit true) do (← addMessageContext r).toString
    setMCtx mctx
    return m!"\n  {what}: {r}"
  let id e := mkAppM ``id #[e]
  let simpT (e : Expr) : MetaM Simp.Result := do
    return (← simp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems]))).1
  let mut out := m!""
  for (what, q) in ([
      ("inferType", do return m!"{← inferType x}, {← inferType (← id x)}, {← inferType y}"),
      ("whnf", do return m!"{← whnf (← id x)}, {← whnfR x}, {← whnfCore x}"),
      ("whnf type", do return m!"{← whnf (← inferType x)}, {← whnf (← inferType y)}"),
      ("isDefEq", do return m!"{← isDefEq x y}, {← isDefEq (← id x) y}, {← isDefEq (← id y) (← id x)}"),
      ("isDefEq reducible", do return m!"{← withReducible <| isDefEq x y}"),
      ("isDefEq 3", do return m!"{← isDefEq x (mkNatLit 3)}, {← isDefEq (mkApp (mkConst ``f) x) (mkApp (mkConst ``f) (mkNatLit 3))}"),
      ("isProp", do return m!"{← isProp x}, {← isProof x}, {← isType x}, {← isTypeFormer x}"),
      ("simp", do return m!"{(← simpT (← id x)).expr}, {(← simpT (← mkEq x x)).expr}"),
      ("simp f", do let r ← simpT (mkApp (mkConst ``f) x); return m!"{r.expr}, {r.proof?.isSome}"),
      ("reduce", do return m!"{← reduce (← id x)}"),
      ("synth C", do return m!"{← synthInstance? (← mkAppM ``C #[← inferType x])}"),
      ("synth Decidable", do return m!"{← synthInstance? (← mkAppM ``Decidable #[← mkEq x y])}"),
      ("synth C x", do return m!"{← synthInstance? (← mkAppM ``C #[x])}"),
      ("mkLambdaFVars", do let e ← mkLambdaFVars #[x, y] (← mkEq x x); return m!"{e} : {← inferType e}"),
      ("check", do check (mkApp (mkConst ``f) x); return m!"ok"),
      ("getFunInfo", do return m!"{(← getFunInfo x).paramInfo.map (·.binderInfo.isInstImplicit)}"),
      ("rewrite", do
        let g ← mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst ``Tr) (← mkAppM ``HAdd.hAdd #[x, x]))
        let r ← g.mvarId!.rewrite (← g.mvarId!.getType) (mkConst ``two_mul')
        return m!"{r.eNew}")
      ] : List (String × MetaM MessageData)) do
    out := out ++ (← show' what q)
  return out

/-- Asks in local contexts that differ but name their variables alike, the name generator as it was
before each; the last is the first again. -/
def inLCtxs : MetaM Unit := do
  let n := mkConst ``Nat
  let b := mkConst ``Bool
  let F i := mkApp (mkConst ``F) (mkNatLit i)
  let decl (nm : Name) (t : Expr) (k : Expr → MetaM Unit) := withLocalDeclD nm t k
  let letd (nondep : Bool) (nm : Name) (t v : Expr) (k : Expr → MetaM Unit) := withLetDecl nm t v k (nondep := nondep)
  let report (what : String) (x y : Expr) : MetaM Unit := do logInfo m!"{what}:{← ask x y}"
  let ways : List (String × (String → MetaM Unit)) := [
    ("x y : Nat", fun s => decl `x n fun x => decl `y n (report s x)),
    ("x : Bool, y : Nat", fun s => decl `x b fun x => decl `y n (report s x)),
    ("x y : Bool", fun s => decl `x b fun x => decl `y b (report s x)),
    ("x : F 0, y : F 1", fun s => decl `x (F 0) fun x => decl `y (F 1) (report s x)),
    ("x := 3, y : Nat", fun s => letd false `x n (mkNatLit 3) fun x => decl `y n (report s x)),
    ("x := 0, y := x", fun s => letd false `x n (mkNatLit 0) fun x => letd false `y n x (report s x)),
    ("have x := 3, y : Nat", fun s => letd true `x n (mkNatLit 3) fun x => decl `y n (report s x)),
    ("x : Prop, y : x", fun s => decl `x (mkSort 0) fun x => decl `y x (report s x)),
    ("x : Type, y : C x", fun s => decl `x (mkSort 1) fun x =>
      withLocalDecl `y .instImplicit (mkApp (mkConst ``C) x) (report s x)),
    ("x : Type, y : C Bool", fun s => decl `x (mkSort 1) fun x =>
      withLocalDecl `y .instImplicit (mkApp (mkConst ``C) b) (report s x)),
    ("x := Bool, y : C x", fun s => letd false `x (mkSort 1) b fun x =>
      withLocalDecl `y .instImplicit (mkApp (mkConst ``C) x) (report s x)),
    ("x : [Inhabited Nat] → Nat, y : Nat", fun s =>
      decl `x (mkForall `i .instImplicit (mkApp (mkConst ``Inhabited [1]) n) n) fun x => decl `y n (report s x))]
  for (what, way) in ways ++ ways.head?.toList do
    let ngen ← getNGen
    resetCache
    way what
    setNGen ngen

run_meta inLCtxs
