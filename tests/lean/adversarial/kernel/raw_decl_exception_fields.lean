import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR31): `Environment.addDeclCore`'s
`Kernel.Exception` is Lean's, constructor and fields, for raw declarations sent straight to the
kernel, and so is that of the kernel's queries. Each line prints the exception's constructor and its
fields: the names and terms, the local context's variables, and which of the names below its
environment declares (a rejection of an unsafe definition's or a mutual block's value holds the
environment with the block; an inductive block's, with the types it declared by then). The output is
reference Lean's.
-/
open Lean

namespace Fields

def watched : List Name :=
  [`F.t, `F.a, `F.b, `F.c, `F.T, `F.U, `F.T.mk, `F.T.rec]

def fvars (lctx : LocalContext) : String :=
  toString (lctx.foldl (init := #[]) fun xs d => xs.push s!"{d.userName} : {d.type}")

def showEx : Kernel.Exception → String
  | .unknownConstant env n => s!"unknownConstant {n}{inEnv env}"
  | .alreadyDeclared env n => s!"alreadyDeclared {n}{inEnv env}"
  | .declTypeMismatch env d t => s!"declTypeMismatch {d.getNames} {t}{inEnv env}"
  | .declHasMVars env n e => s!"declHasMVars {n} {e}{inEnv env}"
  | .declHasFVars env n e => s!"declHasFVars {n} {e}{inEnv env}"
  | .funExpected env lctx e => s!"funExpected {ctx lctx e}{inEnv env}"
  | .typeExpected env lctx e => s!"typeExpected {ctx lctx e}{inEnv env}"
  | .letTypeMismatch env lctx n t u => s!"letTypeMismatch {n} {ctx lctx t} {ctx lctx u}{inEnv env}"
  | .exprTypeMismatch env lctx e t => s!"exprTypeMismatch {ctx lctx e} {ctx lctx t}{inEnv env}"
  | .appTypeMismatch env lctx e f a =>
    s!"appTypeMismatch {ctx lctx e} {ctx lctx f} {ctx lctx a}{inEnv env}"
  | .invalidProj env lctx e => s!"invalidProj {ctx lctx e}{inEnv env}"
  | .thmTypeIsNotProp env n t => s!"thmTypeIsNotProp {n} {t}{inEnv env}"
  | .other m => s!"other {m}"
  | .deterministicTimeout => "deterministicTimeout"
  | .excessiveMemory => "excessiveMemory"
  | .deepRecursion => "deepRecursion"
  | .interrupted => "interrupted"
where
  inEnv (env : Kernel.Environment) : String :=
    match watched.filter fun n => (env.find? n).isSome with
    | [] => ""
    | ns => s!" in {ns}"
  -- the term with the context's variables by their user names, under the context
  ctx (lctx : LocalContext) (e : Expr) : String :=
    let xs := lctx.getFVars
    let e := e.replaceFVars xs (xs.map fun x => mkConst (lctx.getFVar! x).userName)
    if xs.isEmpty then s!"{e}" else s!"{e} [{", ".intercalate (xs.toList.map fun x =>
      toString (lctx.getFVar! x).userName)}]"

/-- The kernel's answer to `d`. -/
def ask (label : String) (d : Declaration) (heartbeats : USize := 200000000) (depth : USize := 512)
    (cancel : Option IO.CancelToken := none) : CoreM Unit := do
  match (← getEnv).toKernelEnv.addDeclCore heartbeats depth d cancel with
  | .ok _ => logInfo m!"{label}: accepted"
  | .error e => logInfo m!"{label}: {showEx e}"

def nat : Expr := .const ``Nat []
def bool : Expr := .const ``Bool []
def tt : Expr := .const ``Bool.true []
def lit (n : Nat) : Expr := .lit (.natVal n)
def ghost : Expr := .const `F.ghost []
def ty : Expr := .sort 1

def defn (n : Name) (type value : Expr) (lps : List Name := []) (safety := DefinitionSafety.safe) :
    Declaration :=
  .defnDecl { name := n, levelParams := lps, type, value, hints := .abbrev, safety }
def thm (n : Name) (type value : Expr) : Declaration :=
  .thmDecl { name := n, levelParams := [], type, value }
def mem (n : Name) (type value : Expr) (safety := DefinitionSafety.partial) : DefinitionVal :=
  { name := n, levelParams := [], type, value, hints := .opaque, safety, all := [`F.a, `F.b] }
def ind (types : List (Name × Expr × List (Name × Expr))) (nparams := 0) (lps : List Name := []) :
    Declaration :=
  .inductDecl lps nparams (types.map fun (n, t, cs) =>
    { name := n, type := t, ctors := cs.map fun (c, t) => { name := c, type := t } }) false

end Fields

open Fields

/-! Unknown constants, wherever a declaration names one. -/

run_meta do
  ask "a value" (defn `F.t nat ghost)
  ask "a type" (defn `F.t ghost (lit 0))
  ask "a value under binders" (defn `F.t (.forallE `x nat nat .default) (.lam `x nat (mkApp ghost (.bvar 0)) .default))
  ask "a theorem's proof" (thm `F.t (.const ``True []) ghost)
  ask "an axiom's type" (.axiomDecl { name := `F.t, levelParams := [], type := ghost, isUnsafe := false })
  ask "an opaque value" (.opaqueDecl { name := `F.t, levelParams := [], type := nat, value := ghost, isUnsafe := false, all := [`F.t] })
  ask "itself" (defn `F.t nat (.const `F.t []))
  ask "an unsafe value" (defn `F.t nat ghost (safety := .unsafe))
  ask "a partial value" (defn `F.t nat ghost (safety := .partial))
  ask "a mutual member's type" (.mutualDefnDecl [mem `F.a nat (lit 0), mem `F.b (mkApp (.const `F.a []) (lit 0)) (lit 0)])
  ask "a mutual member's value" (.mutualDefnDecl [mem `F.a nat (lit 0), mem `F.b nat ghost])
  ask "an inductive type" (ind [(`F.T, .forallE `x ghost ty .default, [])])
  ask "a constructor's type" (ind [(`F.T, ty, [(`F.T.mk, .forallE `x ghost (.const `F.T []) .default)])])
  ask "the constructor's own recursor" (ind [(`F.T, ty, [(`F.T.mk, .forallE `x (.const `F.T.rec [1]) (.const `F.T []) .default)])])
  ask "a projection's structure" (defn `F.t nat (.proj `F.ghost 0 (lit 1)))

/-! Names already declared. -/

run_meta do
  ask "a definition" (defn ``Nat.succ nat (lit 0))
  ask "a theorem" (thm ``Nat.succ (.const ``True []) (.const ``True.intro []))
  ask "before its type is checked" (defn ``Nat.succ ghost (lit 0))
  ask "before its universe parameters" (defn ``Nat.succ nat (lit 0) [`u, `u])
  ask "a quotient constant" (defn ``Quot.mk nat (lit 0))
  ask "a mutual member" (.mutualDefnDecl [mem `F.a nat (lit 0), mem ``Nat.succ nat (lit 0)])
  ask "a mutual member twice" (.mutualDefnDecl [mem `F.a nat (lit 0), mem `F.a nat (lit 0)])
  ask "an inductive type" (ind [(``Nat, ty, [])])
  ask "a recursor" (ind [(`Nat.succ.X, ty, []), (``Nat, ty, [])])
  ask "a type after another's error" (ind [(`F.T, ghost, []), (``Nat, ty, [])])
  ask "a constructor" (ind [(`F.T, ty, [(``Nat.zero, .const `F.T [])])])
  ask "a constructor after another's error"
    (ind [(`F.T, ty, [(`F.T.mk, nat), (``Nat.zero, .const `F.T [])])])
  ask "a constructor named like its type" (ind [(`F.T, ty, [(`F.T, .const `F.T [])])])
  ask "a constructor named like the other type"
    (ind [(`F.T, ty, [(`F.U, .const `F.T [])]), (`F.U, ty, [])])
  ask "a constructor twice"
    (ind [(`F.T, ty, [(`F.T.mk, .const `F.T []), (`F.T.mk, .const `F.T [])])])
  ask "the quotient package again" .quotDecl

/-! Names a block declares twice, its recursors' among them, and the anonymous name. -/

run_meta do
  let list (e : Expr) := mkApp (.const ``List [.zero]) e
  ask "a type twice" (ind [(`F.T, ty, []), (`F.T, ty, [])])
  ask "a type twice, with constructors" (ind [(`F.T, ty, [(`F.T.mk, .const `F.T [])]), (`F.T, ty, [(`F.T.mk, .const `F.T [])])])
  ask "a type named like the other's recursor" (ind [(`F.T, ty, []), (`F.T.rec, ty, [])])
  ask "a type named like the other's recursor, first" (ind [(`F.T.rec, ty, []), (`F.T, ty, [])])
  ask "a constructor named like the recursor" (ind [(`F.T, ty, [(`F.T.rec, .const `F.T [])])])
  ask "a constructor named like the other's recursor" (ind [(`F.T, ty, [(`F.U.rec, .const `F.T [])]), (`F.U, ty, [])])
  ask "a constructor in both types" (ind [(`F.T, ty, [(`F.c, .const `F.T [])]), (`F.U, ty, [(`F.c, .const `F.U [])])])
  ask "a constructor named like a nested recursor" (ind [(`F.T, ty,
    [(`F.T.rec_1, .forallE `xs (list (.const `F.T [])) (.const `F.T []) .default)])])
  ask "a type named like a nested recursor" (ind [(`F.T, ty,
    [(`F.T.mk, .forallE `xs (list (.const `F.T [])) (.const `F.T []) .default)]), (`F.T.rec_1, ty, [])])
  ask "an anonymous type" (ind [(.anonymous, ty, [])])
  ask "an anonymous constructor" (ind [(`F.T, ty, [(.anonymous, .const `F.T [])])])
  ask "an anonymous constructor twice" (ind [(`F.T, ty, [(.anonymous, .const `F.T []), (.anonymous, .const `F.T [])])])
  ask "no types" (ind [])
  ask "a mutual block of none" (.mutualDefnDecl [])
  ask "an anonymous definition" (defn .anonymous nat (lit 0))
  ask "an anonymous mutual member" (.mutualDefnDecl [mem .anonymous nat (lit 0), mem `F.a nat (lit 0)])
  ask "a use of the anonymous constant" (defn `F.t nat (.const .anonymous []))
  ask "a nested type's auxiliary name" (ind [(`_nested.F, ty, [])])
  ask "a use of a nested auxiliary name" (ind [(`F.T, ty, [(`F.T.mk, .forallE `x (.const `_nested.x []) (.const `F.T []) .default)])])

/-! The terms of the other exceptions. -/

run_meta do
  ask "declTypeMismatch" (defn `F.t nat tt)
  ask "declTypeMismatch of a function" (defn `F.t (.forallE `x nat bool .default) (.lam `y nat (.bvar 0) .default))
  ask "declTypeMismatch in an unsafe definition" (defn `F.t nat tt (safety := .unsafe))
  ask "declHasMVars" (defn `F.t nat (mkApp (.const ``Nat.succ []) (.mvar ⟨`m⟩)))
  ask "declHasFVars" (defn `F.t (mkApp (.const ``List [.zero]) (.fvar ⟨`x⟩)) (lit 0))
  ask "funExpected" (defn `F.t (.forallE `x nat nat .default) (.lam `x nat (mkApp (.bvar 0) (lit 3)) .default))
  ask "typeExpected" (defn `F.t (.forallE `x nat (.forallE `h (.bvar 0) nat .default) .default) (lit 0))
  ask "letTypeMismatch" (defn `F.t nat (.letE `x bool (lit 5) (lit 0) false))
  ask "appTypeMismatch" (defn `F.t (.forallE `x bool nat .default) (.lam `x bool (mkApp (.const ``Nat.succ []) (.bvar 0)) .default))
  ask "invalidProj" (defn `F.t (.forallE `x nat nat .default) (.lam `x nat (.proj ``Prod 0 (.bvar 0)) .default))
  ask "thmTypeIsNotProp" (thm `F.t nat (lit 0))
  ask "an inductive type's parameter" (ind [(`F.T, .forallE `α ty (.forallE `x (lit 1) ty .default) .default, [])] (nparams := 1))
  ask "a constructor's field" (ind [(`F.T, .forallE `α ty ty .default,
    [(`F.T.mk, .forallE `α ty (.forallE `x (mkApp (lit 1) (.bvar 0)) (mkApp (.const `F.T []) (.bvar 1)) .default) .default)])] (nparams := 1))

/-! Inductive blocks: the terms checked before the block's constants, those of a nested block's
restored recursors, and what the block's own checks leave in the local context. -/

def Fields.Taken.rec_1 : Nat := 0

run_meta do
  let list (e : Expr) := mkApp (.const ``List [.zero]) e
  ask "a type with a metavariable" (ind [(`F.T, .forallE `x (.mvar ⟨`m⟩) ty .default, [])])
  ask "a constructor with a metavariable"
    (ind [(`F.T, ty, [(`F.T.mk, .forallE `x (.mvar ⟨`m⟩) (.const `F.T []) .default)])])
  ask "a constructor with a free variable, its type already declared"
    (ind [(``Nat, ty, [(`F.T.mk, .forallE `x (.fvar ⟨`y⟩) (.const ``Nat []) .default)])])
  ask "a nested type's recursor" (ind [(`Fields.Taken, ty,
    [(`Fields.Taken.mk, .forallE `xs (list (.const `Fields.Taken [])) (.const `Fields.Taken []) .default)])])
  ask "after a reflexive constructor" (ind [(`F.T, .forallE `α ty ty .default,
    [(`F.T.mk, .forallE `α ty (.forallE `a (.bvar 0)
        (.forallE `f (.forallE `n nat (mkApp (.const `F.T []) (.bvar 2)) .default)
          (mkApp (.const `F.T []) (.bvar 2)) .default) .default) .default),
     (`F.U, .forallE `β ty (.forallE `b (mkApp (lit 1) (.bvar 0))
        (mkApp (.const `F.T []) (.bvar 1)) .default) .default)])] (nparams := 1))
  ask "after other constructors" (ind [(`F.T, .forallE `α ty ty .default,
    [(`F.T.mk, .forallE `α ty (.forallE `a (.bvar 0) (mkApp (.const `F.T []) (.bvar 1)) .default) .default),
     (`F.U, .forallE `β ty (.forallE `b (.bvar 0) (.forallE `c (mkApp (lit 1) (.bvar 0))
        (mkApp (.const `F.T []) (.bvar 2)) .default) .default) .default)])] (nparams := 1))

/-! `Kernel.whnf`, `Kernel.isDefEq` and `Kernel.check` answer with the same exceptions. -/

run_meta do
  let env ← getEnv
  let show' {α : Type} (label : String) (r : Except Kernel.Exception α) : CoreM Unit :=
    logInfo m!"{label}: {match r with | .ok _ => "ok" | .error e => showEx e}"
  Meta.withLocalDeclD `x nat fun x => do
    let lctx ← getLCtx
    show' "check of an unknown constant" (Kernel.check env lctx (mkApp ghost x))
    show' "check of an application" (Kernel.check env lctx (mkApp x (lit 0)))
    show' "check of an argument" (Kernel.check env lctx (mkApp (.const ``Nat.succ []) tt))
    show' "whnf of an unknown constant" (Kernel.whnf env lctx ghost)
    show' "isDefEq of unknown constants" (Kernel.isDefEq env lctx ghost (.const `F.other []))

/-! The limits: the heartbeats, the recursion depth, an interrupt. -/

def Fields.slow : Nat → Nat → Nat := fun n => n.rec (motive := fun _ => Nat → Nat) (fun k => k + 1)
  (fun _ f k => k.rec (motive := fun _ => Nat) (f 1) (fun _ r => f r))

run_meta do
  let slow := mkApp2 (.const ``Eq.refl [1]) nat (mkApp2 (.const ``slow []) (lit 4) (lit 3))
  let claim := mkApp3 (.const ``Eq [1]) nat (mkApp2 (.const ``slow []) (lit 4) (lit 3)) (lit 0)
  ask "out of heartbeats" (thm `F.t claim slow) (heartbeats := 1000)
  let deep := (List.range 20000).foldl (fun e _ => mkApp (.const ``Nat.succ []) e) (lit 0)
  ask "too deep" (defn `F.t nat deep) (depth := 512)
  let tk ← IO.CancelToken.new
  tk.set
  ask "interrupted" (thm `F.t claim slow) (cancel := some tk)
