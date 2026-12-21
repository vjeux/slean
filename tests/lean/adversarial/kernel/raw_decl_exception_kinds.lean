import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1): raw declarations sent straight to the
kernel with `Environment.addDeclCore`, no elaborator in between, so every check below is the
kernel's own. Each line prints the kernel's verdict and the constructor of its exception (never
its wording). The accepted controls are added to the environment, so they are written to this
module's `.olean` and replayed by `leanchecker`.
-/
open Lean

namespace Adv.Raw

def kind : Kernel.Exception → String
  | .unknownConstant .. => "unknownConstant"
  | .alreadyDeclared .. => "alreadyDeclared"
  | .declTypeMismatch .. => "declTypeMismatch"
  | .declHasMVars .. => "declHasMVars"
  | .declHasFVars .. => "declHasFVars"
  | .funExpected .. => "funExpected"
  | .typeExpected .. => "typeExpected"
  | .letTypeMismatch .. => "letTypeMismatch"
  | .exprTypeMismatch .. => "exprTypeMismatch"
  | .appTypeMismatch .. => "appTypeMismatch"
  | .invalidProj .. => "invalidProj"
  | .thmTypeIsNotProp .. => "thmTypeIsNotProp"
  | .other _ => "other"
  | .deterministicTimeout => "deterministicTimeout"
  | .excessiveMemory => "excessiveMemory"
  | .deepRecursion => "deepRecursion"
  | .interrupted => "interrupted"

/-- The kernel's verdict; an accepted declaration is kept when `keep` is set. -/
def verdict (label : String) (d : Declaration) (keep := false) : CoreM Unit := do
  match (← getEnv).addDeclCore 200000000 512 d none with
  | .ok env =>
    if keep then setEnv env
    logInfo m!"{label}: accepted"
  | .error e => logInfo m!"{label}: rejected ({kind e})"

def nat : Expr := .const ``Nat []
def bool : Expr := .const ``Bool []
def lit (n : Nat) : Expr := .lit (.natVal n)
def tt : Expr := .const ``Bool.true []
def u : Level := .param `u
def v : Level := .param `v

def defn (n : Name) (type value : Expr) (lps : List Name := [])
    (safety := DefinitionSafety.safe) : Declaration :=
  .defnDecl { name := n, levelParams := lps, type, value, hints := .abbrev, safety }

def thm (n : Name) (type value : Expr) (lps : List Name := []) : Declaration :=
  .thmDecl { name := n, levelParams := lps, type, value }

def ax (n : Name) (type : Expr) (lps : List Name := []) (isUnsafe := false) : Declaration :=
  .axiomDecl { name := n, levelParams := lps, type, isUnsafe }

def eqNat (a b : Expr) : Expr := mkApp3 (.const ``Eq [1]) nat a b
def reflNat (a : Expr) : Expr := mkApp2 (.const ``Eq.refl [1]) nat a
def pairNat (a b : Expr) : Expr := mkApp4 (.const ``Prod.mk [0, 0]) nat nat a b

end Adv.Raw

open Adv.Raw

/-! Values and types the kernel must refuse. -/

/--
info: value of another type: rejected (declTypeMismatch)
---
info: theorem of a type: rejected (thmTypeIsNotProp)
---
info: unknown constant: rejected (unknownConstant)
---
info: loose bound variable: rejected (other)
---
info: free variable: rejected (declHasFVars)
---
info: metavariable: rejected (declHasMVars)
---
info: level metavariable: rejected (declHasMVars)
---
info: argument of another type: rejected (appTypeMismatch)
---
info: literal applied: rejected (funExpected)
---
info: binder domain not a type: rejected (typeExpected)
---
info: let value of another type: rejected (letTypeMismatch)
---
info: self reference: rejected (unknownConstant)
---
info: Type in Type: rejected (declTypeMismatch)
---
info: False from True.intro: rejected (declTypeMismatch)
---
info: axiom of a non-type: rejected (typeExpected)
---
info: opaque of another type: rejected (declTypeMismatch)
---
info: redeclaring Nat.succ: rejected (alreadyDeclared)
-/
#guard_msgs in
run_meta do
  verdict "value of another type" (defn `Adv.c1 nat tt)
  verdict "theorem of a type" (thm `Adv.c2 nat (lit 0))
  verdict "unknown constant" (defn `Adv.c3 nat (.const `Adv.doesNotExist []))
  verdict "loose bound variable" (defn `Adv.c4 nat (.bvar 0))
  verdict "free variable" (defn `Adv.c5 nat (.fvar ⟨`x⟩))
  verdict "metavariable" (defn `Adv.c6 nat (.mvar ⟨`m⟩))
  verdict "level metavariable" (defn `Adv.c6b (.sort (.succ (.mvar ⟨`lm⟩))) (.sort (.mvar ⟨`lm⟩)))
  verdict "argument of another type" (defn `Adv.c7 nat (mkApp (.const ``Nat.succ []) tt))
  verdict "literal applied" (defn `Adv.c8 nat (mkApp (lit 5) (lit 3)))
  verdict "binder domain not a type"
    (defn `Adv.c9 (.forallE `x (lit 5) nat .default) (.lam `x (lit 5) (lit 0) .default))
  verdict "let value of another type" (defn `Adv.c10 nat (.letE `x bool (lit 5) (.bvar 0) false))
  verdict "self reference" (defn `Adv.c11 nat (.const `Adv.c11 []))
  verdict "Type in Type" (defn `Adv.c12 (.sort 1) (.sort 1))
  verdict "False from True.intro" (thm `Adv.c13 (.const ``False []) (.const ``True.intro []))
  verdict "axiom of a non-type" (ax `Adv.c14 (lit 5))
  verdict "opaque of another type"
    (.opaqueDecl { name := `Adv.c15, levelParams := [], type := nat, value := tt, isUnsafe := false })
  verdict "redeclaring Nat.succ" (defn ``Nat.succ (.forallE `n nat nat .default) (.const ``Nat.succ []))

/-! Projections: out of range, of a non-structure, of another structure, and out of a proof. -/

/--
info: projection past the last field: rejected (invalidProj)
---
info: projection of Nat: rejected (invalidProj)
---
info: projection named after another structure: rejected (invalidProj)
---
info: witness out of an Exists proof: rejected (invalidProj)
---
info: proof field after a witness: rejected (invalidProj)
---
info: first field of a pair: accepted
---
info: second field of a pair: accepted
-/
#guard_msgs in
run_meta do
  let p := pairNat (lit 1) (lit 2)
  verdict "projection past the last field" (defn `Adv.p1 nat (.proj ``Prod 2 p))
  verdict "projection of Nat" (defn `Adv.p2 nat (.proj ``Nat 0 (lit 1)))
  verdict "projection named after another structure" (defn `Adv.p3 nat (.proj ``Prod 0 (lit 1)))
  -- `∃ n : Nat, True`, proved by `⟨0, trivial⟩`
  let exTy := mkApp2 (.const ``Exists [1]) nat (.lam `n nat (.const ``True []) .default)
  let exPf := mkApp4 (.const ``Exists.intro [1]) nat (.lam `n nat (.const ``True []) .default)
    (lit 0) (.const ``True.intro [])
  verdict "witness out of an Exists proof"
    (defn `Adv.p4 nat (.proj ``Exists 0 exPf))
  verdict "proof field after a witness"
    (thm `Adv.p5 (.const ``True []) (.proj ``Exists 1 exPf))
  let _ := exTy
  verdict "first field of a pair" (thm `Adv.p6 (eqNat (.proj ``Prod 0 p) (lit 1)) (reflNat (lit 1))) (keep := true)
  verdict "second field of a pair" (thm `Adv.p7 (eqNat (.proj ``Prod 1 p) (lit 2)) (reflNat (lit 2))) (keep := true)

/-! Universe parameters: duplicated, undeclared, and constants given the wrong number of levels. -/

/--
info: duplicate level parameter: rejected (other)
---
info: undeclared level parameter: rejected (other)
---
info: List without its level: rejected (other)
---
info: Nat with a level: rejected (other)
---
info: polymorphic identity: accepted
---
info: max u v = max v u: accepted
---
info: max u v = u: rejected (appTypeMismatch)
-/
#guard_msgs in
run_meta do
  verdict "duplicate level parameter" (defn `Adv.u1 (.sort (.succ u)) (.sort u) [`u, `u])
  verdict "undeclared level parameter" (defn `Adv.u2 (.sort (.succ v)) (.sort v) [])
  verdict "List without its level"
    (defn `Adv.u3 (.forallE `α (.sort 1) (.sort 1) .default) (.const ``List []))
  verdict "Nat with a level" (defn `Adv.u4 (.sort 1) (.const ``Nat [0]))
  verdict "polymorphic identity"
    (defn `Adv.u5 (.forallE `α (.sort u) (.forallE `a (.bvar 0) (.bvar 1) .default) .implicit)
      (.lam `α (.sort u) (.lam `a (.bvar 0) (.bvar 0) .default) .implicit) [`u]) (keep := true)
  -- `Sort (max u v) = Sort (max v u)` by `rfl`: the kernel's level equivalence.
  let sMax (a b : Level) := Expr.sort (.max a b)
  let eqS (a b : Expr) := mkApp3 (.const ``Eq [.succ (.succ (.max u v))]) (.sort (.succ (.max u v))) a b
  let rflS (a : Expr) := mkApp2 (.const ``Eq.refl [.succ (.succ (.max u v))]) (.sort (.succ (.max u v))) a
  verdict "max u v = max v u" (thm `Adv.u6 (eqS (sMax u v) (sMax v u)) (rflS (sMax u v)) [`u, `v]) (keep := true)
  verdict "max u v = u" (thm `Adv.u7 (eqS (sMax u v) (.sort u)) (rflS (sMax u v)) [`u, `v])

/-! Safety: unsafe and partial constants reached from safe ones, and safe mutual definitions. -/

/--
info: unsafe axiom: accepted
---
info: safe use of an unsafe axiom: rejected (other)
---
info: partial definition: accepted
---
info: safe use of a partial definition: rejected (other)
---
info: unsafe use of a partial definition: accepted
---
info: safe mutual definitions: rejected (other)
---
info: partial mutual definitions: accepted
-/
#guard_msgs in
run_meta do
  verdict "unsafe axiom" (ax `Adv.s1 nat (isUnsafe := true)) (keep := true)
  verdict "safe use of an unsafe axiom" (defn `Adv.s2 nat (.const `Adv.s1 []))
  verdict "partial definition" (defn `Adv.s3 nat (lit 0) (safety := .partial)) (keep := true)
  verdict "safe use of a partial definition" (defn `Adv.s4 nat (.const `Adv.s3 []))
  verdict "unsafe use of a partial definition" (defn `Adv.s5 nat (.const `Adv.s3 []) (safety := .unsafe)) (keep := true)
  let m (n : Name) (safety : DefinitionSafety) : DefinitionVal :=
    { name := n, levelParams := [], type := nat, value := lit 1, hints := .opaque, safety,
      all := [`Adv.m1, `Adv.m2] }
  verdict "safe mutual definitions" (.mutualDefnDecl [m `Adv.m1 .safe, m `Adv.m2 .safe])
  verdict "partial mutual definitions" (.mutualDefnDecl [m `Adv.m3 .partial, m `Adv.m4 .partial]) (keep := true)

/-! Inductive declarations the kernel must refuse, and an unsafe one it accepts. -/

def Adv.Raw.ind (n : Name) (type : Expr) (ctors : List (Name × Expr)) (nparams := 0)
    (lps : List Name := []) (isUnsafe := false) : Declaration :=
  .inductDecl lps nparams [{ name := n, type, ctors := ctors.map fun (c, t) => { name := c, type := t } }] isUnsafe

/--
info: non-positive occurrence: rejected (other)
---
info: non-positive occurrence, unsafe: accepted
---
info: field in a universe too big: rejected (other)
---
info: constructor of another type: rejected (other)
---
info: constructor changing a parameter: rejected (other)
---
info: more parameters than binders: rejected (other)
---
info: inductive type not a sort: rejected (typeExpected)
---
info: constructor named like its type: rejected (alreadyDeclared)
---
info: occurrence in an index of Eq: rejected (other)
---
info: occurrence in a domain of a field's domain: rejected (other)
---
info: positive function field: accepted
-/
#guard_msgs in
run_meta do
  let ty := Expr.sort 1
  let self (n : Name) := Expr.const n []
  verdict "non-positive occurrence"
    (ind `Adv.I1 ty [(`Adv.I1.mk, .forallE `f (.forallE `x (self `Adv.I1) nat .default) (self `Adv.I1) .default)])
  verdict "non-positive occurrence, unsafe"
    (ind `Adv.I2 ty [(`Adv.I2.mk, .forallE `f (.forallE `x (self `Adv.I2) nat .default) (self `Adv.I2) .default)]
      (isUnsafe := true)) (keep := true)
  verdict "field in a universe too big"
    (ind `Adv.I3 ty [(`Adv.I3.mk, .forallE `t (.sort 1) (self `Adv.I3) .default)])
  verdict "constructor of another type" (ind `Adv.I4 ty [(`Adv.I4.mk, nat)])
  -- `inductive I5 (α : Type) | mk : I5 Nat`
  verdict "constructor changing a parameter"
    (ind `Adv.I5 (.forallE `α (.sort 1) (.sort 1) .default)
      [(`Adv.I5.mk, .forallE `α (.sort 1) (mkApp (self `Adv.I5) nat) .default)] (nparams := 1))
  verdict "more parameters than binders"
    (ind `Adv.I6 (.forallE `α (.sort 1) (.sort 1) .default)
      [(`Adv.I6.mk, .forallE `α (.sort 1) (mkApp (self `Adv.I6) (.bvar 0)) .default)] (nparams := 2))
  verdict "inductive type not a sort" (ind `Adv.I7 nat [])
  verdict "constructor named like its type" (ind `Adv.I8 ty [(`Adv.I8, self `Adv.I8)])
  -- `inductive I9 | mk : @Eq Type I9 I9 → I9`: an occurrence in an index of a nested type
  verdict "occurrence in an index of Eq"
    (ind `Adv.I9 ty [(`Adv.I9.mk,
      .forallE `h (mkApp3 (.const ``Eq [2]) (.sort 1) (self `Adv.I9) (self `Adv.I9)) (self `Adv.I9) .default)])
  -- `inductive I10 | mk : ((I10 → Nat) → Nat) → I10`: positive twice over is still non-positive here
  verdict "occurrence in a domain of a field's domain"
    (ind `Adv.I10 ty [(`Adv.I10.mk,
      .forallE `f (.forallE `g (.forallE `x (self `Adv.I10) nat .default) nat .default) (self `Adv.I10) .default)])
  -- `inductive I11 | leaf | node : (Nat → I11) → I11`
  verdict "positive function field"
    (.inductDecl [] 0 [{ name := `Adv.I11, type := ty, ctors := [
      { name := `Adv.I11.leaf, type := self `Adv.I11 },
      { name := `Adv.I11.node, type := .forallE `f (.forallE `n nat (self `Adv.I11) .default) (self `Adv.I11) .default }] }] false)
    (keep := true)

/-! The accepted controls are real constants of this module. -/

#check @Adv.u5
#check @Adv.I11.rec
#print axioms Adv.p6
#print axioms Adv.u6
