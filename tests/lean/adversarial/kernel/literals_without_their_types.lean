import Lean
/-!
Adversarial kernel test (spec 014 FR20, FR31): number and string literals in an environment that has no `Nat` and no
`String`. No term names the type that such a literal has, so a kernel that takes its constants from the environment as it
meets their names comes to this one another way. Stock Lean's `unknown constant` is asked for, word for word.
-/
open Lean

/-- What the kernel says of `d` over `env`. -/
def says (env : Kernel.Environment) (what : String) (d : Declaration) : CoreM Unit := do
  match env.addDeclCore 0 0 d none with
  | .ok _ => logInfo m!"{what}: accepted"
  | .error e => logInfo m!"{what}: {← (e.toMessageData {}).toString}"

def type : Expr := .sort (.succ .zero)
def pi (t b : Expr) : Expr := .forallE `x t b .default
/-- `(fun x : Type => x) e` -/
def applied (e : Expr) : Expr := .app (.lam `x type (.bvar 0) .default) e

def definition (t v : Expr) : Declaration :=
  .defnDecl { name := `d, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
/-- `inductive A : Type | mk : t` -/
def block (t : Expr) : Declaration :=
  .inductDecl [] 0 [{ name := `A, type := type, ctors := [{ name := `A.mk, type := t }] }] false

run_meta do
  let env := (← mkEmptyEnvironment).toKernelEnv
  for (lit, n) in [(Expr.lit (.natVal 5), `Nat), (.lit (.natVal (2 ^ 70)), `Nat), (.lit (.strVal "s"), `String)] do
    says env "a value" (definition type lit)
    says env "an argument" (definition type (applied lit))
    says env "a value of its own type" (definition (.const n []) lit)
    says env "a theorem's proof" (.thmDecl
      { name := `t, levelParams := [], type := pi (.sort .zero) (.bvar 0), value := lit })
    says env "a partial definition's value" (.mutualDefnDecl
      [{ name := `f, levelParams := [], type, value := lit, hints := .opaque, safety := .partial }])
    says env "in a constructor's type" (block (pi (applied lit) (.const `A [])))
    says env "of a `let` in one" (block (.letE `x (.const n []) lit (.const `A []) false))
