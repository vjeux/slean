import Lean
open Lean
set_option linter.all false

/-! A closed `Bool` that's compared with `true`: slean's kernel can run it as a program once it has computed for long
(spec 014 FR111), and has to say what its release's kernel says all the same. Two rules of the kernel are otherwise from
one release to the next there:

- `Lean.reduceBool c` and `Lean.reduceNat c` are what `c`'s compiled code gives up to v4.34, whatever constant has that
  name (`reduce_native`, src/kernel/type_checker.cpp). Here they are definitions, which give something else.
- A recursor on a proof: up to v4.36 the proof is reduced to find a constructor, and v4.37 takes it as it stands
  (`inductive_reduce_rec`, src/kernel/inductive.h). The type here is in any universe, so its name doesn't say whether
  what's of it is a proof. -/

set_option bootstrap.inductiveCheckResultingUniverse false in
inductive At.{u} : Nat → Sort u
  | zero : At 0

def aProof : At.{0} 0 := At.zero
def aValue : At.{1} 0 := At.zero

def theBool := mkConst ``Bool
def theNat := mkConst ``Nat
def fn (t b : Expr) : Expr := .lam `x t b .default

/-- `true`, after so many steps. -/
def steps (n : Nat) : Expr :=
  mkApp4 (mkConst ``Nat.rec [1]) (fn theNat theBool) (mkConst ``Bool.true) (fn theNat (fn theBool (.bvar 0))) (mkRawNatLit n)

/-- Whether the kernel takes `b` for `true`, at once and after `n` steps. -/
def ask (env : Kernel.Environment) (what : String) (b : Expr) (n := 2000) : IO Unit := do
  let isTrue (b : Expr) := match env.addDecl {} (.thmDecl {
      name := `isTrue, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) theBool b (mkConst ``Bool.true)
      value := mkApp2 (mkConst ``Eq.refl [1]) theBool (mkConst ``Bool.true) }) with
    | .ok _ => "true"
    | .error _ => "not true"
  let later := mkApp4 (mkConst ``Bool.rec [1]) (fn theBool theBool) (mkConst ``Bool.false) b (steps n)
  IO.println s!"{what}: {isTrue b}, {isTrue later}"

run_meta do
  -- (an environment that has neither, with constants that have code: `false`, which is all that there is of the instance, and 512)
  let env := (← importModules #[{ module := `Init.Prelude }] {}).toKernelEnv
  let own (env : Kernel.Environment) (name : Name) (t result : Expr) (value : Expr) := env.addDecl {} (.defnDecl {
    name, levelParams := [], type := .forallE `x t result .default, value := fn t value, hints := .abbrev, safety := .safe })
  let inhabited := .app (mkConst ``Inhabited [1]) theBool
  let .ok env := own env `Lean.reduceBool inhabited theBool (mkConst ``Bool.true) | throwError "Lean.reduceBool"
  let .ok env := own env `Lean.reduceNat theNat theNat (mkRawNatLit 5) | throwError "Lean.reduceNat"
  let b := .app (mkConst `Lean.reduceBool) (mkConst ``instInhabitedBool)
  let n := .app (mkConst `Lean.reduceNat) (mkConst ``Lean.defaultMaxRecDepth)
  ask env "a definition called Lean.reduceBool, by its value" b
  ask env "a definition called Lean.reduceBool, by the code" (mkApp4 (mkConst ``Bool.rec [1]) (fn theBool theBool) (mkConst ``Bool.true) (mkConst ``Bool.false) b)
  ask env "a definition called Lean.reduceNat, by its value" (mkApp2 (mkConst ``Nat.beq) n (mkRawNatLit 5))
  ask env "a definition called Lean.reduceNat, by the code" (mkApp2 (mkConst ``Nat.beq) n (mkRawNatLit Lean.defaultMaxRecDepth))
  let env := (← getEnv).toKernelEnv
  let on (u : Level) (x : Expr) := mkApp4 (mkConst ``At.rec [1, u])
    (fn theNat (fn (.app (mkConst ``At [u]) (.bvar 0)) theBool)) (mkConst ``Bool.true) (mkRawNatLit 0) x
  ask env "a recursor on a value" (on 1 (mkConst ``aValue))
  ask env "a recursor on a proof" (on 0 (mkConst ``aProof))
  ask env "a recursor on a proof that is a constructor" (on 0 (mkConst ``At.zero [0]))
