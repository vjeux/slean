import Lean
open Lean
set_option linter.all false

/-! What the kernel has found right in one environment counts in no other one where a constant's compiled code is another (spec 014 FR116). Up to v4.34 `Lean.reduceBool c` is what the code of `c` gives
(`reduce_native`, src/kernel/type_checker.cpp), and that's no part of what `c` says: `implemented_by` changes it alone. From v4.35 on the kernel has no such rule.

`c` is `true` by its declaration in both environments here; its code gives `true` in the one and `false` in the other. The axiom `h` is of the type `Is (Lean.reduceBool c)`: that's `2 = 2` by the one code and
`2 = 3` by the other. `goes` is a cast along `h` as along an equation `2 = 2`, and it's put in unchecked, as an import has it. So it's `true` where the code gives `true`; where it gives `false` the kernel has a
proof of another equation than `rfl` is of, and stops there. `long` is `goes` behind some thousand steps. -/

def eqn (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
def theBool := mkConst ``Bool
def nat (n : Nat) := mkRawNatLit n
/-- `2 = 2` or `2 = 3`. -/
def Is (b : Bool) : Prop := Bool.rec (2 = 3) (2 = 2) b
def after (n : Nat) (goes : Bool) : Bool := n.rec goes fun _ b => b && true
@[noinline] def no : Bool := false

/-- `d : Bool := true` and `c : Bool := d`, with their code. That of `d` is `no`'s if it's asked for, and so is what `c`'s gives. -/
def withCode (isNo : Bool) : CoreM Environment := do
  let before ← getEnv
  for (name, value) in [(`d, mkConst ``Bool.true), (`c, mkConst `d)] do
    let it : Declaration := .defnDecl { name, levelParams := [], type := theBool, value, hints := .abbrev, safety := .safe }
    addDecl it
    if isNo && name == `d then setEnv (← ofExcept (Compiler.implementedByAttr.setParam (← getEnv) name ``no))
    compileDecl it
  let env ← getEnv
  setEnv before
  return env

def more (env : Environment) : Except Kernel.Exception Environment := do
  -- (later releases don't declare it either)
  let env := match env.addDeclCore 0 0 (.axiomDecl { name := `Lean.reduceBool, levelParams := [], type := .forallE `b theBool theBool .default, isUnsafe := false }) none with
    | .ok env => env
    | .error _ => env
  let env ← env.addDeclCore 0 0 (.axiomDecl { name := `h, levelParams := [], type := .app (mkConst ``Is) (.app (mkConst `Lean.reduceBool) (mkConst `c)), isUnsafe := false }) none
  let motive := .lam `x (mkConst ``Nat) (.lam `h (eqn (nat 2) (.bvar 0)) theBool .default) .default
  let goes := mkAppN (mkConst ``Eq.rec [1, 1]) #[mkConst ``Nat, nat 2, motive, mkConst ``Bool.true, .app (mkConst ``Nat.succ) (nat 1), mkConst `h]
  let env ← env.addDeclCore 0 0 (.defnDecl { name := `goes, levelParams := [], type := theBool, value := goes, hints := .abbrev, safety := .safe }) none (doCheck := false)
  env.addDeclCore 0 0 (.defnDecl { name := `long, levelParams := [], type := theBool, value := mkApp2 (mkConst ``after) (nat 3000) (mkConst `goes), hints := .abbrev, safety := .safe }) none

def asked (env : Environment) : String :=
  let type := mkApp3 (mkConst ``Eq [1]) theBool (mkConst `long) (mkConst ``Bool.true)
  let value := mkApp2 (mkConst ``Eq.refl [1]) theBool (mkConst ``Bool.true)
  match env.addDeclCore 0 0 (.thmDecl { name := `it_is_true, levelParams := [], type, value }) none with
  | .ok _ => "true"
  | .error (.declTypeMismatch ..) => "not true"
  | .error (.appTypeMismatch ..) => "an application of another type"
  | .error (.other m) => m
  | .error _ => "another error"

run_meta do
  let of (isNo : Bool) := do ofExceptKernelException (more (← withCode isNo))
  let (yes, no) := (← of false, ← of true)
  for (code, env) in [("false", no), ("true", yes), ("false", no), ("true", yes), ("false", no)] do
    IO.println s!"where the code gives {code}: {asked env}"
