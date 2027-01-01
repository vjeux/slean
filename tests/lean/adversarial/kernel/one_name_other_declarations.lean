import Lean
open Lean

/-! spec 014 FR116: what the kernel has found right in one environment counts in no other one that has something else by the same names. All environments here are one process's, and have `two : 2 = b`,
`goes : Bool := two ▸ true`, `long : Bool`, which computes for a while and ends with `goes`, and the theorem `long = true`, by `rfl`. Whether `goes` computes goes by `b` alone: with `b` for `2` it's `true`,
and with another number the kernel has a proof of another equation than `rfl` is of. Nobody has checked `two`'s type or `goes` where `b` isn't `2`: they were put in unchecked, as an import has them.

The question is asked over a right environment and over wrong ones, in every order, and once more after all others. -/

def nat (n : Nat) : Expr := .app (.const ``Nat.succ []) (mkRawNatLit n)
def eqn (a b : Expr) : Expr := mkApp3 (.const ``Eq [1]) (.const ``Nat []) a b
def aBool : Expr := .const ``Bool []

/-- `true` after so many steps, if `goes` is `true`. -/
def after (n : Nat) (goes : Bool) : Bool := n.rec goes fun _ b => b && true

/-- The environment where `two` is `2 = b`. `goes` is checked where it's right. -/
def with' (env : Environment) (b : Nat) : Except Kernel.Exception Environment := do
  let env ← env.addDeclCore 0 0 (.axiomDecl { name := `two, levelParams := [], type := eqn (nat 1) (mkRawNatLit b), isUnsafe := false }) none
  -- (a cast along `two`, to `2`)
  let motive := .lam `x (.const ``Nat []) (.lam `h (eqn (nat 1) (.bvar 0)) aBool .default) .default
  let value := mkAppN (.const ``Eq.rec [1, 1]) #[.const ``Nat [], nat 1, motive, .const ``Bool.true [], mkRawNatLit 2, .const `two []]
  let env ← env.addDeclCore 0 0 (.defnDecl { name := `goes, levelParams := [], type := aBool, value, hints := .abbrev, safety := .safe }) none (doCheck := b == 2)
  env.addDeclCore 0 0 (.defnDecl { name := `long, levelParams := [], type := aBool, value := mkApp2 (.const ``after []) (mkRawNatLit 3000) (.const `goes []), hints := .abbrev, safety := .safe }) none

def asked (env : Environment) : String :=
  let type := mkApp3 (.const ``Eq [1]) aBool (.const `long []) (.const ``Bool.true [])
  let value := mkApp2 (.const ``Eq.refl [1]) aBool (.const ``Bool.true [])
  match env.addDeclCore 0 0 (.thmDecl { name := `it_is_true, levelParams := [], type, value }) none with
  | .ok _ => "yes"
  | .error (.declTypeMismatch ..) => "no"
  | .error _ => "another error"

run_meta do
  let env ← getEnv
  let of (b : Nat) := ofExceptKernelException (with' env b)
  for order in [[3, 2, 4, 2], [2, 3, 2], [4, 3, 4]] do
    let says ← order.mapM fun b => return s!"2 = {b}: {asked (← of b)}"
    IO.println (", ".intercalate says)
  -- the same environments beside one another
  let both ← [2, 3, 2, 4, 2, 5, 2, 6].mapM of
  IO.println (" ".intercalate ((both.map fun env => Task.spawn fun _ => asked env).map Task.get))
