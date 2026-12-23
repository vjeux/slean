import Lean
/-!
Adversarial kernel test (spec 014 FR20): the anonymous name is a constant's name like any other. slean's
kernel took it for a variable that no term reads. So on `addDecl` the constant of that name was spelled
`"\x00"`, in an export it was declared but never found, and no inductive type could have it.

Each group starts from the file's own environment, since the name is taken once.
-/
open Lean

def anon : Expr := .const .anonymous []
def true_ : Expr := .const ``True []
def false_ : Expr := .const ``False []
def intro_ : Expr := .const ``True.intro []

def defn (n : Name) (type value : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }

def thm (n : Name) (type value : Expr) : Declaration :=
  .thmDecl { name := n, levelParams := [], type, value }

/-- What the kernel says of `ds`, one after another. -/
def ask (env : Environment) (ds : List (String × Declaration)) : MetaM Unit := do
  let mut env := env
  for (what, d) in ds do
    match env.addDeclCore 200000000 512 d none with
    | .ok e => env := e; logInfo m!"{what}: accepted"
    | .error e => logInfo m!"{what}: {e.toMessageData {}}"

run_meta do
  ask (← getEnv) [
    ("a use before the declaration", thm `early anon intro_),
    ("the constant", defn .anonymous (.sort 0) true_),
    ("a proof of it", thm `t anon intro_),
    ("no proof of False", thm `bad false_ intro_),
    ("the same name again", defn .anonymous (.sort 0) false_),
    ("under a variable nothing reads",
      thm `u (.forallE `x (.const ``Nat []) anon .default) (.lam `x (.const ``Nat []) intro_ .default)),
    ("a variable nothing reads is not it",
      thm `v (mkApp3 (.const ``Eq [2]) (.sort 1) (.sort 0) anon) (mkApp2 (.const ``Eq.refl [2]) (.sort 1) anon)),
    ("two functions that read nothing",
      thm `w (mkApp3 (.const ``Eq [1]) (.forallE `x anon (.sort 0) .default)
          (.lam `x anon anon .default) (.lam `y true_ true_ .default))
        (mkApp2 (.const ``Eq.refl [1]) (.forallE `x anon (.sort 0) .default) (.lam `x anon anon .default)))]

/-! A constant that is false, beside the names an encoding might give the anonymous one. -/

run_meta do
  let nul : Name := .str .anonymous "\x00"
  let two : Name := .str .anonymous "\x00\x00"
  let text : Name := .str .anonymous "[anonymous]"
  let empty : Name := .str .anonymous ""
  let c (n : Name) : Expr := .const n []
  ask (← getEnv) [
    ("anonymous is False", defn .anonymous (.sort 0) false_),
    ("one NUL is True", defn nul (.sort 0) true_),
    ("two NULs are True", defn two (.sort 0) true_),
    ("its text is True", defn text (.sort 0) true_),
    ("the empty string is True", defn empty (.sort 0) true_),
    ("one NUL", thm `n (c nul) intro_),
    ("two NULs", thm `nn (c two) intro_),
    ("its text", thm `tx (c text) intro_),
    ("the empty string", thm `e (c empty) intro_),
    ("anonymous itself", thm `a anon intro_)]

/-! An inductive type and a constructor of that name. -/

run_meta do
  let type : Expr := .sort 1
  ask (← getEnv) [
    ("an inductive type", .inductDecl [] 0
      [{ name := .anonymous, type, ctors := [{ name := `mk, type := anon }] }] false),
    ("its recursor", thm `r
      (.forallE `C (.forallE `x anon (.sort 0) .default)
        (.forallE `m (.app (.bvar 0) (.const `mk []))
          (.forallE `x anon (.app (.bvar 2) (.bvar 0)) .default) .default) .default)
      (.lam `C (.forallE `x anon (.sort 0) .default)
        (.lam `m (.app (.bvar 0) (.const `mk []))
          (.lam `x anon (mkApp3 (.const `rec [0]) (.bvar 2) (.bvar 1) (.bvar 0)) .default) .default)
        .default)),
    ("a constructor", .inductDecl [] 0
      [{ name := `T, type, ctors := [{ name := .str .anonymous "\x00", type := .const `T [] }] }] false)]
  ask (← getEnv) [
    ("a constructor of the anonymous name", .inductDecl [] 0
      [{ name := `T, type, ctors := [{ name := .anonymous, type := .const `T [] }] }] false),
    ("it is a T", defn `d (.const `T []) anon)]

/-! What the kernel answers about it. -/

run_meta do
  let env ← getEnv
  let some env := (env.addDeclCore 200000000 512 (defn .anonymous (.sort 0) true_) none).toOption
    | throwError "refused"
  let show_ (what : String) (r : Except Kernel.Exception Expr) : MetaM Unit :=
    match r with
    | .ok e => logInfo m!"{what}: {repr e}"
    | .error e => logInfo m!"{what}: {e.toMessageData {}}"
  show_ "whnf" (Kernel.whnf env {} anon)
  show_ "check" (Kernel.check env {} anon)
  show_ "check of a function" (Kernel.check env {} (.lam `x anon (.lam `y anon (.bvar 0) .default) .default))
  for (a, b) in [(anon, true_), (anon, false_), (anon, anon)] do
    match Kernel.isDefEq env {} a b with
    | .ok r => logInfo m!"isDefEq: {r}"
    | .error e => logInfo m!"isDefEq: {e.toMessageData {}}"
