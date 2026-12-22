import Lean
open Lean

/-! Where Lean's kernel raises `deep recursion`: past `maxRecDepth × 16` nested calls. A chain of
`let`s, of lambdas or of function types is one call; an application's function and argument are one
more each; a term met before is not checked again, whatever its binders are called and however its
variables are counted. Each line gives the kernel's answer just under the limit and just over it. -/

def nat := mkConst ``Nat
def zero := mkConst ``Nat.zero

def iter (n : Nat) (f : Nat → Expr → Expr) (e : Expr) : Expr := Id.run do
  let mut e := e
  for i in [0:n] do e := f i e
  return e

/-- `Nat.succ (Nat.succ … e)` -/
def succs (n : Nat) (e : Expr) : Expr := iter n (fun _ e => mkApp (mkConst ``Nat.succ) e) e
def arrows (n : Nat) (e : Expr) : Expr := iter n (fun i e => .forallE (.num `x i) nat e .default) e
def lams (n : Nat) (e : Expr) : Expr := iter n (fun i e => .lam (.num `x i) nat e .default) e
def lets (n : Nat) (e : Expr) : Expr := iter n (fun i e => .letE (.num `x i) nat zero e false) e

/-- The kernel's answer on `def X : type := value`. -/
def answer (maxRecDepth : Nat) (type value : Expr) : CoreM String := do
  let d : Declaration := .defnDecl {
    name := `X, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  match (← getEnv).addDeclCore 0 maxRecDepth.toUSize d none with
  | .ok _ => return "accept"
  | .error .deepRecursion => return "deep recursion"
  | .error _ => return "another error"

def sizes (label : String) (maxRecDepth : Nat) (ns : List Nat) (type value : Nat → Expr) :
    CoreM Unit := do
  let as ← ns.mapM fun n => return s!"{n}: {← answer maxRecDepth (type n) (value n)}"
  IO.println s!"{label} (maxRecDepth {maxRecDepth}): {", ".intercalate as}"

/-- `let y := 0; (fun x => let y := 0; (fun x => …) 0) 0`, `n` of each, around a term that names every
variable: each binder is of another kind than the one around it. -/
def alternating (n : Nat) : Expr := Id.run do
  let mut e := zero
  for i in [0:2 * n] do e := mkApp2 (mkConst ``Nat.add) e (.bvar i)
  return iter n (fun _ e => .letE `y nat zero (mkApp (.lam `x nat e .default) zero) false) e

run_meta do
  let natT := fun _ => nat
  let toNat := fun _ => Expr.forallE `x nat nat .default
  let add := mkApp2 (mkConst ``Nat.add)
  -- `(fun x => e) 0`
  let under (x : Name) (e : Expr) := mkApp (.lam x nat e .default) zero
  for (depth, limit) in [(512, 8192), (100, 1600)] do
    let far := [20000, 100000]
    sizes "a chain of `let`s" depth far natT fun n => lets n zero
    sizes "a chain of lambdas" depth far (arrows · nat) fun n => lams n zero
    sizes "a chain of function types" depth far (fun _ => mkSort 1) fun n => arrows n nat
    sizes "nested arguments" depth [limit - 192, limit - 1, limit, limit + 8] natT fun n =>
      succs n zero
    sizes "nested second arguments" depth [limit - 1, limit] natT fun n =>
      iter n (fun _ e => add zero e) zero
    sizes "nested functions" depth [limit / 2 - 2, limit / 2] natT fun n =>
      iter n (fun _ e => add e zero) zero
    sizes "one application's arguments" depth [limit - 2, limit - 1] natT fun n =>
      mkAppN (lams n zero) (Array.replicate n zero)
    sizes "a term met before" depth [limit - 2, limit - 1] natT fun n =>
      add (succs (limit - 192) zero) (succs n (succs (limit - 192) zero))
    sizes "a term not met before" depth [limit / 2 - 2, limit / 2] natT fun n =>
      add (succs (limit / 2) (mkNatLit 1)) (succs n (succs (limit / 2) zero))
    let body (i : Nat) := succs (limit - 192) (.bvar i)
    sizes "a function met before under another name" depth [limit - 2, limit - 1] natT fun n =>
      add (under `x (body 0)) (succs n (under `y (body 0)))
    -- `fun x => succ (… x) + succ (… ((fun y => succ (… x)) 0))`
    sizes "a term met before outside a binder" depth [limit - 5, limit - 4] toNat fun n =>
      .lam `x nat (add (body 0) (succs n (under `y (body 1)))) .default
    -- `fun x => succ (… x) + succ (… ((fun y => succ (… y)) 0))`: another variable, another term
    sizes "a term of another variable" depth [187, 188] toNat fun n =>
      .lam `x nat (add (body 0) (succs n (under `y (body 0)))) .default
  sizes "`let`s and lambdas by turns" 100 [228, 229, 6000] natT alternating

/-- The kernel's answer on the inductive types `types`, each a name, a type and constructors. -/
def answerInductive (maxRecDepth numParams : Nat) (types : List (Name × Expr × List (Name × Expr))) :
    CoreM String := do
  let d : Declaration := .inductDecl [] numParams (types.map fun (name, type, ctors) =>
    { name, type, ctors := ctors.map fun (name, type) => { name, type } }) false
  match (← getEnv).addDeclCore 0 maxRecDepth.toUSize d none with
  | .ok _ => return "accept"
  | .error .deepRecursion => return "deep recursion"
  | .error _ => return "another error"

-- An inductive type: its own type and its constructors', the recursor's, whose minor premises are of
-- the motive at a constructor's application to all its fields; and for a type nested in another, the
-- types and the rules once more, by one checker.
run_meta do
  let T := mkConst `T
  let one (type : Expr) (ctors : List Expr) := [(`T, type, ctors.zipIdx.map fun (c, i) => (.num `T.mk i, c))]
  let zeros (n : Nat) (e : Expr) := mkAppN e (Array.replicate n zero)
  let eqn (e : Expr) := mkApp3 (mkConst ``Eq [1]) nat e e
  for depth in [50, 100] do
    let limit := 16 * depth
    let sizes (label : String) (ns : List Nat) (types : Nat → Nat × List (Name × Expr × List (Name × Expr))) : CoreM Unit := do
      let as ← ns.mapM fun n => return s!"{n}: {← answerInductive depth (types n).1 (types n).2}"
      IO.println s!"{label} (maxRecDepth {depth}): {", ".intercalate as}"
    let around := [limit - 8, limit - 5, limit - 4, limit - 3, limit - 2, limit - 1, limit]
    sizes "fields" around fun n => (0, one (mkSort 1) [T, arrows n T])
    sizes "a field's type" around fun n => (0, one (mkSort 1) [arrows 1 T |>.replace fun e => if e == nat then some (eqn (succs n zero)) else none])
    sizes "indices" around fun n => (0, one (arrows n (mkSort 1)) [zeros n T])
    sizes "an index" around fun n => (0, one (arrows 1 (mkSort 1)) [mkApp T (succs n zero)])
    sizes "parameters" around fun n => (n, one (arrows n (mkSort 1)) [arrows n (mkAppN T ((Array.range n).reverse.map .bvar))])
    sizes "constructors" [limit, 2 * limit] fun n => (0, one (mkSort 1) (List.replicate n T))
    sizes "two types" around fun n => (0, one (mkSort 1) [T] ++ [(`U, mkSort 1, [(`U.mk, .forallE `t T (arrows n (mkConst `U)) .default)])])
    let list := mkApp (mkConst ``List [0]) T
    sizes "a type nested in another" around fun n => (0, one (mkSort 1) [.forallE `ts list (arrows n T) .default])
