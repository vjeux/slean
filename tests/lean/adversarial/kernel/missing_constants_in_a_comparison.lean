import Lean
/-!
Terms that name a constant which isn't there, compared by the kernel before anybody infers that part: one that's written out in a closure
beside one that another closure has from its environment. The comparison asks for the constant now, as it makes a value of the part. That
the constant is missing is told where a part is inferred, and nowhere else.

spec 014 FR87.
-/
open Lean Meta

axiom F : Type → Type
axiom G : Type → Type
axiom A : Type
def B : Type := A

def nobody : Expr := .const `nobody.has.this []
def other : Expr := .const `nor.this []
def f (e : Expr) : Expr := .app (.const ``F []) e
def g (e : Expr) : Expr := .app (.const ``G []) e
/-- `fun _ => F part`, written out. -/
def own (part : Expr) (x : Name := `x) : Expr := .lam x (.sort 1) (f part) .default
/-- `(fun z => fun _ => F z) part`, the part from the environment. -/
def given (part : Expr) : Expr := .app (.lam `z (.sort 1) (.lam `y (.sort 1) (f (.bvar 1)) .default) .default) part
/-- The same two binders further in. -/
def deep (e : Expr) : Expr := .lam `a (.sort 1) (.lam `b (.sort 1) e .default) .default

def shown {α} [ToString α] : Except Kernel.Exception α → MetaM String
  | .ok a => return toString a
  | .error e => return s!"error: {← (e.toMessageData {}).toString}"

def compare (what : String) (a b : Expr) : MetaM Unit := do
  let env ← getEnv
  IO.println s!"{what}: {← shown (Kernel.isDefEq env {} a b)}, turned {← shown (Kernel.isDefEq env {} b a)}"

run_meta
  let parts := [("missing", nobody), ("under G", g nobody), ("two missing", .app (g nobody) other), ("there", .const ``A []),
    ("unfolds", .const ``B []), ("a function", .lam `v (.sort 1) (g nobody) .default)]
  for (n, p) in parts do
    for (m, q) in parts do
      compare s!"{n} given, {m} written out" (given p) (own q)
    compare s!"{n}, both written out" (own p) (own p `y)
    compare s!"{n}, both given" (given p) (given p)
    compare s!"{n}, further in" (deep (given p)) (deep (own p))
  IO.println s!"whnf: {← shown (Kernel.whnf (← getEnv) {} (given (g nobody)))}"

/-- Adds a definition of the type `type` with the value `value`, and says what the kernel does. -/
def add (what : String) (type value : Expr) : MetaM Unit := do
  let d := Declaration.defnDecl { name := `d, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  let said ← match (← getEnv).toKernelEnv.addDecl {} d with
    | .ok _ => pure "taken"
    | .error e => (e.toMessageData {}).toString
  IO.println s!"{what}: {(said.splitOn "\n").head!}"

run_meta
  let ty := Expr.forallE `x (.sort 1) (.sort 1) .default
  -- (a proof that two such functions are one, so that the kernel compares them)
  let eq (a b : Expr) := mkApp3 (.const ``Eq [2]) ty a b
  let rfl (a : Expr) := mkApp2 (.const ``Eq.refl [2]) ty a
  for (n, p) in [("missing", nobody), ("under G", g nobody), ("there", .const ``A []), ("unfolds", .const ``B [])] do
    add s!"{n}: the type names it, both ways" (eq (given p) (own p)) (rfl (own p))
    add s!"{n}: the value alone names it" (eq (own (.const ``A [])) (own (.const ``A []))) (rfl (given p))
    add s!"{n}: a function's value" ty (given p)
    add s!"{n}: beside another" (eq (given p) (own (.const ``B []))) (rfl (given p))
