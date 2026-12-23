import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 023 FR1): `inferType`, `check`, `getLevel` and their kin.
Each term, built by hand where the elaborator would not (ill-typed applications, unused `let`s,
wrong universe counts, loose bound variables, metavariables without assignments, projections of
non-structures), goes through every question with the type cache on and off, twice, inside binders
and under metadata, and each answer or refusal prints: `inferType` trusts its input and answers
for many ill-typed terms, `check` refuses them, and which of the two says what is Lean's.
-/
open Lean Meta Elab Command Term

def ask (k : MetaM MessageData) : MetaM String := do
  try
    let m ← addMessageContextFull (← k)
    m.toString
  catch e =>
    let s ← (← addMessageContextFull e.toMessageData).toString
    return "refused: " ++ (s.splitOn "\n").headD ""

def report (name : String) (e : Expr) : MetaM MessageData := do
  let mut lines := #[m!"{name}"]
  let questions : List (String × (Expr → MetaM MessageData)) := [
    ("inferType", fun e => return m!"{← inferType e}"),
    ("inferType uncached", fun e => return m!"{← withReader (fun c => { c with cacheInferType := false }) (inferType e)}"),
    ("check", fun e => do Meta.check e; return "ok"), ("isTypeCorrect", fun e => return m!"{← isTypeCorrect e}"),
    ("level", fun e => return m!"{← getLevel e}"), ("sort", fun e => return m!"{← isType e} {← isProp e} {← isProof e} {← isTypeFormer e}")]
  for (q, k) in questions do
    let once ← ask (k e)
    let again ← ask (k e)
    lines := lines.push (if once == again then m!"  {q}: {once}" else m!"  {q}: {once}, then {again}")
  return .joinSep lines.toList "\n"

universe u v
def poly.{w} (α : Type w) (a : α) : α × Type w := (a, α)
structure Dep where
  n : Nat
  v : Fin (n + 1)
  h : n = n
inductive Tree (α : Type u) where | leaf | node (l : Tree α) (a : α) (r : Tree α)

def nat : Expr := .const ``Nat []
def lit (n : Nat) : Expr := .lit (.natVal n)
def succ : Expr := .const ``Nat.succ []

run_meta do
  let mut out := #[]
  let say (n : String) (e : Expr) (out : Array MessageData) : MetaM (Array MessageData) := return out.push (← report n e)
  -- Well typed.
  out ← say "literal" (lit 5) out
  out ← say "string literal" (.lit (.strVal "é")) out
  out ← say "sort" (.sort (.imax (.succ .zero) .zero)) out
  out ← say "sort of a parameter" (.sort (.max (.param `u) (.succ .zero))) out
  out ← say "constant with levels" (.const ``List [.succ .zero]) out
  out ← say "lambda" (.lam `x nat (.app succ (.bvar 0)) .default) out
  out ← say "lambda, two binders" (.lam `x nat (.lam `y (.app (.const ``Fin []) (.bvar 0)) (.bvar 0) .default) .implicit) out
  out ← say "forall into Prop" (.forallE `x nat (mkApp3 (.const ``Eq [.succ .zero]) nat (.bvar 0) (.bvar 0)) .default) out
  out ← say "arrow of types" (.forallE `x (.sort (.succ .zero)) (.sort .zero) .default) out
  out ← say "let" (.letE `x nat (lit 3) (.app succ (.bvar 0)) false) out
  out ← say "have" (.letE `x nat (lit 3) (.app succ (.bvar 0)) true) out
  out ← say "let whose type needs its value" (.letE `x nat (lit 3) (.lam `h (mkApp3 (.const ``Eq [.succ .zero]) nat (.bvar 0) (lit 3)) (.bvar 0) .default) false) out
  out ← say "applied lambda" (.app (.lam `x nat (.bvar 0) .default) (lit 1)) out
  let dep := mkApp3 (.const ``Dep.mk []) (lit 2) (.app (.const ``Fin.last []) (lit 2)) (mkApp2 (.const ``rfl [.succ .zero]) nat (lit 2))
  out ← say "projection 0" (.proj ``Dep 0 dep) out
  out ← say "projection whose type depends on another" (.proj ``Dep 1 dep) out
  out ← say "projection of a proof" (.proj ``Dep 2 dep) out
  out ← say "recursor" (.const ``Tree.rec [.param `v, .param `u]) out
  out ← say "metadata" (.mdata {} (.app succ (.mdata {} (lit 1)))) out
  out ← say "partial application" (mkApp (.const ``poly [.zero]) nat) out
  -- Ill typed.
  out ← say "argument of a wrong type" (.app succ (.lit (.strVal "a"))) out
  out ← say "applied literal" (.app (lit 1) (lit 2)) out
  out ← say "too many arguments" (mkApp2 succ (lit 1) (lit 2)) out
  out ← say "wrong universe count" (.const ``List []) out
  out ← say "too many universes" (.const ``Nat [.zero]) out
  out ← say "unknown constant" (.const `no.such.constant []) out
  out ← say "binder type that is no type" (.lam `x (lit 1) (.bvar 0) .default) out
  out ← say "forall over no type" (.forallE `x (lit 1) nat .default) out
  out ← say "forall into no type" (.forallE `x nat (.bvar 0) .default) out
  out ← say "let of another type" (.letE `x nat (.lit (.strVal "a")) (.bvar 0) false) out
  out ← say "let whose type is no type" (.letE `x (lit 1) (lit 2) (lit 3) false) out
  out ← say "wrong value hidden by an unused let" (.letE `x nat (.lit (.strVal "a")) (lit 3) true) out
  out ← say "projection of no structure" (.proj ``Dep 0 (lit 1)) out
  out ← say "projection past the end" (.proj ``Dep 7 dep) out
  out ← say "projection of another structure's name" (.proj ``Prod 0 dep) out
  out ← say "projection of a type with two constructors" (.proj ``Nat 0 (lit 1)) out
  out ← say "loose bound variable" (.bvar 0) out
  out ← say "loose bound variable in an application" (.app succ (.bvar 3)) out
  out ← say "unknown free variable" (.fvar ⟨`nobody⟩) out
  out ← say "beta redex of a wrong type" (.app (.lam `x nat (.bvar 0) .default) (.sort .zero)) out
  -- Metavariables.
  let m ← mkFreshExprMVar nat
  out ← say "metavariable" m out
  out ← say "applied metavariable" (.app succ m) out
  let f ← mkFreshExprMVar none
  out ← say "metavariable without a type, applied" (.app f (lit 1)) out
  let assigned ← mkFreshExprMVar nat
  assigned.mvarId!.assign (.lit (.strVal "a"))
  out ← say "metavariable assigned to a wrong value" (.app succ assigned) out
  let l ← mkFreshLevelMVar
  out ← say "universe metavariable" (.sort l) out
  -- Inside binders, where a cache may answer for another variable of the same name.
  withLocalDeclD `x nat fun x => withLocalDeclD `x (.const ``String []) fun y => do
    let mut o := #[]
    o ← say "x : Nat" x o
    o ← say "x : String" y o
    o ← say "succ x" (.app succ x) o
    o ← say "succ (x : String)" (.app succ y) o
    logInfo (.joinSep o.toList "\n")
  withLetDecl `z nat (lit 5) fun z => do
    let mut o := #[]
    o ← say "let variable" z o
    o ← say "Fin of a let variable" (.app (.const ``Fin []) z) o
    logInfo (.joinSep o.toList "\n")
  logInfo (.joinSep out.toList "\n")
