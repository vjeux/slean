import Lean
open Lean Meta
/-!
spec 027 FR15: Meta reduces a kernel projection by the constructor that its structure reduces to (`projectCore?`), whatever
structure the projection names; a natural number's literal is `Nat.succ` of the one before it, a string's the application of
`String.ofList` that `whnf` makes of it, both where the environment has them. Asked by `whnfCore`, `whnf`, `reduceProj?`,
`simp`, `dsimp` and `isDefEq`, for projections that no program of Lean's makes; the kernel leaves one that names another
structure as it is.
-/
structure S where
  a : Nat
  b : Nat
structure T where
  a : Nat
  b : Nat
inductive Two where
  | one (x : Nat)
  | two (x y : Nat)
structure P (α : Type) where
  x : α
  y : α

def said (k : MetaM Expr) : MetaM String := do
  try return toString (← ppExpr (← k)) catch x => return s!"throws {← x.toMessageData.toString}"

def ask (e : Expr) : MetaM Unit := do
  let whnf' ← said (whnf e)
  let core ← said (whnfCore e)
  let one ← said (return (← reduceProj? e).getD (mkConst `none))
  let simp' ← said (return (← Simp.main e (← Simp.mkContext)).1.expr)
  let dsimp' ← said (return (← Simp.dsimpMain e (← Simp.mkContext)).1)
  let kernel := match Kernel.whnf (← getEnv) {} e with | .ok r => if r == e then "as it is" else toString r | .error _ => "error"
  logInfo s!"whnf {whnf'}; whnfCore {core}; reduceProj? {one}; simp {simp'}; dsimp {dsimp'}; kernel {kernel}"

def lit (n : Nat) : Expr := mkRawNatLit n
def t : Expr := mkApp2 (mkConst ``T.mk) (lit 1) (lit 2)

run_meta ask (.proj ``T 0 t)
run_meta ask (.proj ``S 0 t)
run_meta ask (.proj ``S 1 t)
run_meta ask (.proj `noSuch 1 t)
run_meta ask (.proj ``S 2 t)
run_meta ask (.proj ``S 1 (mkApp3 (mkConst ``P.mk) (mkConst ``Nat) (lit 3) (lit 4)))
run_meta ask (.proj ``Two 1 (mkApp2 (mkConst ``Two.two) (lit 5) (lit 6)))
run_meta ask (.proj ``S 0 (mkApp (mkConst ``Two.one) (lit 7)))
run_meta ask (.proj ``S 1 (mkApp (.lam `x (mkConst ``Nat) (mkApp2 (mkConst ``T.mk) (.bvar 0) (.bvar 0)) .default) (lit 8)))
-- Literals: a number has one field, but for zero; a string the list of its characters.
run_meta ask (.proj ``S 0 (lit 9))
run_meta ask (.proj ``S 1 (lit 9))
run_meta ask (.proj ``Nat 0 (lit 0))
run_meta ask (.proj ``Nat 0 (lit (2 ^ 64)))
run_meta ask (.proj ``S 0 (mkStrLit "ab"))
-- Two sides, one of them such a projection: `isDefEq` compares what the two reduce to.
run_meta do
  let same (a b : Expr) : MetaM String := do
    try return toString (← withoutModifyingState (isDefEq a b)) catch _ => return "throws"
  logInfo s!"{← same (.proj ``S 0 t) (.proj ``S 0 t)} {← same (.proj ``S 0 t) (.proj ``T 0 t)} {← same (.proj ``S 0 (lit 9)) (lit 8)} {← same (.proj ``S 0 t) (lit 1)} {← same (.proj ``S 1 t) (lit 1)}"
  withLocalDeclD `x (mkConst ``T) fun x => do
    logInfo s!"{← same (.proj ``S 0 x) (.proj ``T 0 x)} {← same (.proj ``T 0 x) (.proj ``T 0 x)}"
-- Behind definitions, a projection of the same structure: `isDefEqProjDelta` unfolds both and takes their fields.
def eight : T := T.mk 8 2
def nine : Nat := 9
def ten : Nat := 10
run_meta do
  let same (a b : Expr) : MetaM String := do
    try return toString (← withoutModifyingState (isDefEq a b)) catch _ => return "throws"
  let at0 (e : Expr) : Expr := .proj ``T 0 e
  logInfo s!"{← same (at0 (mkConst ``eight)) (at0 (mkConst ``nine))} {← same (at0 (mkConst ``eight)) (at0 (mkConst ``ten))} {← same (at0 (mkConst ``ten)) (at0 (mkConst ``nine))} {← same (at0 (lit 9)) (at0 (mkConst ``nine))}"
-- Where the environment has neither `Nat` nor `String`.
run_meta do
  let raw (k : MetaM Expr) : MetaM String := do
    try return toString (← k) catch x => return s!"throws {← x.toMessageData.toString}"
  let empty ← mkEmptyEnvironment
  for e in [Expr.proj `S 0 (lit 9), .proj `S 0 (lit 0), .proj `S 0 (mkStrLit "ab"), .proj `S 0 (mkStrLit "")] do
    let a ← withEnv empty (raw (whnf e))
    let b ← withEnv empty (raw (whnfCore e))
    let c ← withEnv empty (raw (return (← reduceProj? e).getD (mkConst `none)))
    logInfo s!"{a}; {b}; {c}"
