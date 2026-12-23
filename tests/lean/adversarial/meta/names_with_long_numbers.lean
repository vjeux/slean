import Lean
/-!
Adversarial test of `Meta` (spec 014 FR20, FR78): names with a number from 2^64 on, which only a metaprogram
makes, are as many names as there are numbers. slean's `Meta` cut each such number to 2^64 - 1, so they were
all one name to it: `isDefEq` said that any two of the constants below are equal.
-/
open Lean Meta

def two64 : Nat := 2 ^ 64

def numbers : List Nat := [0, 17, two64 - 1, two64, two64 + 1, two64 + 17, 5 * two64, two64 * two64]

def nat : Expr := .const ``Nat []
def value (n : Nat) : Name := .num `Value n
def atom (n : Nat) : Name := .num `Atom n
def c (n : Name) : Expr := .const n []

run_meta do
  for (n, i) in numbers.zipIdx do
    addDecl <| .defnDecl
      { name := value n, levelParams := [], type := nat, value := mkRawNatLit i, hints := .abbrev, safety := .safe }
    addDecl <| .axiomDecl { name := atom n, levelParams := [], type := nat, isUnsafe := false }

/-! Constants: their values, and which of them are equal. -/

run_meta do
  for n in numbers do
    logInfo m!"{value n}: {← whnf (c (value n))}, {atom n}: {← inferType (c (atom n))}"
    let same (k : Nat → Name) := numbers.filterM fun m => isDefEq (c (k n)) (c (k m))
    logInfo m!"equal to {n}: {← same value}, {← same atom}"

/-! Free variables, metavariables and universes. -/

run_meta do
  for n in numbers do
    withLocalDeclD (.num `x n) nat fun x => do
      let f ← mkLambdaFVars #[x] x
      logInfo m!"{repr (← whnf (mkApp f (c (atom n))))}, {f.bindingName!}, {(← whnfCore f).bindingName!}"
  let ms ← numbers.mapM fun n => mkFreshExprMVarWithId ⟨.num `m n⟩ nat
  for (m, n) in ms.zip numbers do
    unless ← isDefEq m (c (atom n)) do logInfo m!"{n}: not assigned"
  for m in ms do logInfo m!"{repr (← instantiateMVars m)}"
  let u (n : Nat) : Level := .param (.num `u n)
  for n in numbers do
    logInfo m!"levels equal to {n}: {← numbers.filterM fun m => isLevelDefEq (u n) (.max (u m) (u m))}"

/-! Matching, and the order `simp` puts the operands of `+` in. -/

run_meta do
  let add (a b : Expr) : Expr := mkApp6 (.const ``HAdd.hAdd [0, 0, 0]) nat nat nat
    (mkApp2 (.const ``instHAdd [0]) nat (.const ``instAddNat [])) a b
  let sum := (numbers.map fun n => c (atom n)).foldl add (mkNatLit 0)
  for n in numbers do
    let e ← kabstract sum (c (atom n))
    let left := (e.instantiate1 (mkNatLit 7)).foldConsts (0 : Nat) fun _ k => k + 1
    logInfo m!"{n}: {left} constants left"
  for n in numbers do
    logInfo m!"{n} after: {← numbers.filterM fun m => acLt (c (atom m)) (c (atom n))}"

/-! A proof of `False` from two names that are one: none is found. -/

run_meta do
  let t := Name.num `P two64
  let f := Name.num `P (two64 + 1)
  addDecl <| .defnDecl
    { name := t, levelParams := [], type := .sort 0, value := c ``True, hints := .abbrev, safety := .safe }
  addDecl <| .defnDecl
    { name := f, levelParams := [], type := .sort 0, value := c ``False, hints := .abbrev, safety := .safe }
  logInfo m!"True and False: {← isDefEq (c t) (c f)}"
  logInfo m!"trivial proves {f}: {← isDefEq (← inferType (c ``trivial)) (c f)}"
  logInfo m!"trivial proves {t}: {← isDefEq (← inferType (c ``trivial)) (c t)}"
  let bad : Declaration := .thmDecl { name := `bad, levelParams := [], type := c f, value := c ``trivial }
  match (← getEnv).addDeclCore 200000000 512 bad none with
  | .ok _ => logInfo "accepted"
  | .error e => logInfo (e.toMessageData {})
