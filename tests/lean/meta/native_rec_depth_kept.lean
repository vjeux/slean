import Lean
/-! An answer takes no frames of Meta's recursion only where Meta's cache still has it (spec 027
FR48): one found under a high `maxRecDepth` is worked out again, and stops at a lower one, once the
caches were emptied, as a change of the environment does. -/

open Lean Meta

def isEven : Nat → Bool | 0 => true | n + 1 => !isEven n
def even : Expr := mkApp (mkConst ``isEven) (mkNatLit 602)

-- `c700` unfolds to `Nat` in 701 steps, none of which reads an option.
run_meta
  let name (i : Nat) := Name.mkSimple s!"c{i}"
  for i in [0:701] do
    let value := if i = 0 then mkConst ``Nat else mkConst (name (i - 1))
    addDecl <| .defnDecl { name := name i, levelParams := [], type := mkSort 1, value, hints := .regular i.toUInt32, safety := .safe }
def chain : Expr := mkConst `c700

/-- Whether `x` answers under `maxRecDepth := n`. -/
def under (n : Nat) (x : MetaM α) : MetaM String :=
  tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxRecDepth := n }) (do discard x; return "ok"))
    fun ex => return if ex.isMaxRecDepth then "stopped" else "other error"

/-- `x` under a high limit, then at the default one, then there with Meta's caches emptied. -/
def ask (what : String) (x : MetaM α) : MetaM Unit := do
  let high ← under 100000 x
  let kept ← under 512 x
  modify fun s => { s with cache := {} }
  let emptied ← under 512 x
  let again ← under 100000 x
  modifyEnv id
  logInfo m!"{what}: {high}, {kept}, emptied {emptied}, {again}, environment set {← under 512 x}"

run_meta
  let nat := mkConst ``Nat
  let lam := Expr.lam `x chain (.bvar 0) .default
  let mut nested := mkNatLit 1
  let mut pis := nat
  let mut long := nat
  for _ in [0:600] do
    nested := .app (.lam `x nat (.bvar 0) .default) nested
    pis := .forallE `x pis nat .default
    long := .forallE `x nat long .default
  ask "whnf, smart unfolding" (whnf even)
  ask "whnf" (whnf chain)
  ask "whnfR" (whnfR chain)
  ask "whnf at a matcher" (withCanUnfoldAtMatcherPred <| withDefault <| whnf chain)
  ask "isDefEq" (isDefEq chain nat)
  ask "isDefEq, smart unfolding" (isDefEq even (mkConst ``true))
  ask "inferType of a function" (inferType lam)
  ask "inferType, nested applications" (inferType nested)
  ask "inferType, a domain in a domain" (inferType pis)
  ask "inferType, many domains" (inferType long)
  ask "check" (check (mkApp lam (mkNatLit 3)))
  ask "getFunInfo" (do getFunInfo (← mkFreshExprMVar (Expr.forallE `x chain nat .default)))
  ask "getLevel" (do getLevel (Expr.forallE `x chain nat .default))
  ask "isProp" (isProp chain)
  ask "isType" (isType (mkNatLit 3))

/-! The next command starts with empty caches. -/

run_meta logInfo m!"{← under 100000 (whnf chain)}"
run_meta logInfo m!"{← under 512 (whnf chain)}"
set_option maxRecDepth 20000 in
example : (List.replicate 300 1).length = 300 := by rfl
example : (List.replicate 300 1).length = 300 := by rfl
set_option maxRecDepth 20000 in
example : isEven 600 = true := rfl
example : isEven 600 = true := rfl
set_option maxRecDepth 20000 in
#check fun x : c700 => (x : Nat)
#check_failure fun x : c700 => (x : Nat)
