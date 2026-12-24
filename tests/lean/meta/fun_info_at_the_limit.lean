import Lean
/-!
spec 027 FR49: what `realizeValue` works out, once for a constant, it works out in a context of its own: from depth 0
and up to 1000, wherever it's asked for first and whatever `maxRecDepth` says. What a function's arguments are
(`getFunInfo`) is made so, and slean's engine made it at the depth of its question: near the limit a command failed that
Lean accepts, or didn't where another one had asked before.
-/
open Lean Meta

@[reducible] def deep : Nat → Bool
  | 0 => true
  | n + 1 => !(deep n)

/-- To see that it's no class takes a level or more for each of `n`. -/
abbrev Arg (n : Nat) : Type := match deep n with | true => Nat | false => Nat

opaque f1 (_ : Arg 40) : Nat
opaque f2 (_ : Arg 41) : Nat
opaque f3 (_ : Arg 60) : Nat
opaque f4 (_ : Arg 61) : Nat
opaque f5 (_ : Arg 62) : Nat
opaque g1 (_ : Arg 70) : Nat
opaque g2 (_ : Arg 70) : Nat
opaque g3 (_ : Arg 70) : Nat

/-- `k` at the depth `depth`, `maxRecDepth` being `limit`. -/
def at' (depth limit : Nat) (k : MetaM α) : MetaM α :=
  withTheReader Core.Context (fun c => { c with currRecDepth := depth, maxRecDepth := limit }) k

def said (k : MetaM String) : MetaM String :=
  tryCatchRuntimeEx k fun e => return ((← e.toMessageData.toString).takeWhile (· != '\n')).toString

/-- Whether `c x =?= c ?m`: `isDefEq` asks how `c` takes its argument. -/
def unifies (c : Name) (depth limit : Nat) : MetaM String := do
  let .forallE _ d _ _ := (← getConstInfo c).type | return "no function"
  withLocalDeclD `x d fun x => do
  let m ← mkFreshExprMVar d
  said do return s!"{← at' depth limit (isDefEq (mkApp (mkConst c) x) (mkApp (mkConst c) m))}"

/-- `c x + 0` simplified. -/
def simplifies (c : Name) (depth limit : Nat) : MetaM String := do
  let .forallE _ d _ _ := (← getConstInfo c).type | return "no function"
  withLocalDeclD `x d fun x => do
  let e ← mkAppM ``HAdd.hAdd #[mkApp (mkConst c) x, mkNatLit 0]
  let ctx ← Simp.mkContext {} (simpTheorems := #[← ({} : SimpTheorems).addConst ``Nat.add_zero])
    (congrTheorems := ← getSimpCongrTheorems)
  said do return s!"{← ppExpr (← at' depth limit (Prod.fst <$> simp e ctx)).expr}"

run_meta IO.println (← unifies ``f1 0 20)
run_meta IO.println (← unifies ``f2 500 512)
run_meta IO.println (← unifies ``f3 95 100)
run_meta IO.println (← simplifies ``f4 480 512)
run_meta IO.println (← simplifies ``f5 0 32)

/-! The least limit is the same for each of three functions, whoever asks first. -/
def least (ask : Nat → MetaM String) : MetaM Nat := do
  for limit in [1:200] do
    unless (← ask limit).startsWith "maximum" do return limit
  return 0

run_meta IO.println s!"{← least (unifies ``g1 0)}, {← least (unifies ``g2 0)}, {← least (unifies ``g3 0)}"
