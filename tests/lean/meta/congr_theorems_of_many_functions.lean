import Lean
open Lean Meta
/-! spec 027 FR68: the congruence theorems of 3,000 constants of `Init` (`mkCongrSimp?`, `mkHCongr`, `mkHCongrWithArity`), as
they are, with universe metavariables and applied to variables, and what each argument is in them (`getCongrSimpKinds`,
`getCongrSimpKindsForArgZero`): a digest for every 25 constants, of the type, the proof, the kinds and what an exception says. -/

def kinds (ks : Array CongrArgKind) : String := " ".intercalate (ks.toList.map fun k => toString (repr k))

/-- A digest of `e`, a term under the variables `xs`, that no generated name is in. -/
def digest (xs : Array Expr) (e : Expr) : MetaM UInt64 :=
  return (← abstractMVars (← mkLambdaFVars xs e)).expr.hash

/-- What `k` answers, whose function is under `xs`. -/
def ask (xs : Array Expr) (k : MetaM (Option CongrTheorem)) : MetaM String :=
  try match ← k with
    | some t => return s!"{← digest xs t.type} {← digest xs t.proof} {kinds t.argKinds}"
    | none => return "none"
  catch _ => return "threw"

def answers (xs : Array Expr) (f : Expr) (n : Nat) : MetaM String := do
  let mut r ← ask xs (mkCongrSimp? f)
  r := r ++ (← ask xs (mkCongrSimp? f (subsingletonInstImplicitRhs := false) (maxArgs? := some n)))
  r := r ++ (← ask xs (mkHCongr f))
  for k in [0, 1, n, n + 40] do
    r := r ++ (← ask xs (mkHCongrWithArity f k))
  let info ← getFunInfo f
  let ks ← getCongrSimpKindsForArgZero info
  return r ++ kinds (← getCongrSimpKinds f info) ++ kinds ks ++ (← ask xs (mkCongrSimpCore? f info ks))

def answersOf (c : ConstantInfo) : MetaM String := do
  let f := mkConst c.name (c.levelParams.map mkLevelParam)
  let arity := c.type.getForallBinderNames.length
  let r := (← answers #[] f arity) ++ (← answers #[] (← mkConstWithFreshMVarLevels c.name) (arity / 2))
  return r ++ (← forallBoundedTelescope c.type (some (arity / 2)) fun xs _ => answers xs (mkAppN f xs) (arity - xs.size))

run_meta do
  let env ← getEnv
  let all := env.constants.map₁.fold (init := #[]) fun r n c =>
    match env.getModuleIdxFor? n with
    | some m => if n.isInternal || env.header.moduleNames[m.toNat]!.getRoot != `Init then r else r.push c
    | none => r
  let all := all.qsort fun a b => a.name.lt b.name
  let some3000 := (Array.range 3000).map fun i => all[i * (all.size / 3000)]!
  for i in [0:120] do
    let mut h : UInt64 := 7
    for c in some3000[i * 25 : i * 25 + 25] do
      h := mixHash h (hash (← answersOf c))
    IO.println s!"{some3000[i * 25]!.name}: {h}"
