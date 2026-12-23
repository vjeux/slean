import Lean

/-!
spec 027 FR20: what `getFunInfo` reads of a constant it reads in the constant's own environment,
and what the native engine keeps of that environment answers in no other. The constants are
declared in environments of their own first, and the questions asked in turn, without a kernel
check in between: one empties the engine's arena, and nothing is kept. The output is reference
Lean's.
-/

open Lean Meta Elab

set_option Elab.async false

/-- The environments with `n` declared as an axiom of each of the types `ts`. -/
def branches (n : Name) (ts : Array Term) : TermElabM (Array Environment) := do
  let env ← getEnv
  ts.mapM fun t => do
    let type ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    addDecl (.axiomDecl { name := n, levelParams := [], type := ← instantiateMVars type, isUnsafe := false })
    enableRealizationsForConst n
    let e ← getEnv
    setEnv env
    return e

/-- `t` simplified with `e`, and whether the proof has the type it should. -/
def simpWith (t e : Expr) : MetaM MessageData := do
  let thms ← ({} : SimpTheorems).add (.fvar e.fvarId!) #[] e
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp t ctx
  let p ← r.getProof
  let ok ← try isTypeCorrect p <&&> isDefEq (← inferType p) (← mkEq t r.expr) catch _ => pure false
  return m!"{r.expr}, {ok}"

run_elab do
  let envs ← branches `h #[← `(∀ a : Nat, a = a → Nat), ← `(∀ (_ : Nat) [Inhabited Nat], Nat),
    ← `(Nat → Nat → Nat), ← `(∀ {_ : Nat} (_ : Nat), Nat)]
  let nat := mkConst ``Nat
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => do
  withLocalDeclD `e (← mkEq a b) fun e => do
  withLocalDeclD `r (← mkEq a a) fun r => do
  withLocalDecl `i .instImplicit (← mkAppM ``Inhabited #[nat]) fun i => do
    let h x := mkApp2 (mkConst `h) a x
    let ts := envs.zip #[h r, h i, h a, h a]
    for (env, t) in ts ++ ts ++ ts.reverse do
      withEnv env do logInfo m!"{(env.find? `h).get!.type}: {← simpWith t e}"
