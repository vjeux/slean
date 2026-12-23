import Lean

/-! What `simp` hands to code that runs in its context: the side conditions of an equation, and simprocs. That code
sees the variables `simp` is under, and their types may name an argument of a theorem that nothing has determined. -/

open Lean Meta Simp

inductive R | own (n : Nat) | got (n : Nat) | other | more

def f : R → Nat → Bool
  | .got _, _ => false
  | .own n, m => n == m
  | _, _ => true

def f2 : R → R → Nat → Bool
  | .got _, .got _, _ => false
  | .own n, .own m, _ => n == m
  | _, _, _ => true

axiom Q : Prop
axiom T1 (i : R) (m : Nat) (h : ∀ s : Fin m, f i s = true) : Q = True
axiom T2 (i : R) (m : Nat) (h : ∀ s : Fin m, f2 i .other s = true) (e : m = 5) : Q = True

/-! The hypotheses of the last equation of `f` and of `f2` are proved by `subst`, which carries along what depends on
the variable: `s : Fin ?m` does, since `i` is in the context of `?m`. -/

example (i : R) : Q := by
  simp only [T1 i, f, implies_true]

example (i : R) : Q := by
  simp only [T2 i, f2, implies_true]

/-! A simproc that looks at every hypothesis: is each metavariable of its type declared, has it a value, and how many
variables are in its context? -/

def g {α : Sort u} (a : α) : α := a

def mvarsOf (e : Expr) : MetaM MessageData := do
  let mctx ← getMCtx
  let mut out := #[]
  for m in (e.collectMVars {}).result do
    match mctx.findDecl? m with
    | some d => out := out.push m!"{d.type}, assigned: {← m.isAssigned}, {d.lctx.getFVarIds.size} variables"
    | none => out := out.push m!"not declared"
  let us := (collectLevelMVars {} e).result.map (mctx.findLevelDepth? · |>.isSome)
  return m!"{out}, universes declared: {us}"

simproc_decl looks (g _) := fun e => do
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      logInfo m!"{d.userName}: {← mvarsOf d.type}"
      if let some v := d.value? then logInfo m!"{d.userName} := {← mvarsOf v}"
  if let some p := (← getContext).parent? then
    logInfo m!"parent: {← mvarsOf p}"
  return .visit { expr := e.appArg! }

axiom L (m : Nat) (h : ∀ s : Fin m, ∀ t : Nat, g t + s = t + s) : Q = True
axiom U (α : Type u) (h : ∀ s : α, ∀ t : Nat, g t = t ∧ s = s) : Q = True
axiom V (m : Nat) (h : ∀ t : Nat, let v := m + t; g t + v = t + v) : Q = True
axiom W (m : Nat) (h : ∀ t : Nat, g t + m = t + m) : Q = True

example : Q := by simp only [L, looks]
example : Q := by simp only [U, looks]
example : Q := by simp -zeta only [V, looks]
example : Q := by simp only [W, looks]

/-! One that unifies: it gives an argument of the theorem its value, which the theorem keeps. -/

simproc_decl unifies (g _) := fun e => do
  for d in ← getLCtx do
    if d.type.isAppOfArity ``Fin 1 then
      logInfo m!"{← isDefEq d.type.appArg! (mkNatLit 5)}"
  return .visit { expr := e.appArg!, proof? := some (← mkEqRefl e.appArg!) }

axiom X (m : Nat) (h : ∀ s : Fin m, ∀ t : Nat, s.val = 0 → g t = t) : Q = True

theorem given : Q := by simp [X, unifies]

set_option pp.explicit true in
#print given
#print axioms given

/-! Metavariables that nobody declared: a tactic made them in a context it threw away and kept a term that names them.
Beside the term that's handed over, in the type of a hypothesis, and in the term itself. -/

def at_u {α : Sort u} (n : Nat) (_ : α → α) : Nat := n
def beside {α : Sort u} (n : Nat) (_ : α → α) : Nat := n
simproc_decl peels (at_u _ _) := fun e => do
  let n := e.appFn!.appArg!
  if n.isMVar then return .done { expr := mkNatLit 7 } else return .visit { expr := n }

def peel (what : String) (t : Expr) : MetaM Unit := do
  let ctx ← Simp.mkContext {} #[] (← getSimpCongrTheorems)
  let s ← ({} : Simprocs).add ``peels false
  try logInfo m!"{what}: {(← Meta.simp t ctx #[s]).1.expr}"
  catch _ => logInfo m!"{what}: an error"

run_meta do
  let u ← withoutModifyingMCtx mkFreshLevelMVar
  let m ← withoutModifyingMCtx (mkFreshExprMVar (mkConst ``Nat))
  let at' (f : Name) (u : Level) (n : Expr) :=
    let unit := mkConst ``PUnit [u]
    mkApp3 (mkConst f [u]) unit n (.lam `x unit (.bvar 0) .default)
  let far := at' ``beside u (mkNatLit 3)
  let two := at' ``at_u 1 (mkNatLit 2)
  let eq (a : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a a
  peel "a universe beside it" (mkNatAdd far two)
  peel "a universe in a hypothesis" (.lam `h (eq far) two .default)
  peel "a universe in it" (at' ``at_u u (mkNatLit 2))
  peel "one beside it" (mkNatAdd m two)
  peel "one in a hypothesis" (.lam `h (eq m) two .default)
  peel "one in it" (at' ``at_u 1 (mkNatAdd m (mkNatLit 2)))
  peel "one in it, gone" (at' ``at_u 1 m)
