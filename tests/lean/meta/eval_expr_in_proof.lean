import Lean
/-!
spec 023 FR101 (GitHub #32): a tactic evaluates a term that uses a constant of the same file while
it proves a theorem. The theorem's proof may only add constants under the theorem's name (it is
elaborated beside the rest of the file), and `Meta.evalExpr` adds one of its own to compile the term:
`withoutModifyingEnv` lifts the restriction for it. Afterwards, whether it gave a value or threw, the
restriction is back and nothing of it is left. The output is reference Lean's.
-/
open Lean Elab Tactic Meta

def helper (n : Nat) : Nat := n + 1

def natTerm (t : Term) : TacticM Expr := do
  let e ← Term.elabTerm t (some (mkConst ``Nat))
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- The goal `Nat`, by the value of `t`. -/
elab "eval_nat " t:term : tactic => do
  let n ← unsafe Meta.evalExpr Nat (mkConst ``Nat) (← natTerm t)
  (← getMainGoal).assign (mkNatLit n)
elab "eval_nat' " t:term : tactic => do
  let n ← unsafe Meta.evalExpr' Nat ``Nat (← natTerm t)
  (← getMainGoal).assign (mkNatLit n)
elab "eval_term " t:term : tactic => do
  let n ← unsafe Term.evalTerm Nat (mkConst ``Nat) t
  (← getMainGoal).assign (mkNatLit n)

/-! The value is in the statement: a wrong one does not pass. -/

theorem of_file : ∃ n, n = 42 := ⟨by eval_nat (helper 41), rfl⟩
theorem imported : ∃ n, n = 42 := ⟨by eval_nat (Nat.succ 41), rfl⟩
theorem by_name : ∃ n, n = 42 := ⟨by eval_nat' (helper 41), rfl⟩
theorem of_term : ∃ n, n = 42 := ⟨by eval_term (helper 41), rfl⟩
theorem wrong : ∃ n, n = 42 := ⟨by eval_nat (helper 42), rfl⟩
def in_def : { n : Nat // n = 42 } := ⟨by eval_nat (helper 41), rfl⟩
example : ∃ n, n = 42 := ⟨by eval_nat (helper 41), rfl⟩
instance : Inhabited { n : Nat // n = 42 } := ⟨⟨by eval_nat (helper 41), rfl⟩⟩
private theorem priv : ∃ n, n = 42 := ⟨by eval_nat (helper 41), rfl⟩
theorem outer : ∃ n, n = 42 := inner
where inner : ∃ n, n = 42 := ⟨by eval_nat (helper 41), rfl⟩
theorem twice : (∃ n, n = 42) ∧ ∃ n, n = 43 := by
  have a : ∃ n, n = 42 := ⟨by eval_nat (helper 41), rfl⟩
  exact ⟨a, by eval_nat (helper (helper 41)), rfl⟩
mutual
theorem m1 : ∃ n, n = 42 := ⟨by eval_nat (helper 41), rfl⟩
theorem m2 : ∃ n, n = 42 := ⟨by eval_nat (helper 41), rfl⟩
end
namespace N
theorem deep.er {α : Type u} (_ : α) : ∃ n, n = 42 := ⟨by eval_nat (helper 41), rfl⟩
end N

/-! Afterwards. -/

/-- Evaluates `e` as an `expected`, says what the proof may add after that, and declares `n`. -/
def evalThenDeclare (e : Expr) (n : Name) (expected := mkConst ``Nat) (depth? : Option Nat := none) :
    TacticM Unit := do
  let deep (x : MetaM Nat) : MetaM Nat := match depth? with
    | some d => withTheReader Core.Context (fun c => { c with maxRecDepth := c.currRecDepth + d }) x
    | none => x
  let r ← tryCatchRuntimeEx (do pure m!"gave {← deep <| unsafe Meta.evalExpr Nat expected e}") fun ex =>
    if ex.isRuntime then pure "stopped at a limit" else pure m!"threw: {ex.toMessageData}"
  logInfo m!"{r}\nmay add under: {(← getEnv).asyncPrefix?}"
  addDecl <| .defnDecl
    { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0, hints := .opaque, safety := .safe }
  logInfo m!"declared {n}"

theorem gave : True := by
  run_tac evalThenDeclare (← natTerm (← `(helper 41))) `gave.inside
  run_tac evalThenDeclare (← natTerm (← `(helper 41))) `outside
  trivial
theorem wrong_type : True := by
  run_tac evalThenDeclare (← natTerm (← `(helper 41))) `wrong_type.inside (mkConst ``Bool)
  run_tac evalThenDeclare (← natTerm (← `(helper 41))) `outside (mkConst ``Bool)
  trivial
theorem no_value : True := by
  run_tac evalThenDeclare (mkApp (mkConst ``helper) (← mkFreshExprMVar (mkConst ``Nat))) `outside
  trivial
theorem limit : True := by
  run_tac evalThenDeclare (← natTerm (← `(helper 41))) `outside (depth? := some 0)
  trivial

/-! Options whose value uses a constant of this file. -/

def simpCfg : Simp.Config := { maxSteps := 100000 }
def few : Nat := helper 0
def small (n : Nat) : Bool := n < 10

theorem c1 (a b : Nat) : a + 0 + (b + 0) = a + b := by simp (config := simpCfg)
theorem c2 (a b : Nat) : a + 0 + (b + 0) = a + b := by simp (maxSteps := helper 100000)
theorem c3 (a b : Nat) : a + 0 + (b + 0) = a + b := by simp (maxSteps := few)
theorem c4 (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega (splitDisjunctions := small 3)
theorem c5 (a b : Nat) (h : a = b) : b = a := by grind (splits := few)
theorem c6 : (3 : Nat) = 3 := by decide (kernel := small 3)
theorem c7 (a b : Nat) (h : a = b) : b = a := by rw (occs := .pos [helper 0]) [h]
theorem c8 : small 3 = true ∧ small 4 = true := by
  have a : small 3 = true := by native_decide
  exact ⟨a, by native_decide⟩
#print axioms c8

/-- What the file holds of these proofs: which are there, and no temporary constant. -/
def left (names : List Name) : MetaM Unit := do
  let env ← getEnv
  let there := env.constants.map₂.toList.map (·.1)
  logInfo m!"missing: {names.filter fun n => !env.contains n}\noutside: {env.contains `outside}\ntemporary: {there.filter fun n => (n.toString.splitOn "_tmp").length > 1}"

#eval left [``of_file, ``imported, ``by_name, ``of_term, ``in_def, ``priv, ``outer.inner, ``twice,
  ``m1, ``m2, ``N.deep.er, `gave.inside, `wrong_type.inside, ``c1, ``c2, ``c4, ``c5, ``c6, ``c7, ``c8]

/-! The same where a proof is elaborated in its turn: nothing restricts it. -/

set_option Elab.async false

theorem s1 : ∃ n, n = 42 := ⟨by eval_nat (helper 41), rfl⟩
theorem s2 (a b : Nat) : a + 0 + (b + 0) = a + b := by simp (config := simpCfg)
theorem s3 : True := by
  run_tac evalThenDeclare (← natTerm (← `(helper 41))) `outside
  trivial
#eval left [``s1, ``s2, ``s3]
