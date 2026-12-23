-- spec 031 FR88, spec 043 FR5: what a command reads of the constants before it is in its
-- recording, whichever way it reads them. Each `-- reads:` line says what the recording of the
-- command after it must hold (`body of t`: a read of `t`'s proof or value, or of every constant
-- whole) or must not (`no body of t`), so that an edit of `t`'s proof elaborates the first again
-- and not the second (`xtask incr-check`).
import Lean
open Lean Elab Command Meta

axiom surely (p : Prop) : p

theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem above (p : Prop) (hp : p) : p ∧ p := t p p hp hp

def size (c : ConstantInfo) : Nat :=
  (c.value? (allowOpaque := true)).elim 0 (·.approxDepth.toNat)

/-- Logs the size of the proof of `n` as `find` finds it. -/
def sizeBy (n : Name) (find : Environment → Name → BaseIO (Option ConstantInfo)) :
    CommandElabM Unit := do
  logInfo m!"{(← find (← getEnv) n).map size}"

-- reads: body of t
#print axioms t

-- reads: body of t
#print axioms above

-- reads: body of t
#print t

-- reads: body of t
run_cmd sizeBy ``t fun env n => pure (env.find? n)

-- reads: body of t
run_cmd sizeBy ``t fun env n => pure (env.toKernelEnv.find? n)

-- reads: body of t
run_cmd sizeBy ``t fun env n => pure (env.checked.get.find? n)

-- reads: body of t
run_cmd sizeBy ``t fun env n => pure (env.checked.get.constants.find? n)

-- reads: body of t
run_cmd sizeBy ``t fun env n => pure (env.constants.find? n)

-- reads: body of t
run_cmd sizeBy ``t fun env n => pure (env.toKernelEnv.constants.map₂.find? n)

-- reads: body of t
run_cmd sizeBy ``t fun env n => pure ((env.findAsync? n).map (·.toConstantInfo))

-- reads: body of t
run_cmd sizeBy ``t fun env n => pure ((env.findAsync? n).map (·.constInfo.get))

-- reads: body of t
run_cmd sizeBy ``t fun env n => pure (env.checked.map (·.constants.find? n)).get

-- reads: body of t
run_cmd sizeBy ``t fun env n => pure (env.checked.bind fun k => .pure (k.constants.find? n)).get

-- reads: body of t
run_cmd sizeBy ``t fun env n => return (← IO.wait env.checked).constants.find? n

-- reads: body of t
run_cmd sizeBy ``t fun env n => do
  let t ← BaseIO.mapTask (t := env.checked) fun k => pure (k.constants.find? n)
  return t.get

-- reads: body of t
run_cmd sizeBy ``t fun env n => do
  let t ← BaseIO.bindTask env.checked fun k => return .pure (k.constants.find? n)
  return t.get

-- reads: body of t
run_cmd sizeBy ``t fun env n => do
  let infos ← env.getLocalConstantInfos
  return (infos.find? (·.name == n)).map (·.toConstantInfo)

-- reads: body of t
run_cmd logInfo m!"{(← getEnv).constants.map₂.foldl (fun s _ c => s + size c) 0}"

-- reads: body of t
run_cmd logInfo m!"{← collectAxioms ``above}"

theorem lt : 0 < 5 := by decide
def fin : Fin 5 := ⟨0, lt⟩
-- reads: body of lt
#eval fin

theorem acc : Acc (fun a b : Nat => a < b) 0 := ⟨_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
abbrev byAcc : Nat := @Acc.rec Nat (fun a b => a < b) (fun _ _ => Nat) (fun _ _ _ => 5) 0 acc

-- A recursor on a proof is stuck, whatever the proof is.
-- reads: no body of acc
run_meta logInfo m!"{(Kernel.whnf (← getEnv) {} (mkConst ``byAcc)).toOption}"

-- reads: no body of acc
run_meta logInfo m!"{(Kernel.isDefEq (← getEnv) {} (mkConst ``byAcc) (mkNatLit 5)).toOption}"

-- reads: body of acc
run_meta logInfo m!"{(Kernel.whnf (← getEnv) {} (mkConst ``acc)).toOption}"

-- Three times: what the first left in this thread's caches (the environment is the same) is not
-- the others' reading.
def four : Nat := (fun n => n + 1) 3
-- reads: body of four
#reduce four

-- reads: body of four
#reduce four

-- reads: body of four
run_meta logInfo m!"{← whnf (mkConst ``four)}"

theorem two : 1 + 1 = 2 := rfl
-- reads: body of two
set_option backward.dsimp.useDefEqAttr false in
attribute [simp] two

def three : Nat := 3
-- reads: body of three
run_cmd do
  let some info := (← (← getEnv).getLocalConstantInfos).find? (·.name == ``three) | return
  logInfo m!"{info.constInfo.get.value? (allowOpaque := true)}"

-- reads: no body of t
#check t

-- reads: no body of t
set_option Elab.async false in
theorem user (p : Prop) (hp : p) : p ∧ p := t p p hp hp

-- reads: no body of t
set_option Elab.async false in
theorem user' (p : Prop) (hp : p) : p ∧ p ∧ p := by
  exact ⟨hp, by simpa using t p p hp hp⟩

-- reads: no body of t
run_cmd sizeBy ``t fun env n => do
  let _ := (env.findConstVal? n).map (·.type)
  let _ := (env.findAsync? n).map (·.toConstantVal.type)
  let _ := (← env.getLocalConstantInfos).filter (·.toConstantVal.type.isProp)
  return if env.contains n then none else none

-- reads: no body of t
theorem found (p q : Prop) (hp : p) (hq : q) : p ∧ q := by exact?
