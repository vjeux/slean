import Lean
open Lean Meta

/-! spec 014 FR31: on a thread with little stack, which is what `lean --tstack` and `LEAN_STACK_SIZE_KB`
give it, the kernel answers as on a large one: the questions `Meta` asks it, declarations and inductive
types, right and wrong ones, and those of them that recurse deeper than the thread has room for. -/

def said (r : Except Kernel.Exception α) (f : α → MessageData) : MetaM Unit :=
  match r with
  | .ok a => logInfo (f a)
  | .error e => logInfo m!"error: {e.toMessageData {}}"

/-- `n` applications of `Nat.succ` around `e`. -/
def succs : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => succs n (mkApp (mkConst ``Nat.succ) e)

/-- `n` function types around `e`, each the argument's type of the next. -/
def arrows : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => arrows n (mkForall `x .default e (mkConst ``Nat))

run_meta
  let env ← getEnv
  let e := mkNatAdd (mkNatLit 1) (mkNatLit 2)
  said (Kernel.check env {} e) toMessageData
  said (Kernel.whnf env {} e) toMessageData
  said (Kernel.isDefEq env {} e (mkNatLit 3)) (m!"{·}")
  said (Kernel.isDefEq env {} e (mkNatLit 4)) (m!"{·}")
  said (Kernel.check env {} (mkApp e e)) toMessageData
  checkWithKernel e

run_meta
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let (env, lctx) := (← getEnv, ← getLCtx)
    said (Kernel.check env lctx (succs 6000 n)) toMessageData
    said (Kernel.check env lctx (arrows 6000 (mkApp (mkConst ``Fin) n))) toMessageData
    said (Kernel.isDefEq env lctx (succs 6000 n) (succs 6001 n)) (m!"{·}")

inductive Tree where
  | leaf
  | node (n : Nat) (children : List Tree)

/-- Adds an inductive type with one constructor, whose argument has the type `arg`. -/
def addWrapper (name : Name) (arg : Expr) : MetaM Unit := do
  let ctor := { name := name ++ `mk, type := mkForall `x .default arg (mkConst name) }
  try
    addDecl (.inductDecl [] 0 [{ name, type := mkSort 1, ctors := [ctor] }] false)
    logInfo m!"{name}: {(← getConstInfo (name ++ `rec)).levelParams}"
  catch e => logInfo m!"{name}: {e.toMessageData}"

run_meta
  addWrapper `Deep (arrows 6000 (mkConst ``Nat))
  addWrapper `Negative (mkForall `x .default (mkConst `Negative) (mkConst ``Nat))

run_meta
  for (name, value) in [(`right, mkConst ``True.intro), (`wrong, mkNatLit 0)] do
    try
      addDecl (.thmDecl { name, levelParams := [], type := mkConst ``True, value })
      logInfo m!"{name}: added"
    catch e => logInfo m!"{name}: {e.toMessageData}"

theorem sums : (List.range 300).foldl (· + ·) 0 = 44850 := by decide +kernel

-- `grind` asks `Kernel.check` about `Lean.Grind.IsCharP Rat 0` (Lean.Meta.Tactic.Grind.Arith.FieldNormNum).
theorem decimals (a : Rat) (h : a = 779 / 10 ^ 3) : a + 1 = 1779 / 10 ^ 3 := by grind

example (a b : Nat) (h : a ≤ b) (x : List Nat) : a < b + 1 ∧ (x ++ []).length = x.length := by
  simp; omega

#print axioms sums
