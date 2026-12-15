import Lean

/-! Elaborators that only their builtin registration keeps live (refscan's registration rule):
conv's sequences, `conv … at h in p`, `enter`, `skip`, `simp?`/`dsimp?`, `extract_lets` (tactic
and conv, with the unused-name lint), `norm_cast`/`push_cast`/`mod_cast`/`exact_mod_cast`,
`norm_cast_add_elim`, `exact?%` and `deriving instance`. -/

-- spec 002 FR19: a builtin registration runs the Rust port of the declaration it names.

example (a b : Nat) (h : a + 0 = b) : b = a := by
  conv at h =>
    enter [1]
    simp
  exact h.symm

example (f : Nat → Nat) (a : Nat) : f (a + 0) = f a := by
  conv =>
    lhs
    arg 1
    simp?

example (a : Nat) : (fun x => x + 0) a = a := by
  conv =>
    lhs
    dsimp? only
  rfl

example (a b : Nat) : a + b = b + a := by
  conv in a + b => rw [Nat.add_comm]

example (a : Nat) : a = a := by
  conv => skip

example (p : Nat → Prop) (h : p (let x := 1; x + 1)) : True := by
  extract_lets z w at h
  trivial

example : (let x := 2; x + x) = 4 := by
  conv =>
    lhs
    extract_lets y

example (a b : Nat) (h : (a : Int) = b) : a = b := by
  norm_cast at h

example (a b : Nat) (h : (a : Int) + 1 = b + 1) : a + 1 = b + 1 := by
  exact_mod_cast h

example (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by
  push_cast
  rfl

example (a b : Nat) (h : a = b) : (a : Int) = b := mod_cast h

example (a b : Nat) : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by
  conv =>
    lhs
    norm_cast

theorem my_cast_lemma (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by simp

norm_cast_add_elim my_cast_lemma

example (n : Nat) : n + 0 = n := exact?%

inductive Color where
  | red | green
deriving instance Repr, BEq for Color

#eval Color.red == Color.green
#eval repr Color.green

structure Pt where
  x : Nat
  y : Nat

deriving noncomputable instance Repr for Pt

#eval repr ({ x := 1, y := 2 } : Pt)

open Lean Meta Sym.Simp in
meta def myCbvProc : Simproc := fun _ => return .rfl

open Lean Meta Sym.Simp in
builtin_cbv_simproc_pattern% Nat.succ _ => myCbvProc

def notACbvProc : Nat := 42

builtin_cbv_simproc_pattern% Nat.succ _ => notACbvProc

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let ns := env.constants.map₂.toList.filterMap fun (n, _) =>
    let s := toString n.eraseMacroScopes
    if (s.splitOn "myCbvProc").length > 1 then some n.eraseMacroScopes else none
  IO.println (ns.toArray.qsort (·.toString < ·.toString))

/-- A try? suggestion. -/
register_try?_tactic (priority := 500) simp

register_try?_tactic omega

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let ns := env.constants.map₂.toList.filterMap fun (n, _) =>
    let s := toString n
    if (s.splitOn "_auxTryTactic").length > 1 then some n else none
  IO.println (ns.toArray.qsort (·.toString < ·.toString))
