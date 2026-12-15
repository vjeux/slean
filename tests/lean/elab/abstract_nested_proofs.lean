import Lean
set_option Elab.async false
open Lean Meta

/-!
spec 001 FR3 (same declarations), spec 004 FR9: nested proofs in definitions become auxiliary
theorems (`abstractNestedProofs`, Closure's `mkValueTypeClosure` and `mkAuxTheorem`): their names,
universe parameters, abstracted variables (lambda-bound, instance-implicit, `let`-bound) and the
definitions' values that use them. Every constant this file adds is printed with its type and value.
-/

universe u v

def g (n : Nat) : Fin (n+1) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.succ_le_succ (Nat.zero_le n))⟩

def h {α : Type u} (xs : List α) (i : Nat) (hi : i < xs.length) : α :=
  xs[i]'(Nat.lt_of_lt_of_le hi (Nat.le_refl _))

def k (n : Nat) : Fin (n + 2) :=
  let m := n + 1
  ⟨m, Nat.lt_succ_of_le (Nat.le_refl m)⟩

def pairs {α : Type u} {β : Type v} [Inhabited β] (xs : List α) (i : Fin xs.length) : α × β :=
  (xs[i.1]'(Nat.lt_of_lt_of_le i.2 (Nat.le_refl _)), default)

def twice (n : Nat) : Fin (n + 3) × Fin (n + 3) :=
  (⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) (Nat.le_add_left 3 n)⟩,
   ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) (Nat.le_add_left 3 n)⟩)

#eval show MetaM Unit from do
  let env ← getEnv
  let names := env.constants.map₂.foldl (init := #[]) fun acc n _ => acc.push n
  let names := names.qsort (fun a b => a.toString < b.toString)
  for n in names do
    let ci ← getConstInfo n
    logInfo m!"{n}.{ci.levelParams} : {toString ci.type}{match ci.value? (allowOpaque := true) with
      | some v => m!"\n:= {toString v}"
      | none => m!""}"
