-- lsp-edits: module Again
-- spec 043 FR42: commands below an edited proof that run again each time, alone and one behind the other, and one that leaves something else behind an edit. The ones behind them are given
-- back all the same, and `whole_file` says that the file's states have what they'd have without that.
import Lean
open Lean Elab Command Meta

/-- All that the file has so far. (It asks for everything, so it runs again each time.) -/
elab "whole_file" : command => do
  let env ← getEnv
  let mut all : Array String := #[]
  let consts := env.constants.map₂.foldl (init := #[]) fun (all : Array (Name × ConstantInfo)) n c => all.push (n, c)
  for (n, c) in consts.qsort (fun a b => a.1.toString < b.1.toString) do
    let value := (c.value? (allowOpaque := true)).map (·.hash) |>.getD 0
    let lines := match declRangeExt.find? (level := .server) env n with
      | some r => s!" {r.range.pos.line}:{r.range.pos.column}-{r.range.endPos.line}:{r.range.endPos.column}, {r.selectionRange.pos.line}"
      | none => ""
    all := all.push s!"{n} {c.type.hash} {value} {env.containsOnBranch n}{lines}"
  for ext in (← persistentEnvExtensionsRef.get) do
    let n := (ext.exportEntriesFn env (ext.getState env)).server.size
    if n > 0 then all := all.push s!"{ext.name}: {n}"
  for d in getMainModuleDoc env do
    all := all.push s!"{d.declarationRange.pos.line}: {d.doc}"
  logInfo ("\n".intercalate all.toList)
/-- (it asks what time it is, so it runs again each time) -/
elab "each_time" : command => discard IO.monoMsNow
/-- The same in a proof. -/
elab "each_time_too" : tactic => discard IO.monoMsNow
/-- Whether there's a `sorry` in the proof of `x`, as a theorem's statement: it's another one once a proof has one. -/
elab "whole " x:ident " named " n:ident : command => do
  let some c := (← getEnv).find? x.getId | throwError "no {x}"
  let is := ((c.value? (allowOpaque := true)).map (·.hasSorry)).getD true
  elabCommand (← `(theorem $n : $(quote (toString is)) = $(quote (toString is)) := rfl))
-- lsp-edits: first version
import Again
/-! first -/
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
theorem one : 1 = 1 := rfl
each_time
theorem two (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by simp [h]
/-! second -/
section
variable (k : Nat)
each_time
each_time
theorem three : k = k := by induction k <;> rfl
end
/-! third -/
whole edited named says
def four (n : Nat) : Nat := f n (Nat.zero_le _)
theorem five (n : Nat) : four n = n := by
  each_time_too
  simp [four, f]
whole says named says_too
theorem six : 1 + 1 = 2 := by decide
#print says
#print axioms five
example (n : Nat) : four (n + 0) = n := by rw [five]; rfl
whole_file
-- lsp-edits: next version
import Again
/-! first -/
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  subst h; rfl
theorem one : 1 = 1 := rfl
each_time
theorem two (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by simp [h]
/-! second -/
section
variable (k : Nat)
each_time
each_time
theorem three : k = k := by induction k <;> rfl
end
/-! third -/
whole edited named says
def four (n : Nat) : Nat := f n (Nat.zero_le _)
theorem five (n : Nat) : four n = n := by
  each_time_too
  simp [four, f]
whole says named says_too
theorem six : 1 + 1 = 2 := by decide
#print says
#print axioms five
example (n : Nat) : four (n + 0) = n := by rw [five]; rfl
whole_file
-- lsp-edits: next version
import Again
/-! first -/
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  subst h
  rfl
theorem one : 1 = 1 := rfl
each_time
theorem two (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by simp [h]
/-! second -/
section
variable (k : Nat)
each_time
each_time
theorem three : k = k := by induction k <;> rfl
end
/-! third -/
whole edited named says
def four (n : Nat) : Nat := f n (Nat.zero_le _)
theorem five (n : Nat) : four n = n := by
  each_time_too
  simp [four, f]
whole says named says_too
theorem six : 1 + 1 = 2 := by decide
#print says
#print axioms five
example (n : Nat) : four (n + 0) = n := by rw [five]; rfl
whole_file
-- lsp-edits: next version
import Again
/-! first -/
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
theorem one : 1 = 1 := rfl
each_time
theorem two (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by simp [h]
/-! second -/
section
variable (k : Nat)
each_time
each_time
theorem three : k = k := by induction k <;> rfl
end
/-! third -/
whole edited named says
def four (n : Nat) : Nat := f n (Nat.zero_le _)
theorem five (n : Nat) : four n = n := by
  each_time_too
  simp [four, f]
whole says named says_too
theorem six : 1 + 1 = 2 := by decide
#print says
#print axioms five
example (n : Nat) : four (n + 0) = n := by rw [five]; rfl
whole_file
-- lsp-edits: next version
import Again
/-! first -/
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  exact zzz
theorem one : 1 = 1 := rfl
each_time
theorem two (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by simp [h]
/-! second -/
section
variable (k : Nat)
each_time
each_time
theorem three : k = k := by induction k <;> rfl
end
/-! third -/
whole edited named says
def four (n : Nat) : Nat := f n (Nat.zero_le _)
theorem five (n : Nat) : four n = n := by
  each_time_too
  simp [four, f]
whole says named says_too
theorem six : 1 + 1 = 2 := by decide
#print says
#print axioms five
example (n : Nat) : four (n + 0) = n := by rw [five]; rfl
whole_file
-- lsp-edits: next version
import Again
/-! first -/
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  rw [Nat.add_zero]

  -- more lines
  subst h
  rfl
theorem one : 1 = 1 := rfl
each_time
theorem two (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by simp [h]
/-! second -/
section
variable (k : Nat)
each_time
each_time
theorem three : k = k := by induction k <;> rfl
end
/-! third -/
whole edited named says
def four (n : Nat) : Nat := f n (Nat.zero_le _)
theorem five (n : Nat) : four n = n := by
  each_time_too
  simp [four, f]
whole says named says_too
theorem six : 1 + 1 = 2 := by decide
#print says
#print axioms five
example (n : Nat) : four (n + 0) = n := by rw [five]; rfl
whole_file
-- lsp-edits: next version
import Again
/-! first -/
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  (simp [h]
theorem one : 1 = 1 := rfl
each_time
theorem two (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by simp [h]
/-! second -/
section
variable (k : Nat)
each_time
each_time
theorem three : k = k := by induction k <;> rfl
end
/-! third -/
whole edited named says
def four (n : Nat) : Nat := f n (Nat.zero_le _)
theorem five (n : Nat) : four n = n := by
  each_time_too
  simp [four, f]
whole says named says_too
theorem six : 1 + 1 = 2 := by decide
#print says
#print axioms five
example (n : Nat) : four (n + 0) = n := by rw [five]; rfl
whole_file
-- lsp-edits: next version
import Again
/-! first -/
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
theorem one : 1 = 1 := rfl
each_time
theorem two (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by simp [h]
/-! second -/
section
variable (k : Nat)
each_time
each_time
theorem three : k = k := by induction k <;> rfl
end
/-! third -/
whole edited named says
def four (n : Nat) : Nat := f n (Nat.zero_le _)
theorem five (n : Nat) : four n = n := by
  each_time_too
  simp [four, f]
whole says named says_too
theorem six : 1 + 1 = 2 := by decide
#print says
#print axioms five
example (n : Nat) : four (n + 0) = n := by rw [five]; rfl
whole_file
-- lsp-edits: next version
import Again
/-! first -/
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h] -- the same proof
theorem one : 1 = 1 := rfl
each_time
theorem two (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by simp [h]
/-! second -/
section
variable (k : Nat)
each_time
each_time
theorem three : k = k := by induction k <;> rfl
end
/-! third -/
whole edited named says
def four (n : Nat) : Nat := f n (Nat.zero_le _)
theorem five (n : Nat) : four n = n := by
  each_time_too
  simp [four, f]
whole says named says_too
theorem six : 1 + 1 = 2 := by decide
#print says
#print axioms five
example (n : Nat) : four (n + 0) = n := by rw [five]; rfl
whole_file
-- lsp-edits: next version
import Again
/-! first -/
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  subst h; rfl
theorem one : 1 = 1 := rfl
each_time
theorem two (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by simp [h]
/-! second -/
section
variable (k : Nat)
each_time
each_time
theorem three : k = k := by induction k <;> rfl
end
/-! third -/
whole edited named says
def four (n : Nat) : Nat := f n (Nat.zero_le _)
theorem five (n : Nat) : four n = n := by
  each_time_too
  simp [four, f]
whole says named says_too
theorem six : 1 + 1 = 2 := by decide
#print says
#print axioms five
example (n : Nat) : four (n + 0) = n := by rw [five]; rfl
whole_file
