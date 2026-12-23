import Lean
/-! spec 023 FR114: a module's extra module uses (`recordExtraModUse`: the module of a notation, those of a coercion) are
recorded in the order in which Lean's elaborator comes to them, inside one term too: the coercion in `x + n` before the
notation of the `≠` around it is done. A module's file holds them in that order. -/
open Lean

/-- The modules that `input` records, a file of its own that imports `Init` alone, as it would write them. -/
unsafe def usesOf (input : String) : IO Unit := do
  enableInitializersExecution
  let (env, log) ← Elab.process input (← importModules #[{ module := `Init }] {} (loadExts := true)) {}
  for m in log.toList do IO.println (← m.toString)
  let some ext := (← persistentEnvExtensionsRef.get).find? (·.name.toString.endsWith "Lean.extraModUses") | return
  let uses : Array ExtraModUse := unsafeCast (ext.exportEntriesFn env (ext.getState (asyncMode := .local) env)).private
  IO.println (" ".intercalate (uses.toList.map fun u => s!"{u.module}{if u.isMeta then " (meta)" else ""}"))

#eval usesOf "theorem t (n : Nat) (x : Int) : (x + n ≠ x) ∨ True := .inr trivial"
#eval usesOf "theorem t (n : Nat) (x : Int) : ((n : Int) = x ∧ x ≠ n) ∨ True := .inr trivial"
#eval usesOf "theorem t (n : Nat) (x : Int) (l : List Int) (_ : l.length = n) : (x + n ∈ l ++ l) ∨ (n ∣ 2) ∨ True :=
  .inr (.inr trivial)"
#eval usesOf "def f (n : Nat) (g : Int → Prop) : Prop := g n ∧ ∃ m : Nat, g m"
#eval usesOf "example (n : Nat) (x : Int) (h : x = n) : ¬ (x ≠ n) := by rw [h]; simp"
