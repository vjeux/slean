/-!
spec 017 FR23, spec 036 FR3: instance synthesis after an import. Lean v4.37.0 builds the instance
extension's imported state from the modules' summaries
(`registerSimpleScopedEnvExtensionWithSummaries`, whose `importGlobals` reads `(← read).env`), so a
lazily computed imported state needs the import's real `ImportM` context.
-/

example : 2 + 2 = 4 := by decide

/-- info: instDecidableEqNat 2 4 -/
#guard_msgs in #synth Decidable (2 = 4)

/-- info: instAddNat -/
#guard_msgs in #synth Add Nat
