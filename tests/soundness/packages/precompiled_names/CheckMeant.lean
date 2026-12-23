-- slean-refuses-from: 4.37.0 (DIFFERENCES.md, "Two functions of one name in a precompiled library")
import Meant
import MeantModule
/-! What a precompiled module calls is not another module's helper of the same name. Slean refuses `wrong` where
Lake loads the library (`lake build`, `lake lean`, the editor). `lake env lean` and the REPL load none, and there
slean answers as stock Lean does. -/
theorem wrong : Meant.g 0 = 7 := by native_decide
theorem wrong' : MeantModule.g 0 = 7 := by native_decide
#print axioms wrong
#print axioms wrong'
