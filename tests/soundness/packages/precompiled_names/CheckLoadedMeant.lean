import Own
import Meant
import MeantModule
/-! What a precompiled module calls is not another module's helper of the same name, which comes first here. -/
theorem right : Meant.g 0 = 100 := by native_decide
theorem wrong : Meant.g 0 = 7 := by native_decide
theorem wrong' : MeantModule.g 0 = 7 := by native_decide
#print axioms wrong
#print axioms wrong'
