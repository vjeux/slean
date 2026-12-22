import Meant
import MeantModule
/-! What a precompiled module calls is not another module's helper of the same name. -/
theorem wrong : Meant.g 0 = 7 := by native_decide
theorem wrong' : MeantModule.g 0 = 7 := by native_decide
#print axioms wrong
#print axioms wrong'
