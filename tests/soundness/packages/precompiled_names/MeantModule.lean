module
import NamedModule
public import OwnModule
/-! As `Meant`, with an import that the modules importing this one do not see. -/
@[noinline] public def MeantModule.g (n : Nat) : Nat := OwnModule.fs._lam_0 n
public theorem MeantModule.g_eq : MeantModule.g 0 = 100 := by unfold MeantModule.g; rfl
