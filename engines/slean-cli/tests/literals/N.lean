module
/-- The options as the tactic's own code knows them. Nobody but `M` imports this. -/
public structure MOpts where
  a : Nat := 30
  s : String := "s"
