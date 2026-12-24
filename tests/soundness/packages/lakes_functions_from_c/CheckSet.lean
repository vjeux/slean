import WithC

#eval show Lean.CoreM Unit from do
  unless set == expected past do throwError "what the initializer set"
  unless (← kept.get) past == expected past do throwError "what the initializer kept"
