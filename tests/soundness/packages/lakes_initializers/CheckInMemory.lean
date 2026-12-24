import InMemory

#eval show Lean.CoreM Unit from do
  unless packagesName == `package do throwError "what the initializer read"
  unless later == `package do throwError "what the function reads"
#print axioms three
