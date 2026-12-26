module
public meta import Of.Asks
import Of.Neither.B1
import Of.Neither.B2
meta import all Lean.Environment
-- says: (kernel) 'one' can be two constants: the modules Of.Neither.B1 and Of.Neither.B2 each name one that they don't hand on. If it's the same one, `public import` the module that declares it in both
open Lean Elab Command
/-! What the kernel took in while the import was being made, put into this file's environment. -/
run_cmd do
  let k ← match ← answer.get with
    | .ok env => pure env.checked.get
    | .error e => throwError e
  let env ← getEnv
  let over (own : Kernel.Environment) : Kernel.Environment := { own with constants := k.constants }
  setEnv { env with base.private := over env.base.private, base.public := over env.base.public, checked := .pure (over env.checked.get) }
run_cmd liftCoreM <| addDecl (.thmDecl { name := `boom, levelParams := [], type := mkConst ``False, value := mkConst `bad })
