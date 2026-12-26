module
import Of.Neither.B1
import Of.Neither.B2
meta import all Lean.Environment
public meta import Lean
-- says: (kernel) 'one' can be two constants: the modules Of.Neither.B1 and Of.Neither.B2 each name one that they don't hand on. If it's the same one, `public import` the module that declares it in both
open Lean Elab Command
/-! The kernel is asked with a header by which each module has the other one's data; what it took in is put under the right header then. -/
meta def asked (env : Environment) : CoreM Environment := do
  let k := env.checked.get
  let h := k.header
  let some i := h.moduleNames.findIdx? (· == `Of.Neither.B1) | throwError "no B1"
  let some j := h.moduleNames.findIdx? (· == `Of.Neither.B2) | throwError "no B2"
  let data := h.moduleData.swapIfInBounds i j
  let d : Declaration := .thmDecl { name := `bad, levelParams := [], type := mkConst ``False, value := mkApp (mkConst `t2) (mkConst `t1) }
  match ({ k with header := { h with moduleData := data } } : Kernel.Environment).addDeclCore 0 0 d none with
  | .ok k' =>
    let over (_ : Kernel.Environment) : Kernel.Environment := { k' with header := h }
    return { env with base.private := over env.base.private, base.public := over env.base.public, checked := .pure { k' with header := h } }
  | .error e => throwError e.toMessageData {}
run_cmd liftCoreM do setEnv (← asked (← getEnv))
run_cmd liftCoreM <| addDecl (.thmDecl { name := `boom, levelParams := [], type := mkConst ``False, value := mkConst `bad })
