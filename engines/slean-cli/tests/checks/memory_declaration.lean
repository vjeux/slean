import Lean
open Lean Elab Command
-- Each `memory_` file declares nothing unsafe, and official Lean ends by a segmentation fault on it: beside others it would end them, too.
@[noinline] def text (n : Nat) : String := toString n
run_cmd do
  let (n, x) : IR.VarId × IR.VarId := ({ idx := 1 }, { idx := 2 })
  let body : IR.FnBody := .vdecl x .tagged (.lit (.num 1000)) (.ret (.var x))
  let param : IR.Param := { x := n, borrow := false, ty := .tobject }
  let decl : IR.Decl := .fdecl ``text #[param] .object body (by first | exact {} | exact { maxJp := 0, maxVar := 2 })
  modifyEnv fun env => IR.declMapExt.addEntry env decl
def reads (n : Nat) : Nat := (text n).length
#eval reads 5
theorem after : 1 = 1 := rfl
