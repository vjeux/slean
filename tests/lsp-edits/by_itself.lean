-- lsp-edits: module ByItself
module
-- spec 043 FR39: a program makes another environment out of the one it has by itself (`import all` gives it the private fields), which no function of Lean's tells of. A command below goes by what it did.
public import Lean
import all Lean.Environment
open Lean Elab Command
public section
def withoutRealizations (env : Environment) : Environment := { env with allRealizations := .pure {} }
def withoutContexts (env : Environment) : Environment := { env with localRealizationCtxMap := {} }
def adds (env : Environment) (n : Name) (k : Nat) : Environment :=
  let c : ConstantInfo := .thmInfo { name := n, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkRawNatLit k) (mkRawNatLit k), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit k) }
  { env with checked := .pure (env.checked.get.add c), asyncConstsMap := env.asyncConstsMap.map (·.add { constInfo := .ofConstantInfo c, exts? := none, aconstsImpl := .pure (.mk (α := AsyncConsts) default) }) }
elab "is_there " n:ident x:ident : command => do
  let says := s!"{(← getEnv).contains n.getId}"
  elabCommand (← `(theorem $x : $(quote says) = $(quote says) := rfl))
-- lsp-edits: first version
import ByItself
open Lean Elab Command
theorem edited : 1 + 1 = 2 := rfl
theorem before : 1 + 1 = 2 := rfl
run_cmd modifyEnv (adds · `byItself 1)
theorem between : 1 + 1 = 2 := rfl
is_there byItself one
theorem between_too : 1 + 1 = 2 := rfl
run_cmd modifyEnv withoutContexts
theorem between_as_well : 1 + 1 = 2 := rfl
is_there between_too two
run_cmd modifyEnv withoutRealizations
theorem last : 1 + 1 = 2 := rfl
#check one
#check two
-- lsp-edits: next version
import ByItself
open Lean Elab Command
theorem edited : 1 + 1 = 2 := by decide
theorem before : 1 + 1 = 2 := rfl
run_cmd modifyEnv (adds · `byItself 1)
theorem between : 1 + 1 = 2 := rfl
is_there byItself one
theorem between_too : 1 + 1 = 2 := rfl
run_cmd modifyEnv withoutContexts
theorem between_as_well : 1 + 1 = 2 := rfl
is_there between_too two
run_cmd modifyEnv withoutRealizations
theorem last : 1 + 1 = 2 := rfl
#check one
#check two
-- lsp-edits: next version
import ByItself
open Lean Elab Command
theorem edited : 1 + 1 = 2 := by decide
theorem before : 1 + 1 = 2 := rfl
run_cmd modifyEnv (adds · `another 1)
theorem between : 1 + 1 = 2 := rfl
is_there byItself one
theorem between_too : 1 + 1 = 2 := rfl
run_cmd modifyEnv withoutContexts
theorem between_as_well : 1 + 1 = 2 := rfl
is_there between_too two
run_cmd modifyEnv withoutRealizations
theorem last : 1 + 1 = 2 := rfl
#check one
#check two
-- lsp-edits: next version
import ByItself
open Lean Elab Command
theorem edited : 1 + 1 = 2 := rfl
theorem before : 1 + 1 = 2 := rfl
run_cmd modifyEnv (adds · `byItself 1)
theorem between : 1 + 1 = 2 := rfl
is_there byItself one
theorem between_too : 1 + 1 = 2 := rfl
run_cmd modifyEnv withoutContexts
theorem between_as_well : 1 + 1 = 2 := by decide
is_there between_too two
run_cmd modifyEnv withoutRealizations
theorem last : 1 + 1 = 2 := rfl
#check one
#check two
