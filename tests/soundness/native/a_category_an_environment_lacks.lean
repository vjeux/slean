import Lean
open Lean Meta Elab Term Parser
elab "private% " m:ident n:ident : term => Term.mkConst (mkPrivateNameCore m.getId n.getId)
set_option compiler.extract_closed false

/-! spec 011 FR30: whether an environment without any state has a parser category. It has none, whatever this process has registered. slean up
to 1.12.0 made the parser's state for it from the process's tables, by `mkInitial`: another answer once the file had changed these. -/

def header : EnvironmentHeader := by first
  | exact (private% Lean.Environment Lean.EnvironmentHeader.mk) 0 `N false #[] #[] #[] #[] {} #[] #[]
  | exact (private% Lean.Environment Lean.EnvironmentHeader.mk) 0 `N false #[] #[] #[] {} #[] #[]
def ofModule : by first | exact ImportedConsts Unit | exact Std.HashMap Name ModuleIdx := by first
  | exact { tree := .merged .anonymous none #[] }
  | exact (∅ : Std.HashMap Name ModuleIdx)
def empty : Kernel.Environment := by first
  | exact (private% Lean.Environment Lean.Kernel.Environment.mk) {} false {} ofModule #[] #[] #[] 0 header
  | exact (private% Lean.Environment Lean.Kernel.Environment.mk) {} false {} ofModule #[] #[] #[] header
  | exact (private% Lean.Environment Lean.Kernel.Environment.mk) {} false {} ofModule #[] #[] header
def env : Environment := .ofKernelEnv empty
@[noinline] def category (n : Nat) : Name := .str .anonymous (if n = 0 then "mine" else "yours")
@[noinline] def has (n : Nat) : Bool := isParserCategory env (category n)
theorem before : has 0 = false := by native_decide
#eval show IO Unit from builtinParserCategoriesRef.modify fun cs => cs.insert `mine { declName := `mine, behavior := .default }
theorem after : has 0 = true := by native_decide
theorem no : False := by have h := before; rw [after] at h; simp at h
#print axioms no
