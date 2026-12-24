import Lean
import Lean.LibrarySuggestions
open Lean Meta Elab Command Parser
elab "private% " m:ident n:ident : term => Term.mkConst (mkPrivateNameCore m.getId n.getId)
set_option compiler.extract_closed false

/-! spec 011 FR30: what Lean's own readers say of an environment without any state: for each a report, and the answer by the default state of
its extension. A port that has the default of another type for that ends the process, or answers something else. -/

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
def pure' (what : String) (s : Unit → String) : IO Unit := do IO.println s!"{what}: {s ()}"
def core (what : String) (x : CoreM String) : IO Unit := do
  match ← (x.run' { fileName := "", fileMap := default } { env }).toBaseIO with
  | .ok s => IO.println s!"{what}: {s}"
  | .error e => IO.println s!"{what}: throws {← e.toMessageData.toString}"
def meta' (what : String) (x : MetaM String) : IO Unit := core what x.run'

#eval pure' "getTokenTable" fun _ => toString (getTokenTable env).values.size
#eval pure' "getSyntaxNodeKinds" fun _ => toString (getSyntaxNodeKinds env).length
#eval pure' "isParserCategory" fun _ => toString (isParserCategory env `term)
#eval pure' "leadingIdentBehavior" fun _ => toString (leadingIdentBehavior env `term == .default)
#eval pure' "IR.findEnvDecl" fun _ => toString (IR.findEnvDecl env `f).isSome
#eval pure' "IR.getDecls" fun _ => toString (IR.getDecls env).length
#eval pure' "isDeniedModule" fun _ => toString (LibrarySuggestions.isDeniedModule env `Lake.X)
#eval pure' "isDeniedPremise" fun _ => toString (LibrarySuggestions.isDeniedPremise env `Lake.X)
#eval pure' "isInstanceCore" fun _ => toString (isInstanceCore env `f)
#eval pure' "isClass" fun _ => toString (isClass env `f)
#eval pure' "isStructure" fun _ => toString (isStructure env `f)
#eval pure' "getReducibilityStatusCore" fun _ => toString (getReducibilityStatusCore env `f matches .semireducible)
#eval pure' "isNamespace" fun _ => toString (env.isNamespace `f)
#eval pure' "isReservedName" fun _ => toString (isReservedName env `f)
#eval pure' "getAliases" fun _ => toString (getAliases env `f false).length
#eval pure' "getMainModuleDoc" fun _ => toString (getMainModuleDoc env).size
#eval pure' "hasInitAttr" fun _ => toString (hasInitAttr env `f)
#eval pure' "isExtern" fun _ => toString (isExtern env `f)
#eval pure' "getExportNameFor?" fun _ => toString (getExportNameFor? env `f)
#eval pure' "getImplementedBy?" fun _ => toString (Compiler.getImplementedBy? env `f)
#eval pure' "isRecOnRecursor" fun _ => toString (isRecOnRecursor env `f.recOn)
#eval pure' "isNoncomputable" fun _ => toString (isNoncomputable env `f)
#eval pure' "isProtected" fun _ => toString (isProtected env `f)
#eval pure' "isMatcherCore" fun _ => toString (isMatcherCore env `f)
#eval pure' "getAttributeImpl" fun _ => toString ((getAttributeImpl env `simp) matches .ok _)
#eval core "getPassManager" do return toString (← Compiler.LCNF.getPassManager).basePasses.size
#eval core "getSimpTheorems" do return toString ((← getSimpTheorems).isLemma (.decl `f))
#eval core "getSimprocs" do return toString ((← Simp.getSimprocs).simprocNames.contains `f)
#eval core "getSimpCongrTheorems" do return toString ((← getSimpCongrTheorems).get `f).length
#eval core "IR.findLocalDecl" do return toString (← IR.findLocalDecl `f).isSome
#eval core "getOptions" do return toString (← getOptions)
#eval meta' "getUnfoldEqnFor?" do return toString (← getUnfoldEqnFor? `f)
#eval meta' "getEqnsFor?" do return toString (← getEqnsFor? `f)
#eval meta' "getExtTheorems" do return toString (← Ext.getExtTheorems (mkConst `C)).size
#eval show IO Unit from do
  let ictx := mkInputContext "f x" "file"
  for (n, p) in [("term", categoryParserFn `term), ("command", (commandParser 0).fn), ("cached", withCacheFn `x (categoryParserFn `term)), ("impl", categoryParserFnImpl `term), ("ident", identFn),
      ("whitespace", whitespace), ("position", (withPosition (termParser 0)).fn), ("many", (many (termParser 0)).fn), ("quotation", (termParser 0 >> commandParser 0).fn)] do
    let s := p.run ictx { env, options := {} } {} (mkParserState "f x")
    IO.println s!"{n}: at {s.pos}, {s.stxStack.size} on the stack, {s.errorMsg.map toString}, {s.lhsPrec}"
#eval show IO Unit from do
  match runParserCategory env `term "1 + 1" with
  | .ok s => IO.println s!"{s}"
  | .error e => IO.println s!"{e}"
