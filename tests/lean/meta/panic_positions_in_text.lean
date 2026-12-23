import Lean
open Lean Elab Meta

/-! spec 036 FR10: panics of Lean's own functions, reached with arguments they don't expect. Each message names the
position of its `panic!` in this version's sources, also where slean writes it otherwise than as a list of numbers
beside the declaration's name; what comes after it is the value Lean goes on with. -/

/-- The module of `f`'s environment (each panic below goes on with the environment it was given). -/
def after (f : Environment → Environment) : CoreM Name := return (f (← getEnv)).header.mainModule

/-- An environment in which the theorem `thm` is being elaborated. -/
def inside (thm : Name) : CoreM Environment := return (← (← getEnv).addConstAsync thm .thm).asyncEnv

-- an entry about a declaration of another module
#eval after (declRangeExt.insert · ``Nat.add default)
-- an extension of the mode `async` changed without naming a declaration, and naming one that isn't being elaborated
#eval after fun env => declRangeExt.toEnvExtension.modifyState env id
#eval show CoreM Name from return (declRangeExt.toEnvExtension.modifyState (← inside `thm) id (asyncDecl := `other)).mainModule
-- one of the mode `mainOnly` changed inside a theorem
#eval show CoreM Name from return (Parser.parserExtension.ext.toEnvExtension.modifyState (← inside `thm) id (asyncMode := .mainOnly)).mainModule
-- one without a replay function, changed while a constant is being realized
#eval show MetaM Unit from do
  realizeConst ``Nat.add `Nat.add.made do
    modifyEnv fun env => Parser.parserExtension.ext.toEnvExtension.modifyState env id (asyncMode := .sync)
    addDecl <| .defnDecl { name := `Nat.add.made, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit 1, hints := .abbrev, safety := .safe }
-- a declaration the environment doesn't have, and one that isn't being elaborated
#eval show CoreM Unit from do discard <| (← getEnv).enableRealizationsForConst {} `nothing
#eval show CoreM Unit from do discard <| (← inside `thm).enableRealizationsForConst {} ``Nat.add
-- syntax that is no header, and a header with an import that is none
#eval (HeaderSyntax.imports ⟨.missing⟩).size
#eval show CoreM Unit from do
  let h ← `(Parser.Module.header| import Lean)
  let bad := h.raw.modifyArg 2 fun s => s.modifyArg 0 fun _ => .missing
  IO.println s!"{(HeaderSyntax.imports ⟨bad⟩).map (·.module)}"
-- the value of a local declaration that has none, or hides it
#eval (LocalDecl.cdecl 0 ⟨`x⟩ `x (mkConst ``Nat) .default .default).value
#eval (LocalDecl.ldecl 0 ⟨`x⟩ `x (mkConst ``Nat) (mkRawNatLit 0) true .default).value
#eval ((LocalDecl.ldecl 0 ⟨`x⟩ `x (mkConst ``Nat) (mkRawNatLit 0) false .default).setBinderInfo .implicit).userName
-- a quotation by the alias of a parser that has no kind of its own
#eval show TermElabM Name from
  Term.Quotation.getQuotKind (mkNode ``Parser.Term.dynamicQuot #[mkAtom "`(", mkIdent `notFollowedBy, mkAtom "|", mkIdent `x, mkAtom ")"])
