-- lsp-edits: module Place
-- spec 043 FR30: programs that ask where something stands, in every way that Lean code can: a function of Lean's, the fields
-- by themselves, a syntax shown, a parser, a message, a declaration's range. Below an edit they answer as in a file opened
-- anew.
import Lean
open Lean Elab Command Meta Term

/-! Terms made of a place. -/

elab tk:"my_pos" : term => return mkNatLit (tk.getPos?.get!.byteIdx)
macro tk:"macro_pos" : term => return quote (tk.getTailPos?.get!.byteIdx)
elab tk:"my_range" : term => do
  let some r := tk.getRange? | throwError "no range"
  return mkNatLit (r.start.byteIdx * 1000000 + r.stop.byteIdx)
elab tk:"info_pos" : term => do
  match tk.getHeadInfo? with
  | some (.original _ p _ _) => return mkNatLit p.byteIdx
  | _ => throwError "none"
elab tk:"made_pos" : term => do
  match (quote (tk.getKind) : Term).raw.getHeadInfo?, SourceInfo.fromRef tk with
  | _, .synthetic p e _ => return mkNatLit (p.byteIdx + e.byteIdx)
  | _, _ => throwError "none"
elab n:ident "raw_pos" : term => do
  match n.raw with
  | .ident _ raw _ _ => return mkNatLit raw.startPos.byteIdx
  | _ => throwError "none"
elab n:ident "raw_text" : term => do
  match n.raw with
  | .ident _ raw _ _ => return mkStrLit raw.toString
  | _ => throwError "none"
elab "text_size" : term => do
  let some s := (← getRef).getSubstring? | throwError "none"
  return mkNatLit s.str.utf8ByteSize
elab "repr_of" tk:"here" : term => return mkStrLit (toString (repr tk))
elab "cmd_pos" : command => do
  let p := (← read).cmdPos
  elabCommand (← `(def $(mkIdent `cmdPos) : Nat := $(quote p.byteIdx)))
syntax "exact_pos" : tactic
elab_rules : tactic | `(tactic| exact_pos%$tk) => do
  (← Tactic.getMainGoal).assign (mkNatLit (tk.getPos?.get!.byteIdx))

/-! What a command keeps for the ones below. -/

initialize kept : EnvExtension (Option String) ← registerEnvExtension (pure none)
initialize keptSyntax : EnvExtension (Array Syntax) ← registerEnvExtension (pure #[])
initialize keptMessage : EnvExtension (Array Message) ← registerEnvExtension (pure #[])
initialize keptRange : EnvExtension (Array DeclarationRange) ← registerEnvExtension (pure #[])
elab "asks" : command => do
  let env ← getEnv
  logInfo m!"{kept.getState env} {(keptSyntax.getState env).map (·.getPos?.map (·.byteIdx))} {
    (keptMessage.getState env).map (·.pos.line)} {(keptRange.getState env).map (·.pos.line)}"
def keep (s : String) : CommandElabM Unit := modifyEnv (kept.setState · (some s))
elab "keeps" n:ident : command => modifyEnv (keptSyntax.modifyState · (·.push n))
elab "keeps_messages " c:command : command => do
  elabCommand c
  let ms := (← get).messages.toArray
  modifyEnv (keptMessage.modifyState · (· ++ ms))
elab "keeps_range " n:ident : command => do
  let some r ← findDeclarationRanges? n.getId | throwError "none"
  modifyEnv (keptRange.modifyState · (·.push r.range))
elab "lines_of " c:command : command => do
  elabCommand c
  keep s!"{(← get).messages.toList.map fun m => (m.pos.line, m.endPos.map (·.line))}"
elab "range_of " n:ident : command => do
  keep s!"{(← findDeclarationRanges? n.getId).map (·.range.endPos.line)}"
elab "all_ranges" : command => do
  keep s!"{(declRangeExt.getState (← getEnv)).toList.map fun (n, r) => (n, r.range.pos.line)}"
elab "docs" : command => do keep s!"{(getMainModuleDoc (← getEnv)).toList.map (·.declarationRange.pos.line)}"
elab "infos_of " c:command : command => do
  elabCommand c
  let ps := (← getInfoTrees).toList.map fun t => t.foldInfo (init := (0 : Nat)) fun _ i n => n + (i.pos?.map (·.byteIdx)).getD 0
  keep s!"{ps}"

/-! A parser that says where it is. -/

def placeFn : Parser.ParserFn := fun c s =>
  let p := s.pos
  let s := (Parser.symbolFn "here_i_am") c s
  if s.hasError then s else (s.popSyntax).pushSyntax (mkNode `num #[mkAtom (toString p.byteIdx)])
@[combinator_formatter placeFn] def placeFn.formatter : PrettyPrinter.Formatter := pure ()
@[combinator_parenthesizer placeFn] def placeFn.parenthesizer : PrettyPrinter.Parenthesizer := pure ()
def placeQ : Parser.Parser := { fn := placeFn, info := Parser.symbolInfo "here_i_am" }
@[combinator_formatter placeQ] def placeQ.formatter : PrettyPrinter.Formatter := pure ()
@[combinator_parenthesizer placeQ] def placeQ.parenthesizer : PrettyPrinter.Parenthesizer := pure ()
@[term_parser] def placeP : Parser.Parser := leading_parser (withAnonymousAntiquot := false) placeQ
@[term_elab placeP] def elabPlace : TermElab := fun stx _ => return mkNatLit stx[0][0].getAtomVal.toNat!

/-- An attribute's parameter: the syntax, and its place. -/
initialize stxAttr : ParametricAttribute Syntax ← registerParametricAttribute {
  name := `keeps_stx, descr := "keeps its syntax", getParam := fun _ s => return s }
initialize posAttr : ParametricAttribute Nat ← registerParametricAttribute {
  name := `keeps_pos, descr := "keeps its place", getParam := fun _ s => return (s.getPos?.getD 0).byteIdx }
elab "asks_attr " n:ident : command => do
  let env ← getEnv
  logInfo m!"{(stxAttr.getParam? env n.getId).map (·.getPos?.map (·.byteIdx))} {posAttr.getParam? env n.getId}"

/-! The same by a projection, in an info tree's text, in a message's, in what a term is annotated with. -/

elab n:ident "proj_pos" : term => do
  match n.raw with
  | .ident _ raw _ _ => return mkNatLit ((some raw).map Substring.Raw.startPos |>.get!.byteIdx)
  | _ => throwError "none"
elab tk:"mdata_pos" : term => return .mdata (({} : KVMap).insert `place (.ofSyntax tk)) (mkNatLit 0)
elab "asks_mdata " n:ident : command => do
  let some c := (← getEnv).find? n.getId | throwError "none"
  match c.value? with
  | some (.mdata d _) => logInfo m!"{((d.find `place).bind fun | .ofSyntax s => s.getPos? | _ => none).map (·.byteIdx)}"
  | _ => logInfo "none"
elab "format_of " c:command : command => do
  elabCommand c
  let ts ← (← getInfoTrees).toList.mapM fun t => t.format
  keep (toString ts.length ++ " " ++ (toString (ts.map toString)).takeEnd 40)
elab "json_of " c:command : command => do
  elabCommand c
  let ms ← (← get).messages.toList.mapM fun m => m.toJson
  keep (toString ms)
elab "string_of " c:command : command => do
  elabCommand c
  let ms ← (← get).messages.toList.mapM fun m => m.toString (includeEndPos := true)
  keep (toString ms)
elab "range_repr " n:ident : command => do keep (toString (repr (← findDeclarationRanges? n.getId)))
elab "range_expr " n:ident : command => do
  let some r ← findDeclarationRanges? n.getId | throwError "none"
  liftTermElabM do addDecl <| .defnDecl { name := `rangeOf, levelParams := [], type := mkConst ``DeclarationRanges, value := toExpr r, hints := .abbrev, safety := .safe }
elab "sorry_at " n:ident : command => do
  let some v := ((← getEnv).find? n.getId).bind (·.value? (allowOpaque := true)) | throwError "none"
  let some s := v.find? (·.isAppOf ``sorryAx) | throwError "no sorry"
  logInfo m!"{((isLabeledSorry? s).bind (·.module?)).map (·.range.pos.line)}"
elab "sources" : command => do
  let ls := [← getFileMap].map FileMap.source
  elabCommand (← `(def $(mkIdent `theSize) : Nat := $(quote (ls.map String.length).sum)))
syntax "not_elaborated" term : term
-- lsp-edits: first version
import Place

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

/-- What doesn't ask is given back. -/
theorem below (n : Nat) : n + 0 = n := rfl

def pos : Nat := my_pos
#print pos
def macroPos : Nat := macro_pos
#print macroPos
def range : Nat := my_range
#print range
def info : Nat := info_pos
#print info
def made : Nat := made_pos
#print made
def raw : Nat := abc raw_pos
#print raw
def rawText : String := abc raw_text
#print rawText
def size : Nat := text_size
#print size
def shown : String := repr_of here
#print shown
cmd_pos
#print cmdPos
def tactic : Nat := by exact_pos
#print tactic
theorem inProof : ∃ n : Nat, n = n := ⟨my_pos, rfl⟩
#print inProof
def parsed : Nat := here_i_am
#print parsed
open Lean in
#eval show Lean.MetaM Nat from do return (← Lean.getRef).getPos?.get!.byteIdx
open Lean in
#eval show Lean.MetaM Nat from do return ((← findDeclarationRanges? `below).map (·.range.pos.line)).getD 0

keeps abc
asks
keeps_messages #check 1
asks
keeps_range below
asks
lines_of #check 1
asks
range_of below
asks
all_ranges
asks
/-! some text -/
docs
asks
infos_of def f : Nat := 1
asks
@[keeps_stx] def f₁ : Nat := 1
@[keeps_pos] def f₂ : Nat := 1
asks_attr f₁
asks_attr f₂

def projected : Nat := abc proj_pos
#print projected
def annotated : Nat := mdata_pos
asks_mdata annotated
format_of def g : Nat := 1
asks
json_of #check 1
asks
string_of #check 1
asks
range_repr below
asks
range_expr below
#print rangeOf
theorem unknown : 1 = 2 := by exact not_there
sorry_at unknown
sources
#print theSize
set_option pp.raw true in
set_option pp.raw.showInfo true in
example : Nat := not_elaborated (1 + 1)

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Place

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp (id hq)

/-- What doesn't ask is given back. -/
theorem below (n : Nat) : n + 0 = n := rfl

def pos : Nat := my_pos
#print pos
def macroPos : Nat := macro_pos
#print macroPos
def range : Nat := my_range
#print range
def info : Nat := info_pos
#print info
def made : Nat := made_pos
#print made
def raw : Nat := abc raw_pos
#print raw
def rawText : String := abc raw_text
#print rawText
def size : Nat := text_size
#print size
def shown : String := repr_of here
#print shown
cmd_pos
#print cmdPos
def tactic : Nat := by exact_pos
#print tactic
theorem inProof : ∃ n : Nat, n = n := ⟨my_pos, rfl⟩
#print inProof
def parsed : Nat := here_i_am
#print parsed
open Lean in
#eval show Lean.MetaM Nat from do return (← Lean.getRef).getPos?.get!.byteIdx
open Lean in
#eval show Lean.MetaM Nat from do return ((← findDeclarationRanges? `below).map (·.range.pos.line)).getD 0

keeps abc
asks
keeps_messages #check 1
asks
keeps_range below
asks
lines_of #check 1
asks
range_of below
asks
all_ranges
asks
/-! some text -/
docs
asks
infos_of def f : Nat := 1
asks
@[keeps_stx] def f₁ : Nat := 1
@[keeps_pos] def f₂ : Nat := 1
asks_attr f₁
asks_attr f₂

def projected : Nat := abc proj_pos
#print projected
def annotated : Nat := mdata_pos
asks_mdata annotated
format_of def g : Nat := 1
asks
json_of #check 1
asks
string_of #check 1
asks
range_repr below
asks
range_expr below
#print rangeOf
theorem unknown : 1 = 2 := by exact not_there
sorry_at unknown
sources
#print theSize
set_option pp.raw true in
set_option pp.raw.showInfo true in
example : Nat := not_elaborated (1 + 1)

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Place

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp
    (id hq)

/-- What doesn't ask is given back. -/
theorem below (n : Nat) : n + 0 = n := rfl

def pos : Nat := my_pos
#print pos
def macroPos : Nat := macro_pos
#print macroPos
def range : Nat := my_range
#print range
def info : Nat := info_pos
#print info
def made : Nat := made_pos
#print made
def raw : Nat := abc raw_pos
#print raw
def rawText : String := abc raw_text
#print rawText
def size : Nat := text_size
#print size
def shown : String := repr_of here
#print shown
cmd_pos
#print cmdPos
def tactic : Nat := by exact_pos
#print tactic
theorem inProof : ∃ n : Nat, n = n := ⟨my_pos, rfl⟩
#print inProof
def parsed : Nat := here_i_am
#print parsed
open Lean in
#eval show Lean.MetaM Nat from do return (← Lean.getRef).getPos?.get!.byteIdx
open Lean in
#eval show Lean.MetaM Nat from do return ((← findDeclarationRanges? `below).map (·.range.pos.line)).getD 0

keeps abc
asks
keeps_messages #check 1
asks
keeps_range below
asks
lines_of #check 1
asks
range_of below
asks
all_ranges
asks
/-! some text -/
docs
asks
infos_of def f : Nat := 1
asks
@[keeps_stx] def f₁ : Nat := 1
@[keeps_pos] def f₂ : Nat := 1
asks_attr f₁
asks_attr f₂

def projected : Nat := abc proj_pos
#print projected
def annotated : Nat := mdata_pos
asks_mdata annotated
format_of def g : Nat := 1
asks
json_of #check 1
asks
string_of #check 1
asks
range_repr below
asks
range_expr below
#print rangeOf
theorem unknown : 1 = 2 := by exact not_there
sorry_at unknown
sources
#print theSize
set_option pp.raw true in
set_option pp.raw.showInfo true in
example : Nat := not_elaborated (1 + 1)

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Place

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp,

   hq⟩

/-- What doesn't ask is given back. -/
theorem below (n : Nat) : n + 0 = n := rfl

def pos : Nat := my_pos
#print pos
def macroPos : Nat := macro_pos
#print macroPos
def range : Nat := my_range
#print range
def info : Nat := info_pos
#print info
def made : Nat := made_pos
#print made
def raw : Nat := abc raw_pos
#print raw
def rawText : String := abc raw_text
#print rawText
def size : Nat := text_size
#print size
def shown : String := repr_of here
#print shown
cmd_pos
#print cmdPos
def tactic : Nat := by exact_pos
#print tactic
theorem inProof : ∃ n : Nat, n = n := ⟨my_pos, rfl⟩
#print inProof
def parsed : Nat := here_i_am
#print parsed
open Lean in
#eval show Lean.MetaM Nat from do return (← Lean.getRef).getPos?.get!.byteIdx
open Lean in
#eval show Lean.MetaM Nat from do return ((← findDeclarationRanges? `below).map (·.range.pos.line)).getD 0

keeps abc
asks
keeps_messages #check 1
asks
keeps_range below
asks
lines_of #check 1
asks
range_of below
asks
all_ranges
asks
/-! some text -/
docs
asks
infos_of def f : Nat := 1
asks
@[keeps_stx] def f₁ : Nat := 1
@[keeps_pos] def f₂ : Nat := 1
asks_attr f₁
asks_attr f₂

def projected : Nat := abc proj_pos
#print projected
def annotated : Nat := mdata_pos
asks_mdata annotated
format_of def g : Nat := 1
asks
json_of #check 1
asks
string_of #check 1
asks
range_repr below
asks
range_expr below
#print rangeOf
theorem unknown : 1 = 2 := by exact not_there
sorry_at unknown
sources
#print theSize
set_option pp.raw true in
set_option pp.raw.showInfo true in
example : Nat := not_elaborated (1 + 1)

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Place

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

/-- What doesn't ask is given back. -/
theorem below (n : Nat) : n + 0 = n := rfl

def pos : Nat := my_pos
#print pos
def macroPos : Nat := macro_pos
#print macroPos
def range : Nat := my_range
#print range
def info : Nat := info_pos
#print info
def made : Nat := made_pos
#print made
def raw : Nat := abc raw_pos
#print raw
def rawText : String := abc raw_text
#print rawText
def size : Nat := text_size
#print size
def shown : String := repr_of here
#print shown
cmd_pos
#print cmdPos
def tactic : Nat := by exact_pos
#print tactic
theorem inProof : ∃ n : Nat, n = n := ⟨my_pos, rfl⟩
#print inProof
def parsed : Nat := here_i_am
#print parsed
open Lean in
#eval show Lean.MetaM Nat from do return (← Lean.getRef).getPos?.get!.byteIdx
open Lean in
#eval show Lean.MetaM Nat from do return ((← findDeclarationRanges? `below).map (·.range.pos.line)).getD 0

keeps abc
asks
keeps_messages #check 1
asks
keeps_range below
asks
lines_of #check 1
asks
range_of below
asks
all_ranges
asks
/-! some text -/
docs
asks
infos_of def f : Nat := 1
asks
@[keeps_stx] def f₁ : Nat := 1
@[keeps_pos] def f₂ : Nat := 1
asks_attr f₁
asks_attr f₂

def projected : Nat := abc proj_pos
#print projected
def annotated : Nat := mdata_pos
asks_mdata annotated
format_of def g : Nat := 1
asks
json_of #check 1
asks
string_of #check 1
asks
range_repr below
asks
range_expr below
#print rangeOf
theorem unknown : 1 = 2 := by exact not_there
sorry_at unknown
sources
#print theSize
set_option pp.raw true in
set_option pp.raw.showInfo true in
example : Nat := not_elaborated (1 + 1)

theorem last (n : Nat) : n + 0 = n := rfl
