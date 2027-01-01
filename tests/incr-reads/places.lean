-- spec 043 FR30: a command whose code asks where something stands in the file has that in its recording, by whatever way it
-- asks: a function of Lean's, which slean has in Rust, the fields by themselves, a syntax shown with its places, alone or in
-- something else, a message, a declaration's range, an info tree. Each `-- reads:` line says so of the command after it (`a
-- place`), or that it asks for none (`no place`): that one is given back wherever it stands.
import Lean
import Lake
open Lean Elab Command Meta

/-- Asks `f` about the word `w`. (What it says isn't shown: a message asks for its own place, and `#eval` takes the output for
itself, which is a read, too.) -/
unsafe def askThe (f : Name) (w : Syntax) : CommandElabM Unit := do
  let f ← liftCoreM <| evalConst (Syntax → CommandElabM String) f
  discard <| f w
@[implemented_by askThe] opaque ask (f : Name) (w : Syntax) : CommandElabM Unit
elab "ask " f:ident w:ident : command => ask f.getId w

theorem below : 1 = 1 := rfl
def ranges : CommandElabM DeclarationRanges := do
  let some r := declRangeExt.find? (← getEnv) `below | throwError "none"
  return r
def message (w : Syntax) : Message := { fileName := "x", pos := ⟨2, 5⟩, data := .ofSyntax w }
def attributes (w : Syntax) : KVMap := KVMap.empty.insert `x (.ofSyntax w)
/-- An application as an elaborator makes it at `w`: with no place of its own but that one. -/
def applied (w : Syntax) : Term :=
  let f : Term := ⟨.ident (SourceInfo.fromRef w) "f".toRawSubstring `f []⟩
  ⟨.node (SourceInfo.fromRef w) ``Parser.Term.app #[f, .node .none `null #[f]]⟩
partial def tags : Std.Format → List Nat
  | .tag n f => n :: tags f
  | .append a b => tags a ++ tags b
  | .group f _ => tags f
  | .nest _ f => tags f
  | _ => []
partial def firstTag : Widget.TaggedText (Nat × Nat) → Option Nat
  | .tag (n, _) _ => some n
  | .append a => a.toList.findSome? firstTag
  | .text _ => none
structure Tags where
  tags : List Nat := []
instance : Std.Format.MonadPrettyFormat (StateM Tags) where
  pushOutput _ := pure ()
  pushNewline _ := pure ()
  currColumn := pure 0
  startTag n := modify fun s => { tags := n :: s.tags }
  endTags _ := pure ()
instance : Lake.MonadLog (StateT (Array Lake.LogEntry) BaseIO) := ⟨fun e => modify (·.push e)⟩

/-! By Lean's functions. -/

def startOf (w : Syntax) : CommandElabM String := do return s!"{w.getPos?.map (·.byteIdx)}"
-- reads: a place
ask startOf abc

def endOf (w : Syntax) : CommandElabM String := do return s!"{w.getTailPos?.map (·.byteIdx)}"
-- reads: a place
ask endOf abc

def rangeOf (w : Syntax) : CommandElabM String := do return s!"{w.getRange?.map (·.stop.byteIdx)}"
-- reads: a place
ask rangeOf abc

def withTrailing (w : Syntax) : CommandElabM String := do
  return s!"{w.getRangeWithTrailing?.map (·.stop.byteIdx)} {w.getTrailingTailPos?.map (·.byteIdx)}"
-- reads: a place
ask withTrailing abc

def textOf (w : Syntax) : CommandElabM String := do return s!"{w.getSubstring?.map (·.startPos.byteIdx)}"
-- reads: a place
ask textOf abc

def sameInfo (w : Syntax) : CommandElabM String := do return s!"{w.getHeadInfo == .synthetic ⟨5⟩ ⟨8⟩}"
-- reads: a place
ask sameInfo abc

def withInfo (w : Syntax) : CommandElabM String := do return s!"{w.eqWithInfo (.ident .none "abc".toRawSubstring `abc [])}"
-- reads: a place
ask withInfo abc

def refPos (_ : Syntax) : CommandElabM String := do return s!"{(← getRefPos).byteIdx}"
-- reads: a place
ask refPos abc

def refPosition (_ : Syntax) : CommandElabM String := do return s!"{(← getRefPosition).line}"
-- reads: a place
ask refPosition abc

def fileText (_ : Syntax) : CommandElabM String := do return s!"{(← getFileMap).source.length}"
-- reads: a place
ask fileText abc

def command (_ : Syntax) : CommandElabM String := do return s!"{(← read).cmdPos.byteIdx}"
-- reads: a place
ask command abc

def components (w : Syntax) : CommandElabM String := do return s!"{w.identComponents.map (·.getPos?.map (·.byteIdx))}"
-- reads: a place
ask components abc

def nameOf (w : Syntax) : CommandElabM String := do return s!"{w} {w.getKind} {w.getId} {w == w} {w.getNumArgs} {w.structEq w}"
-- reads: no place
ask nameOf abc

def made (w : Syntax) : CommandElabM String := do return s!"{(Syntax.mkApp ⟨w⟩ #[⟨w⟩]).raw.getNumArgs}"
-- reads: no place
ask made abc

/-! By the fields. -/

def infoStart (w : Syntax) : CommandElabM String := do
  match w.getHeadInfo with
  | .original _ p .. => return s!"{p.byteIdx}"
  | _ => throwError "none"
-- reads: a place
ask infoStart abc

def infoEnd (w : Syntax) : CommandElabM String := do
  match w with
  | .ident (.original _ _ _ e) .. => return s!"{e.byteIdx}"
  | _ => throwError "none"
-- reads: a place
ask infoEnd abc

def behind (w : Syntax) : CommandElabM String := do
  match w with
  | .ident (.original _ _ s _) .. => return s!"{s.startPos.byteIdx}"
  | _ => throwError "none"
-- reads: a place
ask behind abc

def rawText (w : Syntax) : CommandElabM String := do
  match w with
  | .ident _ s .. => return s!"{([s].map Substring.Raw.stopPos).map (·.byteIdx)}"
  | _ => throwError "none"
-- reads: a place
ask rawText abc

def canonical (w : Syntax) : CommandElabM String := do
  match w with
  | .ident (.original ..) _ n _ => return s!"{n}"
  | _ => throwError "none"
-- reads: no place
ask canonical abc

/-! Shown, alone or in something else. -/

def shown (w : Syntax) : CommandElabM String := do return s!"{repr w}"
-- reads: a place
ask shown abc

def shownTyped (w : Syntax) : CommandElabM String := do return s!"{repr (⟨w⟩ : Ident)}"
-- reads: a place
ask shownTyped abc

def shownInfo (w : Syntax) : CommandElabM String := do return s!"{repr w.getHeadInfo}"
-- reads: a place
ask shownInfo abc

def formatted (w : Syntax) : CommandElabM String := do return s!"{w.formatStx (showInfo := true)}"
-- reads: a place
ask formatted abc

def formattedPlain (w : Syntax) : CommandElabM String := do return s!"{w.formatStx} {format w}"
-- reads: no place
ask formattedPlain abc

def shownInArray (w : Syntax) : CommandElabM String := do return s!"{repr #[w]}"
-- reads: a place
ask shownInArray abc

def shownInOption (w : Syntax) : CommandElabM String := do return s!"{repr (some (w, 1))}"
-- reads: a place
ask shownInOption abc

def shownOrigin (w : Syntax) : CommandElabM String := do return s!"{repr (Origin.stx `a w)}"
-- reads: a place
ask shownOrigin abc

def shownGrindOrigin (w : Syntax) : CommandElabM String := do return s!"{repr (Meta.Grind.Origin.stx `a w)}"
-- reads: a place
ask shownGrindOrigin abc

def shownValue (w : Syntax) : CommandElabM String := do return s!"{repr (DataValue.ofSyntax w)}"
-- reads: a place
ask shownValue abc

def valueText (w : Syntax) : CommandElabM String := do
  return s!"{DataValue.ofSyntax w} {(DataValue.ofSyntax w).str} {DataValue.ofSyntax w == .ofSyntax w}"
-- reads: no place
ask valueText abc

def shownMap (w : Syntax) : CommandElabM String := do return s!"{repr (attributes w)}"
-- reads: a place
ask shownMap abc

def mapText (w : Syntax) : CommandElabM String := do return s!"{attributes w} {attributes w == attributes w}"
-- reads: no place
ask mapText abc

def shownTerm (w : Syntax) : CommandElabM String := do return s!"{repr (Expr.mdata (attributes w) (.bvar 0))}"
-- reads: a place
ask shownTerm abc

def shownRCases (w : Syntax) : CommandElabM String := do
  return s!"{repr (Tactic.RCases.RCasesPatt.tuple .missing [.one w `b, .clear w])}"
-- reads: a place
ask shownRCases abc

def shownMCases (w : Syntax) : CommandElabM String := do return s!"{repr (Parser.Tactic.MCasesPat.tuple [.one ⟨w⟩, .clear])}"
-- reads: a place
ask shownMCases abc

def shownMRefine (w : Syntax) : CommandElabM String := do return s!"{repr (Parser.Tactic.MRefinePat.pure ⟨w⟩)}"
-- reads: a place
ask shownMRefine abc

def shownAttribute (w : Syntax) : CommandElabM String := do
  return s!"{repr (Html.Syntax.AttrView.bool ⟨w⟩)} {repr (Html.Syntax.AttrValView.str ⟨w⟩)}"
-- reads: a place
ask shownAttribute abc

def shownTag (w : Syntax) : CommandElabM String := do
  return s!"{repr ({ lt := w, name := ⟨.missing⟩, attrs := #[], gt := .missing } : Html.Syntax.TagView)}"
-- reads: a place
ask shownTag abc

def shownInterpolation (w : Syntax) : CommandElabM String := do
  return s!"{repr ({ openBrace := w, term := ⟨w⟩, closeBrace := .missing } : Html.Syntax.InterpView false)}"
-- reads: a place
ask shownInterpolation abc

def ofADocString (w : Syntax) : CommandElabM String := do
  let doc := Syntax.node .none ``Parser.Command.docComment #[w, .node .none ``Parser.Command.commentBody #[w, w]]
  return s!"{(docStringRange ⟨doc⟩).toOption.map (·.1.byteIdx)}"
-- reads: a place
ask ofADocString abc

def replacementText (w : Syntax) : CommandElabM String := do
  liftCoreM <| DeprecatedSyntax.formatReplacement `term w (mkIdent `xyz) ⟨⟨5⟩, ⟨8⟩⟩
-- reads: a place
ask replacementText abc

/-! What the pretty printer tags its output with is where the syntax that it was given stands. -/

def tagsOf (w : Syntax) : CommandElabM String := do return s!"{tags (← liftCoreM <| PrettyPrinter.ppTerm (applied w))}"
-- reads: a place
ask tagsOf abc

def tagsRendered (w : Syntax) : CommandElabM String := do
  return s!"{(((← liftCoreM <| PrettyPrinter.ppTerm (applied w)).prettyM 80 0 : StateM Tags Unit).run {}).2.tags}"
-- reads: a place
ask tagsRendered abc

def tagsOfText (w : Syntax) : CommandElabM String := do
  return s!"{firstTag (Widget.TaggedText.prettyTagged (← liftCoreM <| PrettyPrinter.ppTerm (applied w)))}"
-- reads: a place
ask tagsOfText abc

def tagsOfAMessage (w : Syntax) : CommandElabM String := do return s!"{tags (← (← addMessageContext m!"x {applied w}").format)}"
-- reads: a place
ask tagsOfAMessage abc

def withoutItsTags (w : Syntax) : CommandElabM String := do return s!"{← liftCoreM <| PrettyPrinter.ppTerm (applied w)}"
-- reads: no place
ask withoutItsTags abc

/-! Of a declaration: a line of its range. (Its columns stay as they are.) -/

def lineOf (_ : Syntax) : CommandElabM String := do return s!"{(← ranges).range.pos.line}"
-- reads: a place
ask lineOf abc

def columnOf (_ : Syntax) : CommandElabM String := do
  return s!"{(← ranges).range.charUtf16} {(← ranges).selectionRange.endCharUtf16}"
-- reads: no place
ask columnOf abc

def shownRanges (_ : Syntax) : CommandElabM String := do return s!"{repr (← ranges)}"
-- reads: a place
ask shownRanges abc

def shownLocation (_ : Syntax) : CommandElabM String := do
  return s!"{repr ({ module := `a, range := (← ranges).range } : DeclarationLocation)}"
-- reads: a place
ask shownLocation abc

def rangesAsTerm (_ : Syntax) : CommandElabM String := do return s!"{toExpr (← ranges)}"
-- reads: a place
ask rangesAsTerm abc

def sameRange (_ : Syntax) : CommandElabM String := do return s!"{decide ((← ranges).range = (← ranges).selectionRange)}"
-- reads: a place
ask sameRange abc

def rangeOfAClient (_ : Syntax) : CommandElabM String := do return s!"{(← ranges).range.toLspRange.start.line}"
-- reads: a place
ask rangeOfAClient abc

def inAnIlean (_ : Syntax) : CommandElabM String := do
  return s!"{(toJson (Lsp.DeclInfo.ofDeclarationRanges (← ranges))).compress}"
-- reads: a place
ask inAnIlean abc

def allRanges (_ : Syntax) : CommandElabM String := do
  return s!"{(declRangeExt.getState (← getEnv)).toList.map fun (n, r) => (n, r.range.pos.line)}"
-- reads: a place
ask allRanges abc

def byALinter (_ : Syntax) : CommandElabM String := do
  let all := ({} : Std.HashMap Name MessageData).insert `below "x"
  (← liftCoreM (Linter.EnvLinter.printWarnings all (useErrorFormat := true))).toString
-- reads: a place
ask byALinter abc

/-! Of a message or an error. -/

def messageText (w : Syntax) : CommandElabM String := do (message w).toString
-- reads: a place
ask messageText abc

def messageJson (w : Syntax) : CommandElabM String := do return s!"{← (message w).toJson}"
-- reads: a place
ask messageJson abc

def messageKept (w : Syntax) : CommandElabM String := do return (← (message w).serialize).toString
-- reads: a place
ask messageKept abc

def messageKeptJson (w : Syntax) : CommandElabM String := do return (toJson (← (message w).serialize)).compress
-- reads: a place
ask messageKeptJson abc

def messageLine (w : Syntax) : CommandElabM String := do return s!"{(message w).pos.line}"
-- reads: a place
ask messageLine abc

def messageEnd (w : Syntax) : CommandElabM String := do return s!"{[message w].map (·.endPos.isSome)}"
-- reads: a place
ask messageEnd abc

-- (who makes the message makes its place, and that counts by itself: see below)
def messageData (w : Syntax) : CommandElabM String := do return s!"{← (message w).data.toString} {(message w).fileName}"
-- reads: a place
ask messageData abc

def messageDataOfAnothers (_ : Syntax) : CommandElabM String := do
  return s!"{← (default : Message).data.toString} {(default : Message).fileName}"
-- reads: no place
ask messageDataOfAnothers abc

def nested (w : Syntax) : CommandElabM String := do
  try throwErrorAt w "x" catch e => withRef .missing do (← nestedExceptionToMessageData e).toString
-- reads: a place
ask nested abc

def errorsPlace (w : Syntax) : CommandElabM String := do
  try throwErrorAt w "x" catch e => return s!"{e.getRef.getPos?.map (·.byteIdx)}"
-- reads: a place
ask errorsPlace abc

def errorsText (w : Syntax) : CommandElabM String := do liftCoreM do try throwErrorAt w "x" catch e => e.toMessageData.toString
-- reads: no place
ask errorsText abc

/-! By Lake's log. -/

def lakesEntry (w : Syntax) : CommandElabM String := do return (← Lake.LogEntry.ofMessage { message w with data := "y" }).message
-- reads: a place
ask lakesEntry abc

def lakesLog (w : Syntax) : CommandElabM String := do
  let get : StateT (Array Lake.LogEntry) BaseIO Unit := Lake.logMessage { message w with data := "y" }
  return s!"{(← get.run #[]).2.map (·.message)}"
-- reads: a place
ask lakesLog abc

/-! Of an info tree, and of a snapshot. -/

def infoPlace (w : Syntax) : CommandElabM String := do return s!"{(Info.ofFieldRedeclInfo { stx := w }).pos?.map (·.byteIdx)}"
-- reads: a place
ask infoPlace abc

def infoText (w : Syntax) : CommandElabM String := do
  return s!"{← (Info.ofFieldRedeclInfo { stx := w }).format { env := ← getEnv, fileMap := "a".toFileMap, ngen := {}, currNamespace := .anonymous, openDecls := [], options := {}, mctx := {} }}"
-- reads: a place
ask infoText abc

def reporting (w : Syntax) : CommandElabM String := do
  match Language.SnapshotTask.defaultReportingRange (some w) with
  | .some r => return s!"{r.start.byteIdx}"
  | _ => throwError "none"
-- reads: a place
ask reporting abc

def ofATask (w : Syntax) : CommandElabM String := do
  let t : Language.SnapshotTask Nat := { stx? := some w, cancelTk? := none, task := .pure 1 }
  match t.reportingRange with
  | .some r => return s!"{r.start.byteIdx}"
  | _ => throwError "none"
-- reads: a place
ask ofATask abc

/-! What holds a place by itself, without a syntax: an inlay hint, a suggestion, a widget, what a parser notes, a task's range.
(Each field is read in a function of its own, or the compiler would take the value from where it's made.) -/

@[noinline] def dynamicOf (h : InlayHint) : Dynamic := h.toCustomInfo.value
def ofAHint (_ : Syntax) : CommandElabM String := do
  let h : InlayHint := { position := ⟨5⟩, label := .name "x", lctx := {} }
  return s!"{((dynamicOf h).get? InlayHint).map (·.position.byteIdx)}"
-- reads: a place
ask ofAHint abc

def ofAHintsNode (_ : Syntax) : CommandElabM String := do
  let h : InlayHint := { position := ⟨5⟩, label := .name "x", lctx := {} }
  return s!"{(InlayHint.ofCustomInfo? h.toCustomInfo).map (·.position.byteIdx)}"
-- reads: a place
ask ofAHintsNode abc

@[noinline] def dynamicOfSuggestion (i : Tactic.TryThis.TryThisInfo) : Dynamic := .mk i
def ofASuggestion (_ : Syntax) : CommandElabM String := do
  let i : Tactic.TryThis.TryThisInfo := { edit := { range := ⟨⟨1, 2⟩, ⟨1, 3⟩⟩, newText := "x" }, codeActionTitle := "", suggestion := "x" }
  return s!"{((dynamicOfSuggestion i).get? Tactic.TryThis.TryThisInfo).map (·.edit.range.start.line)}"
-- reads: a place
ask ofASuggestion abc

def ofAnotherDynamic (_ : Syntax) : CommandElabM String := do
  return s!"{((Dynamic.mk ({} : LocalContext)).get? LocalContext).map (·.decls.size)}"
-- reads: no place
ask ofAnotherDynamic abc

@[noinline] def propsOf (w : Widget.WidgetInstance) : Json := (w.props.run {}).1
def ofAWidget (_ : Syntax) : CommandElabM String := do return (propsOf { id := `x, javascriptHash := 5, props := pure .null }).compress
-- reads: a place
ask ofAWidget abc

def ofASuggestionsWidget (_ : Syntax) : CommandElabM String := do
  return (propsOf { id := `x, javascriptHash := Hint.textInsertionWidget.javascriptHash, props := pure .null }).compress
-- reads: a place
ask ofASuggestionsWidget abc

@[noinline] def savedPlace (c : Parser.CacheableParserContext) : Option String.Pos.Raw := c.savedPos?
def ofAParsersNote (_ : Syntax) : CommandElabM String := do return s!"{(savedPlace { prec := 0, savedPos? := some ⟨5⟩ }).map (·.byteIdx)}"
-- reads: a place
ask ofAParsersNote abc
def ofNoNote (_ : Syntax) : CommandElabM String := do return s!"{(savedPlace { prec := 0 }).map (·.byteIdx)}"
-- reads: no place
ask ofNoNote abc

@[noinline] def tokenStart (t : Parser.TokenCacheEntry) : Nat := t.startPos.byteIdx
def ofAToken (w : Syntax) : CommandElabM String := do return s!"{tokenStart { startPos := ⟨5⟩, stopPos := ⟨6⟩, token := w }}"
-- reads: a place
ask ofAToken abc

@[noinline] def tokenEnd (t : Parser.TokenCacheEntry) : Nat := t.stopPos.byteIdx
def ofATokensEnd (w : Syntax) : CommandElabM String := do return s!"{tokenEnd { startPos := ⟨5⟩, stopPos := ⟨6⟩, token := w }}"
-- reads: a place
ask ofATokensEnd abc

@[noinline] def messagesOf (s : Macro.State) : Nat := s.traceMsgs.length
def ofAMacrosState (_ : Syntax) : CommandElabM String := do return s!"{messagesOf default}"
-- reads: no place
ask ofAMacrosState abc

@[noinline] def askedAt (k : Parser.ParserCacheKey) : Nat := k.pos.byteIdx
def ofAKeptQuestion (_ : Syntax) : CommandElabM String := do return s!"{askedAt { prec := 0, parserName := `x, pos := ⟨5⟩ }}"
-- reads: a place
ask ofAKeptQuestion abc

@[noinline] def answeredAt (e : Parser.ParserCacheEntry) : Nat := e.newPos.byteIdx
def ofAKeptAnswer (_ : Syntax) : CommandElabM String := do
  return s!"{answeredAt { stx := .missing, lhsPrec := 0, newPos := ⟨5⟩, errorMsg := none }}"
-- reads: a place
ask ofAKeptAnswer abc

@[noinline] def errorsOf (s : Parser.ParserState) : Nat := s.recoveredErrors.size
def ofARecoveredError (_ : Syntax) : CommandElabM String := do
  let s := Parser.mkParserState "abc"
  return s!"{errorsOf { s with recoveredErrors := #[(⟨5⟩, s.stxStack, {})] }}"
-- reads: a place
ask ofARecoveredError abc
def ofNoError (_ : Syntax) : CommandElabM String := do return s!"{errorsOf (Parser.mkParserState "abc")}"
-- reads: no place
ask ofNoError abc

@[noinline] def taskRange (t : Language.SnapshotTask Nat) : String := match t.reportingRange with
  | .some r => s!"{r.start.byteIdx}"
  | .inherit => "inherit"
  | .skip => "skip"
def ofATasksRange (_ : Syntax) : CommandElabM String := do
  return taskRange { stx? := none, reportingRange := .some ⟨⟨5⟩, ⟨6⟩⟩, cancelTk? := none, task := .pure 1 }
-- reads: a place
ask ofATasksRange abc
def ofATaskWithout (_ : Syntax) : CommandElabM String := do
  return taskRange { stx? := none, reportingRange := .skip, cancelTk? := none, task := .pure 1 }
-- reads: no place
ask ofATaskWithout abc

def ofReferences (_ : Syntax) : CommandElabM String := do
  let (_, r) ← (Linter.UnusedVariables.collectReferences #[] ⟨⟨0⟩, ⟨9⟩⟩ {} |>.run {} : IO _)
  return s!"{r.fvarDefs.size}"
-- reads: a place
ask ofReferences abc

def ofTactics (w : Syntax) : CommandElabM String := do
  let (_, m) ← (Linter.Extra.UnreachableTactic.getTactics {} (fun _ => true) (mkNullNode #[w]) |>.run {} : IO _)
  return s!"{m.size}"
-- reads: a place
ask ofTactics abc

/-! What Lean's own elaborator notes in a term: a recursive call's syntax and its byte, a pattern's syntax. -/

@[noinline] def dataOf : Expr → MData
  | .mdata d _ => d
  | _ => {}
def ofARecursiveCall (w : Syntax) : CommandElabM String := do return s!"{(dataOf (mkRecAppWithSyntax (mkNatLit 1) w)).size}"
-- reads: a place
ask ofARecursiveCall abc

def shownRecursiveCall (w : Syntax) : CommandElabM String := do return toString (mkRecAppWithSyntax (mkNatLit 1) w)
-- reads: a place
ask shownRecursiveCall abc

def ofAPattern (w : Syntax) : CommandElabM String := do return s!"{(dataOf (mkPatternWithRef (mkNatLit 1) w)).size}"
-- reads: a place
ask ofAPattern abc

def ofAnAnnotation (_ : Syntax) : CommandElabM String := do return s!"{(dataOf (mkAnnotation `x (mkNatLit 1))).size}"
-- reads: no place
ask ofAnAnnotation abc

-- reads: a place
def halves (n : Nat) : Nat := if h : n = 0 then 0 else 1 + halves (n / 2)
termination_by n

-- reads: no place
def ups (n m : Nat) : Nat := match n with
  | 0 => m
  | n + 1 => ups n (m + 1)

elab "adds " t:term : command => liftTermElabM do
  let v ← Term.elabTermEnsuringType t (mkConst ``Nat)
  addDecl <| .defnDecl { name := `added, levelParams := [], type := mkConst ``Nat, value := v, hints := .opaque, safety := .safe }
elab tk:"call_here" : term => return mkRecAppWithSyntax (mkNatLit 1) tk
-- reads: a place
set_option Elab.async false in
adds call_here

/-! What a term elaborator, a macro and `panic!` make of it. -/

elab tk:"my_pos" : term => return mkNatLit (tk.getPos?.get!.byteIdx)
macro tk:"macro_pos" : term => return quote (tk.getTailPos?.get!.byteIdx)
elab tk:"mdata_pos" : term => return .mdata (attributes tk) (mkNatLit 0)

-- reads: a place
def byElaborator : Nat := my_pos

-- reads: a place
def byMacro : Nat := macro_pos

-- reads: a place
set_option Elab.async false in
theorem inProof : ∃ n : Nat, n = n := ⟨my_pos, rfl⟩

-- reads: a place
def annotated : Nat := mdata_pos

-- reads: a place
def panics (n : Nat) : Nat := if n = 0 then panic! "x" else n

-- reads: no place
def nothing (n : Nat) : Nat := n + 1

-- reads: no place
#check nothing

/-! By code that makes a place in a text itself: a line of its own numbers, whatever stands there. -/

/-- Shown by a function that the compiler doesn't put in here: else it works out the text, and nobody makes a place. -/
@[noinline] def shownByItself (p : Position) : String := s!"{p}"
def ownPlace (_ : Syntax) : CommandElabM String := do return shownByItself ⟨3, 0⟩
-- reads: a place
ask ownPlace abc

def workedOut (_ : Syntax) : CommandElabM String := do return s!"{(⟨3, 0⟩ : Position)}"
-- reads: no place
ask workedOut abc

def ownPlaceOf (n : Nat) : Position := ⟨n, n + 1⟩
def anothersPlace (w : Syntax) : CommandElabM String := do return s!"{(ownPlaceOf w.getNumArgs).line}"
-- reads: a place
ask anothersPlace abc

@[noinline] def lastLine (r : DeclarationRange) : Nat := r.endPos.line
def ownRange (_ : Syntax) : CommandElabM String := do
  return s!"{lastLine { pos := ⟨1, 0⟩, charUtf16 := 0, endPos := ⟨2, 0⟩, endCharUtf16 := 0 }}"
-- reads: a place
ask ownRange abc

def theSecondLine : Position := ⟨2, 0⟩
def constantPlace (_ : Syntax) : CommandElabM String := do return s!"{theSecondLine.line}"
-- reads: a place
ask constantPlace abc

def nextLine (p : Position) : Position := { p with line := p.line + 1 }
def changedPlace (_ : Syntax) : CommandElabM String := do return s!"{(nextLine (nextLine theSecondLine)).line}"
-- reads: a place
ask changedPlace abc

def nullPlace (_ : Syntax) : CommandElabM String := do return s!"{(default : Position) == default}"
def twoNumbers (_ : Syntax) : CommandElabM String := do return s!"{(⟨1, 2⟩ : Nat × Nat).1}"
-- reads: no place
ask twoNumbers abc

/-! What a command leaves in an option, which the commands below it get; and one that something can be worked out for later has
the options with it. -/

elab "keeps_an_option " w:ident : command => modifyScope fun s => { s with opts := s.opts.set `x (DataValue.ofSyntax w) }
section
-- reads: a place
keeps_an_option abc
-- reads: a place
def withTheOption : Nat := 1
-- reads: no place
#check withTheOption
end
-- reads: no place
set_option maxRecDepth 1000
