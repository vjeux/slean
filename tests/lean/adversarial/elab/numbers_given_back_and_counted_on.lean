/-
Numbers of any size in functions that take one from a structure, count on from it or give it back (spec 002 FR35): the values
around 2^63 and 2^64 that only a program makes.
-/
module
public meta import Lean
meta import all Lean.Expr
meta import all Lean.Environment
meta import all Lean.EnvExtension
meta import all Lean.Elab.AssertExists
meta import all Lean.LocalContext
meta import all Lean.Data.PersistentArray
meta import all Lean.Compiler.LCNF.ToExpr
meta import all Lean.Meta.IndPredBelow
meta import all Lean.Compiler.LCNF.PassManager
meta import all Lean.PrettyPrinter.Parenthesizer
meta import all Lean.DocString.Parser
meta import all Init.Prelude
meta import all Lean.AuxRecursor
meta import all Lean.Elab.PatternVar
meta import all Lean.Elab.MutualDef
open Lean Meta

meta def word := 2 ^ 64
meta def edges := [0, 1, 2 ^ 63 - 1, 2 ^ 63, word - 2, word - 1, word, word + 1, 2 ^ 70]

/-- The index of a motive. -/
meta def ctx (i : Nat) : IndPredBelow.Context :=
  { levelParams := [], largeElim := false, params := #[], motives := #[], motiveToIdx := ({} : FVarIdMap Nat).insert ⟨`motive⟩ i
    minors := #[], recNames := #[], belowNames := #[], brecOnNames := #[] }
#eval edges.map fun i => IndPredBelow.isIH (.app (.fvar ⟨`motive⟩) (.fvar ⟨`x⟩)) (ctx i)
#eval IndPredBelow.isIH (.fvar ⟨`x⟩) (ctx 1)

-- The modules on the way from one whose index is another number than its place.
#eval show CoreM Unit from do
  let env ← getEnv
  for i in edges do
    let header := { env.header with moduleName2Idx := env.header.moduleName2Idx.insert `Init.Prelude i }
    let env := { env with base := env.base.map fun k => { k with header } }
    IO.println s!"importPath from {i}: {decide ((env.importPath `Init.Prelude).size > 0)}"

/-- Parts of local contexts whose arrays say another size than they have. -/
meta def decls (size tailOff : Nat) (ns : List Name) : PersistentArray (Option LocalDecl) :=
  { root := .node #[], tail := (ns.map fun n => if n == `none then none else some (.cdecl 0 ⟨n⟩ n (.sort 0) .default .default)).toArray, size, tailOff }
#eval show CoreM Unit from do
  let arrays := [("whole", decls 2 0 [`a, `b]), ("no size", decls 0 0 [`a, `b]), ("one hidden", decls 1 0 [`a, `b]),
    ("far out", decls (word + 2) word [`a, `b]), ("with none", decls 3 0 [`a, `none, `b])]
  for (n₁, a₁) in arrays do
    for (n₂, a₂) in arrays do
      let places := if n₁ == "far out" || n₂ == "far out" then [(word, word), (word + 1, word), (word, word + 1), (word + 2, word + 2)] else [(0, 0), (1, 0), (0, 1), (1, 1), (5, 0), (word, word)]
      let ok := places.filter fun (i, j) => (i ≥ a₁.tailOff || i ≥ a₁.size) && (j ≥ a₂.tailOff || j ≥ a₂.size)
      IO.println s!"{n₁} in {n₂}: {ok.map fun (i, j) => LocalContext.isSubPrefixOfAux a₁ a₂ #[.fvar ⟨`c⟩] i j}"

-- A variable's level and the offset.
#eval show CoreM Unit from do
  for (level, offset) in [(0, 1), (3, 5), (word - 1, word), (word, word + 1), (word + 5, word + 9), (2 ^ 63, 2 ^ 63 + 2), (word, 3)] do
    let m : Compiler.LCNF.ToExpr.LevelMap := ({} : FVarIdMap Nat).insert ⟨`x⟩ level
    let y : Compiler.LCNF.LetDecl .pure := { fvarId := ⟨`y⟩, binderName := `y, type := .const `T [], value := .fvar ⟨`x⟩ #[] }
    let (e, m) := (Compiler.LCNF.Code.toExprM (.let y (.jmp ⟨`x⟩ #[.fvar ⟨`y⟩]))).run offset |>.run m
    IO.println s!"level {level}, offset {offset}: {repr e} {m.toList.map fun (f, l) => (f.name, l)}"

-- Three that count on from a number, take one off or say it.
#eval show CoreM Unit from do
  for (lowest, highest) in [(0, 2), (word - 1, word + 1), (word, word), (2 ^ 63 - 1, 2 ^ 63), (3, 1)] do
    let pass (occurrence : Nat) : Compiler.LCNF.Pass := { name := `here, occurrence, phase := .base, run := pure }
    let named (n : Nat) : Compiler.LCNF.PassInstaller := { phase := .base, install := fun ps => return ps.push { pass n with name := .num `for n } }
    let ps ← (Compiler.LCNF.PassInstaller.withEachOccurrence .base `here named).install #[pass lowest, pass highest]
    IO.println s!"occurrences {lowest} to {highest}: {ps.map (·.name)}"
#eval show CoreM Unit from do
  let parent := mkNullNode #[mkNode `a #[], mkNode `b #[], mkNode `c #[]]
  for (idx, offset) in [(2, 1), (0, 0), (0, 5), (word + 1, word), (word, word - 1), (word + 2, 2 ^ 63), (word, word + 1)] do
    let st : PrettyPrinter.Parenthesizer.State := { stxTrav := { cur := .missing, parents := #[parent], idxs := #[idx] } }
    try discard <| ((PrettyPrinter.Parenthesizer.parserOfStack.parenthesizer offset).run { cat := .anonymous }).run st
    catch e => IO.println s!"parserOfStack {idx} - {offset}: {← e.toMessageData.toString}"
meta def emphasis : Doc.Parser.InlineCtxt → Parser.ParserFn := by first | exact Doc.Parser.emphFn | exact Doc.Parser.emph
#eval show CoreM Unit from do
  let env ← getEnv
  for depth in [0, 1, 2, 3, 2 ^ 63 - 1, 2 ^ 63, word, word + 7] do
    for text in ["_a_ b", "a", "__a__ b", "___a"] do
      let s := (emphasis { emphDepth := some depth }).run (Parser.mkInputContext text "file") { env, options := {} } {} (Parser.mkParserState text)
      IO.println s!"{text} in {depth}: {s.pos} {s.allErrors.map fun (pos, _, e) => (pos, toString e)}"

-- Two numbers compared: a parameter's index and how many parameters there are.
#eval edges.flatMap fun n => [n - 1, n, n + 1].filterMap fun i =>
  let ctor : ConstructorVal := { name := `c, levelParams := [], type := .sort 0, induct := `I, cidx := 0, numParams := n, numFields := 1, isUnsafe := false }
  let ctx : Elab.Term.CollectPatternVars.Context := { funId := ⟨.missing⟩, explicit := false, ellipsis := false, paramDecls := #[], paramDeclIdx := i, namedArgs := #[], args := [], ctorVal? := some ctor }
  if Elab.Term.CollectPatternVars.isNextArgAccessible ctx == decide (i ≥ n) then none else some (i, n)

-- What a macro counts on from: a position, a macro scope. And a `casesOn` of an inductive type with that many parameters or indices.
meta def macroContext : Macro.Context := { quotContext := `q, currMacroScope := 1, ref := .missing, methods := default }
#eval show CoreM Unit from do
  for at' in edges do
    let field := Syntax.ident (.original "".toRawSubstring ⟨2⟩ { str := "ab  ", startPos := ⟨2⟩, stopPos := ⟨4⟩ } ⟨4⟩) "ab".toRawSubstring `ab []
    let tk := Syntax.atom (.synthetic ⟨at'⟩ ⟨at' + 5⟩) "where"
    let stx := mkNode ``Parser.Command.whereStructInst #[tk, mkNode ``Parser.Term.structInstFields #[mkNullNode #[field]], mkNullNode]
    match Elab.Term.expandWhereStructInst stx macroContext { macroScope := 5 } with
    | .ok s _ => IO.println s!"where at {at'}: {repr (s.getPos? false)} {repr (s.getTailPos? false)}"
    | .error _ _ => IO.println s!"where at {at'}: error"
#eval show CoreM Unit from do
  let alts := mkNode ``Parser.Term.matchAlts #[mkNullNode #[mkNode ``Parser.Term.matchAlt #[mkAtom "|", mkNullNode #[mkNullNode #[mkIdent `a]], mkAtom "=>", mkIdent `b]]]
  for macroScope in edges do
    match Elab.Term.expandMatchAltsIntoMatch .missing alts true macroContext { macroScope } with
    | .ok s st => IO.println s!"macro scope {macroScope}: {st.macroScope} {s.getKind}"
    | .error _ st => IO.println s!"macro scope {macroScope}: error {st.macroScope}"
meta def inductives (consts : ConstMap) (info : ConstantInfo) : ConstMap := by first
  | exact { consts with map₁ := consts.map₁.insert info.name info }
  | exact consts.insert info.name info
meta class Matcher where
  match? (e : Expr) (alsoCasesOn : Bool) : CoreM (Option MatcherApp)
meta instance held : Matcher := ⟨fun e alsoCasesOn => matchMatcherApp? e alsoCasesOn⟩
@[noinline, nospecialize] meta def matcher (m : Matcher) := m.match?
#eval show CoreM Unit from do
  for (numParams, numIndices) in [(0, 0), (1, 0), (2, 0), (word - 2, 0), (word - 1, 0), (word, 0), (0, word - 2), (0, word), (2 ^ 63, 2 ^ 63 - 1), (word - 3, 1), (word, word)] do
    let info := ConstantInfo.inductInfo { name := `I, levelParams := [], type := .sort 0, numParams, numIndices, all := [`I], ctors := [], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
    let env := markAuxRecursor (← getEnv) `I.casesOn
    withEnv { env with base := env.base.map fun k => { k with constants := inductives k.constants info } } do
      let r ← matcher held (mkAppN (.const `I.casesOn []) #[.sort 0, .sort 1, .sort 2]) true
      IO.println s!"casesOn of {numParams} parameters, {numIndices} indices: {r.map fun a => (a.numParams, a.numDiscrs, a.params.size, a.discrs.size, a.remaining.size)}"
