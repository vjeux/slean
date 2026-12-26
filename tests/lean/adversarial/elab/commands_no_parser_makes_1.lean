import Lean
import Std
/-!
Commands on syntax that no parser makes. For each kind of syntax that has a command elaborator of Lean's own, one example from Lean's tests, parsed in a place where it may stand; then each part of
it that the elaborator looks at itself is replaced by something else: by nothing, a name, a number, an empty list, itself twice, itself with a part more or less, or under another
kind. What a quotation pattern takes and what it refuses, the messages, and which elaborators the info trees name, all have to be Lean's (spec 023 FR93).
-/
open Lean Elab Command
set_option Elab.async false
set_option maxRecDepth 300
set_option maxHeartbeats 20000
def others (s : Syntax) : List (String × Syntax) := [
  ("missing", .missing), ("a name", mkIdent `foo), ("a number", Syntax.mkNumLit "1"), ("an empty list", mkNullNode), ("twice", mkNullNode #[s, s]), ("in a list", mkNullNode #[s]),
  ("one more", s.modifyArgs (·.push (mkIdent `foo))), ("one fewer", s.modifyArgs (·.pop)), ("another kind", match s with | .node i _ a => .node i `foo.bar a | s => mkNode `foo.bar #[s])]
/-- The kinds that an elaborator is registered for. -/
def elaborated : CommandElabM NameSet := do
  let env ← getEnv
  let add {γ} [Inhabited γ] (s : NameSet) (a : KeyedDeclsAttribute γ) : NameSet := (a.ext.getState env).table.fold (init := s) fun r k _ => r.insert k
  return add (add (add (add (add {} commandElabAttribute) Term.termElabAttribute) Tactic.tacticElabAttribute) Do.doElemElabAttribute) Tactic.Grind.grindTacElabAttribute
/-- The parts that a syntax's own elaborator looks at: none inside a part that has another. -/
partial def paths (kinds : NameSet) (s : Syntax) (p : List Nat := []) : Array (List Nat) :=
  #[p.reverse] ++ (if !p.isEmpty && kinds.contains s.getKind then #[] else (s.getArgs.mapIdx fun i a => if i < 9 then paths kinds a (i :: p) else #[]).flatten)
def put (s : Syntax) (p : List Nat) (r : Syntax) : Syntax := match p with | [] => r | i :: p => s.setArg i (put s[i] p r)
partial def find (k : Name) (text : String) (s : Syntax) (p : List Nat := []) : Option (List Nat) :=
  if s.getKind == k && (s.unsetTrailing.reprint.map (·.trimAscii.copy)) == some text then some p.reverse
  else (List.range s.getNumArgs).findSome? fun i => find k text s[i] (i :: p)
partial def shows (t : InfoTree) (depth := 0) : Array String :=
  if depth > 7 then #[] else match t with
  | .context _ t => shows t depth
  | .node i cs =>
    let here := match i with
      | .ofCommandInfo i => #[s!"c{depth} {i.elaborator}"]
      | .ofTermInfo i => #[s!"t{depth} {i.elaborator} {i.isBinder}"]
      | .ofPartialTermInfo i => #[s!"p{depth} {i.elaborator}"]
      | .ofTacticInfo i => #[s!"T{depth} {i.elaborator} {i.goalsBefore.length} {i.goalsAfter.length}"]
      | .ofMacroExpansionInfo _ => #[s!"m{depth}"]
      | .ofFieldInfo i => #[s!"f{depth} {i.fieldName}"]
      | .ofOptionInfo i => #[s!"o{depth} {i.optionName}"]
      | .ofCompletionInfo _ => #[s!"C{depth}"]
      | .ofCustomInfo _ => #[]
      | _ => #[s!"?{depth}"]
    here ++ (cs.toArray.extract 0 40).flatMap (shows · (depth + 1))
  | .hole _ => #[s!"h{depth}"]
/-- `text`, a syntax of the kind `k` at the column `col`, behind the first of `heads` that a parser takes it after. -/
def goes (k : Name) (heads : List String) (col : Nat) (text : String) : CommandElabM Unit := do
  let st ← get
  let scope := st.scopes.head!
  let kinds ← elaborated
  for head in heads do
    let ictx := Parser.mkInputContext (if head.isEmpty then text else head ++ "\n" ++ "".pushn ' ' (max col 6) ++ text) "f"
    let (stx, _, _) := Parser.parseCommand ictx { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } {} {}
    let some at_ := find k text stx | continue
    IO.println s!"{k}: {text.quote}"
    let node := at_.foldl (·[·]) stx
    for p in paths kinds node do
      let mut seen : Std.HashSet UInt64 := {}
      for (what, r) in others (p.foldl (·[·]) node) do
        set { st with messages := {}, infoState := { enabled := true } }
        try withReader ({ · with fileMap := ictx.fileMap, fileName := "f" }) <| withoutModifyingEnv <| elabCommandTopLevel (put stx (at_ ++ p) r) catch e => logException e
        let s' ← get
        set st
        let ms ← s'.messages.toList.mapM (·.toString)
        let t := s!"{ms} {s'.infoState.trees.toArray.flatMap (shows ·)}"
        let t := if (t.splitOn "maximum ").length > 1 then "a limit" else t
        if !seen.contains (hash t) then IO.println s!"  {p}, {what}: {hash t} {((t.take 160).copy.replace "\n" "⏎")}"
        seen := seen.insert (hash t)
    return
  IO.println s!"not parsed: {k} {text.quote}"
#eval goes `«Lean».«Elab».«Command».«aux_def» [""] 0 "/--"
#eval goes `«Lean».«Elab».«Command».«reprove» [""] 0 "reprove simpleTheorem by rfl"
#eval goes `«Lean».«Parser».«Command».«addDocString» [""] 0 "/-- no dice -/\nadd_decl_doc Nat.add"
#eval goes `«Lean».«Parser».«Command».«assertNotExists» [""] 0 "assert_not_exists FooBarBaz"
#eval goes `«Lean».«Parser».«Command».«assertNotImported» [""] 0 "assert_not_imported Fake.Module"
#eval goes `«Lean».«Parser».«Command».«attribute» [""] 0 "attribute [simp] f"
#eval goes `«Lean».«Parser».«Command».«check» [""] 0 "#check 0"
#eval goes `«Lean».«Parser».«Command».«checkAssertions» [""] 0 "#check_assertions!"
#eval goes `«Lean».«Parser».«Command».«check_failure» [""] 0 "#check_failure 1 + true"
#eval goes `«Lean».«Parser».«Command».«declaration» [""] 0 "def D := I"
#eval goes `«Lean».«Parser».«Command».«deprecatedSyntax» [""] 12 "deprecated_syntax Lean.Parser.Term.show"
#eval goes `«Lean».«Parser».«Command».«deprecated_module» [""] 12 "deprecated_module \"use NewModule instead\""
#eval goes `«Lean».«Parser».«Command».«deriving» [""] 15 "deriving instance Inhabited for I1, D1"
#eval goes `«Lean».«Parser».«Command».«docs_to_verso» [""] 0 "docs_to_verso five"
#eval goes `«Lean».«Parser».«Command».«elab» [""] 0 "@[tactic_alt test]\nelab \"test2\" : tactic => return ()"
#eval goes `«Lean».«Parser».«Command».«elab_rules» [""] 0 "elab_rules : term\n  | `(mdata% $t) => return .mdata {} (← elabTerm t none)"
#eval goes `«Lean».«Parser».«Command».«end» [""] 0 "end A"
#eval goes `«Lean».«Parser».«Command».«eval» [""] 0 "#eval 0"
#eval goes `«Lean».«Parser».«Command».«evalBang» [""] 0 "#eval! f 0"
#eval goes `«Lean».«Parser».«Command».«export» [""] 0 "export One (one)"
#eval goes `«Lean».«Parser».«Command».«grindAnnotated» [""] 0 "grind_annotated \"invalid-date\""
#eval goes `«Lean».«Parser».«Command».«grindPattern» [""] 0 "grind_pattern And.imp_left => a ∧ b"
#eval goes `«Lean».«Parser».«Command».«guardCmd» [""] 0 "#guard 8#4 % 0 = 8"
#eval goes `«Lean».«Parser».«Command».«guardExprCmd» [""] 0 "#guard_expr 2 = 1 + 1"
#eval goes `«Lean».«Parser».«Command».«importPath» [""] 0 "#import_path LawfulMonadLift"
#eval goes `«Lean».«Parser».«Command».«include» [""] 0 "include h"
#eval goes `«Lean».«Parser».«Command».«init_quot» [""] 0 "init_quot"
#eval goes `«Lean».«Parser».«Command».«initialize» [""] 0 "initialize\n  IO.println \"started the program\"\n  ref.modify (· + 20)\n  registerVal \"hello\""
#eval goes `«Lean».«Parser».«Command».«macro» [""] 0 "macro \"foo!\" x:term : term => pure x"
#eval goes `«Lean».«Parser».«Command».«macro_rules» [""] 0 "macro_rules\n| `(ℕ) => `(Nat)"
#eval goes `«Lean».«Parser».«Command».«moduleDoc» [""] 0 "/-! -/"
#eval goes `«Lean».«Parser».«Command».«mutual» [""] 0 "mutual\ndef foo := ()\n\ndef foo := ()\nend"
#eval goes `«Lean».«Parser».«Command».«namespace» [""] 0 "namespace A"
#eval goes `«Lean».«Parser».«Command».«notation» [""] 0 "notation \"~\" a => a+a"
#eval goes `«Lean».«Parser».«Command».«omit» [""] 0 "omit [ToString α]"
#eval goes `«Lean».«Parser».«Command».«open» [""] 0 "open A"
#eval goes `«Lean».«Parser».«Command».«print» [""] 0 "#print R"
#eval goes `«Lean».«Parser».«Command».«printAxioms» [""] 0 "#print axioms A2"
#eval goes `«Lean».«Parser».«Command».«printEqns» [""] 0 "#print eqns ack"
#eval goes `«Lean».«Parser».«Command».«printSig» [""] 0 "#print sig baz"
#eval goes `«Lean».«Parser».«Command».«printTacTags» [""] 0 "#print tactic tags"
#eval goes `«Lean».«Parser».«Command».«recallCmd» [""] 0 "/-- The additive commutativity of natural numbers. -/\nrecall Nat.add_comm (n m : Nat) : n + m = m + n"
#eval goes `«Lean».«Parser».«Command».«recallQuestionCmd» [""] 0 "recall? nonexistent"
#eval goes `«Lean».«Parser».«Command».«recommended_spelling» [""] 0 "/--      Docstring      -/\nrecommended_spelling \"and\" for \"something\" in [«term_☃_», «term_☋_»]"
#eval goes `«Lean».«Parser».«Command».«registerErrorExplanationStx» [""] 4 "/-- -/ register_error_explanation Lean.MacroScoped { summary := \"\", sinceVersion := \"\" }"
#eval goes `«Lean».«Parser».«Command».«registerSymDSimp» [""] 0 "register_sym_dsimp myDSimp where\n  pre  := beta >> match >> zeta >> zeta_delta\n  post := none"
#eval goes `«Lean».«Parser».«Command».«registerSymSimp» [""] 0 "register_sym_simp withSelf where\n  post := ground\n  discharger := self"
#eval goes `«Lean».«Parser».«Command».«register_tactic_tag» [""] 0 "/-- Tactics that are intended to be extensible -/\nregister_tactic_tag extensible \"extensible\""
#eval goes `«Lean».«Parser».«Command».«section» [""] 0 "section A"
#eval goes `«Lean».«Parser».«Command».«set_option» [""] 0 "set_option linter.all 3"
#eval goes `«Lean».«Parser».«Command».«showDeprecatedModules» [""] 0 "#show_deprecated_modules"
#eval goes `«Lean».«Parser».«Command».«syntax» [""] 0 "syntax \"a\" num : term"
#eval goes `«Lean».«Parser».«Command».«syntaxAbbrev» [""] 0 "syntax blockingConsts := \"blocking\" \"[\" ident,* \"]\""
#eval goes `«Lean».«Parser».«Command».«syntaxCat» [""] 0 "/--\n{syntaxCat}`thing`\n-/\ndeclare_syntax_cat thing"
#eval goes `«Lean».«Parser».«Command».«synth» [""] 0 "#synth Coe Nat Int"
#eval goes `«Lean».«Parser».«Command».«tactic_extension» [""] 0 "/-- It tries `simp_all` -/\ntactic_extension my_trivial"
#eval goes `«Lean».«Parser».«Command».«universe» [""] 0 "universe u"
#eval goes `«Lean».«Parser».«Command».«unlock_limits» [""] 0 "unlock_limits"
#eval goes `«Lean».«Parser».«Command».«variable» [""] 0 "variable [i]"
#eval goes `«Lean».«Parser».«Command».«where» [""] 15 "#where"
#eval goes `«Lean».«Parser».«Command».«withExporting» [""] 0 "#with_exporting\n#print instReprPublic"
#eval goes `«Lean».«Parser».«Command».«withWeakNamespace» [""] 0 "with_weak_namespace _root_.Test1\n  #check 1 * 2"
#eval goes `«Lean».«Parser».«cbvSimprocPattern» [""] 0 "cbv_simproc_pattern% Nat.succ _ => wrongType"
#eval goes `«Lean».«Parser».«checkTactic» [""] 0 "#check_tactic @Add.add _ instAddNat a 1 = 4 ~> a = 3 by simp"
#eval goes `«Lean».«Parser».«discrTreeKeyCmd» [""] 0 "#discr_tree_key (∀ {a n : Nat}, bar a (OfNat.ofNat n) = default)"
#eval goes `«Lean».«Parser».«discrTreeSimpKeyCmd» [""] 0 "#discr_tree_simp_key (∀ m : Nat, m > 0 → m ≠ 0)"
#eval goes `«Lean».«Parser».«resetGrindAttrs» [""] 0 "reset_grind_attrs%"
#eval goes `«Lean».«Widget».«showPanelWidgetsCmd» [""] 0 "show_panel_widgets [-helloWidget]"
#eval goes `«Lean».«Widget».«widgetCmd» [""] 0 "#widget helloWidget with { name? := \"lean\" : HelloWidgetProps }"
#eval goes `«Lean».«guardMsgsCmd» [""] 0 "#guard_msgs in\nopen B"
#eval goes `«Lean».«guardPanicCmd» [""] 0 "#guard_panic in\n#check Nat"
#eval goes `«Lean».«reduceCmd» [""] 0 "#reduce 2 = 1 + 1"
#eval goes `«Lean».«runCmd» [""] 0 "run_cmd trace[debug] \"hello\""
#eval goes `«Lean».«runElab» [""] 0 "run_elab do\n  let env ← getEnv\n  for (l, e) in CSimp.ext.getState env |>.map.toList.mergeSort (le := (·.1.lt ·.1)) do\n    if !isNoncomputable env l then\n      IO.println (l, e.toDeclName)"
#eval goes `«Lean».«runMeta» [""] 0 "run_meta do\n  foo 5"
#eval goes `«Lean».«setLibrarySuggestionsCmd» [""] 0 "set_library_suggestions (fun _ _ => pure #[])"
#eval goes `«Lean».«testExternCmd» [""] 0 "test_extern 4 + 5"
