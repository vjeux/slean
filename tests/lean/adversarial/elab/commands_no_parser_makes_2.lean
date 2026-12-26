import Lean
import Std
/-!
Commands that Lean's tests have no example of, on syntax that no parser makes. For each kind of syntax that has a command elaborator of Lean's own, one example, parsed in a place where it may stand; then each part of
it that the elaborator looks at itself is replaced by something else: by nothing, a name, a number, an empty list, itself twice, itself with a part more or less, or under another
kind. What a quotation pattern takes and what it refuses, the messages, and which elaborators the info trees name, all have to be Lean's (spec 023 FR93).
-/
open Lean Elab Command
open Lean.PostprocessTraces Lean.Linter Lean.Parser.Command.InternalSyntax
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
#eval goes `«Lean».«Grind».«grindLintSkip» [""] 0 "#grind_lint skip List.append_nil"
#eval goes `«Lean».«Linter».«command_Register_linter_set_:=_» [""] 0 "register_linter_set linter.set.mine := linter.unusedVariables"
#eval goes `«Lean».«Parser».«Command».«InternalSyntax».«end_local_scope» [""] 0 "end_local_scope 1"
#eval goes `«Lean».«Parser».«Command».«binderPredicate» [""] 0 "/-- A text. -/\n@[simp] local binder_predicate (name := foo) (priority := 100) x \" >> \" y:term => `($x > $y)"
#eval goes `«Lean».«Parser».«Command».«dumpAsyncEnvState» [""] 0 "#dump_async_env_state"
#eval goes `«Lean».«Parser».«Command».«exit» [""] 0 "#exit"
#eval goes `«Lean».«Parser».«Command».«genInjectiveTheorems» [""] 0 "gen_injective_theorems% Nat"
#eval goes `«Lean».«Parser».«Command».«import» [""] 0 "import"
#eval goes `«Lean».«Parser».«Command».«initGrindNorm» [""] 0 "init_grind_norm Nat.add_zero | Nat.zero_add"
#eval goes `«Lean».«Parser».«Command».«registerTryTactic» [""] 0 "/-- A text. -/\nregister_try?_tactic (priority := 500) rfl"
#eval goes `«Lean».«Parser».«Tactic».«normCastAddElim» [""] 0 "norm_cast_add_elim Nat.cast_inj"
#eval goes `«Lean».«Parser».«cbvSimprocPatternBuiltin» [""] 0 "builtin_cbv_simproc_pattern% _ + 0 => foo"
#eval goes `«Lean».«Parser».«checkTacticFailure» [""] 0 "#check_tactic_failure True by exact 1"
#eval goes `«Lean».«Parser».«simprocPattern» [""] 0 "simproc_pattern% _ + 0 => foo"
#eval goes `«Lean».«Parser».«simprocPatternBuiltin» [""] 0 "builtin_simproc_pattern% _ + 0 => foo"
#eval goes `«Lean».«PostprocessTraces».«postprocessStoredTracesCmd» [""] 0 "#postprocess_traces foo pure"
#eval goes `«Lean».«PostprocessTraces».«postprocessTracesCmd» [""] 0 "postprocess_traces pure in\nexample : Inhabited (List Nat) := inferInstance"
#eval goes `«Lean».«PostprocessTraces».«storeTracesAsCmd» [""] 0 "store_traces_as foo in\nexample : Inhabited (List Nat) := inferInstance"
