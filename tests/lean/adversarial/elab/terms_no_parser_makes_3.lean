import Lean
import Std
/-!
Terms that Lean's tests have no example of, on syntax that no parser makes. For each kind of syntax that has a term elaborator of Lean's own, one example, parsed in a place where it may stand; then each part of
it that the elaborator looks at itself is replaced by something else: by nothing, a name, a number, an empty list, itself twice, itself with a part more or less, or under another
kind. What a quotation pattern takes and what it refuses, the messages, and which elaborators the info trees name, all have to be Lean's (spec 023 FR93).
-/
open Lean Elab Command
open Lean.Elab.Tactic.Ext Lean.Order Std.Do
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
#eval goes `«Lean».«Parser».«Sym».«DSimp».«dsimprocParen» ["register_sym_dsimp foo where\n  pre := "] 2 "(ground)"
#eval goes `«Lean».«Parser».«Sym».«DSimp».«orElse» ["register_sym_dsimp foo where\n  pre := "] 2 "ground <|> beta"
#eval goes `«Lean».«Parser».«Term».«binop_lazy» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :="] 2 "binop_lazy% HOrElse.hOrElse (some x) (some y)"
#eval goes `«Lean».«Parser».«Term».«binrel_no_prop» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :="] 2 "binrel_no_prop% BEq.beq x y"
#eval goes `«Lean».«Parser».«Term».«contractEPosts» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :="] 2 "contract_eposts% x"
#eval goes `«Lean».«Parser».«Term».«debugAssert» ["example (x y a b : Nat) : Nat :="] 2 "debug_assert! x = y; x"
#eval goes `«Lean».«Parser».«Term».«declName» ["example (x : Nat) : Lean.Name :="] 2 "decl_name%"
#eval goes `«Lean».«Parser».«Term».«defaultOrOfNonempty» ["example (x y a b : Nat) : Nat :="] 2 "default_or_ofNonempty% unsafe"
#eval goes `«Lean».«Parser».«Term».«doDebugAssert» ["example (x y : Nat) : IO Unit := do"] 6 "debug_assert! x = y"
#eval goes `«Lean».«Parser».«Term».«elabToSyntax» ["example (x : Nat) : Nat :="] 2 "elabToSyntax% 1"
#eval goes `«Lean».«Parser».«Term».«forInMacro» ["example (x y : Nat) : Id Nat :="] 2 "for_in% [1, 2] x (fun a b => pure (.yield (a + b)))"
#eval goes `«Lean».«Parser».«Term».«forInMacro'» ["example (x y : Nat) : Id Nat :="] 2 "for_in'% [1, 2] x (fun a _ b => pure (.yield (a + b)))"
#eval goes `«Lean».«Parser».«Term».«let_tmp» ["example (x y a b : Nat) : Nat :="] 2 "let_tmp z := x; z + y"
#eval goes `«Lean».«Parser».«Term».«noErrorIfUnused» ["example (x y a b : Nat) : Nat :="] 2 "no_error_if_unused% x"
#eval goes `«Lean».«Parser».«Term».«rightact» ["example (x y a b : Nat) : Nat :="] 2 "rightact% HPow.hPow x y"
#eval goes `«Lean».«Parser».«Term».«showTermElabImpl» ["example (x y a b : Nat) : Nat :="] 2 "show_term_elab x + y"
#eval goes `«Lean».«Parser».«Term».«trailing_parser» ["example (x : Nat) : Lean.Parser.TrailingParser :="] 2 "trailing_parser:10:11 \"x\""
#eval goes `«Lean».«Parser».«Term».«unop» ["example (x : Int) : Int :="] 2 "unop% Neg.neg x"
#eval goes `«Lean».«Parser».«Term».«waitIfContainsMVar» ["example (x y a b : Nat) : Nat :="] 2 "wait_if_contains_mvar% ?m; x"
#eval goes `«Lean».«Parser».«Term».«waitIfTypeContainsMVar» ["example (x y a b : Nat) : Nat :="] 2 "wait_if_type_contains_mvar% ?m; x"
#eval goes `«Lean».«Parser».«Term».«withDeclName» ["example (x y a b : Nat) : Nat :="] 2 "with_decl_name% foo x"
#eval goes `«Lean».«modCast» ["example (h : 1 = 1) : 1 = 1 :="] 2 "mod_cast h"
#eval goes `«Std».«Do».«triple» ["example (x : StateM Nat Nat) : Prop :="] 2 "⦃fun _ => ⌜True⌝⦄ x ⦃⇓ _ => ⌜True⌝⦄"
