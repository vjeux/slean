import Lean
import Std
/-!
Terms on syntax that no parser makes. For each kind of syntax that has a term elaborator of Lean's own, one example from Lean's tests, parsed in a place where it may stand; then each part of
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
#eval goes `«Lean».«Html».«Syntax».«html%» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 6 "html%{{... #[bold, bold]}y}"
#eval goes `«Lean».«Parser».«Command».«quot» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 55 "`($f:command)"
#eval goes `«Lean».«Parser».«Tactic».«quot» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 74 "`(tactic| $t)"
#eval goes `«Lean».«Parser».«Tactic».«quotSeq» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 14 "`(tactic| apply Nat.succ_lt_succ; decreasing_trivial)"
#eval goes `«Lean».«Parser».«Term».«anonymousCtor» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 10 "⟨⟩"
#eval goes `«Lean».«Parser».«Term».«app» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 10 "h 5"
#eval goes `«Lean».«Parser».«Term».«arrow» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 12 "· → ·"
#eval goes `«Lean».«Parser».«Term».«binop» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 34 "binop% a x y"
#eval goes `«Lean».«Parser».«Term».«binrel» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "binrel% Eq (i, j) (0, 0)"
#eval goes `«Lean».«Parser».«Term».«borrowed» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 20 "@& List Nat"
#eval goes `«Lean».«Parser».«Term».«byTactic» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 23 "by cbv"
#eval goes `«Lean».«Parser».«Term».«cdot» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 13 "."
#eval goes `«Lean».«Parser».«Term».«clear» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 21 "clear% x; x"
#eval goes `«Lean».«Parser».«Term».«completion» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "s."
#eval goes `«Lean».«Parser».«Term».«depArrow» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 22 "(h : p) → q"
#eval goes `«Lean».«Parser».«Term».«do» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 22 "do t; t"
#eval goes `«Lean».«Parser».«Term».«doForward» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 21 "do← pure ()"
#eval goes `«Lean».«Parser».«Term».«dotIdent» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 4 ".A"
#eval goes `«Lean».«Parser».«Term».«doubleQuotedName» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 10 "``f"
#eval goes `«Lean».«Parser».«Term».«dynamicQuot» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 14 "`(term| $a)"
#eval goes `«Lean».«Parser».«Term».«ensureExpectedType» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 0 "ensure_expected_type% \"natural number expected, value\" true"
#eval goes `«Lean».«Parser».«Term».«ensureTypeOf» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 9 "ensure_type_of% y \"invalid reassignment, term\" (y+1)"
#eval goes `«Lean».«Parser».«Term».«explicit» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 7 "@C"
#eval goes `«Lean».«Parser».«Term».«explicitUniv» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 25 "a.{0}"
#eval goes `«Lean».«Parser».«Term».«forall» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 27 "∀ {α}, α"
#eval goes `«Lean».«Parser».«Term».«fun» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 12 "λ _ => ()"
#eval goes `«Lean».«Parser».«Term».«have» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 21 "have x := 0; x + 1"
#eval goes `«Lean».«Parser».«Term».«haveI» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 4 "haveI : Nonempty α := ⟨l[i]⟩\n    l[i]? = some l"
#eval goes `«Lean».«Parser».«Term».«hole» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 25 "_%$x"
#eval goes `«Lean».«Parser».«Term».«inaccessible» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 ".(n+1)"
#eval goes `«Lean».«Parser».«Term».«inferInstanceAs» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 18 "inferInstanceAs (C I)"
#eval goes `«Lean».«Parser».«Term».«leading_parser» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 27 "leading_parser\n  \"#collect \" >> withForbidden \"sep\" termParser >> nonReservedSymbol \"sep\" >> ppSpace >> termParser"
#eval goes `«Lean».«Parser».«Term».«leftact» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 23 "leftact% HAdd.hAdd a b"
#eval goes `«Lean».«Parser».«Term».«let» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 40 "let y := 2; 2"
#eval goes `«Lean».«Parser».«Term».«letI» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 4 "letI n := cur / 3 - 2\n    if n = 0 then acc + cur else go (acc + cur) n"
#eval goes `«Lean».«Parser».«Term».«letMVar» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "let_mvar% ?m := x + 1;\n  ?m + ?m"
#eval goes `«Lean».«Parser».«Term».«let_delayed» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 22 "let_delayed x := 1; x * y"
