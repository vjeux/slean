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
#eval goes `«Lean».«Parser».«Term».«let_fun» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 8 "let_fun x := 1; x"
#eval goes `«Lean».«Parser».«Term».«letrec» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "let rec aux (x : Nat) : Nat := x + 1\n  rfl"
#eval goes `«Lean».«Parser».«Term».«logNamedErrorAtMacro» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "logNamedErrorAt (← getRef) lean.bar m!\"Logged error with ref\""
#eval goes `«Lean».«Parser».«Term».«logNamedErrorMacro» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "logNamedError lean.bar m!\"Logged error\""
#eval goes `«Lean».«Parser».«Term».«logNamedWarningAtMacro» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "logNamedWarningAt (← getRef) lean.bar m!\"Logged warning with ref\""
#eval goes `«Lean».«Parser».«Term».«logNamedWarningMacro» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "logNamedWarning lean.bar m!\"Logged warning\""
#eval goes `«Lean».«Parser».«Term».«match» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 7 "match 1 with | x => x + 1"
#eval goes `«Lean».«Parser».«Term».«namedPattern» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 12 "ys@(y :: [])"
#eval goes `«Lean».«Parser».«Term».«nestedAction» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 16 "←f"
#eval goes `«Lean».«Parser».«Term».«noImplicitLambda» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 9 "no_implicit_lambda% (have : _ := 1; ?_)"
#eval goes `«Lean».«Parser».«Term».«nofun» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "nofun"
#eval goes `«Lean».«Parser».«Term».«noindex» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 30 "no_index (OfNat.ofNat <| nat_lit 2)"
#eval goes `«Lean».«Parser».«Term».«nomatch» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "nomatch f x, h.1"
#eval goes `«Lean».«Parser».«Term».«omission» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 22 "⋯"
#eval goes `«Lean».«Parser».«Term».«open» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 54 "open Classical in if Type = Type then 0 else 0"
#eval goes `«Lean».«Parser».«Term».«panic» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 17 "panic! s!\"expected 5 callbacks, got {n}\""
#eval goes `«Lean».«Parser».«Term».«pipeCompletion» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 20 "id f |>."
#eval goes `«Lean».«Parser».«Term».«pipeProj» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 22 "x |>.add 2"
#eval goes `«Lean».«Parser».«Term».«precheckedQuot» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 10 "``(fun x => x)"
#eval goes `«Lean».«Parser».«Term».«privateDecl» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 37 "private_decl% privVal"
#eval goes `«Lean».«Parser».«Term».«proj» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 118 "·.2"
#eval goes `«Lean».«Parser».«Term».«prop» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 10 "Prop"
#eval goes `«Lean».«Parser».«Term».«quot» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 13 "`(0)"
#eval goes `«Lean».«Parser».«Term».«quotedName» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 10 "`f"
#eval goes `«Lean».«Parser».«Term».«set_option» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "set_option diagnostics.threshold 5 in\n  set_option diagnostics true in\n  rfl"
#eval goes `«Lean».«Parser».«Term».«show» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "show 0 + 0 = 0 from rfl"
#eval goes `«Lean».«Parser».«Term».«sorry» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 0 "sorry"
#eval goes `«Lean».«Parser».«Term».«sort» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 39 "Sort (max u v 1)"
#eval goes `«Lean».«Parser».«Term».«stateRefT» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 21 "StateRefT (Std.HashSet USize × Nat) IO"
#eval goes `«Lean».«Parser».«Term».«structInst» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 22 "{ : B}"
#eval goes `«Lean».«Parser».«Term».«structInstDefault» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 8 "struct_inst_default%"
#eval goes `«Lean».«Parser».«Term».«subst» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 119 "h ▸ x.2"
#eval goes `«Lean».«Parser».«Term».«syntheticHole» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 9 "?k"
#eval goes `«Lean».«Parser».«Term».«throwNamedErrorAtMacro» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 4 "throwNamedErrorAt (← getRef) lean.bar \"Thrown error with ref\""
#eval goes `«Lean».«Parser».«Term».«throwNamedErrorMacro» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 24 "throwNamedError lean.bar \"foo\""
#eval goes `«Lean».«Parser».«Term».«type» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 13 "Type (max u v)"
#eval goes `«Lean».«Parser».«Term».«typeAscription» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 13 "(1/4:α)"
#eval goes `«Lean».«Parser».«Term».«typeOf» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 8 "type_of% (x+1)"
#eval goes `«Lean».«Parser».«Term».«unsafe» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 34 "unsafe ptrEq xs ys"
#eval goes `«Lean».«Parser».«Term».«valueOf» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 16 "value_of% x"
#eval goes `«Lean».«Parser».«Term».«waitForExpectedType» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 15 "wait_for_expected_type% (fun n => n)"
#eval goes `«Lean».«Parser».«Term».«waitIfTypeMVar» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 24 "wait_if_type_mvar% ?m; ite ?m $t $e"
#eval goes `«Lean».«byElab» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 18 "by_elab\n  Term.elabTerm (← `(True.intro)) none"
#eval goes `«Lean».«calc» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 2 "calc  a + b  = b + b     := by rw [h₁]\n        _      = 0 + b + b := by rw [Nat.zero_add]\n        _      = 0 + c + b := by rw [h₂]"
#eval goes `«char» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 4 "'+'"
#eval goes `«coeFunNotation» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 7 "⇑(g 1)"
#eval goes `«coeNotation» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 32 "↑(n + 1)"
#eval goes `«coeSortNotation» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 7 "↥t"
#eval goes `«num» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 4 "4"
#eval goes `«rawNatLit» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 37 "nat_lit $n"
#eval goes `«scientific» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 7 "1."
#eval goes `«str» ["example (x y a b : Nat) (p q : Prop) (h : x = y) :=", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   exact"] 10 "\"\""
