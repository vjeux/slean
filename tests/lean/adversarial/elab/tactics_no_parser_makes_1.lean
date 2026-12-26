import Lean
import Std
/-!
Tactics on syntax that no parser makes. For each kind of syntax that has a tactic of Lean's own, one example from Lean's tests, parsed in a place where it may stand; then each part of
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
/-- `text`, a syntax of the kind `k` at the column `col`, behind the first of `heads` that a parser takes it after; without the replacements
`but`, which slean answers otherwise still. -/
def goes (k : Name) (heads : List String) (col : Nat) (text : String) (but : List (List Nat × String) := []) : CommandElabM Unit := do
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
        if but.contains (p, what) then continue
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
#eval goes `«Lean».«Elab».«Tactic».«Ext».«ext» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "ext : 1"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«arg» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "arg 2"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«cbv» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 15 "cbv"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«change» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 21 "change if True then m + 2 else ?a"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«clear» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "clear x y"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«congr» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 15 "congr"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«conv» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "conv => lhs"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«convConvSeq» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "conv =>\n      congr\n      trace_state\n      focus\n        trace_state\n      tactic => simp\n      trace_state\n      all_goals dsimp (config := {}) []"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«convSeq» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 6 "whnf; rfl"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«convSeq1Indented» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 27 "rw [h]"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«dsimpTrace» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "dsimp?"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«enter» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "enter [1, 1, a, b]"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«ext» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "ext a b"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«extractLets» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "extract_lets y"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«fun» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "fun"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«lhs» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 10 "lhs"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«liftLets» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "lift_lets"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«nestedTactic» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 6 "tactic => fail"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«nestedTacticCore» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "tactic' => trace_state"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«pattern» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 58 "pattern (occs := 5) _ + _"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«rhs» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 10 "rhs"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«simp» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "simp [f, h₂]"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«simpMatch» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 56 "simp_match"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«simpTrace» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "simp?"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«skip» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 30 "skip"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«unfold» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 10 "unfold x"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«whnf» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "whnf"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«zeta» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 10 "zeta"
#eval goes `«Lean».«Parser».«Tactic».«acNf0» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "ac_nf0 at h"
#eval goes `«Lean».«Parser».«Tactic».«acRfl» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 5 "ac_rfl"
#eval goes `«Lean».«Parser».«Tactic».«allGoals» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "all_goals admit"
#eval goes `«Lean».«Parser».«Tactic».«anyGoals» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 9 "any_goals (split at *)"
#eval goes `«Lean».«Parser».«Tactic».«apply» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "apply h _"
#eval goes `«Lean».«Parser».«Tactic».«applyAssumption» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 18 "apply_assumption (config := {exfalso := false})"
#eval goes `«Lean».«Parser».«Tactic».«applyRfl» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "apply_rfl"
#eval goes `«Lean».«Parser».«Tactic».«applyRules» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "apply_rules [callsOn_app, callsOn_const]"
#eval goes `«Lean».«Parser».«Tactic».«as_aux_lemma» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 77 "as_aux_lemma => sorry"
#eval goes `«Lean».«Parser».«Tactic».«assumption» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 12 "assumption"
#eval goes `«Lean».«Parser».«Tactic».«bvNormalize» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "bv_normalize (config  := {acNf := true})"
#eval goes `«Lean».«Parser».«Tactic».«case» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "case nil => grind"
#eval goes `«Lean».«Parser».«Tactic».«case'» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "case' zero => sorry"
#eval goes `«Lean».«Parser».«Tactic».«cases» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 33 "cases ·"
#eval goes `«Lean».«Parser».«Tactic».«cbv» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "cbv at h"
#eval goes `«Lean».«Parser».«Tactic».«change» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "change _ < _ at h"
#eval goes `«Lean».«Parser».«Tactic».«classical» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "classical\n    have := ∀ p, decide p"
#eval goes `«Lean».«Parser».«Tactic».«clear» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "clear y x"
#eval goes `«Lean».«Parser».«Tactic».«clearValue» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "clear_value * *"
#eval goes `«Lean».«Parser».«Tactic».«congr» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "congr 1"
#eval goes `«Lean».«Parser».«Tactic».«constructor» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 22 "constructor +first"
#eval goes `«Lean».«Parser».«Tactic».«contradiction» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 10 "contradiction"
#eval goes `«Lean».«Parser».«Tactic».«cutsat» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "cutsat"
#eval goes `«Lean».«Parser».«Tactic».«dbgTrace» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "dbg_trace \"s\""
#eval goes `«Lean».«Parser».«Tactic».«decide» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 48 "decide +kernel +revert"
#eval goes `«Lean».«Parser».«Tactic».«decide_cbv» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 23 "decide_cbv"
#eval goes `«Lean».«Parser».«Tactic».«delta» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "delta Function.comp"
#eval goes `«Lean».«Parser».«Tactic».«done» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 10 "done"
#eval goes `«Lean».«Parser».«Tactic».«dsimp» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "dsimp [x, y, z]"
#eval goes `«Lean».«Parser».«Tactic».«dsimpTrace» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 21 "dsimp? only [trivial,]"
#eval goes `«Lean».«Parser».«Tactic».«eqRefl» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "eq_refl"
#eval goes `«Lean».«Parser».«Tactic».«exact» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "exact 4"
#eval goes `«Lean».«Parser».«Tactic».«exposeNames» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "expose_names"
#eval goes `«Lean».«Parser».«Tactic».«extractLets» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "extract_lets -descend +onlyGivenNames +usedOnly _ at h"
#eval goes `«Lean».«Parser».«Tactic».«fail» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 33 "fail \"first\""
#eval goes `«Lean».«Parser».«Tactic».«failIfSuccess» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "fail_if_success lia"
#eval goes `«Lean».«Parser».«Tactic».«falseOrByContra» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "false_or_by_contra"
#eval goes `«Lean».«Parser».«Tactic».«first» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 29 "first | rfl | exact nomatch hl"
#eval goes `«Lean».«Parser».«Tactic».«focus» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 8 "focus simp [sort.swap, h]"
#eval goes `«Lean».«Parser».«Tactic».«funCases» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "fun_cases ackermann p"
#eval goes `«Lean».«Parser».«Tactic».«funInduction» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "fun_induction fib n"
#eval goes `«Lean».«Parser».«Tactic».«generalize» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "generalize heq1 : (c, s) = h1"
#eval goes `«Lean».«Parser».«Tactic».«grind» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 18 "grind [bne]"
#eval goes `«Lean».«Parser».«Tactic».«grindNorm» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 64 "grind_norm +distrib sym"
#eval goes `«Lean».«Parser».«Tactic».«grindTrace» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "grind? [(mkP)]"
  -- (open, on 4.37 alone: Lean writes its suggestion, slean says that it can't print it. Both give the same.)
  (but := [([2], "in a list"), ([2], "one more")])
#eval goes `«Lean».«Parser».«Tactic».«grind_order» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "grind_order"
#eval goes `«Lean».«Parser».«Tactic».«grobner» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "grobner [sq_def x, sq_def y]"
