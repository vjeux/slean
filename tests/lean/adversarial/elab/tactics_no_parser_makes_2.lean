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
#eval goes `«Lean».«Parser».«Tactic».«guardExpr» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 18 "guard_expr 1 = (by exact 2)"
#eval goes `«Lean».«Parser».«Tactic».«guardExprConv» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "guard_expr ‹α› = q"
#eval goes `«Lean».«Parser».«Tactic».«guardHyp» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "guard_hyp h : x ≤ 0"
#eval goes `«Lean».«Parser».«Tactic».«guardHypConv» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "guard_hyp m := 1"
#eval goes `«Lean».«Parser».«Tactic».«guardTarget» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "guard_target = x = -1"
#eval goes `«Lean».«Parser».«Tactic».«guardTargetConv» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 20 "guard_target = 1"
#eval goes `«Lean».«Parser».«Tactic».«impossible» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "impossible +levels by\n    intro _\n    exact sorry"
#eval goes `«Lean».«Parser».«Tactic».«induction» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "induction x, y"
#eval goes `«Lean».«Parser».«Tactic».«injection» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 18 "injection (congrFun h 0)"
#eval goes `«Lean».«Parser».«Tactic».«injections» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "injections"
#eval goes `«Lean».«Parser».«Tactic».«intro» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "intro H"
#eval goes `«Lean».«Parser».«Tactic».«introMatch» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "intro\n    | 0 => exact true\n    | _ => exact false"
#eval goes `«Lean».«Parser».«Tactic».«intros» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "intros hxy hyz"
#eval goes `«Lean».«Parser».«Tactic».«left» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "left"
#eval goes `«Lean».«Parser».«Tactic».«letToHave» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "let_to_have at *"
#eval goes `«Lean».«Parser».«Tactic».«lia» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "lia [f_pos n, f_pos (n + 1)]"
#eval goes `«Lean».«Parser».«Tactic».«liftLets» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "lift_lets at h"
#eval goes `«Lean».«Parser».«Tactic».«massumption» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "massumption"
#eval goes `«Lean».«Parser».«Tactic».«match» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "match x with\n  | 0 | 1 => decide\n  | x + 2 => simp [h]"
#eval goes `«Lean».«Parser».«Tactic».«mcases» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mcases h with ⟨hp, hQ, hq, rest⟩"
#eval goes `«Lean».«Parser».«Tactic».«mclear» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mclear HP"
#eval goes `«Lean».«Parser».«Tactic».«mconstructor» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mconstructor"
#eval goes `«Lean».«Parser».«Tactic».«mexact» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mexact h"
#eval goes `«Lean».«Parser».«Tactic».«mexfalso» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mexfalso"
#eval goes `«Lean».«Parser».«Tactic».«mexists» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "mexists a"
#eval goes `«Lean».«Parser».«Tactic».«mframe» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mframe"
#eval goes `«Lean».«Parser».«Tactic».«mhave» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mhave HQ : Q := by mspecialize HPQ HP; mexact HPQ"
#eval goes `«Lean».«Parser».«Tactic».«mintro» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mintro HP HQ"
#eval goes `«Lean».«Parser».«Tactic».«mleft» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mleft"
#eval goes `«Lean».«Parser».«Tactic».«mpure» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "mpure h"
#eval goes `«Lean».«Parser».«Tactic».«mpureIntro» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mpure_intro"
#eval goes `«Lean».«Parser».«Tactic».«mrefine» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mrefine ⟨HP, HR⟩"
#eval goes `«Lean».«Parser».«Tactic».«mrenameI» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mrename_i h"
#eval goes `«Lean».«Parser».«Tactic».«mreplace» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mreplace HPQ : Q := by mspecialize HPQ HP; mexact HPQ"
#eval goes `«Lean».«Parser».«Tactic».«mrevert» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mrevert ∀2"
#eval goes `«Lean».«Parser».«Tactic».«mright» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mright"
#eval goes `«Lean».«Parser».«Tactic».«mspecialize» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mspecialize HP hc"
#eval goes `«Lean».«Parser».«Tactic».«mspecializePure» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mspecialize_pure (hΨ (y + 1)) hP HQ => HΨ"
#eval goes `«Lean».«Parser».«Tactic».«mstart» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mstart"
#eval goes `«Lean».«Parser».«Tactic».«mstop» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mstop"
#eval goes `«Lean».«Parser».«Tactic».«mvcgen» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mvcgen -elimLets +jp"
#eval goes `«Lean».«Parser».«Tactic».«mvcgenHint» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "mvcgen? +elimLets [mySum]"
#eval goes `«Lean».«Parser».«Tactic».«nativeDecide» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 48 "native_decide +revert"
#eval goes `«Lean».«Parser».«Tactic».«obtain» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 4 "obtain ⟨x', y, e⟩ := b"
#eval goes `«Lean».«Parser».«Tactic».«omega» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 18 "omega (config := { splitNatSub := false })"
#eval goes `«Lean».«Parser».«Tactic».«open» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "open Nat in show succ x = succ y"
#eval goes `«Lean».«Parser».«Tactic».«paren» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 24 "(subst_vars; grind)"
#eval goes `«Lean».«Parser».«Tactic».«pushCast» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "push_cast [Int.add_zero] at h2"
#eval goes `«Lean».«Parser».«Tactic».«rcases» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "rcases x, y with ⟨a|b, c|d⟩"
#eval goes `«Lean».«Parser».«Tactic».«refine» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 14 "refine x ≤ ?baz"
#eval goes `«Lean».«Parser».«Tactic».«refine'» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "refine' (fun x => _)"
#eval goes `«Lean».«Parser».«Tactic».«rename» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "rename _ = _ => ih"
#eval goes `«Lean».«Parser».«Tactic».«renameI» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "rename_i a"
#eval goes `«Lean».«Parser».«Tactic».«repeat'» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "repeat' first\n  | split\n  | grind\n  | refine Vector.Perm.trans (Vector.swap_perm ..) ?_"
#eval goes `«Lean».«Parser».«Tactic».«replace» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 8 "replace p₁ : mid ≤ i := by grind"
#eval goes `«Lean».«Parser».«Tactic».«revert» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "revert ‹x = y›"
#eval goes `«Lean».«Parser».«Tactic».«rewriteSeq» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "rewrite (occs := [1]) [this]"
#eval goes `«Lean».«Parser».«Tactic».«right» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "right"
#eval goes `«Lean».«Parser».«Tactic».«rintro» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "rintro (⟨_, _⟩ | ⟨_, _⟩)"
#eval goes `«Lean».«Parser».«Tactic».«rotateLeft» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "rotate_left"
