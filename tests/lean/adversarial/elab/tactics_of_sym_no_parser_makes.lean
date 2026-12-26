import Lean
import Std
/-!
The tactics of `sym =>`, and those of `grind =>` that Lean's tests have no example of, on syntax that no parser makes. For each kind of syntax that has one of Lean's own, one example, parsed in a place where it may stand; then each part of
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
#eval goes `«Lean».«Parser».«Tactic».«Grind».«bvCheck» ["example (a b : BitVec 4) (h : a = b) : a + 0 = b := by\n   sym =>"] 6 "bv_check \"foo.lrat\""
#eval goes `«Lean».«Parser».«Tactic».«Grind».«bvDecide» ["example (a b : BitVec 4) (h : a = b) : a + 0 = b := by\n   sym =>"] 6 "bv_decide +acNf"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«bvDecidePush» ["example (a b : BitVec 4) (h : a = b) : a + 0 = b := by\n   sym =>"] 6 "bv_decide_push"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«casesTrace» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "cases? p && Not"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«grindSeqBracketed» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind => skip;", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>"] 6 "{ skip; done }"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«haveSilent» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "have : x = 1 ∨ x = -1"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«instantiate» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "instantiate only [#5976]"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showAsserted» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "show_asserted gen > 0"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showCases» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "show_cases"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showEqcs» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "show_eqcs as || bs"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showFalse» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>"] 6 "show_false gen < 3"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showGoals» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 22 "show_goals"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showLocalThms» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "show_local_thms"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showState» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "show_state gen > 0"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showTerm» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>"] 6 "show_term skip"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showTrue» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "show_true j && gen > 0"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symApply» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "apply h __x"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symByContra» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "by_contra"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symCbv» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "cbv"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symDSimp» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (h2 : p ∧ q) : f (x + 0) = f y := by\n   sym =>"] 6 "dsimp foo [Nat.add_zero, *]"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symInternalize» ["example (p q : Prop) (h : p → q) (hp : p) : q := by\n   sym =>"] 6 "internalize 1"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symInternalizeAll» ["example (p q : Prop) (h : p → q) (hp : p) : q := by\n   sym =>"] 6 "internalize_all"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symIntro» ["example (f : Nat → Nat) : ∀ a b c : Nat, a = b → b = c → f a = f c := by\n   sym =>"] 6 "intro a b"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symIntros» ["example (f : Nat → Nat) : ∀ a b c : Nat, a = b → b = c → f a = f c := by\n   sym =>"] 6 "intros (internalize := false)"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symLetToHave» ["example (x : Nat) : (let y := x; y) = x := by\n   sym =>"] 6 "let_to_have"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symLiftLets» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (h2 : p ∧ q) : f (x + 0) = f y := by\n   sym =>"] 6 "lift_lets"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symRw» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (h2 : p ∧ q) : f (x + 0) = f y := by\n   sym =>"] 6 "rw [h, ← h]"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symSimp» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (h2 : p ∧ q) : f (x + 0) = f y := by\n   sym =>"] 6 "simp foo [h, Nat.add_zero]"
