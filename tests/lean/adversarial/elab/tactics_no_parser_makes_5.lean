import Lean
import Std
/-!
Tactics that Lean's tests have no example of, on syntax that no parser makes. For each kind of syntax that has a tactic of Lean's own, one example, parsed in a place where it may stand; then each part of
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
#eval goes `«Lean».«Elab».«Tactic».«Ext».«applyExtTheorem» ["example (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by"] 6 "apply_ext_theorem"
#eval goes `«Lean».«Order».«monotonicity» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by"] 6 "monotonicity"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«convSeqBracketed» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 6 "{ skip; rfl }"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«convTactic» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by"] 6 "conv' => skip"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«delta» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 6 "delta Nat.add foo"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«dsimp» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 6 "dsimp only [Nat.add_zero, foo]"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«first» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 6 "first | rfl | skip"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«letToHave» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 6 "let_to_have"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«normCast» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 6 "norm_cast"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«paren» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 6 "(skip; skip)"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«reduce» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 6 "reduce"
#eval goes `«Lean».«Parser».«Tactic».«Conv».«rewrite» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 6 "rewrite [Nat.add_zero, Nat.zero_add]"
#eval goes `«Lean».«Parser».«Tactic».«attemptAll» ["example (x : Nat) : x + 0 = x := by\n   try? =>"] 6 "attempt_all | rfl | simp"
#eval goes `«Lean».«Parser».«Tactic».«bvCheck» ["example (a b : BitVec 4) (h : a = b) : a + 0 = b := by"] 6 "bv_check \"foo.lrat\""
#eval goes `«Lean».«Parser».«Tactic».«bvDecide» ["example (a b : BitVec 4) (h : a = b) : a + 0 = b := by"] 6 "bv_decide (timeout := 3)"
#eval goes `«Lean».«Parser».«Tactic».«grind_linarith» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by"] 6 "grind_linarith"
#eval goes `«Lean».«Parser».«Tactic».«mdup» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by"] 6 "mdup h => h2"
#eval goes `«Lean».«Parser».«Tactic».«mspecNoBind» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by"] 6 "mspec_no_bind foo"
#eval goes `«Lean».«Parser».«Tactic».«normCast0» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by"] 6 "norm_cast0 at h"
#eval goes `«Lean».«Parser».«Tactic».«repeat1'» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by"] 6 "repeat1' constructor"
#eval goes `«Lean».«Parser».«Tactic».«substEqs» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by"] 6 "subst_eqs"
#eval goes `«Lean».«Parser».«Tactic».«symmSaturate» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by"] 6 "symm_saturate"
#eval goes `«Lean».«Parser».«Tactic».«tacticTry_» ["example (x : Nat) : x + 0 = x := by\n   try? =>"] 6 "try rfl"
#eval goes `«Lean».«Parser».«Tactic».«tactic_<;>_» ["example (x : Nat) : x + 0 = x := by\n   try? =>"] 6 "skip <;> rfl"
#eval goes `«Lean».«Parser».«Tactic».«tryTrace» ["example (x : Nat) : x + 0 = x := by"] 6 "try? -only"
#eval goes `«Lean».«Parser».«Tactic».«tryTraceWith» ["example (x : Nat) : x + 0 = x := by"] 6 "try? => first | rfl | simp"
