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
#eval goes `«Lean».«Parser».«Tactic».«rotateRight» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "rotate_right"
#eval goes `«Lean».«Parser».«Tactic».«runTac» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "run_tac\n    let env ← Lean.getEnv\n    let lctx ← getLCtx\n    let_expr Eq _ lhs _ := (← Elab.Tactic.getMainTarget) | unreachable!\n    logInfo lhs\n    let ty ← ofExceptKernelException <| Lean.Kernel.check env lctx lhs\n    logInfo ty\n    let sort ← ofExceptKernelException <| Lean.Kernel.check env lctx ty\n    logInfo sort"
#eval goes `«Lean».«Parser».«Tactic».«rwa» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 60 "rwa [Nat.add_comm, Nat.add_sub_assoc hl, Nat.add_mod_left]"
#eval goes `«Lean».«Parser».«Tactic».«rwaAt» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "rwa [] at (ha rfl)"
#eval goes `«Lean».«Parser».«Tactic».«set_option» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "set_option diagnostics true in\n  grind"
#eval goes `«Lean».«Parser».«Tactic».«show» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "show x - 0 = 3 - 3"
#eval goes `«Lean».«Parser».«Tactic».«showTerm» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "show_term constructor"
#eval goes `«Lean».«Parser».«Tactic».«simp» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 26 "simp[h]"
#eval goes `«Lean».«Parser».«Tactic».«simpAll» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 12 "simp_all [UInt32.size]"
#eval goes `«Lean».«Parser».«Tactic».«simpAllArith» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "simp_all_arith"
#eval goes `«Lean».«Parser».«Tactic».«simpAllArithBang» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "simp_all_arith!"
#eval goes `«Lean».«Parser».«Tactic».«simpAllTrace» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "simp_all? [x]"
#eval goes `«Lean».«Parser».«Tactic».«simpArith» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "simp_arith [h, id] at h₂"
#eval goes `«Lean».«Parser».«Tactic».«simpArithBang» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "simp_arith! [h, id] at h₂"
#eval goes `«Lean».«Parser».«Tactic».«simpTrace» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "simp? only [h1, w, x]"
#eval goes `«Lean».«Parser».«Tactic».«simpa» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "simpa [foo] using h"
#eval goes `«Lean».«Parser».«Tactic».«simpaUsingBang» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "simpa using! h"
#eval goes `«Lean».«Parser».«Tactic».«skip» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 12 "skip"
#eval goes `«Lean».«Parser».«Tactic».«solveByElim» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "solve_by_elim -constructor +suggestions"
#eval goes `«Lean».«Parser».«Tactic».«specialize» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "specialize h a"
#eval goes `«Lean».«Parser».«Tactic».«split» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "split at p"
#eval goes `«Lean».«Parser».«Tactic».«subst» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "subst x"
#eval goes `«Lean».«Parser».«Tactic».«substVars» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "subst_vars"
#eval goes `«Lean».«Parser».«Tactic».«suggestions» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "suggestions"
#eval goes `«Lean».«Parser».«Tactic».«sym» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "sym -order => finish?"
#eval goes `«Lean».«Parser».«Tactic».«symm» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 60 "symm at h"
#eval goes `«Lean».«Parser».«Tactic».«tacticRepeat_» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 2 "repeat sorry"
#eval goes `«Lean».«Parser».«Tactic».«tacticSeq» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 17 "{}"
#eval goes `«Lean».«Parser».«Tactic».«tacticSeq1Indented» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 18 "·"
#eval goes `«Lean».«Parser».«Tactic».«tacticSeqBracketed» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 33 "{ rw [negAdd] }"
#eval goes `«Lean».«Parser».«Tactic».«traceMessage» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 55 "trace \"rfl\""
#eval goes `«Lean».«Parser».«Tactic».«traceState» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) : f (n + 0) = f (0 + n) := by\n   conv =>"] 15 "trace_state"
