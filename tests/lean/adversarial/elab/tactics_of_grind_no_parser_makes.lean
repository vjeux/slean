import Lean
import Std
/-!
The tactics of `grind =>` and `sym =>` on syntax that no parser makes. For each kind of syntax that has one of Lean's own, one example from Lean's tests, parsed in a place where it may stand; then each part of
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
#eval goes `«Lean».«Parser».«Sym».«DSimp».«andThen» ["register_sym_dsimp foo where\n  post :="] 10 "beta >> match >> zeta >> zeta_delta"
#eval goes `«Lean».«Parser».«Sym».«DSimp».«beta» ["register_sym_dsimp foo where\n  post :="] 10 "beta"
#eval goes `«Lean».«Parser».«Sym».«DSimp».«ground» ["register_sym_dsimp foo where\n  post :="] 10 "ground"
#eval goes `«Lean».«Parser».«Sym».«DSimp».«none» ["register_sym_dsimp foo where\n  post :="] 10 "none"
#eval goes `«Lean».«Parser».«Sym».«DSimp».«proj» ["register_sym_dsimp foo where\n  post :="] 9 "proj"
#eval goes `«Lean».«Parser».«Sym».«DSimp».«reduceMatch» ["register_sym_dsimp foo where\n  post :="] 18 "match"
#eval goes `«Lean».«Parser».«Sym».«DSimp».«rewriteInline» ["register_sym_dsimp foo where\n  post :="] 20 "rewrite [f, Nat.add_zero]"
#eval goes `«Lean».«Parser».«Sym».«DSimp».«zeta» ["register_sym_dsimp foo where\n  post :="] 27 "zeta"
#eval goes `«Lean».«Parser».«Sym».«DSimp».«zetaDelta» ["register_sym_dsimp foo where\n  post :="] 35 "zeta_delta"
#eval goes `«Lean».«Parser».«Sym».«Simp».«andThen» ["register_sym_simp foo where\n  post :="] 10 "(arith with grind) >> control >> arrow_telescope"
#eval goes `«Lean».«Parser».«Sym».«Simp».«arith» ["register_sym_simp foo where\n  post :="] 11 "arith with grind"
#eval goes `«Lean».«Parser».«Sym».«Simp».«arrowTelescope» ["register_sym_simp foo where\n  post :="] 21 "arrow_telescope"
#eval goes `«Lean».«Parser».«Sym».«Simp».«control» ["register_sym_simp foo where\n  post :="] 10 "control"
#eval goes `«Lean».«Parser».«Sym».«Simp».«dischGrind» ["register_sym_simp foo where\n  post := rewrite [Nat.add_zero] with"] 16 "grind"
#eval goes `«Lean».«Parser».«Sym».«Simp».«dischNone» ["register_sym_simp foo where\n  post := rewrite [Nat.add_zero] with"] 16 "none"
#eval goes `«Lean».«Parser».«Sym».«Simp».«dischParen» ["register_sym_simp foo where\n  post := rewrite [Nat.add_zero] with"] 16 "(self)"
#eval goes `«Lean».«Parser».«Sym».«Simp».«dischSelf» ["register_sym_simp foo where\n  post := rewrite [Nat.add_zero] with"] 16 "self"
#eval goes `«Lean».«Parser».«Sym».«Simp».«ground» ["register_sym_simp foo where\n  post :="] 10 "ground"
#eval goes `«Lean».«Parser».«Sym».«Simp».«none» ["register_sym_simp foo where\n  post :="] 44 "none"
#eval goes `«Lean».«Parser».«Sym».«Simp».«orElse» ["register_sym_simp foo where\n  post :="] 10 "ground >> rewrite [Nat.zero_add] <|> rewrite [Nat.add_zero]"
#eval goes `«Lean».«Parser».«Sym».«Simp».«rewriteInline» ["register_sym_simp foo where\n  post :="] 20 "rewrite [and_true] with self"
#eval goes `«Lean».«Parser».«Sym».«Simp».«rewriteSet» ["register_sym_simp foo where\n  post :="] 9 "rewrite boo"
#eval goes `«Lean».«Parser».«Sym».«Simp».«self» ["register_sym_simp foo where\n  post :="] 44 "self"
#eval goes `«Lean».«Parser».«Sym».«Simp».«simprocParen» ["register_sym_simp foo where\n  post :="] 10 "(arith with grind)"
#eval goes `«Lean».«Parser».«Sym».«Simp».«telescope» ["register_sym_simp foo where\n  post :="] 9 "telescope"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«ac» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 11 "ac"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«allGoals» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "all_goals sorry"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«anyGoals» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "any_goals instantiate"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«bvNormalize» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "bv_normalize types [Pair]"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«case» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "case vc3 b a x => finish"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«cases» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "cases #7b48/2"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«casesNext» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 11 "cases_next"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«casesTrace» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "cases? p && Not"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«done» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 11 "done"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«exposeNames» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "expose_names"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«fail» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "fail \"Failed here\""
#eval goes `«Lean».«Parser».«Tactic».«Grind».«failIfSuccess» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 11 "fail_if_success ac"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«finish» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "finish [hPQ]"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«finishTrace» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 11 "finish? (gen := 50) (ematch := 50) [fooAx1]"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«first» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 12 "first (lia) (cases_next)"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«focus» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "focus instantiate"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«grindSeq» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 11 "ac"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«grindSeq1Indented» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 11 "ac"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«have» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "have h1 := h"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«haveSilent» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "have : a = c"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«instantiate» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "instantiate [qax]"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«lia» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 11 "lia"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«linarith» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 11 "linarith"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«mbtc» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "mbtc"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«nestedTacticCore» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "tactic => rfl"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«next» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 6 "next => sorry"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«paren» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 11 "(first (lia) (cases_next))"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«renameI» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "rename_i y w _"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«ring» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 11 "ring"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«setConfig» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "set_config (lia := true) in\n    have : 3*x ≠ 1\n    sorry"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«setOption» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "set_option trace.grind.ematch.instance true in\n    instantiate"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showAsserted» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "show_asserted gen > 0"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showCases» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "show_cases"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showEqcs» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "show_eqcs a"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showGoals» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 22 "show_goals"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showLocalThms» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "show_local_thms"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showState» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "show_state gen > 0"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«showTrue» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "show_true j && gen > 0"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«skip» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 11 "skip"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«sorry» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 14 "sorry"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symApply» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "apply h"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symByContra» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "by_contra"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symCbv» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "cbv"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symDSimp» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "dsimp [*]"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symInternalize» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "internalize 1"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symInternalizeAll» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "internalize_all"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symIntro» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "intro (internalize := false) h"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symIntros» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "intros"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symLetToHave» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 9 "let_to_have"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symLiftLets» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "lift_lets"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symRw» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "rw [h]"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«symSimp» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "simp [f]"
#eval goes `«Lean».«Parser».«Tactic».«Grind».«vcgen» ["example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   grind =>", "example (n x y : Nat) (f : Nat → Nat) (h : x = y) (p q : Prop) (hp : p ∧ q) (hq : p ∨ q) : p ∧ n + 0 = n := by\n   sym =>"] 4 "vcgen [F]"
