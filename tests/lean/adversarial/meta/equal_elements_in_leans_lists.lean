import Lean
open Lean Elab Server FileWorker
/-!
Lean's functions that sort what they're given, with lists in which many elements are equal in what's sorted by and told apart by the rest
(spec 002 FR39). Each line: how many random lists, a hash of all the answers, and one of these.
-/
/-- A private function of Lean's, by the module that has it. -/
elab "private% " m:ident f:ident : term => return .const (mkPrivateNameCore m.getId f.getId) []
structure Numbers where
  seed : UInt64
abbrev R := StateM Numbers
def step (s : UInt64) : UInt64 := let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)
/-- A number below `n`. -/
def next (n : Nat) : R Nat := modifyGet fun g => ((step g.seed >>> 11).toNat % n, ⟨step g.seed⟩)
def one [Inhabited α] (xs : Array α) : R α := return xs[← next xs.size]!
/-- Up to `n` of `x`. -/
def many (n : Nat) (x : R α) : R (Array α) := do (Array.range (← next (n + 1))).mapM fun _ => x
def ask (name : String) (n : Nat) (f : R String) : IO Unit := do
  let mut g : Numbers := ⟨(hash name) ||| 1⟩
  let mut all : UInt64 := 7
  let mut shown := ""
  for i in [0:n] do
    let (answer, g') := f.run g
    g := g'
    all := mixHash all (hash answer)
    if i == 3 then shown := answer
  IO.println s!"{name}: {n}, {all}: {shown.take 120}"

/-- Names that look alike. -/
def names : Array Name := #[.num `a 1, .str `a "1", .str (.num `a 1) "b", .str (.str `a "1") "b", `x, .str .anonymous "x.y", `x.y, .str .anonymous "a.1", .num .anonymous 1, .str .anonymous "1", `z, .str .anonymous "", .anonymous]
def level : Nat → R Level
  | 0 => one #[.zero, .param `u, .param `v, .param `u_1, .succ (.param `u), .succ .zero, .mvar ⟨`m⟩, .succ (.mvar ⟨`m⟩), .max (.param `u) (.param `v), .imax (.param `u) (.param `v), .param (.num `u 1), .param (.str `u "1")]
  | d + 1 => do match ← next 5 with
    | 0 => return .max (← level d) (← level d)
    | 1 => return .imax (← level d) (← level d)
    | 2 => return .succ (← level d)
    | 3 => return .max (.max (← level d) (← level d)) (.max (← level d) (← level d))
    | _ => level d
def position : R Lsp.Position := return ⟨← next 3, ← next 3⟩
def range : R Lsp.Range := return ⟨← position, ← position⟩

#eval ask "Level.normalize" 20000 do return toString (repr (← level 3).normalize)
#eval ask "sortDeclLevelParams" 20000 do
  let (own, more) := (← many 3 (one names), ← many 9 (one names))
  return match Elab.sortDeclLevelParams own.toList own.toList (own ++ more) with | .ok l => s!"{l.map repr}" | .error e => e
#eval ask "MessageOrdering.apply" 5000 do return toString (Elab.Tactic.GuardMsgs.MessageOrdering.apply .sorted (← many 9 (one #["a", "b", "ab", "", "a"])).toList)
#eval ask "normalizePublishDiagnosticsParams" 6000 do
  let diagnostics ← many 20 (do return ({ range := ← range, fullRange? := ← one #[none, some ⟨⟨1, 1⟩, ⟨1, 2⟩⟩], message := ← one #["a", "b"], source? := some (toString (← next 100)) } : Lsp.Diagnostic))
  return (toJson (Lsp.Ipc.normalizePublishDiagnosticsParams { uri := "u", diagnostics })).compress
#eval ask "UsedSimps.toArray" 6000 do
  let used ← many 20 (do return ((← one names), ← next 4))
  let s : Meta.Simp.UsedSimps := { map := used.foldl (fun m (o, i) => m.insert (.decl o) i) {}, size := 9 }
  return toString (s.toArray.map fun o => repr o.key)
#eval ask "Parser.Error.toString" 5000 do
  return toString ({ unexpected := ← one #["", "x"], expected := (← many 7 (one #["a", "b", "c", "ab", ""])).toList } : Parser.Error)
#eval ask "handleOverlappingSemanticTokens" 20000 do
  let ts ← many 14 (do return ({ pos := ← position, tailPos := ← position, type := #[Lsp.SemanticTokenType.keyword, .variable, .function].getD (← next 3) .keyword, priority := ← next 3 } : AbsoluteLspSemanticToken))
  return toString ((handleOverlappingSemanticTokens ts).map fun t => (t.pos.line, t.pos.character, t.tailPos.line, t.tailPos.character, t.priority, toString (toJson t.type)))
#eval ask "pickMaxFVar?" 20000 do
  let n ← next 9
  let mut l : LocalContext := {}
  for i in [0:n] do
    let d := LocalDecl.cdecl (← next 4) ⟨.num `h i⟩ (.num `x i) (mkConst ``Nat) .default .default
    l := { l with fvarIdToDecl := l.fvarIdToDecl.insert ⟨.num `h i⟩ d, decls := l.decls.push (some d) }
  let ids := (← many 9 (next (max n 1))).filter (· < n) |>.map fun i => (⟨.num `h i⟩ : FVarId)
  return toString (((private% Lean.Elab.MutualDef Lean.Elab.Term.MutualClosure.pickMaxFVar?) l ids).map (·.name))
/-- a tree of terms with the ranges given, some without any -/
def treeOf (rs : Array (Nat × Nat × Nat)) (ctx : ContextInfo) : InfoTree :=
  let node (r : Nat × Nat × Nat) : InfoTree := .node (.ofTermInfo { elaborator := .num `e r.2.2, stx := if r.1 == 9 then .missing else .atom (.synthetic ⟨r.1⟩ ⟨r.1 + r.2.1⟩) "x", lctx := {}, expectedType? := none, expr := .bvar r.2.2 }) {}
  .context (.commandCtx ctx.toCommandContextInfo) (.node (.ofTermInfo { elaborator := `top, stx := .missing, lctx := {}, expectedType? := none, expr := .bvar 99 }) (rs.map node).toPArray')
#eval show CoreM Unit from do
  let ctx : ContextInfo := { env := ← getEnv, fileMap := default, ngen := {}, options := {}, currNamespace := .anonymous, openDecls := [], mctx := {} }
  ask "smallestInfo?" 3000 do
    let rs ← many 9 (do return (← next 10, ← next 3, ← next 1000))
    let t := treeOf (rs.map fun (a, b, c) => (a, b, c)) ctx
    return toString ((t.smallestInfo? fun i => i matches .ofTermInfo _).map fun (_, i) => match i with | .ofTermInfo i => i.elaborator | _ => .anonymous)
-- (a structure that is registered twice is told, and stays as it was)
#eval show CoreM Unit from do
  let env ← getEnv
  ask "reverseFieldLookup" 20 do
    let ss ← many 12 (do return (← next 8, ← one names))
    let env := ss.foldl (init := env) fun env (s, f) => registerStructure env { structName := .num `S s, fields := #[{ fieldName := f, projFn := .num `S s ++ f, subobject? := none, binderInfo := .default }] }
    return toString ((private% Lean.Elab.App Lean.Elab.Term.reverseFieldLookup) env (toString (← one names)))
