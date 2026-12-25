import Lean
/-!
What a macro, a tactic or a `deriving` handler writes goes into the info trees with a position for each word of it: the separators that join the terms of a
splice (`$xs,*`) have none, a word that takes its place from the source (`=>%$tk`) has that one's, and a parenthesis knows the namespaces that are open where
its quotation stands. Every linter and every editor reads that. (specs/023-slean-lean/spec.md, FR2)
-/
open Lean Elab Command
partial def leaves (s : Syntax) (r : Array String) (d : Nat) : Array String := match s with
  | .node i k as => as.foldl (init := r.push s!"{"".pushn ' ' d}{k} {repr i}") fun r a => leaves a r (d + 1)
  | .atom i v => r.push s!"{"".pushn ' ' d}{v} {repr i}"
  | .ident i raw v p => r.push s!"{"".pushn ' ' d}{v.eraseMacroScopes} {p.map (repr · |>.pretty)} {repr i}{if raw.bsize == 0 then " (no text)" else ""}"
  | .missing => r.push "missing"
partial def written (t : InfoTree) (r : Array Syntax) : Array Syntax := match t with
  | .context _ t => written t r
  | .node i ts =>
    let r := match i with | .ofMacroExpansionInfo i => r.push i.output | .ofCommandInfo i => r.push i.stx | .ofTacticInfo i => r.push i.stx | _ => r
    ts.foldl (fun r t => written t r) r
  | .hole _ => r
run_cmd lintersRef.modify (·.push { name := `positions, run := fun stx => do
  if stx.isOfKind ``Parser.Command.eoi || stx.isOfKind ``Parser.Command.end then return
  let mut seen : Std.HashSet String := {}
  for t in (← getInfoTrees) do
    for s in written t #[] do
      let text := "\n".intercalate (leaves s #[] 1).toList
      unless seen.contains text do
        seen := seen.insert text; IO.println s!"{stx.getKind}, {seen.size}:\n{text}" })
-- the separators of `match`'s discriminants and patterns, of `⟨…⟩` and of lists
theorem a_match (h : ∃ n : Nat, n = 1 ∧ n < 2) : True := by
  match h with
  | ⟨n, hn, _⟩ => trivial
def by_equations : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m => by_equations n (m + 1)
example : 1 = 1 ∧ 2 = 2 ∧ 3 = 3 := ⟨rfl, rfl, rfl⟩
def a_pattern (p : Nat × Nat) : Nat := let ⟨a, b⟩ := p; a + b
def with_where (x : Nat) : Nat := f x x where f : Nat → Nat → Nat | 0, y => y | x + 1, y => f x y
-- `deriving`, whose commands are elaborated one by one
inductive E where | a | b | c deriving DecidableEq, Repr, Ord, Hashable, BEq
structure S where (a : Nat) (b : Bool) deriving DecidableEq, Repr, Ord, Hashable, BEq, ToJson, FromJson
-- a macro that writes its two words in the place of the source's one
inductive K where | a | b
open scoped Lean.Elab.ConfigEval in
ensure_eval_term_expr_instances K
