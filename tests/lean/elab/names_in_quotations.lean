import Lean
/-!
spec 023 FR93: an identifier of a quotation has with it what Lean's own quotation resolves it to, also where its place in the syntax
makes nothing of it: `pure` in the pattern `.pure a u`. What a nested `do` block's result is matched with, for each kind of end; and
what `match_expr` becomes.
-/
open Lean Elab Term

/-- The identifiers of a syntax with what they were resolved to. -/
partial def idents : Syntax → List String
  | .ident _ raw n pre =>
    let resolved := pre.map fun
      | .decl n fields => s!"{n}{fields}"
      | .namespace n => s!"namespace {n}"
    [if pre.isEmpty then raw.toString else s!"{raw.toString} ({n.eraseMacroScopes}: {", ".intercalate resolved})"]
  | .node _ _ xs => xs.toList.flatMap idents
  | _ => []

run_cmd do
  let t ← `(term|t)
  let u := mkIdent `u1
  for (a, r, bc) in [(true, false, false), (false, true, false), (false, false, true), (true, true, false), (true, false, true),
      (false, true, true), (true, true, true)] do
    for us in [#[], #[(u : TSyntax `ident)]] do
      let xs ← liftMacroM <| Do.ToTerm.matchNestedTermResult t us a r bc
      IO.println s!"a := {a}, r := {r}, bc := {bc}, {us.size} variables"
      for x in xs do
        IO.println s!"  {" ".intercalate (idents x)}"

run_cmd do
  let t ← `(match_expr e with
    | Nat.succ a => a
    | f@HAdd.hAdd _ β _ _ x y => f x y β
    | _ => e)
  let made ← liftMacroM <| expandMatchExpr t
  IO.println "match_expr"
  for x in idents made do
    IO.println s!"  {x}"
