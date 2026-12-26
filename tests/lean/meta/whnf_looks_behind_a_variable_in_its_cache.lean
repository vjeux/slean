import Lean
open Lean Meta

/-!
spec 027 FR43: `whnfImp` calls itself on what a definition unfolds to. Where that's a metavariable with a value, a variable of a `let` or a term
under metadata, it goes on with what stands behind it, and that is what it looks for in its cache and files there, if it's closed: so an
answer that was kept under another option, or before a declaration, is given again, and no names are taken for it. As official Lean.
-/

def same (n : Nat) : Nat := n
def count : Nat → Nat → Nat | 0, k => k | n + 1, k => count n (k + 1)
@[irreducible] def two : Nat := 2
def pick (n : Nat) : Nat := match n with | 0 => 1 | _ => 2
@[reducible] def twice (n : Nat) : Nat := match n with | 0 => 0 | n + 1 => twice n + 2

/-- What `ask` says of a term, and how many names it takes for that. -/
def says (what : String) (tr : TransparencyMode) (ask : MetaM Expr) : MetaM Unit := do
  let n0 := (← getNGen).idx
  let r ← withTransparency tr ask
  IO.println s!"  {what}: {(← ppExpr r).pretty.replace "\n" " "}, {(← getNGen).idx - n0} names"

/-- Another smart unfolding of `same` than its value: what is reduced after it is something else. -/
def declare : CoreM Unit := do
  let nat := mkConst ``Nat
  let value := .lam `n nat (mkNatLit 7) .default
  unless (← getEnv).contains `same._sunfold do
    addDecl <| .defnDecl { name := `same._sunfold, levelParams := [], type := .forallE `n nat nat .default, value, hints := .abbrev, safety := .safe }

run_meta
  let nat := mkConst ``Nat
  let of (f : Name) (e : Expr) := Expr.app (mkConst f) e
  let no (o : Options) := smartUnfolding.set o false
  for (name, v) in [("pick two", of ``pick (mkConst ``two)), ("count 2 two", mkApp2 (mkConst ``count) (mkNatLit 2) (mkConst ``two)),
      ("pick (count 1 two)", of ``pick (mkApp2 (mkConst ``count) (mkNatLit 1) (mkConst ``two))), ("same 3", of ``same (mkNatLit 3)),
      ("twice 2", of ``twice (mkNatLit 2)), ("two", mkConst ``two), ("5", mkNatLit 5)] do
    for tr in [TransparencyMode.reducible, .instances, .default] do
      for first in [true, false] do
        let act : MetaM Unit := do
          IO.println s!"{name}, {repr tr}, {if first then "the closed term first" else "the others first"}"
          let m ← mkFreshExprMVar nat
          m.mvarId!.assign v
          let m2 ← mkFreshExprMVar nat
          m2.mvarId!.assign (.mdata {} m)
          withLetDecl `x nat v fun x => do
            if first then says "itself" tr (whnf v)
            for (what, e) in [("a metavariable", m), ("one by another", m2), ("a variable", x), ("metadata", .mdata {} v), ("itself", v)] do
              says what tr (whnf e)
              says s!"{what} under a function" tr (whnf (of ``same e))
              says s!"{what} under two" tr (whnf (of ``same (of ``same e)))
              says s!"{what} without smart unfolding" tr (withOptions no (whnf (of ``same e)))
              says s!"{what} compared" tr (do return mkConst (if ← isDefEq (of ``same e) v then ``true else ``false))
        act.run' {}

-- One that was kept before a declaration.
run_meta
  let nat := mkConst ``Nat
  let of (f : Name) (e : Expr) := Expr.app (mkConst f) e
  for hidden in [true, false] do
    let act : MetaM Unit := do
      let v := of ``same (of ``same (mkConst ``two))
      let m ← mkFreshExprMVar nat
      m.mvarId!.assign v
      let env ← getEnv
      says "before" .default (whnf (if hidden then of ``same m else of ``same v))
      declare
      says "after" .default (whnf (if hidden then of ``same m else of ``same v))
      says "after, its part" .default (whnf v)
      setEnv env
      says "undone" .default (whnf (of ``same m))
    act.run' {}
