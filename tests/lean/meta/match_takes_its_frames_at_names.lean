import Lean

/-!
spec 027 FR11: how many frames a walk through a matcher's value takes goes by its levels once they're put in, and Lean simplifies those as it does so, also where each is a name by itself: `max w w` is `w` then, and a part of
the value that has the one is like another that has the other. For matchers made by hand (Lean's own are simplified as they're made): the lowest limit at which `reduceMatcher?` ends, at six pairs of levels.
-/

open Lean Meta Elab

def least (act : MetaM α) (from_ : Nat := 0) : MetaM (Option Nat) := do
  let at_ (k : Nat) := withTheReader Core.Context (fun c => { c with currRecDepth := from_, maxRecDepth := k })
  for k in [1:400] do
    let s ← saveState
    let ends ← tryCatchRuntimeEx (do discard <| at_ k act; return true) fun _ => return false
    s.restore
    if ends then return some k
  return none

def onMore (x : Nat) : Nat := match x with | 3 => 1 | 4 => 2 | _ => 7

def deep (l : Level) : Nat → Expr
  | 0 => mkConst ``PUnit [.succ l]
  | n + 1 => mkApp (mkConst ``List [l]) (deep l n)
def under (e : Expr) : Nat → Expr
  | 0 => e
  | n + 1 => .mdata {} (under e n)

/-- `let k : (Type first → Prop) := fun _ => True; let h : (deep w 30, 20 further down) → Prop := fun _ => True; b`: only the walk looks at these. -/
def withBoth (first second : Level) (b : Expr) : Expr :=
  let one (t b : Expr) := Expr.letE `h (.forallE `u t (.sort 0) .default) (.lam `u t (.const ``True []) .default) (b.liftLooseBVars 0 1) false
  one (deep first 30) (one (under (deep second 30) 20) b)

run_meta do
  let some (.defnInfo m) := (← getEnv).find? ``onMore.match_1 | throwError "no matcher"
  let some info ← getMatcherInfo? ``onMore.match_1 | throwError "no info"
  let w := Level.param `w; let x := Level.param `x
  for (name, first, second) in [(`Raw_max_w_w.match_1, mkLevelMax w w, w), (`Raw_w_w.match_1, w, w), (`Raw_max_w_x.match_1, mkLevelMax w x, w), (`Raw_max_x_w.match_1, mkLevelMax x w, mkLevelMax w x), (`Raw_imax.match_1, mkLevelIMax w w, w), (`Raw_max_0.match_1, mkLevelMax w 0, w), (`Raw_more.match_1, mkLevelMax (mkLevelMax w x) w, mkLevelMax w x), (`Raw_succ.match_1, mkLevelMax w (.succ w), .succ w), (`Raw_imax_0.match_1, mkLevelIMax 0 w, w)] do
    let value ← lambdaTelescope m.value fun xs b => mkLambdaFVars xs (withBoth first second b)
    addDecl <| .defnDecl { m with name, levelParams := [`w, `x] ++ m.levelParams, value }
    Match.addMatcherInfo name info

-- the motive's universe is a name, too
run_meta do
  let c := Level.param `c
  let m ← mkFreshLevelMVar; let m' ← mkFreshLevelMVar
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let unit := mkConst ``PUnit [c]; let star := mkConst ``PUnit.unit [c]
    let motive := .lam `x (mkConst ``Nat) unit .default
    let alt := Expr.lam `u (mkConst ``Unit) star .default
    let args := #[motive, n, alt, alt, .lam `x (mkConst ``Nat) star .default]

    for name in [`Raw_max_w_w.match_1, `Raw_w_w.match_1, `Raw_max_w_x.match_1, `Raw_max_x_w.match_1, `Raw_imax.match_1, `Raw_max_0.match_1, `Raw_more.match_1, `Raw_succ.match_1, `Raw_imax_0.match_1] do
      let mut line := s!"{name}:"
      for us in [[Level.param `a, .param `b], [.param `a, .param `a], [m, m'], [m, m], [1, 2], [c, .param `b]] do
        let e := mkAppN (.const name (us ++ [c])) args
        check e
        let k ← withReducible <| least (reduceMatcher? e)
        let k' ← withReducible <| least (reduceMatcher? e)
        line := line ++ s!" {k.getD 0}{if k' == k then "" else s!" ({k'})"},"
      IO.println line
