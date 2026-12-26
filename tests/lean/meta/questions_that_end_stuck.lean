import Lean
/-! A question that ends stuck, and what it leaves: what a comparison before it in the same question assigned stays, what the one that got stuck
assigned is gone, what somebody went through stays gone through; and what the questions behind it make of that. -/
open Lean Meta
set_option Elab.async false

def nat := mkConst ``Nat
def lit (n : Nat) : Expr := mkNatLit n
axiom any {p : Prop} : p
class Of (n : Nat) (m : outParam Nat) : Prop where
  h : n = m
instance : Of 0 4 := ⟨any⟩
instance [Of n m] : Of (n + 1) m := ⟨any⟩
@[irreducible] def fn (n m : Nat) : Nat := n + m
@[irreducible] def hid (n : Nat) : Nat := n
@[irreducible] def pol.{u} (α : Type u) (n : Nat) : Nat := n

/-- The values of `ms`, as they stand there, and what's postponed. -/
def state (ms : List (String × Expr)) : MetaM String := do
  let all ← ms.mapM fun (n, m) => do
    match ← getExprMVarAssignment? m.mvarId! with
    | none => return s!"{n}: none"
    | some v => return s!"{n}: {v} ({v.hasExprMVar})"
  return s!"{all}, {(← get).postponed.size} postponed"

/-- `ask`, and the state behind it. -/
def after (what : String) (ms : List (String × Expr)) (ask : MetaM String) : MetaM Unit := do
  let said ← try ask catch ex => match ex with
    | .internal id _ => pure (if id == isDefEqStuckExceptionId then "STUCK" else "throws another")
    | ex => pure s!"throws {(← ex.toMessageData.toString).take 60}"
  let mut names := s!"{said}; {← state ms}"
  for (d, _) in (← getMCtx).decls.toList do names := names.replace (toString d.name) "m"
  for (d, _) in (← getMCtx).lDecls.toList do names := names.replace (toString d.name) "l"
  IO.println s!"{what}: {names}"

def hole (t : Expr := nat) (k : MetavarKind := .natural) := mkFreshExprMVar t k

run_meta
  for ex in [false, true] do withConfig (fun c => { c with isDefEqStuckEx := ex }) do
    IO.println s!"== isDefEqStuckEx := {ex}"
    let fnTy := mkForall `n .default nat nat
    -- metavariables of outside, whose applications can't be told from others
    let (f, g, x, y, z) := (← hole fnTy, ← hole fnTy, ← hole, ← hole, ← hole)
    z.mvarId!.assign (← mkAppM ``hid #[y]); y.mvarId!.assign (← mkAppM ``hid #[x])
    let waits (t s : Expr) (n : Nat) := (mkApp f (mkAppN (mkConst ``fn) #[t, lit n]), mkApp g (mkAppN (mkConst ``fn) #[s, lit n]))
    let outer := [("f", f), ("g", g), ("x", x), ("y", y), ("z", z)]
    withNewMCtxDepth do
      -- the comparison's first argument assigns, the second one waits
      let (a, b) := (← hole, ← hole)
      let ms := outer ++ [("a", a), ("b", b)]
      let (l, r) := waits z x 1
      after "isDefEq, one that waits" ms do return toString (← isDefEq l r)
      let two (p q : Expr) := mkAppN (mkConst ``fn) #[p, q]
      after "isDefEq, assigns and waits" ms do return toString (← isDefEq (two a l) (two (lit 5) r))
      after "isExprDefEqAux, the same" ms do return toString (← isExprDefEqAux (two a l) (two (lit 5) r))
      after "isExprDefEqAux, within another" ms do return toString (← isExprDefEqAux (two b (two a l)) (two (lit 6) (two (lit 5) r)))
      after "  then a" ms do return toString (← isDefEq a (lit 9))
      -- kabstract: the first instance assigns, a later one waits
      let c ← hole
      let pat := two c (mkApp f z)
      let e := two (two (lit 7) (mkApp f z)) (two (lit 8) (mkApp g z))
      for (o, occs) in [("all", Occurrences.all), ("2", .pos [2]), ("not 1", .neg [1]), ("3", .pos [3])] do
        let c' ← hole
        let pat := pat.replaceFVar c c' |>.replace fun s => if s == c then some c' else none
        after s!"kabstract, {o}" (outer ++ [("c", c')]) do return toString (← kabstract e pat occs).hasLooseBVars
        after s!"  then c" (outer ++ [("c", c')]) do return toString (← isDefEq c' (lit 9))
      -- universe levels: one assigned, one that waits
    let (u, v) := (← mkFreshLevelMVar, ← mkFreshLevelMVar)
    withNewMCtxDepth do
      let a ← hole
      let w ← mkFreshLevelMVar
      let pol (l : Level) (n : Expr) := mkAppN (mkConst ``pol [l]) #[mkSort l, n]
      after "levels, assigned" (outer ++ [("a", a)]) do return s!"{← isDefEq (pol w a) (pol levelOne (lit 3))}, {← instantiateLevelMVars w}"
      after "levels, one waits" (outer ++ [("a", a)]) do return s!"{← isDefEq (pol u a) (pol (mkLevelMax v levelOne) (lit 3))}"
      after "levels, aux" (outer ++ [("a", a)]) do return s!"{← isExprDefEqAux (pol u a) (pol v (lit 3))}"
    -- instances: with an output that's known by comparison, one that waits
    let (n, m, k) := (← hole, ← hole, ← hole)
    k.mvarId!.assign (← mkAppM ``HAdd.hAdd #[n, lit 1])
    let ms := [("n", n), ("m", m), ("k", k)]
    after "synthInstance? of one that waits" ms do return toString (← synthInstance? (mkApp2 (mkConst ``Of) k m)).isSome
    after "trySynthInstance of it" ms do return match ← trySynthInstance (mkApp2 (mkConst ``Of) k m) with | .some _ => "some" | .none => "none" | .undef => "undef"
    let i ← hole (mkApp2 (mkConst ``Of) k m) .synthetic
    after "synthPending of it" ms do return toString (← Meta.synthPending i.mvarId!)
    n.mvarId!.assign (lit 3)
    after "with a number" ms do return toString (← synthInstance? (mkApp2 (mkConst ``Of) k m)).isSome
    -- a rewrite whose pattern waits
    let ty ← withLocalDeclD `n nat fun n => do mkForallFVars #[n] (← mkEq (mkAppN (mkConst ``fn) #[n, mkApp f z]) n)
    withLocalDeclD `h ty fun h => withNewMCtxDepth do
      let goal ← mkFreshExprMVar (← mkEq (mkAppN (mkConst ``fn) #[lit 7, mkApp g z]) (lit 2))
      after "rewrite" outer do let r ← goal.mvarId!.rewrite (← goal.mvarId!.getType) h; return s!"{r.mvarIds.length} left"
      let goal ← mkFreshExprMVar (← mkEq (mkAppN (mkConst ``fn) #[lit 7, mkApp f z]) (mkAppN (mkConst ``fn) #[lit 7, mkApp g z]))
      after "rewrite, the first is right" outer do let r ← goal.mvarId!.rewrite (← goal.mvarId!.getType) h; return s!"{r.mvarIds.length} left, {r.eNew.getAppNumArgs}"
    -- what goes through a value on its way to nothing
    let (p, q, r) := (← hole, ← hole, ← hole)
    q.mvarId!.assign (← mkAppM ``hid #[p]); r.mvarId!.assign (← mkAppM ``hid #[q]); p.mvarId!.assign (lit 1)
    withNewMCtxDepth do
      let (l, s) := (mkApp f r, mkApp g (lit 1))
      after "isDefEq that waits, r's value" [("p", p), ("q", q), ("r", r)] do return toString (← isDefEq l s)
      after "whnf" [("p", p), ("q", q), ("r", r)] do return toString (← whnf l).getAppFn.isMVar
      after "isDefEq inside a comparison" [("p", p), ("q", q), ("r", r)] do return toString (← isDefEq (mkAppN (mkConst ``fn) #[l, lit 1]) (mkAppN (mkConst ``fn) #[s, lit 1]))
