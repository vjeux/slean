import Lean
open Lean Meta

/-! `letToHave` on the terms of six of Lean's own modules, with every `have` in them made a `let` again: called by name, which
works on Lean's terms, and by `simp`, which works on the engine's. A line says how many `let`s a term has, and for each of the two a
digest of what came out, with how many `let`s are left and how many are `have`s. -/

/-- `e` with every `have` a `let`. -/
partial def allLets (e : Expr) : Expr :=
  e.replace fun
    | .letE n t v b true => some (.letE n (allLets t) (allLets v) (allLets b) false)
    | _ => none

abbrev Seen := StateM (Std.HashMap ExprStructEq UInt64)

/-- A hash that sees which `let`s are `have`s. -/
partial def digest (e : Expr) : Seen UInt64 := do
  if let some h := (← get)[ExprStructEq.mk e]? then return h
  let h ← match e with
    | .app f a => return mixHash 3 (mixHash (← digest f) (← digest a))
    | .lam n t b bi => return mixHash (5 + hash bi) (mixHash n.hash (mixHash (← digest t) (← digest b)))
    | .forallE n t b bi => return mixHash (7 + hash bi) (mixHash n.hash (mixHash (← digest t) (← digest b)))
    | .letE n t v b have? =>
      return mixHash (if have? then 11 else 13) (mixHash n.hash (mixHash (← digest t) (mixHash (← digest v) (← digest b))))
    | .mdata _ b => return mixHash 17 (← digest b)
    | .proj n i b => return mixHash 19 (mixHash n.hash (mixHash i.toUInt64 (← digest b)))
    | e => pure e.hash
  modify (·.insert ⟨e⟩ h)
  return h

def digestOf (e : Expr) : UInt64 := (digest e).run' {} |>.run

def lets (e : Expr) : Nat × Nat := Id.run do
  let mut seen : Std.HashSet ExprStructEq := {}
  let mut todo := #[e]
  let mut (l, h) := (0, 0)
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if seen.contains ⟨e⟩ then continue
    seen := seen.insert ⟨e⟩
    match e with
    | .app f a => todo := todo.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .letE _ t v b nd => todo := todo.push t |>.push v |>.push b; if nd then h := h + 1 else l := l + 1
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return (l, h)

def bySimp (e : Expr) : MetaM Expr := do
  let ctx ← Simp.mkContext { zeta := false, zetaDelta := false, beta := false, eta := false, iota := false, proj := false, decide := false,
                             ground := false, contextual := false, memoize := true, failIfUnchanged := false, maxSteps := 1000000000 }
  return (← simp e ctx).1.expr

def ask (what : String) (k : MetaM Expr) : MetaM (String × UInt64 × Nat × Nat) := do
  try
    let e ← k
    let (l, h) := lets e
    return (what, digestOf e, l, h)
  catch ex => return (s!"{what} throws", hash (← ex.toMessageData.toString), 0, 0)

def modules : List Name := [`Init.Data.Array.Basic, `Init.Data.List.Lemmas, `Init.Omega.Constraint, `Std.Data.DHashMap.Internal.WF,
  `Lean.Meta.Tactic.Simp.Main, `Lean.Elab.Do.Legacy]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_meta do
  let env ← getEnv
  for m in modules do
    let some i := env.getModuleIdx? m | IO.println s!"{m}: not here"
    for c in env.header.moduleData[i]!.constNames do
      let some info := env.find? c | continue
      let some v := info.value? | continue
      let e := allLets v
      let (n, _) := lets e
      if n == 0 then continue
      let (a, h, l1, h1) ← ask "by name" (letToHave e)
      let (b, k, l2, h2) ← ask "by simp" (bySimp e)
      IO.println s!"{c}: {n} lets; {a} {h} {l1} {h1}; {b} {k} {l2} {h2}"
