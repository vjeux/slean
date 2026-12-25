import Lean
/-!
spec 027 FR27: `simp` has one `Simp.State`. Code of the caller's (a simproc, a discharger, a `pre`, `post` or `dpost`) finds in it what
the run has found by then: the answers in `cache` and `dsimpCache`, `congrCache`, the theorems used, `numSteps`, and under
`diagnostics` the counters. And the run goes on with what that code leaves there, more or less than it found.

Until Dec 24, 2026, such code found an empty state, and what it took out of it stayed in the run.
-/
open Lean Meta Simp
set_option Elab.async false
axiom f : Nat → Nat
axiom g : Nat → Nat
axiom h : Nat → Nat → Nat
axiom P : Nat → Prop
axiom Q : Nat → Prop
axiom f_eq (n : Nat) : f n = n
axiom g_eq (n : Nat) (h : P n) : g n = n
axiom g_eq' (n : Nat) (h : P (f n)) (h' : Q (f n)) : g n = n
def k (n : Nat) : Nat := n + 0
def l (n : Nat) : Nat := k n
def c (n : Name) (e : Expr) := mkApp (mkConst n) e
def and (x y : Expr) := mkApp2 (mkConst ``And) x y
def base := Simp.mkDefaultMethodsCore #[]
def sorted (a : Array String) := a.qsort (· < ·) |>.toList
/-- `e` without the number of a binder's variable that has left the local context (`_fvar.7`). -/
def plain (e : Expr) : MetaM String := do
  match (toString (← ppExpr e)).splitOn "_fvar." with
  | [] => return ""
  | s :: rest => return rest.foldl (init := s) fun a b => a ++ "x" ++ (b.dropWhile Char.isDigit).toString
def origin (o : Origin) : String := if o matches .fvar _ then "a hypothesis" else toString o.key
/-- What the state has: each answer, the theorems by when they were used, and how many steps were taken. -/
def shown (s : Simp.State) : MetaM String := do
  let answers ← s.cache.toList.toArray.mapM fun (k, r) => return s!"{← plain k} ↦ {← plain r.expr}"
  let dsimps ← s.dsimpCache.toArray.mapM fun (k, r) => return s!"{← plain k.val} ↦ {← plain r}"
  let congrs ← s.congrCache.toArray.mapM fun (k, r) => return s!"{← plain k}{if r.isSome then "" else " none"}"
  let used := s.usedTheorems.toArray.map origin
  return s!"{s.numSteps} steps; used {used.toList}; answers {sorted answers}; dsimp's {sorted dsimps}; congruences {sorted congrs}"
def ctx (ns : List Name) (cfg : Simp.Config := {}) (unfold : List Name := []) (congr : SimpCongrTheorems := {}) : MetaM Simp.Context := do
  let mut s : SimpTheorems := {}
  for n in ns do s ← s.addConst n
  for n in unfold do s := s.addDeclToUnfoldCore n
  Simp.mkContext cfg (simpTheorems := #[s]) (congrTheorems := congr)
def saysOf (what : String) (x : MetaM (Expr × Simp.State)) (shown : Simp.State → MetaM String := shown) : MetaM Unit := do
  IO.println s!"== {what}"
  try
    let (r, s) ← x
    IO.println s!"  {← ppExpr r}\n  after it: {← shown s}"
  catch e => IO.println s!"  throws {← e.toMessageData.toString}"
def simped (e : Expr) (ns : List Name) (m : Simp.Methods) (cfg : Simp.Config := {}) (unfold : List Name := []) : MetaM (Expr × Simp.State) := do
  let (r, s) ← Simp.mainCore e (← ctx ns cfg unfold) {} m
  return (r.expr, s)
def says (what : String) (e : Expr) (m : Simp.Methods) (ns : List Name := [``f_eq, ``g_eq]) (cfg : Simp.Config := {}) : MetaM Unit :=
  saysOf what (simped e ns m cfg)
/-- Shows the state at each term that is an application of `n`. -/
def at' (n : Name) (where_ : String) (old : Simproc) : Simproc := fun e => do
  if e.isAppOf n then IO.println s!"  {where_} {← ppExpr e}: {← shown (← get)}"
  old e

/-! ## `pre`, `post`, a discharger, code that changes the state, binders, exceptions -/
run_meta withLocalDeclD `a (mkConst ``Nat) fun a => do
  let pf (x : Expr) := c ``P (c ``f x)
  -- a post and a pre
  says "post" (and (pf a) (and (pf (c ``g a)) (pf a))) { base with post := at' ``g "at" base.post }
  says "pre" (and (pf a) (pf (c ``f (c ``g a)))) { base with pre := at' ``g "at" base.pre }
  -- a discharger, which says no, or proves it by `sorry`
  let dis (ok : Bool) : Simp.Discharge := fun e => do
    IO.println s!"  asked for {← ppExpr e}: {← shown (← get)}"
    if ok then return some (← mkSorry e true) else return none
  says "discharger, no" (and (pf a) (pf (c ``g a))) { base with discharge? := dis false }
  says "discharger, yes" (and (pf a) (and (pf (c ``g a)) (pf (c ``g a)))) { base with discharge? := dis true }
  -- one that runs `simp` itself, whose answers are the run's
  let runs : Simproc := fun e => do
    if e.isAppOfArity ``g 1 then
      let r ← Simp.simp (c ``f (c ``f e.appArg!))
      IO.println s!"  by itself: {← ppExpr r.expr}; {← shown (← get)}"
    base.post e
  says "a post that runs simp" (and (pf (c ``g a)) (and (pf (c ``g a)) (pf (c ``f a)))) { base with post := runs }
  -- one that puts answers and theorems there
  let puts : Simproc := fun e => do
    if e.isAppOfArity ``g 1 then
      modify fun s => { s with cache := s.cache.insert (c ``f (c ``f a)) { expr := mkNatLit 7 }, numSteps := s.numSteps + 100,
                               usedTheorems := s.usedTheorems.insert (.decl ``Nat.add_comm) }
    return .continue
  says "a post that puts an answer there" (and (pf (c ``g a)) (pf (c ``f a))) { base with post := puts }
  -- one that empties it
  let empties : Simproc := fun e => do
    if e.isAppOfArity ``g 1 then modify fun s => { s with cache := {}, usedTheorems := {}, congrCache := {}, dsimpCache := {} }
    return .continue
  says "a post that empties it" (and (pf a) (and (pf (c ``g a)) (pf a))) { base with post := empties }
  -- `numSteps` against `maxSteps`
  says "a post that takes the steps" (and (pf (c ``g a)) (pf a)) { base with post := fun e => do
    if e.isAppOfArity ``g 1 then modify fun s => { s with numSteps := 1000 }
    return .continue } (cfg := { maxSteps := 500 })
  -- under a binder
  let lam (b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkSort 1) (mkForall `n .default (mkConst ``Nat) b) (mkConst ``True)
  says "under a binder" (lam (and (pf (mkBVar 0)) (and (pf (c ``g (mkBVar 0))) (pf a)))) { base with post := at' ``g "at" base.post }
  -- an exception
  says "one that throws" (and (pf a) (pf (c ``g a))) { base with post := fun e => do
    if e.isAppOfArity ``g 1 then throwError "at {e}: {← shown (← get)}"
    base.post e }
  -- one that throws, caught by one that goes on
  says "one that throws inside of its own simp" (and (pf a) (pf (c ``g (c ``f a)))) { base with post := fun e => do
    if e.isAppOfArity ``g 1 then
      try discard <| Simp.simp (c ``h (c ``f a)); throwError "no" catch _ => IO.println s!"  caught: {← shown (← get)}"
    return .continue }
  -- a hypothesis
  says "contextual" (← mkArrow (c ``P (c ``f a)) (and (pf (c ``g a)) (c ``P a))) { base with post := at' ``g "at" base.post } (cfg := { contextual := true })

/-! ## Dischargers that run `simp` and change the state, and `dsimp` -/
run_meta withLocalDeclD `a (mkConst ``Nat) fun a => do
  -- a discharger that runs `simp`: its answers go with it, whether it proves or not, and the theorems it used only where it doesn't
  for ok in [false, true] do
    for which in [``P, ``Q] do
      let dis : Simp.Discharge := fun e => do
        let r ← Simp.simp e
        IO.println s!"  {← ppExpr e}, now {← ppExpr r.expr}: {← shown (← get)}"
        if ok || e.isAppOf which then return some (← mkSorry e true) else return none
      saysOf s!"a discharger that runs simp, {ok} or for {which}" <| simped (and (c ``P (c ``g a)) (and (c ``P (c ``f a)) (c ``P (c ``g a)))) [``f_eq, ``g_eq'] { base with discharge? := dis }
  -- one that empties the state, or puts something there
  let dis : Simp.Discharge := fun e => do
    IO.println s!"  asked for {← ppExpr e}: {← shown (← get)}"
    modify fun s => { s with cache := {}, usedTheorems := ({} : UsedSimps).insert (.decl ``Nat.add_comm), numSteps := s.numSteps + 10 }
    if e.isAppOf ``Q then return none else return some (← mkSorry e true)
  saysOf "a discharger that empties the state, then saysOf no" <| simped (and (c ``P (c ``f a)) (and (c ``P (c ``g a)) (c ``P (c ``f a)))) [``f_eq, ``g_eq'] { base with discharge? := dis }
  saysOf "a discharger that empties the state, then saysOf yes" <| simped (and (c ``P (c ``f a)) (and (c ``P (c ``g a)) (c ``P (c ``f a)))) [``f_eq, ``g_eq] { base with discharge? := dis }
  -- one inside another: the discharger's `simp` asks the discharger again
  let deep : Simp.Discharge := fun e => do
    if (← readThe Simp.Context).dischargeDepth < 3 then
      let r ← Simp.simp (c ``P (c ``g (c ``f a)))
      IO.println s!"  at depth {(← readThe Simp.Context).dischargeDepth}, {← ppExpr r.expr}: {← shown (← get)}"
      return none
    return some (← mkSorry e true)
  saysOf "one inside another" <| simped (and (c ``P (c ``f a)) (c ``P (c ``g (c ``g a)))) [``f_eq, ``g_eq] { base with discharge? := deep }
  -- `dsimp`, with a `dpost` of the caller's
  let at'' (old : DSimproc) : DSimproc := fun e => do
    if e.isAppOfArity ``Nat.succ 1 then IO.println s!"  at {← ppExpr e}: {← shown (← get)}"
    old e
  let t := and (c ``P (c ``l a)) (and (c ``P (mkApp (mkConst ``Nat.succ) (c ``l a))) (c ``P (c ``l a)))
  saysOf "dsimp" do
    let (r, s) ← Simp.dsimpMain t (← ctx [] {} [``k, ``l]) {} { base with dpost := at'' base.dpost }
    return (r, { usedTheorems := s.usedTheorems })
  -- `dsimp` inside of `simp`, for a type that depends
  let fin (n : Expr) := c ``Fin n
  let dep := mkApp3 (mkConst ``Eq [1]) (fin (mkApp (mkConst ``Nat.succ) (c ``l a))) (mkApp (mkConst ``Fin.last) (c ``l a)) (mkApp (mkConst ``Fin.last) (c ``l a))
  saysOf "dsimp inside of simp" <| simped (mkNot (and dep (c ``P (c ``f a)))) [``f_eq] { base with dpost := at'' base.dpost } {} [``k, ``l]
  -- `dsimp` run by the caller's code within `dsimp`
  let runs (old : DSimproc) : DSimproc := fun e => do
    if e.isAppOfArity ``Nat.succ 1 then
      let r ← Simp.dsimp (c ``P (c ``l e.appArg!))
      IO.println s!"  {← ppExpr r}: {← shown (← get)}"
    old e
  saysOf "dsimp within dsimp" <| simped (mkNot (and dep (c ``P (c ``f a)))) [``f_eq] { base with dpost := runs base.dpost } {} [``k, ``l]
  saysOf "without memoize" <| simped (and (c ``P (c ``f a)) (and (c ``P (c ``g a)) (c ``P (c ``f a)))) [``f_eq, ``g_eq] { base with discharge? := dis } { memoize := false }

/-! ## The counters under `diagnostics`, Meta's among them -/
axiom g_two (n : Nat) (h : P (f n)) : g n = f n
@[congr] axiom P_congr {a b : Nat} (h : a = b) : P a = P b
def counted (s : Simp.State) : MetaM String := do
  let of (m : PHashMap Origin Nat) := sorted (m.foldl (init := #[]) fun a o n => a.push s!"{origin o} {n}")
  let congrs := sorted (s.diag.congrThmCounter.foldl (init := #[]) fun a o n => a.push s!"{o} {n}")
  let m := (← getThe Meta.State).diag
  let ofMeta (m : PHashMap Name Nat) := sorted (m.foldl (init := #[]) fun a o n => a.push s!"{o} {n}")
  return s!"{s.numSteps} steps; used {of s.diag.usedThmCounter}; tried {of s.diag.triedThmCounter}; congruences {congrs}; bad keys {s.diag.thmsWithBadKeys.size}; unfolded {ofMeta m.unfoldCounter}; instances {ofMeta m.instanceCounter}"
run_meta withLocalDeclD `a (mkConst ``Nat) fun a => withOptions (diagnostics.set · true) do
  let with' (what : String) (e : Expr) (m : Simp.Methods) (cfg : Simp.Config := {}) : MetaM Unit := saysOf what (shown := counted) do
    let (r, s) ← Simp.mainCore e (← ctx [``f_eq, ``g_eq, ``g_two] cfg [``k] (← getSimpCongrTheorems)) {} m
    return (r.expr, s)
  let e := and (c ``P (c ``f (c ``k a))) (and (c ``P (c ``g a)) (c ``P (c ``f a)))
  let at'' (old : Simproc) : Simproc := fun e => do
    if e.isAppOfArity ``g 1 then IO.println s!"  at {← ppExpr e}: {← counted (← get)}"
    old e
  with' "post" e { base with post := at'' base.post }
  for ok in [false, true] do
    with' s!"a discharger, {ok}" e { base with discharge? := fun e => do
      IO.println s!"  asked for {← ppExpr e}: {← counted (← get)}"
      if ok then return some (← mkSorry e true) else return none }
  with' "a discharger that runs simp" e { base with discharge? := fun e => do
      let r ← Simp.simp (c ``P (c ``f (c ``k a)))
      IO.println s!"  asked for {← ppExpr e}, {← ppExpr r.expr}: {← counted (← get)}"
      return none }
  with' "one that empties the counters" e { base with post := fun e => do
    if e.isAppOfArity ``g 1 then modify fun s => { s with diag := {} }
    base.post e }
  with' "one that throws" e { base with post := fun e => do
    if e.isAppOfArity ``g 1 then throwError "no"
    base.post e }
  with' "without the index" e { base with post := at'' base.post } { index := false }

/-! ## Entries that name metavariables, of theorems with variables that only a hypothesis has -/
axiom f_by (n m : Nat) (_ : g m = h n m) : f n = n
axiom g_all (m : Nat) : g m = h m m
/-- `e`, and what the context has of each metavariable in it: the depth, the name, the number, and whether it has a value. -/
def declared (e : Expr) : MetaM String := do
  let mctx ← getMCtx
  let ms ← (e.collectMVars {}).result.mapM fun m => do
    let some d := mctx.decls.find? m | return "not declared"
    return s!"{d.depth} {d.userName} {d.index}{if ← m.isAssigned then " assigned" else ""}"
  return s!"{← plain e}{if ms.isEmpty then "" else toString ms.toList}"
run_meta withLocalDeclD `a (mkConst ``Nat) fun a => do
  let shows (where_ : String) (old : Simproc) : Simproc := fun e => do
    let answers ← (← get).cache.toList.toArray.mapM fun (k, r) => return s!"{← declared k} ↦ {← declared r.expr}"
    IO.println s!"  {where_} {← declared e}: {answers.toList}"
    old e
  -- a hypothesis that stays open: its metavariables' depth ends, and the entries stay
  saysOf "a pre, no proof" <| simped (and (c ``P (c ``f a)) (c ``P (c ``f (c ``f a)))) [``f_by] { base with pre := shows "at" base.pre }
  -- one that the hypothesis determines
  saysOf "a post, a proof" <| simped (and (c ``P (c ``f a)) (c ``P (c ``f (c ``f a)))) [``f_by, ``g_all] { base with post := shows "at" base.post }

/-! ## What a simproc says of `cache` -/
run_meta withLocalDeclD `a (mkConst ``Nat) fun a => do
  let e := and (c ``P (c ``g a)) (and (c ``Q (c ``g a)) (c ``P (c ``k (c ``g a))))
  for done in [true, false] do
    let answers (what : String) : Simproc := fun e => do
      unless e.isAppOfArity ``g 1 do return .continue
      IO.println s!"  {what} at {← ppExpr e}"
      let r := { expr := e.appArg!, cache := false }
      return if done then .done r else .visit r
    -- a method's result isn't kept, a simproc's is: `Step.addExtraArgs` makes it anew
    saysOf s!"a pre, {done}" <| simped e [] { base with pre := answers "pre" }
    for post in [false, true] do
      let s : Simprocs := ({} : Simprocs).addCore #[.const ``g 1, .star] `answers post (.inl (answers "simproc"))
      saysOf s!"a simproc, {done}, post {post}" <| simped e [] (Simp.mkDefaultMethodsCore #[s])

/-! ## A discharger that puts another cache there, and goes on -/
run_meta withLocalDeclD `a (mkConst ``Nat) fun a => do
  let e := and (c ``P (c ``f a)) (and (c ``P (c ``g a)) (and (c ``P (c ``g (c ``f a))) (c ``Q (c ``f (c ``f a)))))
  for ok in [false, true] do
    for what in ["nothing", "a new one", "one with an answer", "the old one again", "a new one, and one more discharger"] do
      let dis : Simp.Discharge := fun e => do
        IO.println s!"  asked for {← ppExpr e}: {← shown (← get)}"
        let old := (← get).cache
        let own := c ``Q (c ``f (c ``f e.appArg!))
        match what with
        | "nothing" => discard <| Simp.simp own
        | "a new one" => modify ({ · with cache := {} }); discard <| Simp.simp own
        | "one with an answer" => modify ({ · with cache := ({} : Simp.Cache).insert (c ``f (c ``f a)) { expr := mkNatLit 5 } }); discard <| Simp.simp own
        | "the old one again" => modify ({ · with cache := {} }); discard <| Simp.simp own; modify ({ · with cache := old }); discard <| Simp.simp (mkNot own)
        | _ =>
          modify ({ · with cache := {} })
          discard <| withPreservedCache do Simp.simp own
          discard <| Simp.simp (mkNot own)
        if ok then return some (← mkSorry e true) else return none
      saysOf s!"{what}, {ok}" <| simped e [``f_eq, ``g_eq] { base with discharge? := dis }
