import Lean
/-!
spec 027 FR27: `Simp.mainCore` begins with the state that it's given, and what that state's cache has for a term is its answer,
in a native run as in Lean's. `grind` hands one state from call to call, thousands of times.
-/
open Lean Meta

def nat := mkConst ``Nat
def add (a b : Expr) := mkNatAdd a b
def f := mkConst ``Nat.succ

/-- `simp only` with `Nat.add_zero`, from the state `s`. -/
def run (s : Simp.State) (e : Expr) (cfg : Simp.Config := {}) : MetaM (Simp.Result × Simp.State) := do
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``Nat.add_zero
  let ctx ← Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  Simp.mainCore e ctx s (methods := ← Simp.mkDefaultMethods)

def size (s : Simp.State) : Nat := s.cache.fold (fun n _ _ => n + 1) 0

/-- `hide`: a variable whose name is a number. `under`: there's a binder, whose entries slean doesn't keep: no other call has
its variable. -/
def say (what : String) (s : Simp.State) (e : Expr) (cfg : Simp.Config := {}) (hide? : Option Expr := none) (under := false) :
    MetaM Simp.State := do
  try
    let (r, s') ← run s e cfg
    let shown := if let some x := hide? then r.expr.replaceFVar x (mkConst `it) else r.expr
    let kept := if under then m!"" else m!" {size s'} in the cache,"
    logInfo m!"{what}: {e} ⇒ {shown}{if r.proof?.isSome then ", with a proof" else ""};{kept} {s'.numSteps} steps"
    return s'
  catch ex =>
    logInfo m!"{what}: {if hide?.isSome then m!"an exception" else ex.toMessageData}"
    return s

run_meta do
  withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => do
    let zero := mkNatLit 0
    let e := mkApp f (add x zero)
    -- the second call finds the first one's results
    let s ← say "first" {} e
    let s ← say "again" s e
    let s ← say "more" s (add e (add y zero))
    discard <| say "a part of it" s (add x zero)
    -- an entry that no theorem gives: it's the answer, wherever the term stands
    let own (k r : Expr) (proof? : Option Expr := none) (cache := true) : Simp.State :=
      { cache := ({} : Simp.Cache).insert k { expr := r, proof?, cache } }
    let wrong := own (add x zero) y
    discard <| say "an entry" wrong (add x zero)
    discard <| say "an entry, inside" wrong (mkApp f (add x zero))
    discard <| say "an entry, twice inside" wrong (add (add x zero) (add x zero))
    discard <| say "another term" wrong (add y zero)
    discard <| say "an entry with a proof" (own (add x zero) y (some (mkConst ``True.intro))) (add x zero)
    discard <| say "an entry not to be cached" (own (add x zero) y (cache := false)) (mkApp f (add x zero))
    discard <| say "without memoize" wrong (mkApp f (add x zero)) { memoize := false }
    -- the names of bound variables don't count, a bound variable's term isn't there
    let lam (n : Name) (b : Expr) := mkLambda n .default nat b
    discard <| say "another binder's name" (own (lam `a (add (.bvar 0) zero)) (lam `b (.bvar 0))) (lam `c (add (.bvar 0) zero))
    discard <| say "under a binder" wrong (lam `a (add (add x zero) (.bvar 0))) (under := true)
    discard <| say "a variable of its own" wrong (lam `x (add (.bvar 0) zero)) (under := true)
    -- an entry of a hypothesis that's gone
    let gone ← withLocalDeclD `z nat fun z => return own (add z zero) x
    discard <| say "a variable that's gone" gone (add y zero)
    let (z, gone) ← withLocalDeclD `z nat fun z => return (z, own (add x zero) (mkApp f z))
    discard <| say "a result with a variable that's gone" gone (add (add x zero) (add y zero)) (hide? := z)
    -- metavariables
    let m ← mkFreshExprMVar nat
    let s := own (add m zero) y
    discard <| say "a metavariable's" s (add m zero)
    discard <| say "another metavariable's" s (add (← mkFreshExprMVar nat) zero)
    discard <| say "a result with a metavariable" (own (add x zero) (mkApp f m)) (add (add x zero) y)
    m.mvarId!.assign x
    discard <| say "assigned since" s (add m zero)
    discard <| say "assigned since, by its value" s (add x zero)
    discard <| say "a result with it, assigned since" (own (add y zero) (mkApp f m)) (add (add y zero) y)
    -- where Lean begins with an empty cache for a while: under a new hypothesis, for `contextual`
    let p := mkNatEq x zero
    let e ← mkArrow p (mkNatEq (add x zero) y)
    discard <| say "under a hypothesis" wrong e
    discard <| say "under a hypothesis, contextual" wrong e { contextual := true }

-- one state through 300 calls, each with a term of its own
run_meta do
  withLocalDeclD `x nat fun x => do
    let mut s : Simp.State := {}
    for i in [0:300] do
      let (r, s') ← run s (add (add x (mkNatLit (i + 1))) (mkNatLit 0))
      unless r.expr == add x (mkNatLit (i + 1)) do throwError "{r.expr}"
      s := s'
    logInfo m!"{size s} in the cache, {s.numSteps} steps"

/-- `e` by `simp` or by `dsimp` from the state `s`, where `act` runs before each term is visited. (How many entries there are
isn't said: slean gives those of the running call to Lean's code only at its end.) -/
def runWith (act : Expr → SimpM Unit) (e : Expr) (s : Simp.State := {}) (dsimp := false) : MetaM Unit := do
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``Nat.add_zero
  let ctx ← Simp.mkContext {} (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let m ← Simp.mkDefaultMethods
  let m := { m with pre := fun e => do act e; m.pre e, dpre := fun e => do act e; m.dpre e }
  if dsimp then
    let (r, s) ← Simp.dsimpMainCore e ctx s m
    logInfo m!"{e} ⇒ {r}; {s.dsimpCache.contains ⟨e⟩}"
  else
    let (r, s) ← Simp.mainCore e ctx s m
    logInfo m!"{e} ⇒ {r.expr}; {s.cache.contains e}"

-- what a simproc files in the state itself is found from there on
run_meta do
  withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => do
    let one := mkNatLit 1
    let (a, b) := (mkApp f x, mkApp f y)
    let file (k r : Expr) : SimpM Unit := modify fun s => { s with cache := s.cache.insert k { expr := r } }
    let at_ (t : Expr) (k : SimpM Unit) (e : Expr) : SimpM Unit := if e == t then k else return
    runWith (at_ b (file a y)) (add b a)
    runWith (at_ b (file a y)) (add a b)
    runWith (at_ b (file a one)) (add b (add a a))
    -- a result with the variable of the binder that the simproc runs under
    let bound (k : Expr → SimpM Unit) : SimpM Unit := do if let some d := (← getLCtx).lastDecl then k d.toExpr
    runWith (at_ b (bound (file a))) (mkLambda `z .default nat (add b (add a (.bvar 0))))
    -- all of it taken away again
    runWith (at_ b (modify ({ · with cache := {} }))) (add (add b a) x) (s := { cache := ({} : Simp.Cache).insert a { expr := y } })

-- the state's `dsimpCache` is `dsimp`'s to ask, but not for another `dsimp` inside of it, and an exception empties it
run_meta do
  withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => do
    let zero := mkNatLit 0
    let e := add x zero
    let s : Simp.State := { dsimpCache := ({} : ExprStructMap Expr).insert ⟨e⟩ y }
    let nothing (_ : Expr) : SimpM Unit := return
    runWith nothing e s (dsimp := true)
    runWith nothing (mkApp f e) s (dsimp := true)
    runWith nothing (mkLambda `a .default nat (add e (.bvar 0))) s (dsimp := true)
    runWith nothing (add y zero) s (dsimp := true)
    let b := mkApp f y
    let inside (t : Expr) (e' : Expr) : SimpM Unit := do
      if e' == b then logInfo m!"inside: {t} ⇒ {← Simp.dsimp t}"
    runWith (inside e) (add b e) s (dsimp := true)
    runWith (inside e) (add b x) s
    let fails (e' : Expr) : SimpM Unit := do
      if e' == x then throwError "no"
      if e' == b then
        try discard <| Simp.dsimp (mkApp f x) catch ex => logInfo m!"{ex.toMessageData}; {(← get).dsimpCache.size} in the cache"
    runWith fails b s
