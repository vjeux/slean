import Lean
open Lean Meta

/-! `instantiateMVars` in contexts made at random (spec 027 FR66, FR58): metavariables whose values name others,
delayed assignments inside one another, some of them unknown, with arguments that stand under binders or are more
than the variables, universe metavariables, and terms that share their parts. For each context: what
`instantiateMVars` gives, of how many objects, and what it keeps as the metavariables' values; then what four of
Meta's questions, which instantiate the same terms, give and keep. All names are the test's own. -/

structure MV where
  id : MVarId
  /-- the scope whose variables it sees -/
  scope : Nat
  /-- how many numbers it takes -/
  arity : Nat
  /-- how large its value is with all others in it -/
  size : Nat
  deriving Inhabited

/-- What a term can name. A scope sees the variables and metavariables of the one it lies in, its `parent`. -/
structure Case where
  parent : Array Nat := #[0]
  vars : Array Nat := #[2]
  mvars : Array MV := #[]
  lmvars : Array LMVarId := #[]

structure St where
  seed : Nat
  /-- the terms made so far, each with its scope and how many numbers it takes -/
  pool : Array (Nat × Nat × Expr) := #[]

abbrev R := StateT St MetaM

def rand (n : Nat) : R Nat := modifyGet fun s =>
  let next := (s.seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  (next / 2 ^ 33 % n, { s with seed := next })

def nat : Expr := mkConst ``Nat

/-- the type of what takes `n` numbers and gives one -/
def fn : Nat → Expr
  | 0 => nat
  | n + 1 => .forallE `z nat (fn n) .default

def var (scope i : Nat) : Expr := .fvar ⟨.num (.num `x scope) i⟩

/-- whether `scope` is `outer`, or lies in it -/
partial def Case.sees (c : Case) (scope outer : Nat) : Bool :=
  scope == outer || (scope > outer && c.sees c.parent[scope]! outer)

partial def Case.lctx (c : Case) (scope : Nat) : LocalContext := Id.run do
  let mut l := if scope == 0 then {} else c.lctx c.parent[scope]!
  for i in [0:c.vars[scope]!] do
    l := l.mkLocalDecl (var scope i).fvarId! (.mkSimple s!"x{scope}_{i}") nat
  return l

/-- how large `e` is with the metavariables' values in it -/
partial def Case.size (c : Case) (e : Expr) : Nat :=
  match e with
  | .mvar id => ((c.mvars.find? (·.id == id)).map (·.size)).getD 1
  | .app f a => c.size f + c.size a
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => c.size b + 1
  | .letE _ _ v b _ => c.size v + c.size b + 1
  | _ => 1

def level (c : Case) : Nat → R Level
  | 0 => do
    match ← rand 5 with
    | 0 => return .zero
    | 1 => return .param (if (← rand 2) == 0 then `u else `v)
    | _ => if c.lmvars.isEmpty then return .zero else return .mvar c.lmvars[← rand c.lmvars.size]!
  | n + 1 => do
    match ← rand 6 with
    | 0 => level c 0
    | 1 | 2 => return .succ (← level c n)
    | 3 | 4 => return .max (← level c n) (← level c n)
    | _ => return .imax (← level c n) (← level c n)

mutual
/-- A term in `scope` that takes `arity` numbers, under `bs` binders; now and then one that was made before. -/
partial def term (c : Case) (size arity bs scope : Nat) : R Expr := do
  if (← rand 4) == 0 then
    let fit := (← get).pool.filter fun (s, a, e) =>
      a == arity && e.looseBVarRange ≤ bs && c.sees scope s
    if !fit.isEmpty then return fit[← rand fit.size]!.2.2
  let e ← newTerm c size arity bs scope
  modify fun s => { s with pool := s.pool.push (scope, arity, e) }
  return e

partial def newTerm (c : Case) (size arity bs scope : Nat) : R Expr := do
  let sub (arity bs : Nat) := term c (size - 1) arity bs scope
  -- a metavariable with the arguments that it's short of
  let fit := c.mvars.filter fun m =>
    m.arity ≥ arity && (m.arity == arity || size > 0) && m.size < 60 && c.sees scope m.scope
  if !fit.isEmpty && (← rand 3) != 0 then
    let m := fit[← rand fit.size]!
    let mut e := Expr.mvar m.id
    for _ in [arity:m.arity] do e := .app e (← term c (size / 2) 0 bs scope)
    return e
  if arity > 0 then
    if arity == 1 && (← rand 3) == 0 then return mkConst ``Nat.succ
    if arity == 2 && (← rand 3) == 0 then return mkConst ``Nat.add
    return .lam `z nat (← sub (arity - 1) (bs + 1)) .default
  if size > 0 then
    match ← rand 9 with
    | 0 | 1 => return mkApp2 (mkConst ``Nat.add) (← sub 0 bs) (← sub 0 bs)
    | 2 => return .app (mkConst ``Nat.succ) (← sub 0 bs)
    | 3 => return .app (← sub 1 bs) (← sub 0 bs)
    | 4 => return .letE `z nat (← sub 0 bs) (← sub 0 (bs + 1)) (nondep := (← rand 2) == 0)
    | 5 => return .mdata (KVMap.empty.insert `note (.ofBool true)) (← sub 0 bs)
    | 6 =>
      let pair := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) nat nat (← sub 0 bs) (← sub 0 bs)
      return .proj ``Prod (← rand 2) pair
    | 7 =>
      -- a number that forgets a sort
      let l ← level c 2
      let body := (← sub 0 bs).liftLooseBVars 0 1
      return .app (.lam `s (.sort (.succ l)) body .default) (.sort l)
    | _ => pure ()
  if bs > 0 && (← rand 2) == 0 then return .bvar (← rand bs)
  if (← rand 5) == 0 then return mkRawNatLit (← rand 3)
  let mut s := scope
  while s > 0 && (← rand 2) == 0 do s := c.parent[s]!
  return var s (← rand c.vars[s]!)
end

def declare (c : Case) (id : MVarId) (scope arity size : Nat) (kind : MetavarKind) : R MV := do
  modifyMCtx fun m => m.addExprMVarDecl id .anonymous (c.lctx scope) #[] (fn arity) kind
  return { id, scope, arity, size }

/-- A context: whatever has a value names only what was there before. -/
def context : R Case := do
  let mut c : Case := {}
  for s in [1:2 + (← rand 5)] do
    c := { c with parent := c.parent.push (← rand s), vars := c.vars.push (1 + (← rand 2)) }
  for i in [0:4] do
    let id : LMVarId := ⟨.num `l i⟩
    modifyMCtx fun m => m.addLevelMVarDecl id
    if (← rand 4) != 0 then assignLevelMVar id (← level c 2)
    c := { c with lmvars := c.lmvars.push id }
  for i in [0:4 + (← rand 12)] do
    let size := 1 + (← rand 4)
    if (← rand 2) == 0 then
      let scope := 1 + (← rand (c.parent.size - 1))
      let (vars, more) := (c.vars[scope]!, ← rand 2)
      let v ← term c size more 0 scope
      let pending ← declare c ⟨.num `p i⟩ scope more (c.size v) .syntheticOpaque
      if (← rand 6) != 0 then pending.id.assign v
      let delayed ← declare c ⟨.num `d i⟩ c.parent[scope]! (vars + more) (c.size v) .syntheticOpaque
      assignDelayedMVar delayed.id ((Array.range vars).map (var scope)) pending.id
      if (← rand 3) == 0 then c := { c with mvars := c.mvars.push pending }
      c := { c with mvars := c.mvars.push delayed }
    else
      let (scope, arity) := (← rand c.parent.size, ← rand 3)
      let v ← term c size arity 0 scope
      let m ← declare c ⟨.num `m i⟩ scope arity (c.size v) .natural
      if (← rand 5) != 0 then m.id.assign v
      c := { c with mvars := c.mvars.push m }
  return c

/-- `e` as a number, the metavariables that Meta made on its way all taken for one -/
def digest (e : Expr) : UInt64 :=
  let mine (n : Name) := (`l).isPrefixOf n || (`m).isPrefixOf n || (`p).isPrefixOf n || (`d).isPrefixOf n || n == `ask
  hash <| e.replace fun
    | .mvar id => if mine id.name then none else some (.const `other [])
    | _ => none

/-- what is kept as the metavariables' values, and in how many objects where they are Lean's own -/
unsafe def kept (c : Case) (objects : Bool) : MetaM UInt64 := do
  let mut h := 7
  for m in c.mvars ++ #[{ id := ⟨`ask⟩, scope := 0, arity := 0, size := 0 }] do
    if let some v ← getExprMVarAssignment? m.id then
      h := mixHash h (digest v)
      if objects then h := mixHash h (hash (← v.numObjs))
    else if let some d ← getDelayedMVarAssignment? m.id then
      if let some v ← getExprMVarAssignment? d.mvarIdPending then
        h := mixHash h (digest v)
        if objects then h := mixHash h (hash (← v.numObjs))
  for l in c.lmvars do
    if let some v ← getLevelMVarAssignment? l then h := mixHash h (hash v)
  return h

/-- the answer of `ask`, and what it keeps -/
unsafe def asked (c : Case) (ask : MetaM UInt64) : MetaM String := withoutModifyingState do
  let r ← try pure (toString (← ask)) catch _ => pure "throws"
  return s!"{r}/{← kept c false}"

unsafe def one (seed : Nat) : MetaM String := withoutModifyingState do
  let ((c, e, e', o), _) ← StateT.run (s := { seed }) do
    let c ← context
    -- (the third under two binders that aren't there)
    return (c, ← term c 6 0 0 0, ← term c 4 0 0 0, ← term c 6 0 2 0)
  let objects ← withoutModifyingState do
    let r ← instantiateMVars e
    let o ← instantiateMVars o
    return s!"{digest r} {← r.numObjs} {digest o} {← o.numObjs}/{← kept c true}"
  withLCtx (c.lctx 0) #[] do
    let whnf ← asked c do return digest (← whnfCore e)
    let same ← asked c do return hash (← isDefEq e e')
    let find ← asked c do return digest (← kabstract e e')
    let give ← asked c do
      modifyMCtx fun m => m.addExprMVarDecl ⟨`ask⟩ .anonymous (c.lctx 0) #[] nat .natural
      return hash (← isDefEq (.mvar ⟨`ask⟩) e)
    return s!"{seed}: {objects}; {whnf}; {same}; {find}; {give}"

set_option maxHeartbeats 0 in
run_meta do
  for seed in [0:400] do
    IO.println (← unsafe one seed)
