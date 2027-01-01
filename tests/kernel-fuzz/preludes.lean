import Lean
open Lean Meta
set_option linter.unusedVariables false

/-! spec 040 FR100, spec 014 FR111: closed `Bool`s over preludes that aren't Lean's, which `cargo xtask oracle kernel-fuzz` compares with stock Lean's kernel. (By
soundness-redteam, who found with them that slean's kernel took every text for the first one's constructor, where a `String` of one's own has two: `False` went
through.)

A prelude is drawn first: `Bool`, `List` and `String` with their constructors in any order and with others beside them, what `String.ofList` gives for some
characters (another text's literal among that), and functions over these and over nested, mutual and indexed types, quotients and types in several universes. Then `EACH` closed `Bool`s are drawn: recursors,
casts along equations that hold and such that are only said to (by an axiom), fields, `let`s, texts and numbers around the places where one no longer fits into a
machine's word, and terms at whose comparison the kernel ends with an error though their values are equal (`byHidden`; perf-db found that none had been drawn). A case is one of them: its number divided by `EACH` is its prelude's. Asked is whether it equals `true` by `rfl`, and whether its negation does:
`1` for yes, `0` for no. `aside`: it came to a limit, and these aren't the same on both sides.

`KERNEL_FUZZ_SEED` (the first case), `KERNEL_FUZZ_COUNT` (how many), `KERNEL_FUZZ_SHOW` (the prelude and the terms). `KERNEL_FUZZ_TEXTS`: mostly texts.

`KERNEL_FUZZ_TO=DIR`: nothing is asked. Each prelude becomes the module `Prelude7` in that directory, and its closed `Bool`s, each compared with `true` in a
theorem that holds whatever comes of that, the module `Asked7`. `cargo xtask oracle decide-runs` has slean's kernel check these. With `KERNEL_FUZZ_FORGED` some
constants of the prelude are others than were checked, as in a wrong import. What Lean's kernel comes to a limit with is left out. -/

namespace Preludes

/-- The cases over one prelude. -/
def EACH : Nat := 25

structure G where
  s : UInt64
  /-- Constants to call. -/
  pool : Array (Expr × Expr) := #[]
  /-- Closed types: any, and those with a recursor into every type. -/
  types : Array Expr := #[]
  inductives : Array Expr := #[]
  /-- Whether texts can be written. -/
  texts : Bool := false
  /-- `KERNEL_FUZZ_TEXTS`. -/
  mostlyTexts : Bool := false

abbrev M := StateRefT G MetaM

/-- The quotient of `a` by a relation that no two of it have: every function can be asked for it. -/
def quotientOf (u : Level) (a : Expr) : Expr := mkApp2 (mkConst `Quot [u]) a (mkApp (mkConst `never [u]) a)
/-- The type that a quotient is one of. -/
def isQuotient (goal : Expr) : Option Expr := if goal.isAppOfArity `Quot 2 then some goal.appFn!.appArg! else none
def quotientMade (goal a : Expr) : Expr := mkAppN (mkConst `Quot.mk goal.getAppFn.constLevels!) (goal.getAppArgs.push a)

def rnd (k : Nat) : M Nat := do
  let g ← get
  let s := g.s ^^^ (g.s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  set { g with s }
  return (s >>> 11).toNat % k
def oneIn (k : Nat) : M Bool := return (← rnd k) == 0
def pick {α : Type} [Inhabited α] (xs : Array α) : M α := return xs[← rnd xs.size]!

/-- Small ones, and those around the places where a number no longer fits. -/
def number : M Nat := do
  match ← rnd 12 with
  | 0 => pick #[2^61 - 2, 2^61 - 1, 2^61, 2^61 + 1, 2^62, 2^63 - 1, 2^63, 2^64 - 1, 2^64, 2^64 + 1, 2^128, 2^128 - 1]
  | 1 => pick #[31, 32, 33, 60, 61, 62, 63, 64, 65, 127, 128]
  | _ => rnd 5

def text : M String := pick #["", "a", "b", "ab", "ba", "é", "aa", "∀b"]

/-- The operations on numbers by name, and whether they give a `Bool`. -/
def opNames : Array (Name × Bool) :=
  #[(`Nat.add, false), (`Nat.sub, false), (`Nat.mul, false), (`Nat.div, false), (`Nat.mod, false), (`Nat.gcd, false), (`Nat.land, false), (`Nat.lor, false),
    (`Nat.xor, false), (`Nat.shiftLeft, false), (`Nat.shiftRight, false), (`Nat.pow, false), (`Nat.beq, true), (`Nat.ble, true)]

/-- The variables of this type, and the functions that give one, with their arguments' types. -/
def locals (goal : Expr) : M (Array (Expr × Option Expr)) := do
  let mut found := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := d.type
    if ← withReducible (isDefEq t goal) then found := found.push (d.toExpr, none)
    else if let .forallE _ a b _ := t then
      if !b.hasLooseBVars && !a.isForall then
        if ← withReducible (isDefEq b goal) then found := found.push (d.toExpr, some a)
  return found

/-- `use`, a function of a `t`, gets `a`, and is told a type that comes to `t`. `a` is of one that's the same only by proof irrelevance, and comes to nothing: each part is right, and where `use` has
been applied there's an `a` of which the kernel finds no function type any more, or no type at all. (Up to v4.36.0 a recursor is stuck on a proof that's an axiom, from v4.37.0 on on any that isn't
the constructor as it stands, but there `PU`'s value is taken for its constructor. `Quot.lift` is stuck on an axiom, by way of a quotient of proofs.) -/
def byHidden (t a use : Expr) : M Expr := do
  let .lam n _ b i := use | throwError "a function"
  let (at0, one) := (Level.zero, Level.succ .zero)
  let quotient := (`HidQu, [], mkApp3 (mkConst `Quot.mk [at0]) (mkConst `True) (mkConst `anyTwo) (mkConst `True.intro))
  let pu (k : Level) := (`HidPU, [k], mkConst `PU.unit [k])
  let at_ (k : Level) := (`HidAt, [k], mkConst `At.mk [k])
  let (hide, hid, k, made) ← pick #[(`hideAx, pu at0), (`hidePU, pu at0), (`hidePU, pu one), (`hideAt, at_ at0), (`hideBy, at_ at0), (`hideBy, at_ one), (`hideQu, quotient), (`hideQu, quotient),
    (`hideQuBy, quotient)]
  -- (a proposition has functions of its own: what's in a universe above it would be no proposition)
  let (own, w) : (Name → Name) × List Level := match ← getLevel t with
    | .succ w => (id, [w])
    | _ => (fun n => .str n "ofProp", [])
  let ofAxiom := hide == `hideAx || hide == `hideAt || hide == `hideQu || hide == `hideQuBy
  return mkApp (.lam n (mkApp2 (mkConst (own hid) (w ++ k)) t made) b i) (mkApp2 (mkConst (own hide) (w ++ if ofAxiom then [] else k)) t a)

/-- `m`, of the type `goal`, cast along `h : x = y`, two terms of the type `a`, whose universe is `u`. -/
def castBy (goal a x y m h : Expr) (u : Option Level := none) : M Expr := do
  let (u, v) := (← match u with | some u => pure u | none => getLevel a, ← getLevel goal)
  let motive := Expr.lam `b a (.lam `h (mkApp3 (mkConst `Eq [u]) a x (.bvar 0)) goal .default) .default
  return mkAppN (mkConst `Eq.rec [v, u]) #[a, x, motive, m, y, h]

mutual
/-- A term of this type that's soon at its end: past so many of its parts within one another it takes what has none. -/
partial def small (goal : Expr) (deep : Nat := 8) : M Expr := do
  let goal := goal.headBeta
  if let .forallE n d b bi := goal then
    return ← withLocalDecl n bi d fun x => do mkLambdaFVars #[x] (← small (b.instantiate1 x) deep)
  if goal.isAppOfArity `Eq 3 then return ← proof goal
  if goal.isConstOf `Nat && (← oneIn 2) then return mkRawNatLit (← number)
  let vars := (← locals goal).filter fun (_, a) => deep > 0 || a.isNone
  if !vars.isEmpty && (← rnd 4) != 0 then
    match ← pick vars with
    | (x, none) => return x
    | (f, some a) => return mkApp f (← small a (deep - 1))
  if goal.isConstOf `Nat then return mkRawNatLit (← number)
  if goal.isConstOf `String && (← get).texts then return mkStrLit (← text)
  if let some a := isQuotient goal then return quotientMade goal (← small a (deep - 1))
  let iv ← getConstInfoInduct goal.getAppFn.constName!
  let mut soon := #[]
  let mut later := #[]
  for c in iv.ctors do
    let t := (← getConstInfoCtor c).type
    let again := (t.getForallBody.getUsedConstants.isEmpty) || (← forallTelescope t fun xs _ => xs.anyM fun x => do
      return (← inferType x).getUsedConstants.any (iv.all.contains ·))
    if again then later := later.push c else soon := soon.push c
  if deep > 0 && (← oneIn 2) then soon := soon.reverse
  for c in (if soon.isEmpty then later else soon) do
    if let some e ← ofCtor c goal (small · (deep - 1)) then return e
  throwError "nothing small of {goal}"

/-- The constructor `c` for the type `goal`, its fields by `field`. -/
partial def ofCtor (c : Name) (goal : Expr) (field : Expr → M Expr) : M (Option Expr) := do
  let ci ← getConstInfoCtor c
  let us := goal.getAppFn.constLevels!
  let ps := goal.getAppArgs[:ci.numParams].toArray
  let t ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams us) ps
  let (ms, _, r) ← forallMetaTelescope t
  unless ← isDefEq r goal do return none
  for m in ms do
    let m ← instantiateMVars m
    if m.isMVar then m.mvarId!.assign (← field (← instantiateMVars (← inferType m)))
  return some (← instantiateMVars (mkAppN (mkConst c us) (ps ++ ms)))

partial def proof (goal : Expr) : M Expr := do
  let #[α, a, b] := goal.getAppArgs | throwError "an equation"
  let u ← getLevel α
  if a == b && (← rnd 5) != 0 then return mkApp2 (mkConst (← pick #[`Eq.refl, `Eq.refl, `eqAx, `eqTh]) [u]) α a
  return mkApp3 (mkConst (← pick #[`anyEq, `anyEq2]) [u]) α a b

partial def gen (goal : Expr) (fuel : Nat) : M Expr := do
  let goal := goal.headBeta
  if let .forallE n d b bi := goal then
    if fuel > 0 then
      match ← rnd 10 with
      | 0 => if let some e ← ofPool goal (fuel - 1) then return e
      | 1 => return ← ofRec goal (fuel - 1)
      | _ => pure ()
    return ← withLocalDecl n bi d fun x => do mkLambdaFVars #[x] (← gen (b.instantiate1 x) fuel)
  if goal.isAppOfArity `Eq 3 then return ← proof goal
  let less + 1 := fuel | small goal
  match ← rnd 23 with
  | 0 => small goal
  | 1 | 2 | 3 =>
    if let some a := isQuotient goal then return quotientMade goal (← gen a less)
    if goal.isConstOf `Nat || goal.isConstOf `String && (← oneIn 2) then return ← small goal
    let iv ← getConstInfoInduct goal.getAppFn.constName!
    for _ in [0:4] do
      if let some e ← ofCtor (← pick iv.ctors.toArray) goal (gen · less) then return e
    small goal
  | 4 | 5 | 6 | 7 | 8 | 9 => ofRec goal less
  | 10 =>
    let a ← pick (← get).types
    let v ← gen a less
    withLetDecl `y a v fun y => do mkLetFVars (usedLetOnly := false) #[y] (← gen goal less)
  | 11 | 12 =>
    let a ← pick (← get).types
    let f ← gen (.forallE `z a goal .default) less
    return mkApp f (← gen a less)
  | 13 => return .mdata (KVMap.empty.insert `m (.ofNat 1)) (← gen goal less)
  | 14 =>
    -- a field
    let vs := (← get).types.filter fun (t : Expr) => t.isConstOf `P2 || t.isConstOf `P3
    if vs.isEmpty then return ← ofRec goal less
    let s ← pick vs
    let c ← getConstInfoCtor (← getConstInfoInduct s.constName!).ctors.head!
    let fits ← forallTelescope c.type fun xs _ => do
      let mut out := #[]
      for x in xs, i in [0:xs.size] do if (← inferType x) == goal then out := out.push i
      return out
    if fits.isEmpty then return ← ofRec goal less
    return .proj s.constName! (← pick fits) (← gen s less)
  | 15 =>
    -- `K` by an equation, true or not
    let a ← pick (← get).types
    let x ← gen a less
    let y ← match ← rnd 7 with
      | 0 | 1 => pure x
      | 5 | 6 => again a x less
      | 2 => pure (mkApp (.lam `i a (.bvar 0) .default) x)
      | 3 => pure (.mdata {} x)
      | _ => gen a less
    let u ← getLevel a
    -- (both beside a number that nobody needs for them: the kernel compares the two numbers first, and ends there if they're past its limits)
    let far (k : Nat) := mkApp2 (mkConst `Nat.pow) (mkRawNatLit 2) (mkApp2 (mkConst `Nat.pow) (mkRawNatLit k) (mkRawNatLit 40))
    let isFar := (← getEnv).contains `Nat.pow && (← oneIn 10)
    let (x, y) ← match isFar, u with
      | true, .succ w =>
        let to (n x : Expr) := mkApp3 (mkConst `beside [w]) a n x
        pure (to (far 2) x, to (← pick #[far 3, mkRawNatLit 3]) y)
      | _, _ => pure (x, y)
    let h ← proof (mkApp3 (mkConst `Eq [u]) a x y)
    castBy goal a x y (← gen goal less) h
  | 16 =>
    let v ← getLevel goal
    let yes := mkConst `Bool.true
    let n (k : Nat) := mkRawNatLit k
    -- a family, its parameters, the indices and a proof
    let intro := mkConst `True.intro
    let qBy ← pick #[`qAx, `qTh]
    let q (a b : Expr) := (`Q, #[mkConst `True, a], #[b], mkApp3 (mkConst qBy) (mkConst `True) a b)
    let (fam, ps, is, h) ← match ← rnd 16 with
      | 0 => pure (`J, #[], #[yes], mkConst `J.mk)
      | 1 => pure (`J, #[], #[yes], mkConst `jAx)
      | 2 => pure (`J, #[], #[yes], mkConst `jTh)
      | 3 => pure (`J, #[], #[mkConst `Bool.false], mkConst `jNo)
      | 4 => pure (`K2, #[], #[yes, n 3], mkConst `K2.mk)
      | 5 => pure (`K2, #[], #[yes, n 3], mkApp2 (mkConst `kAny) yes (n 3))
      | 6 => pure (`K2, #[], #[yes, n 4], mkApp2 (mkConst `kAny) yes (n 4))
      | 7 => do let a ← gen (mkConst `Bool) less; let b ← gen (mkConst `Nat) less; pure (`K2, #[], #[a, b], mkApp2 (mkConst `kAny) a b)
      | 8 => pure (q intro intro)
      | 9 => pure (q intro (mkConst `tAx))
      | 10 => pure (q (mkConst `tAx) (mkConst `tTh))
      | 11 => pure (q (mkConst `tTh) (mkConst `tAx1))
      | 12 => pure (q (mkConst `tAx1) intro)
      | 13 => pure (q (mkApp (mkConst `tOf) (← gen (mkConst `Nat) less)) (mkApp (mkConst `tOf) (← gen (mkConst `Nat) less)))
      | 14 => pure (q (mkConst `tAx) (mkConst `tAx1))
      | _ => pure (q (mkConst `tAx1) (mkConst `tAx2))
    let ri ← getConstInfoRec (mkRecName fam)
    let t ← instantiateForall (ri.type.instantiateLevelParams ri.levelParams [v]) ps
    let .forallE _ d _ _ := t | throwError "a motive"
    let motive ← forallTelescope d fun xs _ => mkLambdaFVars xs goal
    return mkApp (mkAppN (mkAppN (mkConst ri.name [v]) ps) (#[motive, ← gen goal less] ++ is)) h
  | 17 =>
    if (← getEnv).contains `Nat.add then
      let bool := goal.isConstOf `Bool
      if bool || goal.isConstOf `Nat then
        let its := opNames.filter fun (n, b) => b == bool
        let (n, _) ← pick its
        if (← getEnv).contains n then
          let count := n == `Nat.pow || n == `Nat.shiftLeft
          let y ← if count then pure (mkRawNatLit (← rnd 70)) else gen (mkConst `Nat) less
          return mkApp2 (mkConst n) (← gen (mkConst `Nat) less) y
    ofRec goal less
  | 21 | 22 => throughHidden goal less
  | 20 =>
    -- a function of what a quotient was made of, often of its own type: then no type shows whether anybody asked it
    let a ← if ← oneIn 2 then pure goal else pick (← get).inductives
    let (u, v) := (← getLevel a, ← getLevel goal)
    let f ← gen (.forallE `z a goal .default) less
    return mkAppN (mkConst `Quot.lift [u, v]) #[a, mkApp (mkConst `never [u]) a, goal, f, mkApp3 (mkConst `neverTwo [u, v]) a goal f, ← gen (quotientOf u a) less]
  | _ => match ← ofPool goal less with
    | some e => return e
    | none => ofRec goal less

/-- A term of this type that has something of a type which is that one only by proof irrelevance (`byHidden`), for whoever looks at it there. -/
partial def throughHidden (goal : Expr) (less : Nat) : M Expr := do
  match ← rnd 7 with
  | 0 =>
    -- a function by way of such a type, for whoever calls it here
    let a ← pick (← get).types
    let b ← pick (← get).types
    let t := Expr.forallE `z a b .default
    let f ← gen t less
    withLocalDeclD `g t fun g => do byHidden t f (← mkLambdaFVars #[g] (← gen goal less))
  | 1 | 2 =>
    -- `K` by a proof that's handed on so: its type is asked for first
    let a ← pick (← get).types
    let x ← gen a less
    let y ← if ← oneIn 2 then pure x else gen a less
    let b ← pick (← get).types
    let arg ← gen b less
    let eq := mkApp3 (mkConst `Eq [← getLevel a]) a x y
    let t := Expr.forallE `z b eq .default
    let f := Expr.lam `z b (← proof eq) .default
    let m ← gen goal less
    withLocalDeclD `g t fun g => do byHidden t f (← mkLambdaFVars #[g] (← castBy goal a x y m (mkApp g arg)))
  | 3 =>
    -- an inductive type that's one only so: whoever looks at a term of it asks for its type
    let t ← pick (← get).types
    let x ← gen t less
    withLocalDeclD `g t fun g => do byHidden t x (← mkLambdaFVars #[g] (← gen goal less))
  | 4 =>
    -- an equation itself
    let a ← pick (← get).types
    let x ← gen a less
    let y ← if ← oneIn 2 then pure x else gen a less
    let eq := mkApp3 (mkConst `Eq [← getLevel a]) a x y
    let m ← gen goal less
    let h ← proof eq
    withLocalDeclD `g eq fun g => do byHidden eq h (← mkLambdaFVars #[g] (← castBy goal a x y m g))
  | _ =>
    -- a sort that's one only so: two functions of such a type are compared
    let (one, types) := (Level.succ .zero, (← get).types)
    let as ← types.filterM fun a => return (← getLevel a) == one
    if as.isEmpty then return ← small goal
    let a ← pick as
    let b ← pick types
    let (x, y) := (← gen b less, ← gen b less)
    let y ← if ← oneIn 2 then pure x else pure y
    let m ← gen goal less
    let u := (Level.max one (← getLevel b)).normalize
    withLocalDeclD `g (.sort one) fun g => do
      let fn := Expr.forallE `z g b .default
      let (x, y) := (Expr.lam `z g x .default, Expr.lam `z g y .default)
      byHidden (.sort one) a (← mkLambdaFVars #[g] (← castBy goal fn x y m (mkApp3 (mkConst `anyEq [u]) fn x y) (some u)))

/-- `x` by what a hidden function gives, or one of its fields if it's a constructor. -/
partial def again (a x : Expr) (fuel : Nat) : M Expr := do
  let args := x.getAppArgs
  let c ← match x.getAppFn with
    | .const c _ => try some <$> getConstInfoCtor c catch _ => pure none
    | _ => pure none
  let fields := match c with
    | some c => (Array.range args.size).filter (· ≥ c.numParams)
    | none => #[]
  let own ← fields.filterM fun i => do
    let t ← inferType args[i]!
    return (← getLevel t) != .zero && !t.isSort && !(← inferType (mkAppN x.getAppFn args[:i].toArray)).bindingBody!.hasLooseBVars
  let at_ ← if own.isEmpty || (← oneIn 3) then pure none else some <$> pick own
  let part := (at_.map (args[·]!)).getD x
  let of ← inferType part
  let b ← pick (← get).types
  let t := Expr.forallE `z b of .default
  let arg ← gen b fuel
  withLocalDeclD `g t fun g => do
    let here := mkApp g arg
    let whole := match at_ with
      | some i => mkAppN x.getAppFn (args.set! i here)
      | none => here
    byHidden t (.lam `z b part .default) (← mkLambdaFVars #[g] whole)

/-- A constant with arguments, as many as it takes for this type; one of these, if there are any. -/
partial def ofPool (goal : Expr) (fuel : Nat) (these : Array (Expr × Expr) := #[]) : M (Option Expr) := do
  let all := (← get).pool
  let pool := if these.isEmpty then all else these
  if pool.isEmpty then return none
  for _ in [0:6] do
    let (c, type) ← pick pool
    let mut t := type
    let mut e := c
    for _ in [0:9] do
      if t == goal then return some e
      let .forallE _ a b _ := t | break
      -- (whether it can come to the goal is asked before anything is made)
      unless (type.getForallBody.hasLooseBVars || type.getForallBody == goal || goal.isForall) do break
      let x ← if a.isAppOfArity `Eq 3 then proof a else gen a fuel
      e := mkApp e x
      t := (b.instantiate1 x).headBeta
      if ← withReducible (isDefEq t goal) then return some e
  return none

/-- A recursor into this type. -/
partial def ofRec (goal : Expr) (fuel : Nat) : M Expr := do
  let mut vars := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some c := d.type.getAppFn.constName? then
      if (← get).inductives.any (·.getAppFn.constName? == some c) then vars := vars.push d.toExpr
  let major ← if !vars.isEmpty && (← rnd 3) != 0 then pick vars else gen (← pick (← get).inductives) fuel
  -- (computed: it can be one that `byHidden` made)
  let of ← whnf (← inferType major)
  let iv ← getConstInfoInduct of.getAppFn.constName!
  let ri ← getConstInfoRec (mkRecName iv.name)
  let us := of.getAppFn.constLevels!
  let l ← getLevel goal
  let ls := if ri.levelParams.length > us.length then l :: us else us
  let all := of.getAppArgs
  let ps := all[:iv.numParams].toArray
  let mut e := mkAppN (mkConst ri.name ls) ps
  let mut t ← instantiateForall (ri.type.instantiateLevelParams ri.levelParams ls) ps
  -- (the major premise's motive gives the goal, the others any type of the same level)
  let last := match ri.type.getForallBody.getAppFn with
    | .bvar i => ri.type.getForallBinderNames.length - 1 - i - iv.numParams
    | _ => 0
  let l ← getLevel goal
  let same ← (← get).types.filterM fun a => return (← getLevel a) == l
  for i in [0:ri.numMotives] do
    let .forallE _ d b _ := t | throwError "a motive"
    let to ← if i == last || same.isEmpty then pure goal else pick same
    let m ← forallTelescope d fun xs _ => mkLambdaFVars xs to
    (e, t) := (mkApp e m, b.instantiate1 m)
  for _ in [0:ri.numMinors] do
    let .forallE _ d b _ := t | throwError "a minor premise"
    let m ← gen (← Core.betaReduce d) (fuel - 1)
    (e, t) := (mkApp e m, b.instantiate1 m)
  return mkApp (mkAppN e all[iv.numParams:].toArray) major
end

def add (d : Declaration) : M Unit := do
  IO.setNumHeartbeats 0
  match (← getEnv).addDeclCore 20000000 10000 d none with
  | .ok env => setEnv env
  | .error e => throwError "{e.toMessageData {}}"

def define (n : Name) (type value : Expr) : M Unit := do
  let hints ← pick #[.abbrev, .regular 1, .regular 2, .opaque]
  add (.defnDecl { name := n, levelParams := [], type, value, hints, safety := .safe })

/-- The types of a prelude: some always, `String`, `Bool` and `Nat` by chance. -/
def prelude_ (strings bool nat list famOf notOf : String) : String :=
  [("BOOL", bool), ("NAT", nat), ("LIST", list), ("STRING", strings), ("FAM", famOf), ("NOT", notOf)].foldl (fun s (a, b) => s.replace s!"@{a}@" b) "
set_option genCtorIdx false
universe u v
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcVoid : Type
inductive Bool : Type where@BOOL@
inductive Nat : Type where@NAT@
noncomputable def three : Nat := Nat.succ (Nat.succ (Nat.succ Nat.zero))
inductive False : Prop
inductive True : Prop where | intro : True
inductive Eq {α : Sort u} : α → α → Prop where | refl (a : α) : Eq a a
axiom eqAx {α : Sort u} (a : α) : Eq a a
theorem eqTh {α : Sort u} (a : α) : Eq a a := Eq.refl a
init_quot
noncomputable def never {α : Sort u} (_ _ : α) : Prop := False
theorem neverTwo {α : Sort u} {β : Sort v} (f : α → β) (a b : α) (h : never a b) : Eq (f a) (f b) := @False.rec.{0} (fun _ => Eq (f a) (f b)) h
noncomputable def quotOf.{w} {α : Type w} (a : α) : Quot (@never α) := Quot.mk never a
noncomputable def quotTo.{w, z} {α : Type w} {β : Type z} (f : α → β) (q : Quot (@never α)) : β := Quot.lift f (neverTwo f) q
inductive List (α : Type u) : Type u where@LIST@
inductive Char : Type where | mk : Nat → Char | of : Bool → Char
inductive String : Type where@STRING@
inductive T3 : Type where | x : T3 | y : T3 | z : T3
structure P2 : Type where
  one : Nat
  two : Bool
structure P3 : Type where
  one : P2
  two : List Bool
  three : Bool → Nat
inductive J : Bool → Prop where | mk : J Bool.true
axiom jAx : J Bool.true
axiom jNo : J Bool.false
theorem jTh : J Bool.true := J.mk
axiom anyEq {α : Sort u} (a b : α) : Eq a b
axiom anyEq2 {α : Sort u} : ∀ (a b : α), (fun x y : α => Eq x y) a b
inductive K2 : Bool → Nat → Prop where | mk : K2 Bool.true three
axiom kAny (b : Bool) (n : Nat) : K2 b n
def True1 : Prop := True
def True2 : Prop := True1
axiom tAx : True
axiom tAx1 : True1
axiom tAx2 : True2
theorem tTh : True := True.intro
axiom tOf (n : Nat) : True
inductive Q (p : Prop) (h : p) : p → Prop where | mk : Q p h h
axiom qAx (p : Prop) (a b : p) : Q p a b
theorem qTh (p : Prop) (a b : p) : Q p a b := Q.mk
structure Up.{s, r} (α : Type s) : Type (max s r) where
  down : α
inductive Pr (α : Type u) (β : Type v) : Type (max u v) where | mk (fst : α) (snd : β) : Pr α β
inductive Op (α : Type u) : Type u where | none : Op α | some (val : α) : Op α
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PU : Sort u where | unit : PU
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive At : Bool → Sort u where | mk : At Bool.true
inductive Rose (α : Type u) : Type u where | node (a : α) (its : Op (Rose α)) (more : List (Rose α)) : Rose α
noncomputable def swap.{a, b} {α : Type a} {β : Type b} (p : Pr α β) : Pr β α := @Pr.rec.{(max a b) + 1, a, b} α β (fun _ => Pr β α) (fun x y => Pr.mk y x) p
noncomputable def iter.{w} {α : Type w} (f : α → α) (n : Nat) (x : α) : α := @Nat.rec.{w + 1} (fun _ => α) x (fun _ y => f y) n
noncomputable def lift.{w, z} {α : Type w} {β : Type z} (f : α → β) (x : Op α) : Op β := @Op.rec.{z + 1, w} α (fun _ => Op β) Op.none (fun a => Op.some (f a)) x
noncomputable def there.{w} (n : Nat) : Nat := @Up.rec.{1, 0, w} Nat (fun _ => Nat) (fun k => k) (Up.mk.{0, w} n)
noncomputable def unitTo.{w} (b : Bool) : Bool := @PU.rec.{1, w} (fun _ => Bool) b PU.unit
noncomputable def inT3 (b : Bool) : Bool := @T3.rec.{1} (fun _ => Bool) Bool.false b Bool.false T3.y
noncomputable def inP2 (b : Bool) : Bool := @P2.rec.{1} (fun _ => Bool) (fun _ x => x) (P2.mk three b)
noncomputable def inOp (b : Bool) : Bool := @Op.rec.{1, 0} Bool (fun _ => Bool) Bool.false (fun x => x) (Op.some b)
noncomputable def Fam (b : Bool) : Type := @Bool.rec.{2} (fun _ => Type) @FAM@ b
noncomputable def not_ (b : Bool) : Bool := @Bool.rec.{1} (fun _ => Bool) @NOT@ b
noncomputable def skipB (_ : Bool) (n : Nat) : Nat := n
noncomputable def cast_ {a b : Bool} (h : Eq a b) (n : Nat) : Nat := @Eq.rec.{1, 1} Bool a (fun _ _ => Nat) n b h
def anyTwo (_ _ : True) : Prop := True
axiom puAx : PU.{0}
axiom puAt.{k} : PU.{k}
axiom atAx : At.{0} Bool.true
noncomputable def atBy.{k} : At.{k} Bool.true := At.mk
noncomputable def HidPU.{w, k} (α : Type w) (p : PU.{k}) : Type w := @PU.rec.{w + 2, k} (fun _ => Type w) α p
noncomputable def HidAt.{w, k} (α : Type w) (p : At.{k} Bool.true) : Type w := @At.rec.{w + 2, k} (fun _ _ => Type w) α Bool.true p
noncomputable def hideAx.{w} {α : Type w} (a : HidPU.{w, 0} α PU.unit) : HidPU.{w, 0} α puAx := a
noncomputable def hidePU.{w, k} {α : Type w} (a : HidPU.{w, k} α PU.unit) : HidPU.{w, k} α puAt.{k} := a
noncomputable def hideAt.{w} {α : Type w} (a : HidAt.{w, 0} α At.mk) : HidAt.{w, 0} α atAx := a
noncomputable def hideBy.{w, k} {α : Type w} (a : HidAt.{w, k} α At.mk) : HidAt.{w, k} α atBy.{k} := a
axiom quAx : @Quot.{0} True anyTwo
noncomputable def quBy : @Quot.{0} True anyTwo := Quot.mk anyTwo True.intro
noncomputable def HidQu.{w} (α : Type w) (q : @Quot.{0} True anyTwo) : Type w := @Quot.lift.{0, w + 2} True anyTwo (Type w) (fun _ => α) (fun _ _ _ => Eq.refl α) q
noncomputable def hideQu.{w} {α : Type w} (a : HidQu.{w} α (Quot.mk anyTwo True.intro)) : HidQu.{w} α quAx := a
noncomputable def hideQuBy.{w} {α : Type w} (a : HidQu.{w} α (Quot.mk anyTwo True.intro)) : HidQu.{w} α quBy := a
noncomputable def HidPU.ofProp.{k} (α : Prop) (p : PU.{k}) : Prop := @PU.rec.{1, k} (fun _ => Prop) α p
noncomputable def HidAt.ofProp.{k} (α : Prop) (p : At.{k} Bool.true) : Prop := @At.rec.{1, k} (fun _ _ => Prop) α Bool.true p
noncomputable def HidQu.ofProp (α : Prop) (q : @Quot.{0} True anyTwo) : Prop := @Quot.lift.{0, 1} True anyTwo Prop (fun _ => α) (fun _ _ _ => Eq.refl α) q
theorem hideAx.ofProp {α : Prop} (a : HidPU.ofProp.{0} α PU.unit) : HidPU.ofProp.{0} α puAx := a
theorem hidePU.ofProp.{k} {α : Prop} (a : HidPU.ofProp.{k} α PU.unit) : HidPU.ofProp.{k} α puAt.{k} := a
theorem hideAt.ofProp {α : Prop} (a : HidAt.ofProp.{0} α At.mk) : HidAt.ofProp.{0} α atAx := a
theorem hideBy.ofProp.{k} {α : Prop} (a : HidAt.ofProp.{k} α At.mk) : HidAt.ofProp.{k} α atBy.{k} := a
theorem hideQu.ofProp {α : Prop} (a : HidQu.ofProp α (Quot.mk anyTwo True.intro)) : HidQu.ofProp α quAx := a
axiom hideQuBy.ofProp {α : Prop} (a : HidQu.ofProp α (Quot.mk anyTwo True.intro)) : HidQu.ofProp α quBy
noncomputable def beside.{w} {α : Type w} (_ : Nat) (a : α) : α := a
noncomputable def castU.{w} {α : Type w} {a b : α} (h : Eq a b) (n : Bool) : Bool := @Eq.rec.{1, w + 1} α a (fun _ _ => Bool) n b h
inductive Tree : Type where | node : List Tree → Nat → Tree
inductive W : Type where | leaf : Bool → W | sup : (Bool → W) → W
mutual
inductive Ev : Type where | zero : Ev | succ : Od → T3 → Ev
inductive Od : Type where | succ : Ev → Od
end
inductive Vec : Bool → Type where | nil : Vec Bool.false | one : Nat → Vec Bool.true | two (b : Bool) : Vec b → Vec b
"

def elabIn (src : String) : IO (Environment × Bool) := do
  let ctx := Parser.mkInputContext src "<prelude>"
  let s ← Elab.IO.processCommands ctx {} (Elab.Command.mkState (← mkEmptyEnvironment) {} {})
  let mut right := true
  for m in s.commandState.messages.toList do
    if m.severity == .error then
      right := false
      IO.println s!"prelude: {(← m.toString).take 300}"
  return (s.commandState.env, right)

/-- The prelude's text, and whether its `Bool` is Lean's. -/
def drawPrelude : M (String × Bool) := do
  let ctor (n : Nat) : M String := do
    let fields ← pick #["", "List Char → ", "List Char → ", "List Char → ", "Nat → ", "List Char → Nat → ", "Bool → ", "Char → List Char → "]
    return s!" | c{n} : {fields}String"
  let mut strings := ""
  if (← get).mostlyTexts then
    for i in [0:2 + (← rnd 2)] do strings := strings ++ s!" | c{i} : {if ← oneIn 5 then "" else "List Char → "}String"
  else
    for i in [0:1 + (← rnd 4)] do strings := strings ++ (← ctor i)
  let (bool, famOf, notOf) ← pick #[(" | false : Bool | true : Bool", "Nat Bool", "Bool.true Bool.false"), (" | false : Bool | true : Bool", "Nat Bool", "Bool.true Bool.false"),
    (" | true : Bool | false : Bool", "Bool Nat", "Bool.false Bool.true"), (" | false : Bool | maybe : Bool | true : Bool", "Nat T3 Bool", "Bool.true Bool.maybe Bool.false")]
  let right := " | zero : Nat | succ (n : Nat) : Nat"
  let nat := right
  let right := " | nil : List α | cons (head : α) (tail : List α) : List α"
  let list ← pick #[right, right, right, " | cons (head : α) (tail : List α) : List α | nil : List α", right ++ " | other (n : Nat) : List α"]
  return (prelude_ strings bool nat list famOf notOf, famOf == "Nat Bool")

def c0 (n : Name) : Expr := mkConst n
def listOf (a : Expr) : Expr := mkApp (mkConst `List [.zero]) a
def up1 (a : Expr) : Expr := mkApp (mkConst `Up [.zero, .succ .zero]) a
def to (a b : Expr) : Expr := .forallE `a a b .default

/-- The type of the variable that the binder `k` of this binds. -/
def binderType : Expr → Nat → Option Expr
  | .forallE _ d _ _, 0 => some d
  | .forallE _ _ b _, k + 1 => binderType b k
  | _, _ => none

/-- (slean's kernel has literals, and computes with them, only where these are of Lean's shape: spec 014 FR20) -/
def isLeans (n : Name) : Bool := #[`Bool, `Nat, `String, `Char, `List].contains n

/-- The constant `k` of these changed, as a wrong import may have it. (Each type still has its constructors: without them nobody reads the import. `gone`: a type
may be missing by itself, or be one that nobody has.) -/
def change (all : Array ConstantInfo) (k : Nat) (gone : Bool) : M (Array ConstantInfo) := do
  let isLeans (n : Name) := gone && isLeans n
  let c := all[k]!
  let ctors := all.filterMap fun | .ctorInfo v => some v.name | _ => none
  let near (n : Nat) : M Nat := pick #[n + 1, n - 1, 0, 1, 2]
  let one (c : ConstantInfo) := all.set! k c
  match c with
  | .recInfo r =>
    let rules := r.rules.toArray
    let to (l : Array RecursorRule) := one (.recInfo { r with rules := l.toList })
    if rules.isEmpty then return all
    let i ← rnd rules.size
    let j ← rnd rules.size
    match ← rnd 11 with
    | 0 => return to (rules.reverse)
    | 1 => return to (rules.modify i fun x => { x with ctor := rules[j]!.ctor })
    | 2 => return to (rules.modify i fun x => { x with rhs := rules[j]!.rhs })
    | 3 => let c ← pick ctors; return to (rules.modify i fun x => { x with ctor := c })
    | 4 => let n ← near rules[i]!.nfields; return to (rules.modify i fun x => { x with nfields := n })
    | 5 => return to (rules.push rules[j]!)
    | 6 => return to (#[{ rules[i]! with rhs := rules[j]!.rhs }] ++ rules)
    | 7 => return to (rules.eraseIdx! i)
    | 8 => return one (.recInfo { r with k := !r.k })
    | 9 =>
      -- both sides exchanged, where they take as many fields
      return to ((rules.modify i fun x => { x with rhs := rules[j]!.rhs }).modify j fun x => { x with rhs := rules[i]!.rhs })
    | _ =>
      let n ← near r.numMinors
      let m ← near r.numIndices
      let p ← near r.numParams
      let r' ← pick #[{ r with numMinors := n }, { r with numIndices := m }, { r with numParams := p }]
      -- (Lean's kernel reads a name behind so many binders, whatever stands there, and asks for its constant: at a variable, a `Sort` or past the last binder
      -- its process can end)
      return match binderType r.type r'.getMajorIdx with
        | some d => if d.getAppFn matches .const .. | .forallE .. then one (.recInfo r') else all
        | none => all
  | .ctorInfo v =>
    if gone && !isLeans v.induct && (← oneIn 4) then
      let o ← pick (all.filterMap fun | .inductInfo w => some w.name | _ => none)
      return one (.ctorInfo { v with induct := ← pick #[o, `Nobodys] })
    match ← rnd 4 with
    | 0 | 1 => let n ← near v.cidx; return one (.ctorInfo { v with cidx := n })
    | 2 => let n ← near v.numFields; return one (.ctorInfo { v with numFields := n })
    | _ => let n ← near v.numParams; return one (.ctorInfo { v with numParams := n })
  | .inductInfo v =>
    if isLeans v.name then return all
    if gone && (← oneIn 2) then return all.eraseIdx! k
    if ← oneIn 2 then return one (.inductInfo { v with ctors := v.ctors.reverse })
    let n ← near v.numParams
    return one (.inductInfo { v with numParams := n })
  | .defnInfo v =>
    -- the value of another one of its type
    let same := all.filterMap fun | .defnInfo w => if w.name != v.name && w.type == v.type && w.levelParams == v.levelParams then some w else none | _ => none
    let ctor := all.filterMap fun | .ctorInfo w => if w.type == v.type && w.levelParams == v.levelParams then some w.name else none | _ => none
    if !ctor.isEmpty && (← oneIn 2) then return one (.defnInfo { v with value := mkConst (← pick ctor) (v.levelParams.map .param) })
    if same.isEmpty then return all
    return one (.defnInfo { v with value := (← pick same).value })
  | .thmInfo v => return one (.axiomInfo { v with isUnsafe := false })
  | .axiomInfo v =>
    -- one that says something else: its type is another one's
    let o ← pick (all.filterMap fun | .axiomInfo w => if w.levelParams == v.levelParams then some w.type else none | _ => none)
    return one (.axiomInfo { v with type := o })
  | .quotInfo v =>
    -- (slean's kernel has the quotients' rule for their own constants alone, stock Lean's by their names: spec 014 FR20)
    if gone then return all
    let kind ← pick #[.type, .ctor, .lift, .ind]
    return one (← pick #[.quotInfo { v with kind }, .axiomInfo { v with isUnsafe := false }])
  | _ => return all

/-- What the import `Prelude7` has: the constants of `env`, with `forged` some of them changed (`gone`: `change`). -/
def constantsOf (env : Environment) (forged gone : Bool) : M (Array ConstantInfo) := do
  let mut its := env.constants.fold (fun (a : Array ConstantInfo) _ c => a.push c) #[]
  its := (its.filter (!·.isUnsafe)).qsort fun a b => a.name.toString < b.name.toString
  if forged then
    -- a type that's gone, and what makes and takes apart its values isn't; or its recursor says so many minor premises that a function's type stands where its own would
    if gone && (← oneIn 2) then
      let t ← pick #[`T3, `P2, `Op, `PU]
      if ← oneIn 2 then its := its.filter (·.name != t) else
        its := its.map fun
          | .recInfo r => if r.name == mkRecName t && r.numMinors > 0 && (binderType r.type (r.getMajorIdx - 1)).any (·.isForall)
              then .recInfo { r with numMinors := r.numMinors - 1 } else .recInfo r
          | c => c
    for _ in [0:2 + (← rnd 6)] do
      -- mostly what the kernel's rules look at
      let mut k ← rnd its.size
      for _ in [0:3] do if !(its[k]! matches .recInfo _ | .ctorInfo _) then k ← rnd its.size
      its ← change its k gone
  return its

/-- Of these functions those that take apart a value of a type which `its` hasn't, or by a recursor that says other numbers there, where their own types don't show it. -/
def hidden (env its : Environment) (pool : Array (Expr × Expr)) : Array (Expr × Expr) := pool.filter fun (f, type) =>
  match env.find? f.getAppFn.constName! with
  | some (.defnInfo v) => v.value.getUsedConstants.any fun c => match env.find? c, its.find? c with
    | some (.recInfo r), some (.recInfo r') =>
      (!its.contains r.getMajorInduct || r'.getMajorIdx != r.getMajorIdx) && !type.getUsedConstants.contains r.getMajorInduct
    | _, _ => false
  | _ => false

def writeModule (dir : System.FilePath) (name : String) (imports : Array Import) (its : Array ConstantInfo) : IO Unit :=
  -- (by the parts, though there's one: `saveModuleData` would leave out the trees of names by which Lean finds the constants from v4.37.0 on)
  saveModuleDataParts (.mkSimple name) #[(dir / (name ++ ".olean"),
    { isModule := false, imports, constNames := its.map (·.name), constants := its, extraConstNames := #[], entries := #[] })]

/-- The import `Prelude7` that's written there, with what `constantsOf` gives. -/
def asImport (dir : System.FilePath) (i : Nat) (env : Environment) (forged gone : Bool) : M Environment := do
  let name := s!"Prelude{i}"
  writeModule dir name #[] (← constantsOf env forged gone)
  searchPathRef.set [dir]
  importModules #[{ module := .mkSimple name }] {} (loadExts := false)

/-- `a = b`, of a type in the first universe, and `rfl` for it. -/
def equal (type a b : Expr) : Expr × Expr := (mkApp3 (mkConst `Eq [.succ .zero]) type a b, mkApp2 (mkConst `Eq.refl [.succ .zero]) type a)
def theorem_ (name : Name) (s : Expr × Expr) : TheoremVal := { name, levelParams := [], type := s.1, value := s.2 }

/-- What the kernel says of the theorem: `none` at a limit. (On a thread of its own: the kernel's steps add up over all that a thread asks.) -/
def says (env : Environment) (t : TheoremVal) : BaseIO (Option String) := do
  let ask : Unit → Option String := fun _ => match env.addDeclCore 2000000 10000 (.thmDecl t) none with
    | .ok _ => some "1"
    | .error .deepRecursion | .error .deterministicTimeout => none
    | .error (.declTypeMismatch ..) => some "0"
    -- (slean's kernel has no literals where `String` or `Nat` isn't of Lean's shape: spec 014 FR20)
    | .error (.other m) => if (m.splitOn "is not the built-in type").length > 1 then none else some "e"
    | .error _ => some "e"
  IO.wait (Task.spawn ask .dedicated)

/-- The types that are drawn, those with a recursor into every type. -/
def grounds (texts : Bool) : Array Expr :=
  let (bool, nat, text, char) := (c0 `Bool, c0 `Nat, c0 `String, c0 `Char)
  let pr (us : List Level) (a b : Expr) := mkApp2 (mkConst `Pr us) a b
  let l1 := Level.succ .zero
  if texts then #[bool, text, text, text, char, listOf char, listOf text, mkApp (mkConst `Op [.zero]) text, pr [.zero, .zero] text text] else
  #[bool, nat, c0 `T3, c0 `P2, c0 `P3, c0 `Tree, c0 `W, c0 `Ev, c0 `Od, listOf bool, listOf nat, listOf (c0 `Tree), listOf (c0 `T3), char, text, listOf char, listOf text,
    mkApp (c0 `Vec) (c0 `Bool.true), mkApp (c0 `Vec) (c0 `Bool.false), up1 nat, mkApp (mkConst `Up [.zero, .zero]) bool, pr [.zero, l1] bool (up1 nat), pr [.zero, .zero] nat text,
    mkApp (mkConst `Op [.zero]) (pr [.zero, .zero] text nat), mkApp (mkConst `Op [l1]) (up1 bool), mkConst `PU [l1], mkApp (mkConst `Rose [.zero]) nat, mkApp (mkConst `Rose [l1]) (up1 bool)]

/-- The prelude's functions in several universes, at some of these. -/
def functions : Array Expr :=
  let (bool, nat, text, l1) := (c0 `Bool, c0 `Nat, c0 `String, Level.succ .zero)
  #[mkApp2 (mkConst `swap [.zero, l1]) bool (up1 nat), mkApp2 (mkConst `swap [l1, .zero]) (up1 nat) bool, mkApp2 (mkConst `swap [.zero, .zero]) nat text,
    mkApp (mkConst `iter [.zero]) nat, mkApp (mkConst `iter [.zero]) bool, mkApp (mkConst `iter [l1]) (up1 nat), mkApp (mkConst `iter [.zero]) text,
    mkApp2 (mkConst `lift [.zero, l1]) (mkApp2 (mkConst `Pr [.zero, .zero]) text nat) (up1 bool), mkApp2 (mkConst `lift [l1, l1]) (up1 bool) (up1 bool),
    mkConst `there [.zero], mkConst `there [l1], mkConst `unitTo [.zero], mkConst `unitTo [l1], mkConst `unitTo [.succ l1], mkConst `inT3, mkConst `inP2, mkConst `inOp, mkConst `cast_, mkApp (mkConst `castU [.zero]) text,
    mkApp (mkConst `castU [l1]) (up1 nat), mkConst `String.ofList, mkConst `Char.ofNat, mkApp (mkConst `quotOf [.zero]) nat, mkApp2 (mkConst `Quot.mk [l1]) bool (mkApp (mkConst `never [l1]) bool),
    mkApp2 (mkConst `quotTo [.zero, .zero]) nat bool, mkApp2 (mkConst `quotTo [.zero, .zero]) bool nat, mkApp2 (mkConst `quotTo [l1, .zero]) (up1 nat) nat,
    mkApp2 (mkConst `quotTo [.zero, .zero]) nat (quotientOf l1 bool)]

/-- `String.ofList` by how many characters there are: for none, one and more a constructor each, or what the characters behind the first give, or a literal. (The
kernel takes a literal apart once: one that comes to another literal is no constructor to it.) -/
def byLength : M Expr := do
  let cs := (← getConstInfoInduct `String).ctors.toArray
  let one (chars : Expr) (xs : Array Expr) : M Expr := do
    match ← rnd 5 with
    | 0 => return mkStrLit (← text)
    | 1 => if let some rest := xs[2]? then return rest
    | _ => pure ()
    let c ← getConstInfoCtor (← pick cs)
    return mkAppN (mkConst c.name) (.replicate c.numFields chars)
  let ri ← getConstInfoRec `List.rec
  let us := [.succ .zero, .zero]
  -- (`s` are all of them, `l` those behind so many)
  let rec cases (s l : Expr) (more : Nat) : M Expr := do
    let mut e := mkApp (mkConst `List.rec us) (c0 `Char)
    let mut t ← instantiateForall (ri.type.instantiateLevelParams ri.levelParams us) #[c0 `Char]
    for i in [0:1 + ri.numMinors] do
      let .forallE _ d x _ := t | throwError "a minor premise"
      let m ← forallTelescope (← Core.betaReduce d) fun xs _ => do mkLambdaFVars xs (← match i, more, xs with
        | 0, _, _ => pure (c0 `String)
        | _, more + 1, #[_, rest, _] => cases s rest more
        | _, _, _ => one s xs)
      (e, t) := (mkApp e m, x.instantiate1 m)
    return mkApp e l
  withLocalDeclD `s (listOf (c0 `Char)) fun s => do mkLambdaFVars #[s] (← cases s s (← rnd 2))

/-- Whether some texts are the constructors that they are: a `Bool` for each by its constructor, and whether these are alike. -/
def told : M Expr := do
  let (bool, l) := (c0 `Bool, [Level.succ .zero])
  let ri ← getConstInfoRec `String.rec
  let one : M Expr := do
    let mut args := #[.lam `t (c0 `String) bool .default]
    let mut t ← instantiateForall (ri.type.instantiateLevelParams ri.levelParams l) args
    for _ in [0:ri.numMinors] do
      let .forallE _ d x _ := t | throwError "a minor premise"
      let m ← forallTelescope (← Core.betaReduce d) fun xs _ => do mkLambdaFVars xs (c0 (← pick #[`Bool.true, `Bool.false]))
      (args, t) := (args.push m, x.instantiate1 m)
    return mkApp (mkAppN (mkConst `String.rec l) args) (mkStrLit (← text))
  let mut e ← one
  for _ in [0:1 + (← rnd 3)] do
    let b ← one
    let ways := (← getConstInfoInduct `Bool).ctors.map fun c => if c == `Bool.true then b else mkApp (c0 `not_) b
    e := mkApp (mkAppN (mkConst `Bool.rec l) (#[.lam `t bool bool .default] ++ ways.toArray)) e
  return e

/-- What's behind the prelude's types: what a text is taken apart into, operations on numbers that aren't Lean's, and some functions. -/
def defineOthers (ops : Bool) : M Unit := do
  let (bool, nat, text, char, chars) := (c0 `Bool, c0 `Nat, c0 `String, c0 `Char, listOf (c0 `Char))
  let texts := (← get).mostlyTexts
  let ground := grounds texts
  let quot (a : Expr) := quotientOf (.succ .zero) a
  let more := if texts then #[to text bool, to text text, quot text] else #[to bool nat, to nat nat, to nat bool, to (to bool bool) bool, to (listOf bool) nat, quot nat, quot bool, quot (quot nat),
    quotientOf (.succ (.succ .zero)) (up1 nat), to (quot nat) bool, to bool (quot nat)]
  modify fun g => { g with types := ground ++ more, inductives := ground }
  define `Char.ofNat (to nat char) (← gen (to nat char) 2)
  if ← oneIn 3 then modify fun g => { g with texts := true }
  define `String.ofList (to chars text) (← if texts then byLength else gen (to chars text) (2 + (← rnd 2)))
  let pool ← functions.mapM fun e => return (e, ← inferType e)
  modify fun g => { g with texts := true, pool }
  if ops then
    for (n, toBool) in opNames do
      let t := to nat (to nat (if toBool then bool else nat))
      try define n t (← gen t 1) catch _ => pure ()
  for k in [0:6] do
    let mut t ← pick #[bool, bool, nat, text, c0 `T3, listOf bool]
    for _ in [0:← rnd 3] do t := to (← pick (← get).types) t
    let n := Name.mkSimple s!"f{k}"
    let (value, type) := (← try some <$> gen t 3 catch _ => pure none, t)
    if let some value := value then
      try
        define n type value
        modify fun g => { g with pool := g.pool.push (c0 n, type) }
      catch _ => pure ()

/-- The cases `from_` to `to_ - 1`, which are over the prelude `i`. -/
def over (i from_ to_ : Nat) (dir : Option System.FilePath) (shown : Bool) : IO Unit := do
  let mostlyTexts := (← IO.getEnv "KERNEL_FUZZ_TEXTS").isSome
  let forged := (← IO.getEnv "KERNEL_FUZZ_FORGED").isSome
  let ctx : Core.Context := { fileName := "<prelude>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 2000 }
  let start : G := { s := UInt64.ofNat ((i + 1) * 0x9E3779B97F4A7C15 % 2^64) ^^^ 0x5DEECE66D, mostlyTexts }
  let (((text, leans), g), _) ← ((drawPrelude.run start).run' {}).toIO ctx { env := ← mkEmptyEnvironment }
  let (env, right) ← elabIn text
  unless right do throw (.userError s!"no prelude: {text}")
  let go : M Unit := do
    -- (Lean's kernel computes them by their names. What gives a `Bool` is something else in slean where that isn't Lean's: spec 014 FR20)
    defineOthers (leans && (← oneIn 2))
    let env ← getEnv
    if shown then
      IO.println text
      for (n, _) in opNames ++ #[(`Char.ofNat, false), (`String.ofList, false)] ++ (Array.range 6).map fun k => (.mkSimple s!"f{k}", false) do
        if let some (.defnInfo v) := env.find? n then IO.println s!"def {n} : {v.type} := {v.value}"
    let its ← if dir.isNone && forged then some <$> IO.FS.withTempDir fun dir => asImport dir i env true true else pure none
    let pool := (← get).pool
    let hidden := (its.map (hidden env · pool)).getD #[]
    let mut asked := #[]
    for k in [0:EACH] do
      -- (nobody learns much from a `Bool` that stands there)
      let mut drawn := none
      for _ in [0:3] do
        if drawn.all (·.isConst) then
          let one := do
            if mostlyTexts && (← oneIn 2) then return ← told
            if !hidden.isEmpty && (← oneIn 3) then
              if let some b ← ofPool (c0 `Bool) 2 hidden then return b
            gen (c0 `Bool) (3 + (← rnd 3))
          drawn ← try some <$> one catch _ => pure none
      let n := i * EACH + k
      if n < from_ || n ≥ to_ then continue
      let some b := drawn
        | if dir.isNone then IO.println s!"{n}: none"
          continue
      let q := Name.mkSimple s!"q{n}"
      if shown then IO.println s!"  {n}: {b}"
      if dir.isSome then
        let skip (b : Expr) := mkApp2 (c0 `skipB) b (mkRawNatLit 0)
        asked := asked.push (theorem_ q (equal (c0 `Nat) (skip b) (skip (c0 `Bool.true))))
        continue
      let isTrue (b : Expr) := theorem_ q ((equal (c0 `Bool) b (c0 `Bool.true)).1, (equal (c0 `Bool) (c0 `Bool.true) b).2)
      let over := its.getD env
      match ← says over (isTrue b), ← says over (isTrue (mkApp (c0 `not_) b)) with
      | some yes, some no => IO.println s!"{n}: accept {yes}{no} {b.hash}"
      | _, _ => IO.println s!"{n}: aside"
    if let some dir := dir then
      let its ← asImport dir i env forged false
      -- (one that Lean's kernel doesn't come to an end with is nobody's to follow. Nor is one that it refuses over a right prelude: whoever follows a check wants it accepted there, and that slean
      -- refuses it, too, is asked where both kernels are)
      asked ← asked.filterM fun t => return match ← says its t with
        | none => false
        | some it => forged || it == "1"
      writeModule dir s!"Asked{i}" #[{ module := .mkSimple s!"Prelude{i}" }] (asked.map .thmInfo)
  discard <| ((go.run' g).run' {}).toIO ctx { env }

end Preludes

open Preludes in
run_meta do
  let num (n : String) (d : Nat) : IO Nat := return ((← IO.getEnv n).bind (·.toNat?)).getD d
  let first ← num "KERNEL_FUZZ_SEED" 1
  let end_ := first + (← num "KERNEL_FUZZ_COUNT" 100)
  let dir := (← IO.getEnv "KERNEL_FUZZ_TO").map System.FilePath.mk
  let shown := (← IO.getEnv "KERNEL_FUZZ_SHOW").isSome
  for i in [first / EACH : (end_ + EACH - 1) / EACH] do over i first end_ dir shown
