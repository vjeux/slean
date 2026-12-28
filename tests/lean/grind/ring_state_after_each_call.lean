import Lean
/-!
spec 027 FR82: what `grind`'s solver for commutative rings leaves in the goal after each of its steps, as a program finds it there: the
program tells it of an equation or a disequality at a time, lets it complete, and prints the state in between, every field of it: the
queue with the shape of its tree, the basis, the disequalities and the constant equation, each constraint once, with its polynomial, its
sugar, its number and its proof. So it's seen, too, which constraints are one object: a proof's term is made once for each.
-/
open Lean Meta Grind Arith CommRing

/-- A ring, one without zero divisors, one with a characteristic, one whose characteristic is 0, a field, and a semiring. -/
axiom R : Type
@[instance] axiom R_ring : Grind.CommRing R
axiom D : Type
@[instance] axiom D_ring : Grind.CommRing D
@[instance] axiom D_no_zero_divisors : Grind.NoNatZeroDivisors D
axiom C : Type
@[instance] axiom C_ring : Grind.CommRing C
@[instance] axiom C_char : Grind.IsCharP C 12
axiom Z : Type
@[instance] axiom Z_ring : Grind.CommRing Z
@[instance] axiom Z_char : Grind.IsCharP Z 0
axiom K : Type
@[instance] axiom K_field : Grind.Field K
@[instance] axiom K_char : Grind.IsCharP K 0
axiom S : Type
@[instance] axiom S_semiring : Grind.CommSemiring S
@[instance] axiom S_cancel : Grind.AddRightCancel S

section

partial def mon : Grind.CommRing.Mon → String
  | .unit => "1"
  | .mult pw m => s!"x{pw.x}^{pw.k}.{mon m}"

partial def poly : Grind.CommRing.Poly → String
  | .num k => toString k
  | .add k m p => s!"{k}·{mon m} + {poly p}"

partial def shape : Grind.CommRing.Expr → String
  | .num k => toString k | .natCast k => s!"n{k}" | .intCast k => s!"i{k}" | .var x => s!"x{x}" | .neg a => s!"-{shape a}"
  | .add a b => s!"({shape a} + {shape b})" | .sub a b => s!"({shape a} - {shape b})"
  | .mul a b => s!"({shape a} * {shape b})" | .pow a k => s!"{shape a}^{k}"

/-- Which constraints a state has: each once, by its address, with a number of its own; what it is, and what its proof names. -/
structure Seen where
  known : Std.HashMap USize Nat := {}
  lines : Array String := #[]

/-- (each constraint is worked out where it's met first) -/
unsafe def once {α : Type} (c : α) (line : StateM Seen String) : StateM Seen Nat := do
  if let some n := (← get).known[ptrAddrUnsafe c]? then return n
  let line ← line
  modifyGet fun s =>
    let n := s.lines.size
    (n, { s with known := s.known.insert (ptrAddrUnsafe c) n, lines := s.lines.push s!"\n    {n}. {line}" })

unsafe def eqn (c : EqCnstr) : StateM Seen Nat := once c do
  let why ← match c.h with
    | .core _ _ a b => pure s!"given {shape a} {shape b}"
    | .coreS _ _ sa sb a b => pure s!"of a semiring {shape sa} {shape sb} {shape a} {shape b}"
    | .superpose k₁ m₁ a k₂ m₂ b => pure s!"{k₁}·{mon m₁} times {← eqn a}, {k₂}·{mon m₂} times {← eqn b}"
    | .simp k₁ a k₂ m₂ b => pure s!"{k₁} times {← eqn a}, {k₂}·{mon m₂} times {← eqn b}"
    | .mul k a => pure s!"times {k} {← eqn a}"
    | .div k a => pure s!"by {k} {← eqn a}"
    | .gcd a b c d => pure s!"{a} times {← eqn c}, {b} times {← eqn d}"
    | .numEq0 k a b => pure s!"modulo {k} {← eqn a} {← eqn b}"
  return s!"{poly c.p} = 0, sugar {c.sugar}, number {c.id}: {why}"

unsafe def derived (d : PolyDerivation) : StateM Seen Nat := once d do
  match d with
  | .input p => return s!"{poly p}"
  | .step p k₁ d k₂ m₂ c => return s!"{poly p}: {k₁} times {← derived d}, {k₂}·{mon m₂} times {← eqn c}"
  | .normEq0 p d c => return s!"{poly p}: {← derived d} modulo {← eqn c}"

unsafe def diseqn (c : DiseqCnstr) : StateM Seen Nat := once c do
  let of := match c.ofSemiring? with
    | some (sa, sb) => s!" of a semiring {shape sa} {shape sb}"
    | none => ""
  return s!"{shape c.rlhs} ≠ {shape c.rrhs}{of}: {← derived c.d}"

partial def tree : Std.DTreeMap.Internal.Impl EqCnstr (fun _ => Unit) → String
  | .leaf => "·"
  | .inner n c _ l r => s!"({tree l} {n}:{c.id} {tree r})"

unsafe def linesOf (t : CommRingState) : String := Id.run do
  let ((queue, basis, diseqs, zero), seen) := (do
    let queue ← t.queue.toList.mapM eqn
    let basis ← t.basis.mapM eqn
    let diseqs ← t.diseqs.toList.mapM diseqn
    return (queue, basis, diseqs, ← t.numEq0?.mapM eqn) : StateM Seen _).run {}
  let shape := tree t.queue.inner.inner.inner
  let lines := String.join seen.lines.toList
  return s!"\n    queue {shape} {queue}, basis {basis}, disequalities {diseqs}, constant {zero} {t.numEq0Updated}{lines}"
@[implemented_by linesOf] opaque lines (t : CommRingState) : String

def state (what : String) : GoalM Unit := do
  let s ← CommRing.get'
  let mut out := s!"{what}: steps {s.steps}, {s.reportedMaxDegreeIssue}, closed {← isInconsistent}, {s.semirings.size} semirings"
  for t in s.rings do
    let vars ← t.vars.toList.mapM fun e => return toString (← ppExpr e)
    out := out ++ s!"\n  next {t.nextId}, {vars}, {t.denoteEntries.size} terms, recheck {t.recheck}, {t.powIdentityVarCount}{lines t}"
  IO.println out

unsafe def fromDiskImpl (goal : Grind.Goal) : GrindM Grind.Goal := IO.FS.withTempFile fun _ path => do
  saveModuleData path `goal (unsafeCast goal)
  return unsafeCast (← readModuleData path).1
@[implemented_by fromDiskImpl] opaque fromDisk (goal : Grind.Goal) : GrindM Grind.Goal
unsafe def keepImpl (goal : Grind.Goal) : BaseIO Grind.Goal := Runtime.markPersistent goal
@[implemented_by keepImpl] opaque keep (goal : Grind.Goal) : BaseIO Grind.Goal

/-- What a program does with a goal between two steps: it's shared, kept for good, read on another thread, written to a file. (Where each
term is another object then, the solver's tables of terms find none any more but by chance: only the basis is completed.) -/
def passedAround : GoalM Unit := do
  let goal ← getThe Goal
  let go (what : String) (goal : Grind.Goal) : GoalM Unit := do set goal; discard check; state what
  let basis (what : String) (goal : Grind.Goal) : GoalM Unit := do
    set goal
    for i in [0:(← CommRing.get').rings.size] do RingM.run i do
      while !(← isInconsistent) do
        let some c ← getNext? | break
        c.addToBasis
    state what
  basis "shared" (ShareCommon.shareCommon' goal)
  basis "from a file" (← fromDisk goal)
  let t := Task.spawn fun _ => (goal.sstates.size, { goal with nextIdx := 0 })
  go s!"from another thread, {t.get.1}" { t.get.2 with nextIdx := goal.nextIdx }
  go "kept for good" (← keep goal)
  go "as it was" goal
  set goal

/-- What a program gets that asks for the solver's own functions by name, with each constraint of the ring numbered `i`. -/
def asked (i : Nat) (t : CommRingState) : GoalM Unit := do
  let goal ← getThe Goal
  let say (what : String) (x : RingM String) : GoalM Unit := do
    let line ← try x.run i catch e => pure s!"error: {← e.toMessageData.toString}"
    IO.println s!"  {what}: {line}"
    set goal
  let rec chain : PolyDerivation → String
    | .input p => poly p
    | .step p k₁ d k₂ m₂ c => s!"{poly p} [{k₁} {k₂}·{mon m₂} {c.id}] < {chain d}"
    | .normEq0 p d c => s!"{poly p} [mod {c.id}] < {chain d}"
  let shown (c : EqCnstr) := s!"{poly c.p}, sugar {c.sugar}, number {c.id}"
  let eqs := t.basis ++ t.queue.toList
  for (c, j) in eqs.zipIdx do
    say "simplified" do return shown (← c.simplify)
    say "simplified and checked" do return s!"{(← c.simplifyAndCheck).map shown}, closed {← isInconsistent}"
    say "monic" do return shown (← c.toMonic)
    say "to the queue" do c.addToQueue; return s!"{(← getCommRingState).queue.toList.map (·.id)}"
    say "to the basis" do c.addToBasis; return s!"{(← getCommRingState).basis.map shown}, {(← getCommRingState).queue.size}"
    say "superposed" do c.superposeWith; return s!"{(← getCommRingState).queue.toList.map shown}"
    say "the basis by it" do c.simplifyBasis; return s!"{(← getCommRingState).basis.map shown}, {(← getCommRingState).queue.size}"
    say "a constant" do return s!"{← c.checkConstant}, {(← getCommRingState).numEq0?.map shown}, closed {← isInconsistent}"
    if let some d := eqs[j + 1]? then
      say "by the next one" do return s!"{(← c.simplifyWithCore d).map shown}; {shown (← c.simplifyWithExhaustively d)}"
      say "with it" do
        let s ← c.p.spolM d.p
        return s!"{poly s.spol}, {s.k₁}·{mon s.m₁}, {s.k₂}·{mon s.m₂}; {(← c.p.simpM? d.p).map fun r => (poly r.p, r.k₁, r.k₂, mon r.m₂)}"
      say "sum and product" do
        return s!"{poly (← c.p.combineM d.p)}; {poly (← c.p.mulM d.p)}; {poly (← c.p.mulConstM 7)}; {poly (← c.p.mulMonM 3 d.p.lm)}"
  for c in t.diseqs do
    say "disequality" do let c ← c.simplify; return chain c.d
    say "its constant" do return s!"{← c.checkConstant}, closed {← isInconsistent}"
    say "once more" do saveDiseq c; return s!"{(← getCommRingState).diseqs.toList.map fun c => chain c.d}"

/-- In a goal that has the facts which `facts` lists of its variables: the solver is told of each, and completes after every second one,
twice from the same state; and before the next one the program changes the state by `by_hand`. -/
def tell (facts : Name) (steps := 1000) (degree := 1024) (by_hand : CommRingState → CommRingState := id) (around := false)
    (by_name := false) : MetaM Unit := do
  IO.println s!"--- {facts}"
  let .defnInfo d ← getConstInfo facts | return
  lambdaTelescope d.value fun _ list => do
  let some (_, props) := list.listLit? | return
  withLocalDeclsD (props.toArray.map fun p => (`h, fun (_ : Array Lean.Expr) => pure p)) fun _ => do
    let goal ← mkFreshExprMVar (Lean.mkConst ``False)
    let params ← mkDefaultParams { ring := false, linarith := false, order := false, ac := false, ringSteps := steps, ringMaxDegree := degree }
    discard <| GrindM.runAtGoal goal.mvarId! params fun goal => GoalM.run' goal do
    withTheReader Grind.Context (fun ctx => { ctx with config.ring := true }) do
      let terms := (← get).exprs.toArray
      for e in terms do
        for parent in terms do if parent.getAppArgs.any (isSameExpr e) then CommRing.internalize e parent
      for fact in (← get).facts do
        if let some (_, l, r) := (fact.not?.getD fact).eq? then
          CommRing.internalize l fact
          CommRing.internalize r fact
      state "terms"
      let mut n := 0
      for fact in (← get).facts do
        if (← isInconsistent) then return
        match fact.eq?, fact.not?.bind (·.eq?) with
        | some (_, l, r), _ => processNewEq l r
        | _, some (_, l, r) => processNewDiseq l r
        | _, _ => continue
        state s!"{← ppExpr fact}"
        n := n + 1
        if n % 2 == 0 then
          let before ← getThe Goal
          state s!"completed: {repr (← check)}"
          let new := (← getThe Goal).toProcess.map fun | .eq a b h _ => (a.hash, b.hash, h.hash) | _ => (0, 0, 0)
          IO.println s!"  told {new.toList}"
          set before
          state "back"
          discard check
          discard check
          state "twice"
          modify' fun s => { s with rings := s.rings.map by_hand }
          if around then passedAround
          if by_name then for (t, i) in (← CommRing.get').rings.toList.zipIdx do asked i t

def equations (x y z : R) : List Prop := [x * y = z + 1, x ^ 2 = y, x * z ≠ y ^ 2, y * z = 2 * x, 3 * z = x * y - 4, z ^ 3 ≠ x]
def coefficients (x y z : R) : List Prop := [2 * x = 3 * y, 5 * y * z = 1, 6 * x * z ≠ 4, 4 * x ^ 2 = z, x * y ≠ 0, 10 * z = 15 * x]
def divided (x y z : D) : List Prop := [2 * x = 4 * y, 6 * y * z = 9, 3 * x * z ≠ 4, 4 * x ^ 2 = 8 * z, x * y ≠ z, 10 * z = 15 * x]
def modulo (x y z : C) : List Prop := [5 * x = 3 * y, 8 * y * z = 4, 6 * x * z ≠ 1, x ^ 2 = 11 * z, x * y ≠ 13 * z, 7 * z = x + 25]
def zero_ (x y z : Z) : List Prop := [x * y = 2, y * z = 3 * x, x ^ 2 ≠ z, 2 * z = y, z ≠ 4, x = y + 1]
def field_ (x y z : K) : List Prop := [x / 2 = y + 1, y * z⁻¹ = 3, x ≠ z, 7⁻¹ * z = x ^ 2, z * z⁻¹ ≠ y, x = 2 / 3]
def semi (x y z : S) : List Prop := [x * y + 1 = z, x + y = 3 * z, x * z ≠ y, y ^ 2 = z + 2, x + 2 ≠ z, z = x * x]
def constants (x y z : R) : List Prop := [x = 6, x = 10, y * z ≠ 3 * y, 5 * y = 7 * z, x * y = 8, 9 * z = x * z + 1]
def closed (x y z : R) : List Prop := [x * y = z, z ≠ x * y, x = 1, y = 2]
def cyclic (a b c d : R) : List Prop :=
  [a + b + c + d = 0, a * b + b * c + c * d + d * a = 0, a * b * c + b * c * d + c * d * a + d * a * b = 0, a * b * c * d = 1]
def two_rings (x y : R) (a b : D) : List Prop := [x * y = 2, a * b = 3, x ≠ y ^ 2, a ^ 2 = b, y = 5 * x, b ≠ a + 1]
def powers (x y : C) : List Prop := [x ^ 5 * y = x + 1, y ^ 7 = x ^ 3, x ^ 9 ≠ y, x * y ^ 2 = 3]

#eval tell ``equations
#eval tell ``coefficients
#eval tell ``divided
#eval tell ``modulo
#eval tell ``zero_
#eval tell ``field_
#eval tell ``semi
#eval tell ``constants
#eval tell ``closed
#eval tell ``cyclic
#eval tell ``two_rings
#eval tell ``powers
-- a completion that's stopped by its limits, of steps and of the degree
#eval tell ``cyclic (steps := 23)
#eval tell ``equations (steps := 7)
#eval tell ``powers (degree := 8)
-- a program's changes: the basis turned round, or gone and its equations in the queue again; each disequality twice; another number
#eval tell ``equations (by_hand := fun s => { s with basis := s.basis.reverse, recheck := true })
#eval tell ``coefficients (by_hand := fun s =>
  let diseqs := s.diseqs.foldl (·.push ·) s.diseqs
  { s with basis := [], queue := s.basis.foldl (·.insert ·) s.queue, diseqs, nextId := 2 ^ 64 + s.nextId })
#eval tell ``constants (by_hand := fun s => { s with numEq0? := none, numEq0Updated := true })
#eval tell ``modulo (by_hand := fun s => { s with diseqs := {}, recheck := true })
-- what the solver says of itself
set_option trace.grind.ring true in
set_option trace.grind.debug.ring.basis true in
set_option trace.grind.debug.ring.simp true in
#eval tell ``coefficients
-- goals that a program passes around
#eval tell ``equations (around := true)
#eval tell ``divided (around := true)
#eval tell ``modulo (around := true)
#eval tell ``constants (around := true)
#eval tell ``two_rings (around := true)
#eval tell ``semi (around := true)
-- what the solver's own functions say where a program calls them by name
#eval tell ``equations (by_name := true)
#eval tell ``coefficients (by_name := true)
#eval tell ``divided (by_name := true)
#eval tell ``modulo (by_name := true)
#eval tell ``zero_ (by_name := true)
#eval tell ``field_ (by_name := true)
#eval tell ``semi (by_name := true)
#eval tell ``constants (by_name := true)
#eval tell ``powers (by_name := true)
