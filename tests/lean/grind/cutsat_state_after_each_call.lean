import Lean
/-!
spec 027 FR81: what `grind`'s solver for whole numbers leaves in the goal after each of its steps, as a program finds it there: the
program tells it of a fact at a time, lets it search for a model, and prints the state in between, every field of it: the bounds, the
disequalities and the divisibility of each variable, the equation that eliminates it, its value and where it occurs, and each constraint
once, with its proof. So it's seen, too, which constraints are one object: a proof's term is made once for each.
-/
open Lean Meta Grind Arith Cutsat
open Int.Internal.Linear (Poly)

section

partial def poly : Poly → String
  | .num k => toString k
  | .add k x p => s!"{k}*{x} + {poly p}"
partial def lin : Int.Internal.Linear.Expr → String
  | .num k => toString k
  | .var x => s!"v{x}"
  | .add a b => s!"({lin a} + {lin b})"
  | .sub a b => s!"({lin a} - {lin b})"
  | .neg a => s!"-{lin a}"
  | .mulL k a => s!"{k}*{lin a}"
  | .mulR a k => s!"{lin a}*{k}"

/-- A term by its hash, which has the names of all decisions in it. -/
def term (e : Lean.Expr) : String := match e with
  | .fvar x => toString x.name
  | _ => toString e.hash
def names (xs : Array FVarId) : List Name := xs.toList.map (·.name)
/-- The split depth of the goal that keeps a constraint. -/
def of (depth? : Option Nat) : String := depth?.elim "" fun d => s!" of goal {d}"
def alt (a : OrHullAlt) : String :=
  let kind := match a.kind with | .le => "le" | .eq => "eq" | .eqNeg => "eqNeg"
  s!"({kind} {a.path} {a.toIntThm?.map term} {lin a.lhs} {lin a.rhs} {a.k})"

/-- Which constraints a state has: each once, by its address, with a number of its own; what it is, and what its proof names. -/
structure Seen where
  known : Std.HashMap USize Nat := {}
  lines : Array String := #[]

def met (at_ : USize) (line : String) : StateM Seen Nat := modifyGet fun s =>
  let n := s.lines.size
  (n, { known := s.known.insert at_ n, lines := s.lines.push s!"\n    {n}. {line}" })

mutual
unsafe def eqn (c : EqCnstr) : StateM Seen Nat := do
  if let some n := (← get).known[ptrAddrUnsafe c]? then return n
  let why ← match c.h with
    | .core0 a z => pure s!"core0 {term a} {term z}"
    | .core a b p q => pure s!"core {term a} {term b} [{poly p}] [{poly q}]"
    | .coreToInt a b h l r => pure s!"coreToInt {term a} {term b} {term h} {lin l} {lin r}"
    | .hyp h l r => pure s!"hyp {term h} {lin l} {lin r}"
    | .defn e p => pure s!"defn {term e} [{poly p}]"
    | .defnExpr h x is => pure s!"defnExpr {term h} {x} {lin is}"
    | .norm c => pure s!"norm {← eqn c}"
    | .divCoeffs c => pure s!"divCoeffs {← eqn c}"
    | .subst x a b => pure s!"subst {x} {← eqn a} {← eqn b}"
    | .ofLeGe a b => pure s!"ofLeGe {← le a} {← le b}"
    | .ofZeroDvd c => pure s!"ofZeroDvd {← dvd c}"
    | .ofDvdDiv c e x t => pure s!"ofDvdDiv {← dvd c} {lin e} {x} {term t}"
    | .reorder c => pure s!"reorder {← eqn c}"
    | .commRingNorm c e p => pure s!"commRingNorm {← eqn c} {hash e} {hash p}"
    | .defnCommRing e p re rp q => pure s!"defnCommRing {term e} [{poly p}] {hash re} {hash rp} [{poly q}]"
    | .defnExprCommRing h x is p re rp q =>
      pure s!"defnExprCommRing {term h} {x} {lin is} [{poly p}] {hash re} {hash rp} [{poly q}]"
    | .mul a cs => pure s!"mul {a.map term} {← cs.toList.mapM fun (e, k, c) => return (term e, k, ← eqn c)}"
    | .div k y c => pure s!"div {k} {y} {← eqn c}"
    | .mod k y c => pure s!"mod {k} {y} {← eqn c}"
    | .pow ka a kb b => pure s!"pow {ka} {← a.mapM eqn} {kb} {← b.mapM eqn}"
  met (ptrAddrUnsafe c) s!"{poly c.p} = 0{of c.depth?}: {why}"

unsafe def dvd (c : DvdCnstr) : StateM Seen Nat := do
  if let some n := (← get).known[ptrAddrUnsafe c]? then return n
  let why ← match c.h with
    | .core e => pure s!"core {term e}"
    | .coreOfNat e h d a => pure s!"coreOfNat {term e} {term h} {d} {lin a}"
    | .norm c => pure s!"norm {← dvd c}"
    | .divCoeffs c => pure s!"divCoeffs {← dvd c}"
    | .solveCombine a b => pure s!"solveCombine {← dvd a} {← dvd b}"
    | .solveElim a b => pure s!"solveElim {← dvd a} {← dvd b}"
    | .elim c => pure s!"elim {← dvd c}"
    | .bmodCoeffs c a => pure s!"bmodCoeffs {← dvd c} {a}"
    | .ofEqZero c => pure s!"ofEqZero {← eqn c}"
    | .subst x a b => pure s!"subst {x} {← eqn a} {← dvd b}"
    | .cooper₁ c => pure s!"cooper₁ {← split c}"
    | .cooper₂ c => pure s!"cooper₂ {← split c}"
    | .reorder c => pure s!"reorder {← dvd c}"
    | .commRingNorm c e p => pure s!"commRingNorm {← dvd c} {hash e} {hash p}"
  met (ptrAddrUnsafe c) s!"{c.d} ∣ {poly c.p}{of c.depth?}: {why}"

unsafe def le (c : LeCnstr) : StateM Seen Nat := do
  if let some n := (← get).known[ptrAddrUnsafe c]? then return n
  let why ← match c.h with
    | .core e => pure s!"core {term e}"
    | .coreNeg e p => pure s!"coreNeg {term e} [{poly p}]"
    | .coreToInt e pos h l r => pure s!"coreToInt {term e} {pos} {term h} {lin l} {lin r}"
    | .coreExpr e pos l r => pure s!"coreExpr {term e} {pos} {lin l} {lin r}"
    | .hyp h l r => pure s!"hyp {term h} {lin l} {lin r}"
    | .orHull e alts => pure s!"orHull {term e} {alts.toList.map alt}"
    | .ofNatNonneg a => pure s!"ofNatNonneg {term a}"
    | .bound h => pure s!"bound {term h}"
    | .dec h => pure s!"dec {h.name}"
    | .norm c => pure s!"norm {← le c}"
    | .divCoeffs c => pure s!"divCoeffs {← le c}"
    | .combine a b => pure s!"combine {← le a} {← le b}"
    | .combineDivCoeffs a b k => pure s!"combineDivCoeffs {← le a} {← le b} {k}"
    | .subst x a b => pure s!"subst {x} {← eqn a} {← le b}"
    | .ofLeDiseq a b => pure s!"ofLeDiseq {← le a} {← diseq b}"
    | .ofDiseqSplit c x h xs => pure s!"ofDiseqSplit {← diseq c} {x.name} {← unsat h} {names xs}"
    | .cooper c => pure s!"cooper {← split c}"
    | .dvdTightMod a b t g => pure s!"dvdTightMod {← dvd a} {← le b} {t} {g}"
    | .reorder c => pure s!"reorder {← le c}"
    | .commRingNorm c e p => pure s!"commRingNorm {← le c} {hash e} {hash p}"
  met (ptrAddrUnsafe c) s!"{poly c.p} ≤ 0{of c.depth?}: {why}"

unsafe def diseq (c : DiseqCnstr) : StateM Seen Nat := do
  if let some n := (← get).known[ptrAddrUnsafe c]? then return n
  let why ← match c.h with
    | .core0 a z => pure s!"core0 {term a} {term z}"
    | .core a b p q => pure s!"core {term a} {term b} [{poly p}] [{poly q}]"
    | .coreToInt a b h l r => pure s!"coreToInt {term a} {term b} {term h} {lin l} {lin r}"
    | .norm c => pure s!"norm {← diseq c}"
    | .divCoeffs c => pure s!"divCoeffs {← diseq c}"
    | .neg c => pure s!"neg {← diseq c}"
    | .subst x a b => pure s!"subst {x} {← eqn a} {← diseq b}"
    | .reorder c => pure s!"reorder {← diseq c}"
    | .commRingNorm c e p => pure s!"commRingNorm {← diseq c} {hash e} {hash p}"
  met (ptrAddrUnsafe c) s!"{poly c.p} ≠ 0{of c.depth?}: {why}"

unsafe def split (c : CooperSplit) : StateM Seen Nat := do
  if let some n := (← get).known[ptrAddrUnsafe c]? then return n
  let pred ← match (← get).known[ptrAddrUnsafe c.pred]? with
    | some n => pure n
    | none => do
      let line := s!"{← le c.pred.c₁} {← le c.pred.c₂} {← c.pred.c₃?.mapM dvd}, left {c.pred.left}"
      met (ptrAddrUnsafe c.pred) line
  let why ← match c.h with
    | .dec h => pure s!"dec {h.name}"
    | .last hs xs => pure s!"last {← hs.toList.mapM fun (x, h) => return (x.name, ← unsat h)} {names xs}"
  met (ptrAddrUnsafe c) s!"{pred} at {c.k}: {why}"

unsafe def unsat (h : UnsatProof) : StateM Seen String := do match h with
  | .dvd c => return s!"dvd {← dvd c}"
  | .le c => return s!"le {← le c}"
  | .eq c => return s!"eq {← eqn c}"
  | .diseq c => return s!"diseq {← diseq c}"
  | .cooper a b c => return s!"cooper {← le a} {← le b} {← dvd c}"
end

unsafe def linesOf (s : Cutsat.State) : String := Id.run do
  let ((vars, conflict), seen) := (do
    let mut out := #[]
    for x in [:s.vars.size] do
      let d ← s.dvds[x]!.mapM dvd
      let ls ← s.lowers[x]!.toList.mapM le
      let us ← s.uppers[x]!.toList.mapM le
      let ds ← s.diseqs[x]!.toList.mapM diseq
      let e ← s.elimEqs[x]!.mapM eqn
      let occurs := s.occurs[x]!.toList
      if d.isNone && ls.isEmpty && us.isEmpty && ds.isEmpty && e.isNone && occurs.isEmpty then continue
      out := out.push s!"\n  {x}: dvd {d}, lowers {ls}, uppers {us}, diseqs {ds}, elim {e}, occurs {occurs}"
    return (out, ← s.conflict?.mapM unsat) : StateM Seen _).run {}
  let sizes := [s.dvds.size, s.lowers.size, s.uppers.size, s.diseqs.size, s.elimEqs.size]
  return String.join vars.toList ++ s!"\n  sizes {sizes}, conflict {conflict}" ++ String.join seen.lines.toList
@[implemented_by linesOf] opaque lines (s : Cutsat.State) : String

/-- What was printed of a goal so far: a state that comes again is said by its number. -/
abbrev Printed := IO.Ref (Array String)

def state (printed : Printed) (what : String) : GoalM Unit := do
  let s ← Cutsat.get'
  let mut out := s!"steps {s.steps}, closed {← isInconsistent}, {s.vars.toList.map term}"
  out := out ++ s!"\n  values {s.assignment.toList}, eliminated {s.elimStack}, splits {s.caseSplits} {s.diseqSplits.toList.map fun (p, x) => (poly p, x.name)}"
  out := out ++ s!", ring {s.usedCommRing}, orders {s.varsHistory.size}, naturals {s.natToIntMap.toList.length} {s.natDef.toList.length}"
  out := out ++ s!", quotients {s.divMod.toList.length}, products {s.nonlinearOccs.toList}"
  out := out ++ s!", active {s.active.toList.filter (!·) |>.length} not, reorderings {s.numReorderRequests} {s.penalties.toList.length}"
  out := out ++ lines s
  let before ← printed.get
  if let some n := before.idxOf? out then
    println! "{what}: as state {n}"
  else
    println! "{what}: state {before.size}, {out}"
    printed.set (before.push out)

unsafe def fromDiskImpl (goal : Grind.Goal) : GrindM Grind.Goal := IO.FS.withTempFile fun _ path => do
  saveModuleData path `goal (unsafeCast goal)
  return unsafeCast (← readModuleData path).1
@[implemented_by fromDiskImpl] opaque fromDisk (goal : Grind.Goal) : GrindM Grind.Goal
unsafe def keepImpl (goal : Grind.Goal) : BaseIO Grind.Goal := Runtime.markPersistent goal
@[implemented_by keepImpl] opaque keep (goal : Grind.Goal) : BaseIO Grind.Goal

/-- What a program does with a goal between two steps: it's shared, kept for good, read on another thread, written to a file. -/
def passedAround (state : String → GoalM Unit) : GoalM Unit := do
  let goal ← getThe Goal
  let go (what : String) (goal : Grind.Goal) : GoalM Unit := do set goal; discard check; state what
  go "shared" (ShareCommon.shareCommon' goal)
  go "from a file" (← fromDisk goal)
  let t := Task.spawn fun _ => (goal.sstates.size, { goal with nextIdx := 0 })
  go s!"from another thread, {t.get.1}" { t.get.2 with nextIdx := goal.nextIdx }
  go "kept for good" (← keep goal)
  go "as it was" goal
  set goal

elab "private% " n:ident : term => return .const (mkPrivateNameCore `Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof (`Lean.Meta.Grind.Arith.Cutsat ++ n.getId)) []

/-- `x` in a `ProofM` of the program's own, as `UnsatProof.toExprProof` runs one. -/
def inProof (x : (private% ProofM) Lean.Expr) : GoalM Lean.Expr := do
  let n := (← get').varsHistory.size + 1
  let (h, s) ← x.run ((private% ProofM.Context.mk) (n - 1) (← getGoalStackDepth) false) |>.run
    ((private% ProofM.State.mk) {} (Array.replicate n default) {} {} {} {} #[])
  (private% mkProof) h s

/-- `EqCnstr.toExprProof` has a symbol. In a program's own `ProofM` its declarations come to those that are there, a proof that was made isn't
made again, and the program's code finds them all where it binds them around the proof. -/
def proofs : GoalM Unit := do
  for c in (← get').elimEqs do
    let some c := c | continue
    let h ← inProof do
      let declared (what : String) := do
        let s ← get
        for d in (private% ProofM.State.decls) s do
          let vars := ((private% EpochDecls.varDecls) d).toList.map (·.1)
          let polys := ((private% EpochDecls.polyDecls) d).toList.map fun d => poly d.1
          let exprs := ((private% EpochDecls.exprDecls) d).toList.map fun d => lin d.1
          println! "  {what}: {vars}, {polys}, {exprs}"
        let polys := ((private% ProofM.State.ringPolyDecls) s).toList.map fun d => hash d.1
        let exprs := ((private% ProofM.State.ringExprDecls) s).toList.map fun d => hash d.1
        println! "  {((private% ProofM.State.cache) s).size} proofs, {polys}, {exprs}"
      discard <| (private% mkVarDecl) 0
      discard <| (private% mkPolyDecl) c.p
      declared "by hand"
      let h ← (private% EqCnstr.toExprProof) c
      declared "with it"
      println! "  again: {h == (← (private% EqCnstr.toExprProof) c)}, {((private% ProofM.State.cache) (← get)).size} proofs"
      return h
    println! "{← ppExpr (← c.denoteExpr)}: {term h}"

partial def ofBounds (c : EqCnstr) : List LeCnstr := match c.h with
  | .ofLeGe a b => [a, b]
  | .norm c | .divCoeffs c | .reorder c => ofBounds c
  | .subst _ a b => ofBounds a ++ ofBounds b
  | _ => []
/-- The proof of an equation that comes of bounds, and those of these bounds, in one `ProofM`: a bound's is Lean's own code's, the
equation's goes by the symbol. Each constraint has one proof, whichever of the two comes to it first. -/
def together : GoalM Unit := do
  for c in (← get').elimEqs do
    let some c := c | continue
    for bound in ofBounds c do for first in [true, false] do
      discard <| inProof do
        let ofBound := (private% LeCnstr.toExprProof) bound
        let ofIt := (private% EqCnstr.toExprProof) c
        for proof in if first then [ofBound, ofIt] else [ofIt, ofBound] do
          let h ← proof
          println! "  {term h}, {((private% ProofM.State.cache) (← get)).size} proofs"
        ofIt

/-- In a goal that has the facts of the statement `p`: the solver is told of each, and searches after every second one, twice from the
same state; and before the next one the program changes the state by `by_hand`. With `all` it's told of all terms of the goal, too. With
`ofProofs` only the proofs of what's eliminated are shown. -/
def tell (p : Name) (steps := 10000) (all := false) (around := false) (by_hand : Cutsat.State → Cutsat.State := id) (ofProofs := false) :
    MetaM Unit := do
  let printed ← IO.mkRef #[]
  let state (what : String) := if ofProofs then pure () else state printed what
  let goal ← mkFreshExprMVar (← getConstInfoDefn p).value
  let (_, goal) ← goal.mvarId!.intros
  goal.withContext do
    let params ← mkDefaultParams { lia := false, liaSteps := steps }
    discard <| GrindM.runAtGoal goal params fun goal => GoalM.run' goal do
    withTheReader Grind.Context (fun ctx => { ctx with config.lia := true }) do
      if all then
        for e in (← get).exprs do Cutsat.internalize e none
        for e in (← get).exprs do if e.isAppOf ``LE.le && (← isEqFalse e) then propagateLe e false
        state "terms"
      let mut n := 0
      for fact in (← get).facts do
        if (← isInconsistent) then return
        let (is, e) := match fact.not? with
          | some e => (false, e)
          | none => (true, fact)
        match_expr e with
        | Eq _ l r =>
          Cutsat.internalize l none
          Cutsat.internalize r none
          if is then processNewEq l r else processNewDiseq l r
        | LE.le _ _ _ _ => propagateLe e is
        | Dvd.dvd α _ _ _ => if α.isConstOf ``Nat then propagateNatDvd e else propagateIntDvd e
        | _ => continue
        state s!"{← ppExpr fact}"
        n := n + 1
        if n % 2 == 0 then
          let before ← getThe Goal
          state s!"checked: {← check}"
          set before
          state "back"
          discard check
          discard check
          state "twice"
          if ofProofs then proofs; together
          modify' by_hand
          if around then passedAround state

abbrev bounds := ∀ a b c : Int, a + b ≤ 3 → 2*c ≤ a → c ≥ 2 → b ≥ 0 → False
#eval tell ``bounds
#eval tell ``bounds (all := true) (around := true)
abbrev cooper := ∀ x y : Int, 27 ≤ 11*x + 13*y → 11*x + 13*y ≤ 45 → -10 ≤ 7*x - 9*y → 7*x - 9*y ≤ 4 → False
#eval tell ``cooper
#eval tell ``cooper (steps := 9)
abbrev cooperDvd := ∀ x y : Int, 2 ∣ x + y → 5*x ≤ 3*y → 3*y < 5*x + 2 → x ≥ 1 → y ≤ 20 → x ≠ 3 → 3 ∣ x → False
#eval tell ``cooperDvd
abbrev dvds := ∀ x y z : Int, 6 ∣ x + 2*y → 10 ∣ x + y → 4 ∣ 3*x + z → 15 ∣ 2*z + y → x + y + z = 7 → 3*x ≤ 5*z → False
#eval tell ``dvds
abbrev eqs := ∀ a b c d : Int, 3*a + 5*b = c → 6*a + 4*c = 2*d → a ≠ b → 7*c = 4*d + 3 → b ≥ 10 → 2*a + 3*b ≠ c + d → b ≤ 40 → False
#eval tell ``eqs
#eval tell ``eqs (all := true)
abbrev nats := ∀ m n k : Nat, m + 1 ≤ n → 2*n ≤ k + m → k ≠ n → k - m = 3 → 3 ∣ k → m ≤ 5 → False
#eval tell ``nats
#eval tell ``nats (all := true) (around := true)
abbrev quotients := ∀ x y : Int, x / 7 = y → x % 5 = 3 → y ≥ 2 → x ≤ 30 → x ≠ 23 → False
#eval tell ``quotients (all := true)
abbrev products := ∀ x y z : Int, x*y = z → y/x ≤ 4 → x = 3 → y % x = 1 → x^2 + y ≤ z → z ≤ 40 → y ≠ 10 → False
#eval tell ``products (all := true)
abbrev rings := ∀ x y z : Int, x*(y + z) ≤ x*y + 3 → x*z ≥ 5 → (x + y)*(x - y) = x*x - 7 → y*y ≠ 8 → False
#eval tell ``rings
#eval tell ``rings (all := true)
abbrev disequalities := ∀ x y : Int, 2*x + y ≤ 8 → x ≥ 2 → y ≥ 1 → x ≤ 3 → x ≠ 2 → y ≠ 1 → y + x ≠ 5 → False
#eval tell ``disequalities
abbrev large := ∀ x y : Int, 36893488147419103232*x ≤ 55340232221128654847*y → y ≤ 3 → 18446744073709551616*x + y ≥ 5 → x ≠ 4 →
  340282366920938463463374607431768211456 ∣ x + 18446744073709551617*y → x ≥ -73786976294838206464 → False
#eval tell ``large
abbrev divisors := ∀ x y z : Int, 0 ∣ x + y → 3*x + 2*y = 5*z → 6 ∣ 2*x + z → y ≠ 0 → 4 ∣ x + 1 → x + z ≤ 9 → x ≥ -20 → False
#eval tell ``divisors
abbrev tightened := ∀ x y : Int, 5 ∣ 3*x + y → 3*x + y ≤ 13 → 3*x + y ≥ 1 → x ≥ 1 → 7 ∣ 2*x + 3*y → y ≥ 2 → False
#eval tell ``tightened
abbrev negated := ∀ (x y : Int) (p q : Prop), (x ≤ 3 ↔ p) → ¬ p → (2*x + y ≤ 9 ↔ q) → ¬ q → x + y ≤ 6 → y ≠ 2 → False
#eval tell ``negated (all := true)
abbrev casts := ∀ (m n : Nat) (i j : Fin 5) (b : BitVec 8), m*n + n*m = 12 → i.val + j.val ≤ 3 → i.val*m ≥ 4 → b.toNat + m ≥ 250 → i ≠ j → m ≤ 6 → False
#eval tell ``casts (all := true)
abbrev shadows := ∀ x y : Int, 3 ∣ y + 2*x → 4*x ≤ 5*y + 1 → 5*y < 4*x + 4 → 2 ∣ x → x + y ≥ 7 → x ≤ 30 → y ≠ 6 → 6*x ≥ 5*y → 9 ∣ x + y → False
#eval tell ``shadows
abbrev unary := ∀ x : Int, 4 ∣ 3*x + 1 → x ≥ 2 → x ≤ 4 → x ≠ 3 → False
#eval tell ``unary
abbrev unsolved := ∀ z x y : Int, z ≥ 1 → 6 ∣ 2*x + z → 3*x + 2*y = 5*z → z ≤ 7 → 4 ∣ y + 2*x → y ≠ x → False
#eval tell ``unsolved
abbrev reordered := ∀ x y z w : Int, 7*x ≤ 3*y + z → 3*y + z < 7*x + 3 → 5*z ≤ 2*w + x → 2*w + x ≤ 5*z + 1 → 3 ∣ w + y → 4*w ≥ 3*x → x ≥ 1 →
  11*z ≤ 6*w + 1 → w ≤ 60 → 2 ∣ z + 1 → False
#eval tell ``reordered
#eval tell ``reordered (steps := 300) (around := true)
abbrev two := ∀ x y : Int, x + y ≥ 0 → False
/-- Constraints that a program makes, and asserts itself. -/
def poke : MetaM Unit := do
  let state := state (← IO.mkRef #[])
  let goal ← mkFreshExprMVar (← getConstInfoDefn ``two).value
  let (xs, goal) ← goal.mvarId!.intros
  goal.withContext do
  discard <| GrindM.runAtGoal goal (← mkDefaultParams {}) fun goal => GoalM.run' goal do
    for e in (← get).exprs do Cutsat.internalize e none
    let vars := (← get').vars.toList
    let e := (← get).facts[0]!
    let (x, y) := (vars.idxOf (.fvar xs[0]!), vars.idxOf (.fvar xs[1]!))
    state s!"{x} {y}"
    let c : DvdCnstr := { d := -12, p := .add 4 x (.add 6 y (.add 2 x (.num 12))), h := .core e }
    c.assert
    state "a negative divisor"
    let c : LeCnstr := { p := .add (-3) x (.add 1 y (.num 1)), h := .core e }
    c.assert
    LeCnstr.assert { c with p := (c.p.mul (-1)).addConst (-2) }
    state "two bounds"
    c.erase
    DiseqCnstr.assert { p := c.p, h := .core0 e e }
    state "a bound less, and a disequality"
    discard check
    state "checked"
    let c : DvdCnstr := { d := 0, p := .add 4 y (.add 6 x (.num 10)), h := .core e }
    c.assert
    state "0 divides nothing else"
    let pred : CooperSplitPred := { left := true, c₁ := { p := .add (-2) x (.num 1), h := .core e }, c₂ := { p := .add 3 x (.num 1), h := .core e }, c₃? := some c }
    println! "{pred.numCases} {CooperSplitPred.numCases { pred with c₃? := none, left := false }}"
#eval poke

#eval tell ``eqs (ofProofs := true)
#eval tell ``dvds (ofProofs := true)
#eval tell ``quotients (all := true) (ofProofs := true)
#eval tell ``products (all := true) (ofProofs := true)
#eval tell ``rings (all := true) (ofProofs := true)
#eval tell ``nats (all := true) (ofProofs := true)
#eval tell ``reordered (ofProofs := true)
abbrev squeezed := ∀ x y z : Int, x + y ≤ 3 → 2*x + 3*z ≤ 7 → 3 ≤ y + x → 5*y ≤ z → z + x ≤ 9 → 2*z + 2*x ≥ 17 → False
#eval withOptions (·.setBool `trace.grind.debug.lia.proof true) do tell ``squeezed (ofProofs := true)

-- a program's changes between two calls: lists turned round, a value and a bound less, a conflict that there isn't, other numbers
#eval tell ``cooperDvd (by_hand := fun s => { s with lowers := s.lowers.map (·.toList.reverse.toPArray'), uppers := s.uppers.map fun _ => {} })
#eval tell ``dvds (by_hand := fun s => { s with dvds := s.dvds.map fun _ => none, assignment := s.assignment.pop, steps := 2 ^ 64 })
#eval tell ``disequalities (by_hand := fun s =>
  { s with diseqs := s.diseqs.map fun cs => cs.toList.foldl (fun cs c => (cs.push c).push c) {}, assignment := s.assignment.set 0 (7/2) })
#eval tell ``eqs (by_hand := fun s => { s with elimEqs := s.elimEqs.map fun c => c.map fun c => { c with p := c.p }, diseqSplits := {} })
#eval tell ``bounds (by_hand := fun s =>
  { s with caseSplits := true, conflict? := (s.uppers.toList.flatMap (·.toList)).head?.map .le, varsHistory := s.varsHistory.push (s.vars, s.varMap) })
