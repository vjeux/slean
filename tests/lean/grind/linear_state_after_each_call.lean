import Lean
/-!
spec 027 FR81: what `grind`'s solver for linear arithmetic leaves in the goal after each of its steps, as a program finds it there: the
program tells it of an inequality, an equation or a disequality at a time, lets it search for values, and prints the state in between,
every field of it: of each variable its bounds, its disequalities, the equation that eliminates it and where it occurs, the values, the
splits, and each constraint once, with its polynomial and its proof. So it's seen, too, which constraints are one object: a proof's term
is made once for each.
-/
open Lean Meta Grind Arith Linear

/-- A module with a linear order, one with an order that isn't linear, one without an order, and one without zero divisors, too. -/
axiom M : Type
@[instance] axiom M_module : Grind.IntModule M
@[instance] axiom M_le : LE M
@[instance] axiom M_lt : LT M
@[instance] axiom M_lawful : Std.LawfulOrderLT M
@[instance] axiom M_linear : Std.IsLinearOrder M
@[instance] axiom M_ordered : Grind.OrderedAdd M
axiom P : Type
@[instance] axiom P_module : Grind.IntModule P
@[instance] axiom P_le : LE P
@[instance] axiom P_lt : LT P
@[instance] axiom P_lawful : Std.LawfulOrderLT P
@[instance] axiom P_preorder : Std.IsPreorder P
@[instance] axiom P_ordered : Grind.OrderedAdd P
axiom U : Type
@[instance] axiom U_module : Grind.IntModule U
axiom W : Type
@[instance] axiom W_module : Grind.IntModule W
@[instance] axiom W_no_zero_divisors : Grind.NoNatZeroDivisors W
/-- A ring, a field and a module of natural multiples, each with a linear order. -/
axiom R : Type
@[instance] axiom R_ring : Grind.CommRing R
@[instance] axiom R_le : LE R
@[instance] axiom R_lt : LT R
@[instance] axiom R_lawful : Std.LawfulOrderLT R
@[instance] axiom R_linear : Std.IsLinearOrder R
@[instance] axiom R_ordered : Grind.OrderedRing R
axiom K : Type
@[instance] axiom K_field : Grind.Field K
@[instance] axiom K_le : LE K
@[instance] axiom K_lt : LT K
@[instance] axiom K_lawful : Std.LawfulOrderLT K
@[instance] axiom K_linear : Std.IsLinearOrder K
@[instance] axiom K_ordered : Grind.OrderedRing K
axiom N : Type
@[instance] axiom N_module : Grind.NatModule N
@[instance] axiom N_le : LE N
@[instance] axiom N_lt : LT N
@[instance] axiom N_lawful : Std.LawfulOrderLT N
@[instance] axiom N_linear : Std.IsLinearOrder N
@[instance] axiom N_ordered : Grind.OrderedAdd N
@[instance] axiom N_cancel : Grind.AddRightCancel N
/-- One without a law to cancel by. -/
axiom Q : Type
@[instance] axiom Q_module : Grind.NatModule Q
@[instance] axiom Q_le : LE Q
@[instance] axiom Q_lt : LT Q
@[instance] axiom Q_lawful : Std.LawfulOrderLT Q
@[instance] axiom Q_linear : Std.IsLinearOrder Q
@[instance] axiom Q_ordered : Grind.OrderedAdd Q

section

partial def poly : Linarith.Poly → String
  | .nil => "0"
  | .add k x p => s!"{k}·{x} + {poly p}"

partial def shape : Linarith.Expr → String
  | .zero => "0" | .var x => s!"x{x}" | .neg a => s!"-{shape a}"
  | .add a b => s!"({shape a} + {shape b})" | .sub a b => s!"({shape a} - {shape b})"
  | .natMul k a => s!"{k}n{shape a}" | .intMul k a => s!"{k}i{shape a}"

partial def ringPoly : CommRing.Poly → String
  | .num k => toString k
  | .add k m p => s!"{k}·{mon m} + {ringPoly p}"
where mon : CommRing.Mon → String
  | .unit => "1"
  | .mult pw m => s!"x{pw.x}^{pw.k}.{mon m}"

partial def ringShape : CommRing.Expr → String
  | .num k => toString k | .natCast k => s!"n{k}" | .intCast k => s!"i{k}" | .var x => s!"x{x}" | .neg a => s!"-{ringShape a}"
  | .add a b => s!"({ringShape a} + {ringShape b})" | .sub a b => s!"({ringShape a} - {ringShape b})"
  | .mul a b => s!"({ringShape a} * {ringShape b})" | .pow a k => s!"{ringShape a}^{k}"

/-- Which constraints a state has: each once, by its address, with a number of its own; what it is, and what its proof names. The
variables that stand for a decision by the order in which they're met. -/
structure Seen where
  known : Std.HashMap USize Nat := {}
  lines : Array String := #[]
  decisions : Std.HashMap Name Nat := {}

unsafe def met (at_ : USize) (line : String) : StateM Seen Nat := modifyGet fun s =>
  let n := s.lines.size
  (n, { s with known := s.known.insert at_ n, lines := s.lines.push s!"\n    {n}. {line}" })

def decision (x : FVarId) : StateM Seen String := modifyGet fun s =>
  let n := s.decisions.getD x.name s.decisions.size
  (s!"d{n}", { s with decisions := s.decisions.insert x.name n })

/-- (each constraint is worked out where it's met first) -/
unsafe def once {α : Type} (c : α) (line : StateM Seen String) : StateM Seen Nat := do
  if let some n := (← get).known[ptrAddrUnsafe c]? then return n
  met (ptrAddrUnsafe c) (← line)

unsafe def ringIneq (c : RingIneqCnstr) : StateM Seen Nat := once c do
  let why ← match c.h with
    | .core _ a b => pure s!"given {ringShape a} {ringShape b}"
    | .notCore _ a b => pure s!"not given {ringShape a} {ringShape b}"
    | .cancelDen c val x n => pure s!"without {val}⁻¹, x{x}, {n} times {← ringIneq c}"
  return s!"{ringPoly c.p} {if c.strict then "<" else "≤"} 0: {why}"
unsafe def ringEq (c : RingEqCnstr) : StateM Seen Nat := once c do
  let why ← match c.h with
    | .core _ _ a b => pure s!"given {ringShape a} {ringShape b}"
    | .symm c => pure s!"turned round {← ringEq c}"
    | .cancelDen c val x n => pure s!"without {val}⁻¹, x{x}, {n} times {← ringEq c}"
  return s!"{ringPoly c.p} = 0: {why}"
unsafe def ringDiseq (c : RingDiseqCnstr) : StateM Seen Nat := once c do
  let why ← match c.h with
    | .core _ _ a b => pure s!"given {ringShape a} {ringShape b}"
    | .cancelDen c val x n => pure s!"without {val}⁻¹, x{x}, {n} times {← ringDiseq c}"
  return s!"{ringPoly c.p} ≠ 0: {why}"

unsafe def eqn (c : EqCnstr) : StateM Seen Nat := once c do
  let why ← match c.h with
    | .core _ _ a b => pure s!"given {shape a} {shape b}"
    | .coreCommRing _ _ a b p l => pure s!"of a ring {ringShape a} {ringShape b} {ringPoly p} {shape l}"
    | .coreOfNat _ _ i a b => pure s!"of natural multiples {i} {shape a} {shape b}"
    | .neg c => pure s!"minus {← eqn c}"
    | .coeff k c => pure s!"by {k} {← eqn c}"
    | .subst x a b => pure s!"x{x} of {← eqn a} in {← eqn b}"
  return s!"{poly c.p} = 0: {why}"
unsafe def diseqn (c : DiseqCnstr) : StateM Seen Nat := once c do
  let why ← match c.h with
    | .core _ _ a b => pure s!"given {shape a} {shape b}"
    | .ring c l => pure s!"of a ring {← ringDiseq c} {shape l}"
    | .coreOfNat _ _ i a b => pure s!"of natural multiples {i} {shape a} {shape b}"
    | .neg c => pure s!"minus {← diseqn c}"
    | .subst k l a b => pure s!"{k} times {← eqn a}, {l} times {← diseqn b}"
    | .subst1 k a b => pure s!"{k} times {← eqn a}, {← diseqn b}"
    | .oneNeZero => pure "1 isn't 0"
  return s!"{poly c.p} ≠ 0: {why}"
mutual
unsafe def ineq (c : IneqCnstr) : StateM Seen Nat := once c do
  let why ← match c.h with
    | .core _ a b => pure s!"given {shape a} {shape b}"
    | .notCore _ a b => pure s!"not given {shape a} {shape b}"
    | .ring c l => pure s!"of a ring {← ringIneq c} {shape l}"
    | .coreOfNat _ i a b => pure s!"of natural multiples {i} {shape a} {shape b}"
    | .notCoreOfNat _ i a b => pure s!"not of natural multiples {i} {shape a} {shape b}"
    | .combine a b => pure s!"{← ineq a} and {← ineq b}"
    | .norm c k => pure s!"by {k} {← ineq c}"
    | .dec x => pure s!"decided {← decision x}"
    | .ofDiseqSplit c x h xs =>
      pure s!"{← diseqn c} split, not {← decision x}, for {← unsat h}, of {← xs.mapM decision}"
    | .oneGtZero => pure "1 is above 0"
    | .ofEq _ _ a b => pure s!"equal {shape a} {shape b}"
    | .ofEqOfNat _ _ i a b => pure s!"equal, of natural multiples {i} {shape a} {shape b}"
    | .ringEq c l => pure s!"equal in a ring {← ringEq c} {shape l}"
    | .subst x a b => pure s!"x{x} of {← eqn a} in {← ineq b}"
  return s!"{poly c.p} {if c.strict then "<" else "≤"} 0: {why}"
unsafe def unsat (h : UnsatProof) : StateM Seen String := do
  match h with
  | .diseq c => return s!"disequality {← diseqn c}"
  | .lt c => return s!"inequality {← ineq c}"
end

unsafe def linesOf (t : Struct) : String := Id.run do
  let (out, seen) := (do
    let of {α : Type} (f : α → StateM Seen Nat) (a : PArray α) : StateM Seen (List Nat) := a.toList.mapM f
    let lowers ← t.lowers.toList.mapM (of ineq)
    let uppers ← t.uppers.toList.mapM (of ineq)
    let diseqs ← t.diseqs.toList.mapM (of diseqn)
    let elims ← t.elimEqs.toList.mapM fun c => c.mapM eqn
    let conflict ← t.conflict?.mapM unsat
    let splits ← t.diseqSplits.toList.mapM fun (p, x) => return s!"{poly p}: {← decision x}"
    return s!"\n    lower {lowers}, upper {uppers}, not {diseqs}\n    eliminated {elims} {t.elimStack}, conflict {conflict}, splits {splits.toArray.qsort (· < ·)}"
    : StateM Seen String).run {}
  return out ++ String.join seen.lines.toList
@[implemented_by linesOf] opaque lines (t : Struct) : String

def state (what : String) : GoalM Unit := do
  let s ← Linear.get'
  let mut out := s!"{what}: closed {← isInconsistent}"
  for t in s.structs do
    let vars ← t.vars.toList.mapM fun e => return toString (← ppExpr e)
    let «occurs» := t.occurs.toList.map (·.toList)
    let ignored ← t.ignored.toList.mapM fun e => return toString (← ppExpr e)
    out := out ++ s!"\n  {← ppExpr t.type} {vars}, values {t.assignment.toList}, splits cases {t.caseSplits}, occur {«occurs»}, ignored {ignored}{lines t}"
  IO.println out

unsafe def fromDiskImpl (goal : Grind.Goal) : GrindM Grind.Goal := IO.FS.withTempFile fun _ path => do
  saveModuleData path `goal (unsafeCast goal)
  return unsafeCast (← readModuleData path).1
@[implemented_by fromDiskImpl] opaque fromDisk (goal : Grind.Goal) : GrindM Grind.Goal
unsafe def keepImpl (goal : Grind.Goal) : BaseIO Grind.Goal := Runtime.markPersistent goal
@[implemented_by keepImpl] opaque keep (goal : Grind.Goal) : BaseIO Grind.Goal

/-- What a program does with a goal between two steps: it's shared, kept for good, read on another thread, written to a file. -/
def passedAround : GoalM Unit := do
  let goal ← getThe Goal
  let go (what : String) (goal : Grind.Goal) : GoalM Unit := do set goal; discard check; state what
  go "shared" (ShareCommon.shareCommon' goal)
  go "from a file" (← fromDisk goal)
  let t := Task.spawn fun _ => (goal.sstates.size, { goal with nextIdx := 0 })
  go s!"from another thread, {t.get.1}" { t.get.2 with nextIdx := goal.nextIdx }
  go "kept for good" (← keep goal)
  go "as it was" goal
  set goal

/-- What a program gets that asks for the solver's own functions by name, with each constraint of the state, in monads of its own. -/
def asked (i : Nat) (t : Struct) : GoalM Unit := do
  let goal ← getThe Goal
  let back : GoalM Unit := set goal
  let say (what : String) (x : LinearM String) : GoalM Unit := do
    let line ← try x.run i catch e => pure s!"error: {← e.toMessageData.toString}"
    IO.println s!"  {what}: {line}"
  let vars (s : FVarIdSet) := s.toList.map (·.name)
  let ineqs := (t.lowers.toList ++ t.uppers.toList).flatMap (·.toList)
  let diseqs := t.diseqs.toList.flatMap (·.toList)
  let eqs := t.elimEqs.toList.filterMap id
  let word : LBool → String | .true => "yes" | .false => "no" | .undef => "?"
  let of (p : Linarith.Poly) (holds : LinearM LBool) : LinearM String := do
    let found := (← p.findVarToSubst).map fun (k, x, c) => (k, x, poly c.p)
    return s!"{poly p}: {← p.eval?}, holds {word (← holds)}, by {found}"
  for c in ineqs do say "ineq" (of c.p c.satisfied)
  for c in diseqs do say "diseq" (of c.p c.satisfied)
  -- the decisions that all of them rest on, one after the other from one state
  let all : CollectDecVarsM Unit := do
    ineqs.forM (·.collectDecVars); diseqs.forM (·.collectDecVars); eqs.forM (·.collectDecVars)
    for c in t.conflict? do c.collectDecVars
  let (_, found) := (all {}).run {}
  IO.println s!"  rest on {found.visited.size}, {vars found.found}"
  -- proofs in a `ProofM` of the program's, each twice, with declarations of its own in between
  say "proofs" do
    let proof (x : ProofM Lean.Expr) : ProofM String := do
      try let h ← x; return s!"{h.hash} {h.approxDepth}" catch e => return s!"error: {← e.toMessageData.toString}"
    let twice (x : ProofM Lean.Expr) : ProofM (List String) := return [← proof x, ← proof x]
    let own : ProofM (List (List String)) := do
      let p : Linarith.Poly := .add 0 3 (.add 2 (2 ^ 64 + 3) .nil)
      let q : CommRing.Poly := .add 2 (.mult ⟨1, 2⟩ .unit) (.num 5)
      [mkVarDecl 3, mkVarDecl (2 ^ 64 + 3), mkPolyDecl p, mkExprDecl (.sub (.var 1) .zero), mkRingPolyDecl q,
        mkRingExprDecl (.pow (.var 1) 2), mkRingVarDecl 0].mapM twice
    let ring : ProofM (List (List String)) := do
      let some c := ineqs.findSome? (fun c => match c.h with | .ring c _ => some c | _ => none) | return []
      return [← twice (← c.cleanupDenominators).toExprProof]
    let (lines, st) ← (do return [← ineqs.mapM (twice ·.toExprProof), ← own, ← diseqs.mapM (twice ·.toExprProof), ← ring,
      ← eqs.mapM (twice ·.toExprProof), ← (t.conflict?.toList.mapM (twice ·.toExprProofCore))]
      : ProofM _).run { ctx := mkConst `ctx, ringCtx := mkConst `ringCtx } |>.run {}
    return s!"{lines}\n    {st.cache.size} proofs, variables {st.varDecls.toList.map (·.1)}, polynomials {st.polyDecls.toList.map (poly ·.1)
      }, expressions {st.exprDecls.toList.map (shape ·.1)}\n    of the ring {st.ringVarDecls.toList.map (·.1)
      }, {st.ringPolyDecls.toList.map (ringPoly ·.1)}, {st.ringExprDecls.toList.map (ringShape ·.1)}"
  -- a constraint that the program made: that the sides of an inequality between natural multiples aren't equal, which may be known or not
  for c in ineqs do
    let .coreOfNat e j lhs rhs := c.h | continue
    let c : DiseqCnstr := { p := c.p, h := .coreOfNat e.appFn!.appArg! e.appArg! j lhs rhs }
    say "its own disequality" do
      let h ← (c.toExprProof : ProofM _).run { ctx := mkConst `ctx, ringCtx := mkConst `ringCtx } |>.run' {}
      return s!"{h.hash} {h.approxDepth}"
  -- a step at a time, each from the state as it was
  for c in ineqs.take 3 do
    say "conflict" do let h ← (UnsatProof.lt c).toExprProof; return s!"{h.hash}, {h.approxDepth}"
    say "inconsistent" do setInconsistent (.lt c); return s!"{← inconsistent}"
    back
    say "asserted" do c.assert; return s!"{(← getStruct).lowers.toList.map (·.size)} {(← getStruct).uppers.toList.map (·.size)}"
    back
  for c in diseqs.take 3 do
    say "case" do
      let (x, st) ← (do let x ← mkCase c; return [x.name, (← mkCase c).name] : SearchM _).run {}
      return s!"{x}, {st.cases.toList.map fun c => (c.fvarId.name, poly c.c.p, c.saved.caseSplits, lines c.saved)} {vars st.decVars} {(← getStruct).caseSplits}"
    back
  for c in eqs do
    say s!"told of {poly c.p}" do
      propagateImpEq c
      return s!"{(← getThe Goal).toProcess.map fun | .eq a b h _ => (a.hash, b.hash, h.hash) | _ => (0, 0, 0)}"
    back
  for x in [2 ^ 64, 2, 1, 0] do
    say s!"values before x{x}" do resetAssignmentFrom x; return s!"{(← getStruct).assignment.toList}"
  back
  for (e, x) in t.vars.toList.zipIdx do
    say s!"x{x}" do
      addOcc x (x + 1); addOcc x (2 ^ 64)
      return s!"{getAssignment? t e}, eliminated {← eliminated x}, occurs in {(← getStruct).occurs.toList.map (·.toList)}"
  say "occurrences" do
    ineqs.forM (·.p.updateOccs)
    return s!"{(← getStruct).occurs.toList.map (·.toList)}"
  back

/-- In a goal that has the facts which `facts` lists of its variables: the solver is told of each, and searches after every second one,
twice from the same state; and before the next one the program changes the state by `by_hand`. -/
def tell (facts : Name) (by_hand : Struct → Struct := id) (around := false) (by_name := false) : MetaM Unit := do
  IO.println s!"--- {facts}"
  let .defnInfo d ← getConstInfo facts | return
  lambdaTelescope d.value fun _ list => do
  let some (_, props) := list.listLit? | return
  withLocalDeclsD (props.toArray.map fun p => (`h, fun (_ : Array Lean.Expr) => pure p)) fun _ => do
    let goal ← mkFreshExprMVar (Lean.mkConst ``False)
    let params ← mkDefaultParams { linarith := false, order := false, ac := false }
    discard <| GrindM.runAtGoal goal.mvarId! params fun goal => GoalM.run' goal do
    withTheReader Grind.Context (fun ctx => { ctx with config.linarith := true }) do
      let terms := (← get).exprs.toArray
      for e in terms do
        for parent in terms do if parent.getAppArgs.any (isSameExpr e) then Linear.internalize e parent
      for fact in (← get).facts do
        if let some (_, l, r) := (fact.not?.getD fact).eq? then
          Linear.internalize l fact
          Linear.internalize r fact
      state "terms"
      let mut n := 0
      for fact in (← get).facts do
        if (← isInconsistent) then return
        let is (e : Lean.Expr) := e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4
        match fact.eq?, fact.not? with
        | some (_, l, r), _ => processNewEq l r
        | _, some e =>
          if let some (_, l, r) := e.eq? then processNewDiseq l r
          else if is e then propagateIneq e (eqTrue := false)
          else continue
        | _, _ => if is fact then propagateIneq fact (eqTrue := true) else continue
        state s!"{← ppExpr fact}"
        n := n + 1
        if n % 2 == 0 then
          let before ← getThe Goal
          state s!"searched: {← check}"
          set before
          state "back"
          discard check
          discard check
          state "twice"
          Linear.modify' fun s => { s with structs := s.structs.map by_hand }
          if around then passedAround
          if by_name then for (t, i) in (← Linear.get').structs.toList.zipIdx do asked i t

def bounds (a b c : M) : List Prop := [a + b ≤ c, 2 • c < b, ¬ (a < 0), ¬ (b ≤ (3 : Int) • a - c), c ≤ a, b < 0]
def splits (a b c : M) : List Prop := [a ≤ b, b ≤ c, c ≤ a + b, a ≠ 0, b ≠ a, c ≠ b, a + c ≤ 2 • b, 0 ≤ a]
def between (a b c : M) : List Prop := [0 ≤ a, a ≤ 2 • b, b ≠ 0, a ≠ b, 3 • b ≤ c, c ≠ 3 • b, c ≤ 3 • b, a ≠ 2 • b]
def decisions (a b c d : M) : List Prop := [0 ≤ a, a ≤ b, b ≤ a, b ≠ 0, b ≤ c, c ≤ b, c ≠ a + b - d, d ≤ a, 2 • a ≤ 3 • d, d ≠ c, a ≤ d]
def equalities (a b c d : M) : List Prop := [a = b + c, c ≤ d, d = 2 • a, b ≠ c, a ≤ 0, d ≠ c, 0 < b, 0 ≤ c]
def closed (a b c : M) : List Prop := [a ≤ b, b ≤ a, b ≤ c, a ≠ b, c ≤ 0]
def preorder (a b c : P) : List Prop := [a ≤ b, ¬ (b ≤ c), a ≠ b, b < c, ¬ (c < a), a = c]
def eliminated_ (a b c d : U) : List Prop := [2 • a = 3 • b, a + c = d, b ≠ d, 4 • c = 0, c ≠ a, d = 3 • c, a = b]
def divided (a b c d : W) : List Prop := [2 • a = 4 • b, a + c = d, b ≠ d, 6 • c = 4 • d, c ≠ 3 • d, d = 2 • c, a ≠ 0]
def ring_ (a b c : R) : List Prop := [a * b ≤ c + 1, c < a, b = 1, ¬ (a ≤ 2), a ≠ c + 1, a * b + b * a ≤ 2 * c + 2]
def field_ (a b c : K) : List Prop := [a / 2 ≤ b, b < c / 3 + 1, a ≠ b / 4, c = a / 2 - 5⁻¹, ¬ (b ≤ 2⁻¹ * c), a ≤ 0, c = 1 / 7]
def naturals (a b c : N) : List Prop := [a + b ≤ c, ¬ (c < 2 • b), a = b, c ≠ b, b < a + c, c = 2 • b, ¬ (a ≤ 0)]
def uncancelled (a b c : Q) : List Prop := [a ≤ b, b + c ≤ a, a ≠ b, 0 ≤ 2 • c, c ≤ b, b ≠ c]

#eval tell ``bounds
#eval tell ``splits
#eval tell ``between
#eval tell ``decisions
#eval tell ``equalities
#eval tell ``closed
#eval tell ``preorder
#eval tell ``eliminated_
#eval tell ``divided
#eval tell ``ring_
#eval tell ``field_
#eval tell ``naturals
-- a program's changes: values of its own; the bounds the other way round; each disequality twice; variables that occur nowhere
#eval tell ``between (by_hand := fun s => { s with «assignment» := s.assignment.toList.map (· + 1 / 2) |>.toPArray' })
#eval tell ``splits (by_hand := fun s => { s with lowers := s.lowers.map fun cs => cs.toList.reverse.toPArray', «assignment» := {} })
#eval tell ``between (by_hand := fun s =>
  { s with diseqs := s.diseqs.map fun cs => cs.toList.foldl (·.push ·) cs, «assignment» := {} })
#eval tell ``divided (by_hand := fun s => { s with elimEqs := s.elimEqs.map fun _ => none, elimStack := [] })
#eval tell ``bounds (by_hand := fun s => { s with «occurs» := s.occurs.map fun _ => {}, uppers := s.lowers, lowers := s.uppers })
-- what the search says of itself: what it decides, what it takes back
set_option trace.grind.debug.linarith.search true in
set_option trace.grind.linarith true in
#eval tell ``decisions
-- and each constraint that it takes, leaves or finds impossible, with what it puts in for a variable that an equation eliminates
-- (three of these classes aren't registered, so only a program can ask for them)
def traced (facts : Name) : MetaM Unit :=
  let classes := [`linarith.assert, `linarith.assert.store, `linarith.assert.ignored, `linarith.trivial, `linarith.unsat, `linarith.subst,
    `debug.linarith.subst]
  withOptions (fun o => classes.foldl (fun o c => o.setBool (`trace.grind ++ c) true) o) do tell facts
#eval traced ``eliminated_
#eval traced ``divided
#eval traced ``bounds
#eval traced ``decisions
#eval traced ``ring_
#eval traced ``equalities
#eval traced ``preorder
-- goals that a program passes around
#eval tell ``splits (around := true)
#eval tell ``decisions (around := true)
#eval tell ``divided (around := true)
#eval tell ``field_ (around := true)
-- what the solver's own functions say where a program calls them by name
#eval tell ``bounds (by_name := true)
#eval tell ``decisions (by_name := true)
#eval tell ``equalities (by_name := true)
#eval tell ``preorder (by_name := true)
#eval tell ``eliminated_ (by_name := true)
#eval tell ``divided (by_name := true)
#eval tell ``ring_ (by_name := true)
#eval tell ``field_ (by_name := true)
#eval tell ``naturals (by_name := true)
#eval tell ``uncancelled (by_name := true)
