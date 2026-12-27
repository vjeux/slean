import Lean
/-!
spec 027 FR81: what `grind`'s solver for associative operators leaves in the goal after each of its steps, as a program finds it
there: the program tells it of an equation or a disequality at a time, lets it complete, and prints the state in between, every
field of it: the queue with the shape of its tree, the basis, the disequalities, the counts, and each constraint once, with its
number and its proof. So it's seen, too, which constraints are one object: a proof's term is made once for each.
-/
open Lean Meta Grind AC

axiom A : Type
axiom f : A → A → A
axiom g : A → A → A
axiom i : A → A → A
axiom j : A → A → A
axiom z : A
@[instance] axiom f_assoc : Std.Associative f
@[instance] axiom g_assoc : Std.Associative g
@[instance] axiom g_comm : Std.Commutative g
@[instance] axiom i_assoc : Std.Associative i
@[instance] axiom i_comm : Std.Commutative i
@[instance] axiom i_idem : Std.IdempotentOp i
@[instance] axiom i_neutral : Std.LawfulIdentity i z
@[instance] axiom j_assoc : Std.Associative j
@[instance] axiom j_idem : Std.IdempotentOp j
@[instance] axiom j_neutral : Std.LawfulIdentity j z

section

def vars : AC.Seq → List Nat | .var x => [x] | .cons x s => x :: vars s
instance : ToString AC.Seq := ⟨fun s => ".".intercalate ((vars s).map toString)⟩
def shape : AC.Expr → String | .var x => toString x | .op a b => s!"({shape a} {shape b})"

/-- Which constraints a state has: each once, by its address, with a number of its own; what it is, and what its proof names. -/
structure Seen where
  known : Std.HashMap USize Nat := {}
  lines : Array String := #[]

mutual
unsafe def eqn (c : EqCnstr) : StateM Seen Nat := do
  if let some n := (← get).known[ptrAddrUnsafe c]? then return n
  let why ← match c.h with
    | .core _ _ ea eb => pure s!"given {shape ea} {shape eb}"
    | .erase_dup c => pure s!"erase_dup {← eqn c}"
    | .erase0 c => pure s!"erase0 {← eqn c}"
    | .simp_exact l a b => pure s!"exact {l} {← eqn a} {← eqn b}"
    | .simp_ac l s a b => pure s!"ac {l} {s} {← eqn a} {← eqn b}"
    | .simp_suffix l s a b => pure s!"suffix {l} {s} {← eqn a} {← eqn b}"
    | .simp_prefix l s a b => pure s!"prefix {l} {s} {← eqn a} {← eqn b}"
    | .simp_middle l s t a b => pure s!"middle {l} {s} {t} {← eqn a} {← eqn b}"
    | .superpose_ac r c s a b => pure s!"superpose_ac {r} {c} {s} {← eqn a} {← eqn b}"
    | .superpose p s c a b => pure s!"superpose {p} {s} {c} {← eqn a} {← eqn b}"
    | .superpose_ac_idempotent x c => pure s!"ac_idempotent {x} {← eqn c}"
    | .superpose_head_idempotent x c => pure s!"head {x} {← eqn c}"
    | .superpose_tail_idempotent x c => pure s!"tail {x} {← eqn c}"
    | .refl s => pure s!"refl {s}"
    | .erase_dup_rhs c => pure s!"erase_dup_rhs {← eqn c}"
    | .erase0_rhs c => pure s!"erase0_rhs {← eqn c}"
    | .swap c => pure s!"swap {← eqn c}"
  met (ptrAddrUnsafe c) s!"{c.lhs} = {c.rhs}, number {c.id}: {why}"
unsafe def met (at_ : USize) (line : String) : StateM Seen Nat := modifyGet fun s =>
  let n := s.lines.size
  (n, { known := s.known.insert at_ n, lines := s.lines.push s!"\n    {n}. {line}" })
end

unsafe def diseqn (c : DiseqCnstr) : StateM Seen Nat := do
  if let some n := (← get).known[ptrAddrUnsafe c]? then return n
  let why ← match c.h with
    | .core _ _ ea eb => pure s!"given {shape ea} {shape eb}"
    | .erase_dup c => pure s!"erase_dup {← diseqn c}"
    | .erase0 c => pure s!"erase0 {← diseqn c}"
    | .simp_exact l a b => pure s!"exact {l} {← eqn a} {← diseqn b}"
    | .simp_ac l s a b => pure s!"ac {l} {s} {← eqn a} {← diseqn b}"
    | .simp_suffix l s a b => pure s!"suffix {l} {s} {← eqn a} {← diseqn b}"
    | .simp_prefix l s a b => pure s!"prefix {l} {s} {← eqn a} {← diseqn b}"
    | .simp_middle l s t a b => pure s!"middle {l} {s} {t} {← eqn a} {← diseqn b}"
  met (ptrAddrUnsafe c) s!"{c.lhs} ≠ {c.rhs}: {why}"

partial def tree : Std.DTreeMap.Internal.Impl EqCnstr (fun _ => Unit) → String
  | .leaf => "·"
  | .inner n c _ l r => s!"({tree l} {n}:{c.id} {tree r})"

unsafe def linesOf (t : Struct) : String := Id.run do
  let ((queue, basis, diseqs), seen) := (do
    let queue ← t.queue.toList.mapM eqn
    let basis ← t.basis.mapM eqn
    let diseqs ← t.diseqs.toList.mapM diseqn
    return (queue, basis, diseqs) : StateM Seen _).run {}
  let shape := tree t.queue.inner.inner.inner
  let lines := String.join seen.lines.toList
  return s!"\n    queue {shape} {queue}, basis {basis}, disequalities {diseqs}{lines}"
@[implemented_by linesOf] opaque lines (t : Struct) : String

def state (what : String) : GoalM Unit := do
  let s ← AC.get'
  let mut out := s!"{what}: steps {s.steps}, closed {← isInconsistent}"
  for t in s.structs do
    let (vars, terms) := (t.vars.size, t.denoteEntries.size)
    out := out ++ s!"\n  {← ppExpr t.op} next {t.nextId}, {vars} variables, {terms} terms, recheck {t.recheck}{lines t}"
  IO.println out

/-- A term of the operator `op`, by a word: each letter a variable, `z` the neutral element. -/
def term (xs : Array Lean.Expr) (op : Name) (word : String) : Lean.Expr :=
  let letters := word.toList.map fun c => if c == 'z' then Lean.mkConst ``z else xs[c.toNat - 'a'.toNat]!
  match letters.reverse with
  | [] => xs[0]!
  | y :: ys => ys.foldl (fun e x => mkApp2 (Lean.mkConst op) x e) y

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

/-- In a goal that has `facts` about the operator `op`: the solver is told of each, and completes after every second one, twice from
the same state; and before the next one the program changes the state by `by_hand`. -/
def tell (op : Name) (facts : List (String × Bool × String)) (steps := 1000) (by_hand : Struct → Struct := id)
    (around := false) : MetaM Unit := do
  let names := #[`a, `b, `c, `d, `e].map fun n => (n, fun (_ : Array Lean.Expr) => pure (Lean.mkConst ``A))
  withLocalDeclsD names fun xs => do
  let props ← facts.toArray.mapM fun (l, is, r) => do
    let e ← mkEq (term xs op l) (term xs op r)
    return (`h, fun (_ : Array Lean.Expr) => pure (if is then e else mkNot e))
  withLocalDeclsD props fun _ => do
    let goal ← mkFreshExprMVar (Lean.mkConst ``False)
    let params ← mkDefaultParams { ac := false, acSteps := steps }
    discard <| GrindM.runAtGoal goal.mvarId! params fun goal => GoalM.run' goal do
    withTheReader Grind.Context (fun ctx => { ctx with config.ac := true }) do
      for e in (← get).exprs do AC.internalize e none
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
          state s!"checked: {repr (← check)}"
          set before
          state "back"
          discard check
          discard check
          state "twice"
          modify' fun s => { s with structs := s.structs.map by_hand }
          if around then passedAround

#eval tell ``f [("abc", true, "de"), ("cd", true, "ab"), ("ea", true, "b"), ("abb", false, "ded")]
#eval tell ``f [("aba", true, "c"), ("bab", true, "d"), ("cb", true, "ad"), ("bc", false, "da")]
#eval tell ``g [("aab", true, "c"), ("bbc", true, "ad"), ("cc", true, "abd"), ("abcd", false, "dd")]
#eval tell ``g [("ab", true, "cd"), ("ac", true, "bd"), ("ad", true, "bc"), ("aabb", false, "ccd"), ("abc", true, "e")]
#eval tell ``i [("abz", true, "c"), ("bcz", true, "zza"), ("acd", true, "ez"), ("abcde", false, "de")]
#eval tell ``j [("abaz", true, "c"), ("bzb", true, "zd"), ("dcd", true, "ea"), ("abab", false, "cb")]
-- a completion that's stopped by its limit
#eval tell ``g [("ab", true, "cd"), ("ac", true, "bd"), ("ad", true, "bc"), ("bce", true, "aa")] (steps := 7)
-- a program's changes: the basis turned round, or gone and its equations in the queue again; each disequality twice; another number
#eval tell ``f [("abc", true, "de"), ("cd", true, "ab"), ("ea", true, "b"), ("dc", false, "e"), ("bb", true, "a")]
  (by_hand := fun s => { s with basis := s.basis.reverse })
#eval tell ``g [("aab", true, "c"), ("bbc", false, "ad"), ("cc", true, "abd"), ("ab", true, "d")] (by_hand := fun s =>
  let queue := s.basis.foldl (·.insert ·) s.queue
  let diseqs := s.diseqs.foldl (·.push ·) s.diseqs
  { s with basis := [], queue, diseqs, nextId := 2 ^ 64 + s.nextId })
-- goals that a program passes around
#eval tell ``i [("abz", true, "c"), ("bcz", true, "zza"), ("acd", true, "ez"), ("abcd", false, "de")] (around := true)
#eval tell ``f [("abc", true, "de"), ("cd", true, "ab"), ("ea", true, "b"), ("abb", false, "ded")] (around := true)
