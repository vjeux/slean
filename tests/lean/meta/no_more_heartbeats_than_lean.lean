import Lean
/-! spec 001 FR5: what slean's engine does counts no more heartbeats than what stock Lean does for it, where a kind of step
comes by very often. Until Dec 24, 2026, each of these counted more, and a proof near `maxHeartbeats` failed in slean alone:
- the answer of a reduction that's known, which Lean works out again, was charged as a step beside what working it out takes:
  a proof of Mathlib's `Primrec` for a function of nested pairs asks for 1.7 million of them;
- an answer of a type class search was charged as if Lean made all of it anew, also what names only metavariables of the
  question, which are of a lower depth;
- a term that goes to a `post` of the caller's in `simp` was made for that call, and counted: Lean has it;
- under a trace option each question asked for every trace class, and that counted;
- `simp` with a rule that permutes compares two terms (`acLt`), and a step on two terms with bound variables, which Lean
  doesn't reduce first, was charged like one on two that it does;
- what ends at a limit was charged for one more step than Lean comes to, whose steps count more: a type class search at its own
  limit, and code that runs with a budget. One step can take many times what all before it took together, and an elaboration
  that goes on after it ran out of heartbeats by that. (Until Dec 25, 2026.)

The number after a name is its count in stock Lean v4.36.0; v4.33 and v4.34 take up to 7% more. -/
open Lean Meta Elab Command
set_option linter.all false

/-- Whether `x`, done once before, counts at most a twentieth more than `count`. -/
def cost (name : String) (count : Nat) (x : MetaM Unit) : MetaM Unit := do
  let count := if version.minor < 35 then count * 107 / 100 else count
  let ask : MetaM Unit := withoutModifyingState do
    modifyThe Meta.State fun s => { s with cache := {} }
    x
  ask
  let start ← IO.getNumHeartbeats
  ask
  let n := (← IO.getNumHeartbeats) - start
  let says := if n ≤ count + count / 20 then "no more than in Lean" else s!"{n}, more than in Lean"
  IO.println s!"{name}: {says}"

/-- `isDefEq` on the sides of the equation `t`, where a variable `q…` is a metavariable. -/
elab "#compare " name:str count:num t:term : command => liftTermElabM do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  lambdaTelescope (← instantiateMVars e) fun xs b => do
    let some (_, l, r) := b.eq? | throwError "not an equation: {b}"
    cost name.getString count.getNat do
      let mut (l, r) := (l, r)
      for x in xs do
        if (← x.fvarId!.getUserName).toString.startsWith "q" then
          let m ← mkFreshExprMVar (← inferType x)
          (l, r) := (l.replaceFVar x m, r.replaceFVar x m)
      discard <| isDefEq l r

set_option maxHeartbeats 0

/-! Known answers -/
abbrev Bits := List Bool
def memStr (z : Bits) (S : List Bits) : Bool := S.foldr (fun y b => decide (y = z) || b) false
def len (m : Nat) (S S' : List Bits) : Nat := S'.foldr (fun z acc => (bif memStr z S then 0 else m + z.length) + acc) 0
#compare "nested pairs" 307071 fun (α : Type) (f : Nat → Nat)
    (u : α → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)
    (q : α → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) (a : α) =>
  f (q a).2.2.2.2.2.2.2.2.2 = f (u a).2.2.2.2.2.2.2.2
#compare "folds" 83701 fun (α : Type) (m : α → Nat) (u : α → List Bits) (S : List Bits)
    (q : α → Nat × List Bits × List Bits) (a : α) =>
  len (q a).1 (q a).2.1 (q a).2.2 = len (m a) (u a) S

/-! Answers of a search -/
class C (a : Type) where x : a
structure Wrap (f : Nat → Type) (n : Nat) where w : f n
instance (f : Nat → Type) (n : Nat) : C (Wrap f n → Nat) := ⟨fun _ => 3⟩
instance [C a] : C (List a) := ⟨[C.x]⟩
instance [C a] : C (Option a) := ⟨some C.x⟩
run_meta do
  let nat := mkConst ``Nat
  let add := mkApp4 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat (mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat))
  let rec tree : Nat → Expr → Expr
    | 0, e => e
    | n + 1, e => mkApp2 add (tree n e) (tree n (mkApp (mkConst ``Nat.succ) e))
  let search (leaf : Expr) (k : Nat) : MetaM Unit := do
    let ty := mkApp2 (mkConst ``Wrap) (mkLambda `n .default nat nat) (tree k leaf)
    let ty := [``List, ``Option, ``List].foldl (fun t c => mkApp (mkConst c [0]) t) (← mkArrow ty nat)
    discard <| withOptions (synthInstance.maxHeartbeats.set · 0) <| synthInstance (mkApp (mkConst ``C) ty)
  let u ← mkFreshLevelMVar
  let unit := mkConst ``PUnit [.succ u]
  let none := mkApp (mkConst ``List.nil [u]) unit
  cost "a universe of the question's" 43792 <| search (mkApp2 (mkConst ``List.length [u]) unit none) 7
  cost "a metavariable of the question's" 42199 <| search (← mkFreshExprMVar nat) 7

/-! A `post` of the caller's -/
class A (a : Type) where z : a
class B (a b : Type) [A a] [A b] where act : a → b → b
axiom P : {a b : Type} → [A a] → [A b] → [B a b] → (a → b) → a → Prop
axiom comp : {a b c : Type} → (b → c) → (a → b) → a → c
axiom T : ∀ (a b c : Type) [A a] [A b] [A c] [B a b] [B b c] [B a c] (f : a → b) (g : b → c) (x : a),
  P f x → P g (f x) → P (comp g f) x
def step : Simp.Simproc := fun e => do
  unless e.isAppOfArity ``comp 5 do return .continue
  let r ← withLocalDeclD `x (e.getArg! 0) fun x => mkLambdaFVars #[x] (.app (e.getArg! 3) (.app (e.getArg! 4) x))
  return .continue (some { expr := r })
run_meta do
  let ty := (← getConstInfo ``T).type
  let ctx : Simp.Context ← Simp.mkContext {} (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  cost "a post that changes a term" 21771 <| discard <| Simp.main ty ctx (methods := { post := step })
  cost "a post that changes none" 3078 <| discard <| Simp.main ty ctx (methods := { post := fun _ => return .continue })

/-! A rule that permutes, under binders -/
opaque K : ((Nat → Nat → Nat) → Nat → Nat → Nat) → Nat
def bound (n i : Nat) : Expr := match n with
  | 0 => mkBVar (i % 2)
  | n + 1 => mkApp2 (mkBVar 2) (bound n (2 * i)) (bound n (i + 1))
run_meta do
  let nat := mkConst ``Nat
  let thms ← ({} : SimpTheorems).addConst ``Nat.mul_left_comm
  let ctx : Simp.Context ← Simp.mkContext {} (simpTheorems := #[thms]) (congrTheorems := {})
  let two ← mkArrow nat (← mkArrow nat nat)
  let lams (e : Expr) := mkLambda `f .default two (mkLambda `a .default nat (mkLambda `b .default nat e))
  let k (i : Nat) := mkApp (mkConst ``K) (lams (bound 3 i))
  withLocalDeclD `x nat fun x => cost "a rule that permutes" 319043 <| discard <| simp (mkNatMul (k 0) (mkNatMul (k 1) x)) ctx

/-! A trace option -/
set_option trace.Meta.Match.debug true in
run_meta do
  let ty := (← getConstInfo ``Array.getElem_set_ne).type
  cost "many small questions under a trace option" 13726 <| forallTelescope ty fun xs _ => do
    for x in xs do for y in xs do discard <| isDefEq x y

/-! A search that ends at its limit, and whose answers are each eight times as large as the one before -/
axiom Leaf : Nat → Nat
axiom Eight : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
class Q (n : Nat) : Prop where q : True
class Never (n : Nat) : Prop where q : True
class Goal : Prop where q : True
instance (n : Nat) : Q (Leaf n) := ⟨trivial⟩
instance [Q n] : Q (Eight n n n n n n n n) := ⟨trivial⟩
set_option synthInstance.checkSynthOrder false in
instance [Q n] [Never n] : Goal := ⟨trivial⟩
run_meta do
  let search (max : Nat) : MetaM Unit := withOptions (synthInstance.maxHeartbeats.set · max) do
    tryCatchRuntimeEx (discard <| synthInstance (mkConst ``Goal)) fun _ => pure ()
  cost "a search with a limit of 12,000" 14233 <| search 12
  cost "a search with a limit of 80,000" 85753 <| search 80
  cost "a search with a limit of 600,000" 656433 <| search 600
  cost "a search with a limit of 4,800,000" 5218378 <| search 4800

set_option synthInstance.maxHeartbeats 4800 in
set_option maxHeartbeats 12000 in
/-- What the search takes, 5.2 million in Lean, is less than half of what the proof may. -/
theorem goesOn : True := by
  first
  | exact (inferInstance : Goal).q
  | trivial

/-! The same where the answers are sums, which `evalNat` goes over as trees -/
class IsSum (n : Nat) : Prop where q : True
class NoSum (n : Nat) : Prop where q : True
class SumGoal : Prop where q : True
instance : IsSum 1 := ⟨trivial⟩
instance [IsSum n] : IsSum (n + n + n + n + n + n + n + n) := ⟨trivial⟩
instance (n : Nat) : NoSum (n * 0 + 7) := ⟨trivial⟩
set_option synthInstance.checkSynthOrder false in
instance [IsSum n] [NoSum n] : SumGoal := ⟨trivial⟩
run_meta do
  -- (v4.33 and v4.34 take 14% more here.)
  let count := if version.minor < 35 then 2333500 else 2195657
  cost "a search over sums" count <| withOptions (synthInstance.maxHeartbeats.set · 1500) do
    tryCatchRuntimeEx (discard <| synthInstance (mkConst ``SumGoal)) fun _ => pure ()

/-! Comparisons with a budget of their own, after which the caller goes on -/
/-- A tree of `8 ^ k` ones, the equal parts of each sum one object. -/
def sum : Nat → Expr
  | 0 => mkNatLit 1
  | k + 1 => let e := sum k; (List.range 7).foldl (fun a _ => mkNatAdd a e) e
run_meta do
  for (budget, count) in [(10, 10070), (33, 36112), (250, 250040)] do
    cost s!"comparisons with a budget of {budget},000" count <| withCurrHeartbeats <|
      withTheReader Core.Context ({ · with maxHeartbeats := budget * 1000 }) do
        tryCatchRuntimeEx (do
          for k in [1:9] do
            let m ← mkFreshExprMVar (mkConst ``Nat)
            discard <| isDefEq (sum k) (mkNatAdd (mkNatMul m (mkNatLit 0)) (mkNatLit 7))) fun _ => pure ()

/-! A search whose last step never ends, past the search's own limit: the elaboration's ends it. Where nothing counted past a
search's limit this went on, four times as long for each two sizes. -/
axiom Pair : Nat → Nat → Nat
axiom Left : Nat → Nat
axiom Right : Nat → Nat
axiom start : Nat
class Long (n : Nat) : Prop where q : True
noncomputable abbrev t0 (n : Nat) : Nat := n
noncomputable abbrev u0 (n : Nat) : Nat := n
run_cmd for k in [0:40] do
  for x in ["t", "u"] do
    let (f, g) := (mkIdent (.mkSimple s!"{x}{k}"), mkIdent (.mkSimple s!"{x}{k + 1}"))
    elabCommand (← `(noncomputable abbrev $g (n : Nat) : Nat := Pair ($f (Left n)) ($f (Right n))))
instance (n : Nat) : Long (no_index (u40 n)) := ⟨trivial⟩
run_meta do
  let goal := mkApp (mkConst ``Long) (mkApp (mkConst ``t40) (mkConst ``start))
  let says ← withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 3000 * 1000 }) do
    tryCatchRuntimeEx
      (do let r ← withOptions (synthInstance.maxHeartbeats.set · 100) <| synthInstance? goal; pure s!"found: {r.isSome}")
      (fun e => do return (((← e.toMessageData.toString).replace "\n" " ").take 100).toString)
  IO.println s!"a step that never ends: {says}"

/-! Searches whose steps grow, each a longer unification that fails: Lean's ends before the last one, slean's in it -/
opaque a : Nat → Nat
opaque p : Nat
opaque q : Nat
@[reducible] def f0 (s : Nat) : Nat := a s
@[reducible] def f1 (s : Nat) : Nat := f0 (f0 (a s))
@[reducible] def f2 (s : Nat) : Nat := f1 (f1 (a s))
@[reducible] def f3 (s : Nat) : Nat := f2 (f2 (a s))
@[reducible] def f4 (s : Nat) : Nat := f3 (f3 (a s))
@[reducible] def f5 (s : Nat) : Nat := f4 (f4 (a s))
@[reducible] def f6 (s : Nat) : Nat := f5 (f5 (a s))
@[reducible] def f7 (s : Nat) : Nat := f6 (f6 (a s))
@[reducible] def f8 (s : Nat) : Nat := f7 (f7 (a s))
@[reducible] def f9 (s : Nat) : Nat := f8 (f8 (a s))
@[reducible] def f10 (s : Nat) : Nat := f9 (f9 (a s))
@[reducible] def f11 (s : Nat) : Nat := f10 (f10 (a s))
@[reducible] def f12 (s : Nat) : Nat := f11 (f11 (a s))
class D (x0 y0 x1 y1 x2 y2 : Nat) : Prop
instance (priority := 1000) (x1 y1 x2 y2 z : Nat) : D z z x1 y1 x2 y2 := ⟨⟩
instance (priority := 999) (x0 y0 x2 y2 z : Nat) : D x0 y0 z z x2 y2 := ⟨⟩
instance (priority := 998) (x0 y0 x1 y1 z : Nat) : D x0 y0 x1 y1 z z := ⟨⟩
set_option synthInstance.maxHeartbeats 100
set_option maxHeartbeats 800 in
example : True := by
  try (have : D (f4 p) (f4 q) (f7 p) (f7 q) (f12 p) (f12 q) := inferInstance)
  try (have : D (f4 p) (f4 q) (f7 p) (f7 q) (f12 p) (f12 q) := inferInstance)
  trivial

/-! Searches whose first step is long and whose second one the limit refuses, again and again in code with a budget: that first step
counts whole, since Lean's search is in it, too, and the budget ends. (Before that step slean's search counts 2,509, to look up the
instances. That's less than an eighth of the limit.) -/
run_meta do
  let of (f x : Name) := mkApp (mkConst f) (mkConst x)
  let long := #[of ``f9 ``p, of ``f9 ``q]
  let goal := mkAppN (mkConst ``D) (long ++ long ++ long)
  let says ← withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 4000 * 1000 }) do
    tryCatchRuntimeEx (do
      for _ in [0:50] do
        modifyThe Meta.State fun s => { s with cache := {} }
        tryCatchRuntimeEx (discard <| withOptions (synthInstance.maxHeartbeats.set · 40) <| synthInstance goal) fun _ => pure ()
        checkSystem "a loop"
      return "went through")
      fun _ => return "stopped by the budget"
  IO.println s!"searches with a long first step: {says}"
