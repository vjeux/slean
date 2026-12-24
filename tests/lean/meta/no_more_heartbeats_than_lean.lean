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
  doesn't reduce first, was charged like one on two that it does.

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
