import Lean

/-!
spec 027 FR20: `isDefEq` answers as Meta's does, on the shapes that it once answered otherwise. The output, the
errors included, is stock Lean's.

- `have` variables left alone by the pattern assignment (`simpAssignmentArg`'s `getValue?`) under `cbv`; a
  pair's `casesOn` reduced with its fields in declaration order (`mkProjFn`); a smart-unfolded `Nat.add`
  whose match is stuck on a pending instance (`smartUnfoldingReduce?`'s `goMatch`).
- Two matchers with the same value (`unfoldDefinition?` unfolds a matcher alone); an inaccessible
  pattern's `succ _` under an index `n + 1` (`isOffset?` sees through its metadata); a `let` variable defined
  by a match on a `let`-bound type (`reduceMatcher?` reduces the type); one whose value is a delayed-assigned
  metavariable.
- `whnf` of a reducible definition applied under `beta := false` (`deltaBetaDefinition`), and an
  assignment under `zetaDelta := false` whose types need a `let` variable unfolded (`withImplicitConfig`).
- Functions, matches, polymorphic operators, a coercion to a function, `Int` sums against offsets
  (`isOffset?`'s `matchesInstance`), two compositions with different arguments (`isNonTrivialRegular`), two
  `∀`s with a `DecidableEq` binder, sums of variables associated differently, a list's length against a literal
  list's (a constructor at the head is no delta candidate), and `ap g 1 = g 1`, whose unfolding leaves the redex
  `(fun f x => f x) g 1` (`betaRev`).
- A metavariable compared again with its value once that value's metavariables are assigned
  (`instantiateMVars` saves the instantiated value).
-/

section Shapes
example :
  have v :=
    BitVec.ofNat 64 ((BitVec.ofNat (64 - 0) ((BitVec.setWidth 64 (Int64.toBitVec 2)).toNat >>> 0)).toNat >>> 0) - 1;
  have v_1 := BitVec.ofNat 64 ((BitVec.ofNat (64 - 0) (v.toNat >>> 0)).toNat >>> 0) - 1;
  v ≠ v_1
:= by
  cbv
  intro hyp
  trivial

set_option linter.unusedVariables false in
theorem zip_hint (l1 : List α) (l2 : List β) (f : α → β → γ) :
    List.zipWith f l1 l2 = (List.zip l1 l2).mapIdx
      (fun i ⟨a, b⟩ => binderNameHint a f <| binderNameHint b (f a) <| f a b)
  := by simp [List.zip_eq_zipWith, List.map_zipWith]

set_option backward.grind.normalizer false in
example {C : Type} (h : Fin 2 → C) : h (@OfNat.ofNat (Fin (1 + 1)) 0 Fin.instOfNat) = h 0 := by
  grind

theorem filter_singleton' {α : Type} {p : α → Bool} {a : α} :
    [a].filter p = bif p a then [a] else [] :=
  rfl

inductive Fin2' : Nat → Type where
  | fz {n} : Fin2' (n + 1)
  | fs {n} : Fin2' n → Fin2' (n + 1)

open Nat in
def Fin2'.insertPerm : ∀ {n}, Fin2' n → Fin2' n → Fin2' n
  | _, @Fin2'.fz _, @Fin2'.fz _ => .fz
  | _, @Fin2'.fz _, @Fin2'.fs _ j => .fs j
  | _, @Fin2'.fs (succ _) _, @Fin2'.fz _ => .fs .fz
  | _, @Fin2'.fs (succ _) i, @Fin2'.fs _ j =>
    match insertPerm i j with
    | .fz => .fz
    | .fs k => .fs (.fs k)

theorem sigma_let_match {ι α : Type} {β : ι → Type} (f : ∀ n, β n → α)
    (P : (∀ n, β n → α) → Prop) (h : P f) : True := by
  let γ := Σ n, β n
  let F : γ → α := fun ⟨n, x⟩ ↦ f n x
  have : P (fun n x => F ⟨n, x⟩) := h
  trivial

theorem cond_let_rec (P : Nat → Prop) (h : P 1) : True := by
  let g_min : Nat → Bool := fun n => Nat.rec true (fun _ _ => false) n
  have : P (cond (g_min 0) 1 0) := h
  trivial

#check @zip_hint
end Shapes

section Meta'
abbrev MyId (α : Sort u) : Sort u := α

open Lean Meta in
#eval show MetaM Unit from do
  let nn ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
  let t := mkApp (mkConst ``MyId [Level.one]) nn
  let r ← withConfig (fun c => { c with beta := false }) (whnf t)
  IO.println r.isForall

open Lean Meta in
#eval show MetaM Unit from do
  withLetDecl `n (mkConst ``Nat) (mkNatLit 1) fun n => do
    let finN := mkApp (mkConst ``Fin) n
    let m ← mkFreshExprMVar finN
    let v := mkApp (mkConst ``Fin.last) (mkNatLit 0)
    let n0 ← mkAdd n (mkNatLit 0)
    let lhs := mkApp4 (mkConst ``Prod.mk [levelZero, levelZero]) (mkConst ``Nat) finN n0 m
    let rhs := mkApp4 (mkConst ``Prod.mk [levelZero, levelZero]) (mkConst ``Nat) (← inferType v) n v
    IO.println (← withConfig (fun c => { c with zetaDelta := false }) (isDefEq lhs rhs))
end Meta'

section Names
example : (fun (x : Nat) => x + 0) = (fun y => y) := rfl

example (f : Nat → Nat) : (fun x => f x) = f := rfl

def g : Nat → Nat
  | 0 => 1
  | n + 1 => g n

example : g 3 = 1 := rfl

example {α : Type _} [Add α] (a b : α) : a + b = a + b := rfl

theorem t1 {α : Type _} [Mul α] (a b : α) (h : a * b = b * a) : b * a = a * b := h.symm

example (xs : List Nat) : (xs.map fun x => x + 1).length = xs.length := by simp

example : ∀ (n : Nat), n + 0 = n := fun n => rfl

def h2 (p : Nat × Nat) : Nat := match p with
  | (a, b) => a + b

example : h2 (1, 2) = 3 := rfl

structure Fn where
  f : Nat → Nat

instance : CoeFun Fn (fun _ => Nat → Nat) := ⟨Fn.f⟩

example (x : Fn) : x 3 = x.f 3 := rfl

example (x : Nat) (h : ∀ n : Nat, (n : Int) + 1 > 0) : (x : Int) + 1 > 0 := h _

example (x y : Nat) (h : ∀ n m : Nat, (n : Int) + 1 + ((m : Int) + 1) > 0) :
    (x : Int) + 1 + ((y : Int) + 1) > 0 := h _ _

example (x y : Nat)
    (h : ∀ n m : Nat, ((n : Int) + 1) * ((m : Int) + 1) = ((m : Int) + 1) * ((n : Int) + 1)) :
    ((x : Int) + 1) * ((y : Int) + 1) = ((y : Int) + 1) * ((x : Int) + 1) := h _ _

example (h : Nat → Nat → Nat) (g : Nat → Nat) :
    Function.comp (h (2 + 2)) g = Function.comp (h 4) g := rfl

example (x a b : Nat) (h : x ≤ (a + b) + 1) : x ≤ a + (b + 1) := h

example (a b : Nat) : (a + b) + 1 = a + (b + 1) := rfl

example (x a b c : Nat) (h : x ≤ ((a + b) + c) + 1) : x ≤ a + (b + (c + 1)) := h

example (l : List Nat) (h : 2 ≤ l.length) : 2 ≤ [0, 1].length := by
  first | exact h | decide

example (h : ∀ {α : Type} [DecidableEq α] (a : α), a = a ∧ True) :
    ∀ {α : Type} [DecidableEq α] (a : α), a = a ∧ id True := h

def ap : (Nat → Nat) → Nat → Nat := id (fun f x => f x)

example (g : Nat → Nat) : ap g 1 = g 1 := rfl
end Names

section Assigned
structure Box (α : Type u) where
  val : α

open Lean Meta in
#eval show MetaM Unit from do
  let v ← mkFreshLevelMVar
  withLocalDeclD `α (mkSort (.succ v)) fun α => do
    let u ← mkFreshLevelMVar
    let n ← mkFreshExprMVar (mkSort (.succ u))
    let m ← mkFreshExprMVar (mkSort (.succ u))
    let b := mkApp (.const ``Box [u]) n
    let r1 ← isDefEq m b
    let r2 ← isDefEq n α
    let r3 ← isDefEq m b
    IO.println (r1, r2, r3)
end Assigned
