import Lean
/-! spec 027 FR70: a type class search inside `simp` that ends in an error of Lean's is made once: it takes as many names as
Lean's, and what a search inside it found stays in `Meta`'s cache once. ("Invalid projection", from a metavariable whose type is
one. slean's engine gave such a search up, and Lean's own code made it again: 34 names for 26. The case is of `oracle meta-fuzz
--seed 1798313344488704`, `Q10`.) -/
open Lean Meta Elab
set_option linter.all false

structure Pt where
  (x y : Nat)
def c : Nat := 1

/-! Classes whose search finds an `Add Nat` or a `Zero Nat` first and ends in the error after it. -/
class OfZero (α : Type) (a : α) (p : Prop) : Prop where
  has : True
instance viaZero {α : Type} [Zero α] {p : Prop} [Nonempty p] : OfZero α (Zero.zero) p := ⟨trivial⟩
class OfSum (α : Type) (a : α) (p : Prop) : Prop where
  has : True
instance viaAdd {α : Type} [Add α] {a b : α} {p : Prop} [Nonempty p] : OfSum α (Add.add a b) p := ⟨trivial⟩
class OfFun (α : Type) (f : α → α) (p : Prop) : Prop where
  has : True
instance viaFun {α : Type} [Add α] {b : α} {p : Prop} [Nonempty p] : OfFun α (fun x => Add.add x b) p := ⟨trivial⟩
theorem byZero (α : Type) (a : α) (p : Prop) [OfZero α a p] : (a = a → p) = (p ∧ True) := by simp
theorem bySum (α : Type) (a : α) (p : Prop) [OfSum α a p] : (a = a → p) = (p ∧ True) := by simp
theorem byFun (α : Type) (f : α → α) (p : Prop) [OfFun α f p] : (f = f → p) = (p ∧ True) := by simp

/-- What `x` takes and leaves behind. -/
def counted (what : String) (x : MetaM Unit) : MetaM Unit := do
  let before := (← getNGen).idx
  let said ← try x; pure "" catch ex => pure s!", {(((← ex.toMessageData.toString).splitOn "\n").headD "")}"
  let cache := (← get).cache
  let found := cache.synthInstance.toList.map fun (k, _) => toString k.type.getAppFn
  let unfolded := (← get).diag.unfoldCounter.toList.map fun (n, k) => s!"{n} {k}"
  let sorted (l : List String) := l.toArray.qsort (· < ·)
  IO.println s!"{what}: {(← getNGen).idx - before} names{said}; cached {sorted found}; unfolded {sorted unfolded}"

def simpWith (thms : Array Name) (e : Expr) : MetaM Unit := do
  let mut s : SimpTheorems := {}
  for t in thms do s ← s.addConst t
  let (r, _) ← simp e (← Simp.mkContext (simpTheorems := #[s]) (config := { maxSteps := 200 }))
  IO.println s!"  {← ppExpr r.expr}"

run_meta do
  let nat := mkConst ``Nat
  let same (α a : Expr) := mkApp3 (mkConst ``Eq [1]) α a a
  let zero ← mkNumeral nat 0
  let sum ← mkAdd (mkConst ``c) (mkConst ``c)
  let f ← withLocalDeclD `x nat fun x => do mkLambdaFVars #[x] (← mkAdd x (mkConst ``c))
  for diag in [false, true] do
    for transparency in [TransparencyMode.all, .default, .instances] do
      for ends in [false, true] do
        let run (thm : Name) (e : Expr → Expr) : MetaM Unit := withoutModifyingState do
          modify fun s => { s with cache := {}, diag := {} }
          let point ← mkFreshExprMVar (← mkFreshExprMVar (mkSort 1))
          let p := if ends then mkApp3 (mkConst ``Eq [1]) nat (mkConst ``c) (mkApp (mkConst ``Pt.x) point) else mkConst ``True
          withOptions (diagnostics.set · diag) <| withTransparency transparency do
            counted s!"{thm}" (simpWith #[thm] (e p))
            counted s!"{thm}, again" (simpWith #[thm] (e p))
        run ``forall_const fun p => .forallE `h p (mkConst ``False) .default
        run ``byZero fun p => .forallE `h (same nat zero) p .default
        run ``bySum fun p => .forallE `h (same nat sum) p .default
        run ``byFun fun p => .forallE `h (same (.forallE `x nat nat .default) f) p .default
