import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1): binder telescopes. Deeply nested `let`s,
`have`s (`letE` with `nondep`), `fun`s, `∀`s and applications, built as raw terms and sent to the
kernel: each body's variables must resolve to the binder they name, with every substitution shared
and none captured. Values that later types depend on, unused variables, shadowed variables, and
bodies ill-typed only through a `let` are all checked, by `addDeclCore` and by `Kernel.whnf`.
-/
open Lean Meta

namespace Adv.Tele

def nat : Expr := .const ``Nat []
def lit (n : Nat) : Expr := .lit (.natVal n)
def add (a b : Expr) : Expr := mkApp2 (.const ``Nat.add []) a b
def eqN (a b : Expr) : Expr := mkApp3 (.const ``Eq [1]) nat a b
def rflN (a : Expr) : Expr := mkApp2 (.const ``Eq.refl [1]) nat a
def fin (n : Expr) : Expr := .app (.const ``Fin []) n

def accept (label : String) (type value : Expr) : MetaM Unit := do
  let d := Declaration.defnDecl { name := `Adv.Tele.t, levelParams := [], type, value,
                                  hints := .abbrev, safety := .safe }
  match (← getEnv).addDeclCore 200000000 512 d none with
  | .ok _ => logInfo m!"{label}: accepted"
  | .error e => logInfo m!"{label}: rejected ({e.toMessageData (← getOptions)})"

def whnf (label : String) (e : Expr) : MetaM Unit := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok (.lit (.natVal n)) => logInfo m!"{label}: {n}"
  | .ok e => logInfo m!"{label}: {e}"
  | .error _ => logInfo m!"{label}: error"

/-- `let x₁ := 1; let x₂ := x₁ + x₁; …; let xₙ := xₙ₋₁ + xₙ₋₁; xₙ` (`nondep`: as `have`s): 2^(n-1). -/
def doubling (n : Nat) (nondep : Bool) : Expr :=
  let rec go : Nat → Expr
    | 0 => .bvar 0
    | k + 1 => .letE `x nat (add (.bvar 0) (.bvar 0)) (go k) nondep
  .letE `x nat (lit 1) (go (n - 1)) nondep

/-- `let x₁ := v₁; …; let xₙ := vₙ; x₁ + … + xₙ`, `vᵢ = i`: each variable at its own depth. -/
def summing (n : Nat) : Expr :=
  let body := (List.range n).foldl (fun e i => add e (.bvar i)) (lit 0)
  (List.range n).foldl (fun e i => .letE `x nat (lit (n - i)) e false) body

/-- `(fun x₁ … xₙ => xᵢ) 1 … n`. -/
def betaPick (n i : Nat) : Expr :=
  let f := (List.range n).foldl (fun e _ => .lam `x nat e .default) (.bvar (n - 1 - i))
  mkAppN f ((List.range n).map fun j => lit (j + 1)).toArray

/-- `fun x₁ … xₙ => x₁` at type `∀ x₁ … xₙ, Nat`. -/
def deepPi (n : Nat) : Expr × Expr :=
  ((List.range n).foldl (fun e _ => .forallE `x nat e .default) nat,
   (List.range n).foldl (fun e _ => .lam `x nat e .default) (.bvar (n - 1)))

/-- `let n := 5; let v : Fin n := 3; … ; v` where each later type names `n` through the `let`. -/
def dependent (k : Nat) (nondep : Bool) : Expr :=
  let five (d : Nat) := fin (.bvar d)
  let rec go : Nat → Nat → Expr
    | 0, _ => .bvar 0
    | j + 1, d => .letE `v (five d) (.bvar 0) (go j (d + 1)) false
  .letE `n nat (lit 5) (.letE `v (fin (.bvar 0)) (mkApp3 (.const ``Fin.mk []) (lit 5) (lit 3)
    (.app (.app (.const ``Nat.lt_of_sub_eq_succ []) (lit 5)) (lit 3))) (go k 1) false) nondep

end Adv.Tele

open Adv.Tele

/-- info: depth 200 lets: 803469022129495137770981046170581301261101496891396417650688 -/
#guard_msgs in
#eval whnf "depth 200 lets" (doubling 200 false)

/-- info: depth 200 haves: 803469022129495137770981046170581301261101496891396417650688 -/
#guard_msgs in
#eval whnf "depth 200 haves" (doubling 200 true)

/--
info: doubling through lets: accepted
---
info: doubling through haves: accepted
---
info: summing 100 lets: accepted
---
info: summing 100 lets, off by one: rejected ((kernel) declaration type mismatch, 'Adv.Tele.t' has type
  5050 = 5050
but it is expected to have type
  5050 = 5051)
-/
#guard_msgs (whitespace := lax) in
#eval show MetaM Unit from do
  accept "doubling through lets" (eqN (doubling 100 false) (lit (2^99))) (rflN (lit (2^99)))
  accept "doubling through haves" (eqN (doubling 100 true) (lit (2^99))) (rflN (lit (2^99)))
  accept "summing 100 lets" (eqN (summing 100) (lit 5050)) (rflN (lit 5050))
  let some v := some (rflN (lit 5050)) | return
  accept "summing 100 lets, off by one" (eqN (lit 5050) (lit 5051)) v

/--
info: 1st of 60: 1
---
info: 30th of 60: 30
---
info: 60th of 60: 60
---
info: 300 binders: accepted
---
info: 300 binders, one too few: rejected (declTypeMismatch)
-/
#guard_msgs in
#eval show MetaM Unit from do
  whnf "1st of 60" (betaPick 60 0)
  whnf "30th of 60" (betaPick 60 29)
  whnf "60th of 60" (betaPick 60 59)
  let (t, v) := deepPi 300
  accept "300 binders" t v
  let (t', _) := deepPi 301
  let d := Declaration.defnDecl { name := `Adv.Tele.t, levelParams := [], type := t', value := v,
                                  hints := .abbrev, safety := .safe }
  match (← getEnv).addDeclCore 200000000 512 d none with
  | .ok _ => logInfo "300 binders, one too few: accepted"
  | .error (.declTypeMismatch ..) => logInfo "300 binders, one too few: rejected (declTypeMismatch)"
  | .error _ => logInfo "300 binders, one too few: rejected (other)"

/-! Types depending on earlier `let`s and `have`s; shadowed names; unused binders. -/

theorem let_type : (let n := 5; let v : Fin n := 3; v.val) = 3 := rfl
theorem have_value : (have n := 5; n * 2) = 10 := rfl
theorem shadow : (let x := 1; let x := x + 1; let x := x + x; x) = 4 := rfl
theorem unused : (let _x := 1; let y := 2; let _z := 3; y) = 2 := rfl
theorem let_func : (let f := fun (n : Nat) => n + 1; f (f 3)) = 5 := rfl
theorem let_proof : (let n := 3; (⟨n, by decide⟩ : { k : Nat // k < 5 })) = ⟨3, by decide⟩ := rfl
theorem let_in_type : (let α := Nat; (id : α → α) 5) = 5 := rfl
theorem let_big : (let x := 2^64; let y := x * x; y - x * x) = 0 := by decide

/--
error: Type mismatch
  k n
has type
  Fin n
but is expected to have type
  Fin 5
-/
#guard_msgs in
example (k : (n : Nat) → Fin n) : Nat := have n := 5; (k n : Fin 5).val

/-- error: Tactic `rfl` failed: The left-hand side -/
#guard_msgs (substring := true) in
example : (have n := 5; n) = 5 := by
  have n := 5
  have h : n = 5 := by rfl
  exact rfl

def letDep (n : Nat) (h : 0 < n) : Fin n :=
  let m := n
  let v : Fin m := ⟨0, h⟩
  v
theorem letDep_eq : (letDep 5 (by decide)).val = 0 := rfl

#print letDep
#print axioms let_type
#print axioms letDep_eq
