import Lean
/-! What a question recorded before it ended with an exception stays (spec 023 FR102), as Lean records it as it
goes: the trace of a unification, a type class search, a rewrite and a `simp` call that ran out of recursion
depth; what `diagnostics` counted until there; and what Meta's caches got, which the next question finds. -/
open Lean Meta

set_option trace.Meta.isDefEq true in
set_option maxRecDepth 30 in
example (f : Nat → Nat) (h : f (List.replicate 20 true).length = 0) : f 20 = 0 := by exact h

def g : Nat → Nat
  | 0 => 0
  | n + 1 => g n
set_option trace.Meta.Tactic.simp true in
set_option maxRecDepth 40 in
example : g 200 = 0 := by simp [g]

set_option trace.Meta.isDefEq true in
set_option maxRecDepth 40 in
example (f : Nat → Nat) (h : ∀ a, f (a + (List.replicate 20 true).length) = a) : f 21 = 1 := by rw [h]

def counts : MetaM String := do
  let d := (← get).diag
  let n (m : PHashMap Name Nat) := (m.toList.map fun (n, k) => s!"{n} {k}").toArray.qsort (· < ·)
  return s!"{n d.unfoldCounter} {n d.instanceCounter}"

/-- What `k` counts under the limit `n`, and how it ends; it finds Meta's caches as `counted` left them. -/
def counted (n : Nat) (what : String) (k : MetaM Unit) : MetaM Unit :=
  withOptions (diagnostics.set · true) <|
  withTheReader Core.Context (fun c => { c with currRecDepth := 0, maxRecDepth := n }) do
    modify fun s => { s with diag := {} }
    let r ← tryCatchRuntimeEx (do k; return "ok") fun e => do
      let s ← e.toMessageData.toString
      return if (s.splitOn "maximum recursion").length > 1 then "limit" else "error"
    IO.println s!"{what} {r}: {← counts}"
def num (n : Nat) := mkNatLit n
def len (n : Nat) : MetaM Expr := do mkAppM ``List.length #[← mkAppM ``List.replicate #[num n, mkConst ``true]]
def pairs : MetaM Expr := do
  mkAppM ``Decidable #[← mkEq (← mkAppM ``Prod.mk #[num 1, num 2]) (← mkAppM ``Prod.mk #[num 1, num 3])]

/-- `k` with Meta's own traces, which the message shows. -/
def traced (k : MetaM Unit) : MetaM Unit :=
  withOptions (fun o => o.setBool `trace.Meta.isDefEq true |>.setBool `trace.Meta.synthInstance true) k
run_meta traced <| counted 4 "traced synthInstance" do discard <| synthInstance (← pairs)
run_meta traced <| counted 13 "traced isDefEq" do discard <| isDefEq (← len 20) (num 20)
run_meta do
  counted 21 "isDefEq" do discard <| isDefEq (← len 100) (num 100)
  counted 10000 "isDefEq after it" do discard <| isDefEq (← len 100) (num 100)
run_meta do
  counted 20 "whnf" do discard <| whnf (← mkAppM ``Nat.succ #[← len 100])
  counted 20 "reduce" do discard <| reduce (← len 100)
  counted 10000 "reduce after it" do discard <| reduce (← len 100)
run_meta do
  counted 4 "synthInstance" do discard <| synthInstance (← pairs)
  counted 100 "synthInstance after it" do discard <| synthInstance (← pairs)
run_meta counted 100 "inferType" do discard <| inferType (mkApp (← len 3) (num 2))
run_meta counted 100 "check" do Meta.check (mkApp (mkConst ``Nat.succ) (mkConst ``true))
