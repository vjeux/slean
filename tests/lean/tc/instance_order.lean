import Lean
/-! spec 023 FR97, FR34: the instances a search tries, in Lean's order: by priority, then the last declared
first; the ones of a general key, of the goal's own head, and local ones; asked twice in a row, and
again after an instance was added or erased. -/
open Lean Meta

class K (α : Type) where tag : Nat
instance k1 {α : Type} : K α := ⟨1⟩
instance k2 {α : Type} : K (List α) := ⟨2⟩
instance k3 : K (List Nat) := ⟨3⟩
instance k4 {α : Type} : K (List α) := ⟨4⟩
instance (priority := low) k5 : K (List Nat) := ⟨5⟩
instance (priority := high) k6 {α : Type} [K α] [K (Option α)] : K (List α) := ⟨6⟩
instance (priority := high) k7 {α : Type} [Inhabited (Fin 0)] : K (List α) := ⟨7⟩
instance (priority := 500) k8 {α : Type} : K (Option α) := ⟨8⟩
instance (priority := 500) k9 : K (Option Nat) := ⟨9⟩
@[reducible] def Many (α : Type) := List α
abbrev NatList := List Nat

/-- The instances the search for `K α` tries, and the one it finds, by the value it reduces to. -/
def tried (α : MetaM Expr) : MetaM Unit := do
  let α ← α
  let ty := mkApp (mkConst ``K) α
  for _ in [0:2] do
    let r ← withOptions (·.set `trace.Meta.synthInstance true) (synthInstance? ty)
    let n ← r.mapM fun i => whnf (mkApp2 (mkConst ``K.tag) α i)
    logInfo m!"{r}, {n}"
def nat : MetaM Expr := return mkConst ``Nat
def list (a : MetaM Expr) : MetaM Expr := return mkApp (mkConst ``List [0]) (← a)
def opt (a : MetaM Expr) : MetaM Expr := return mkApp (mkConst ``Option [0]) (← a)

run_meta tried (list nat)
run_meta tried (list (list nat))
run_meta tried (opt nat)
run_meta tried (opt (opt nat))
run_meta tried (return mkConst ``NatList)
run_meta tried (return mkApp (mkConst ``Many) (mkConst ``Nat))
run_meta tried nat

instance k10 {α : Type} : K (List α) := ⟨10⟩
run_meta tried (list nat)
attribute [-instance] k10 k6 in
run_meta tried (list nat)
run_meta tried (list nat)
attribute [instance 5000] k2
run_meta tried (list nat)

/-! Without a trace. -/
def tag (α : Type) [i : K α] : Nat := i.tag
#eval tag (List Nat)
#eval tag (List (List Nat))
#eval tag (Option Nat)
#eval tag (Option Bool)
#eval tag NatList
#eval tag (Many Bool)
example [i : K (List Nat)] : (inferInstance : K (List Nat)) = i := rfl
example [i : K Nat] [j : K Nat] : (inferInstance : K Nat) = j := rfl
#synth K (List (List Nat))
#synth K (Option Nat)
