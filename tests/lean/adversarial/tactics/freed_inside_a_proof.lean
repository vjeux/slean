-- check-output
import Lean
/-!
Adversarial tactic test (spec 006 FR16, spec 003 FR17): a module's file is read and freed while a proof is
under way, on the thread that makes it: by a `simproc` inside `simp`, by an elaborator before, around
and after the terms it elaborates, between two tactics, around one, in a structural and a well-founded
definition. What is freed is nobody's: every proof goes as it does without.
-/
open Lean Meta Elab

namespace FreedInsideAProof

def nothing : ModuleData :=
  { isModule := false, imports := #[], constNames := #[`freedOnce]
    constants := #[], extraConstNames := #[], entries := #[] }

unsafe def freeOnceImpl : IO Unit := IO.FS.withTempDir fun dir => do
  let file := dir / "FreedOnce.olean"
  saveModuleData file `FreedOnce nothing
  let (_, region) ← readModuleData file
  region.free
@[implemented_by freeOnceImpl] opaque freeOnce : IO Unit

elab "free! " t:term : term <= type => do
  freeOnce
  let e ← Term.elabTermEnsuringType t type
  freeOnce
  Term.synthesizeSyntheticMVars
  freeOnce
  return e
elab "free" : tactic => do freeOnce
elab "around " s:tacticSeq : tactic => do freeOnce; Tactic.evalTacticSeq s; freeOnce
simproc freed (_) := fun _ => do freeOnce; return .continue

class Depth (α : Type) where depth : Nat
instance : Depth Nat := ⟨3⟩
instance [Depth α] : Depth (List α) := ⟨Depth.depth α + 1⟩

theorem order (x y z : Nat) (h : x < y) (h2 : y < z) : (free! x + 1) < (free! (z + 0)) := by
  free; simp; around omega
theorem rewritten (f : Nat → Nat) (h : ∀ x, f x = x) (y : Nat) : f (f (free! y)) = y := by
  free; rw [h]; free; around (rw [h])
def len : List α → Nat
  | [] => free! 0
  | _ :: xs => free! (len xs + 1)
theorem len_eq (l : List α) : len l = l.length := by
  around induction l with
  | nil => free; rfl
  | cons x xs ih => free; simp [len, ih]
theorem len_append (l m : List α) : len (l ++ m) = len m + len l := by
  simp [len_eq, List.length_append, freed]; around omega
def ack : Nat → Nat → Nat
  | 0, n => free! (n + 1)
  | m + 1, 0 => ack m (free! 1)
  | m + 1, n + 1 => ack m (free! (ack (m + 1) n))
termination_by m n => (m, n)
theorem ack_zero (n : Nat) : ack 0 n = n + 1 := by around simp [ack]
example (a b c : Nat) (f : Nat → Nat) (h : a = b) (h' : b = c) : f a = f c := by free; grind
example (a b : Nat) (h : a = b) (p : Nat → Prop) (hp : p (a + 0)) : p b := by
  free; simp at hp; free; exact h ▸ hp
example : Depth.depth (free! (List (List Nat))) = 5 := by free; decide
example (xs : List Nat) (h : xs ≠ []) : 0 < len xs := by
  free; cases xs <;> free <;> simp_all [len]
structure Pair where
  x : Nat
  y : Nat := free! x
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited
example (p : Pair) : p = ⟨p.x, p.y⟩ := by free; rfl
mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => free! (isOdd n)
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => free! (isEven n)
end
example : isEven 4 = true := by free; simp [isEven, isOdd]

/-- `simp` with methods made before a file is freed, used before and after. -/
def twice : MetaM Unit := do
  let e := mkNatAdd (mkNatLit 2) (mkNatLit 3)
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
  let methods := Simp.mkMethods #[← Simp.getSimprocs] Simp.dischargeDefault? true
  for _ in [0:2] do
    let (r, _) ← Simp.main e ctx (methods := methods)
    logInfo m!"{e} is {r.expr}"
    freeOnce
run_meta twice

#print axioms ack_zero
#print axioms len_append

end FreedInsideAProof
