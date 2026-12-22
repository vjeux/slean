/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1, FR41): checks that are rolled back. A tactic
alternative that fails takes back the auxiliary lemmas it added and what the kernel learned while
checking them (a wrong value of a heavy closed term, accepted nowhere); the alternative that follows
must be checked afresh, and a declaration of the same name in another scope must be its own. Every
true statement here is accepted and every false one refused, whatever ran before it, in whatever
order the checks finish.
-/

def heavy (k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) k (fun _ r => Nat.succ r) 4000

/-! Wrong alternatives first, each checking the same closed term at another value. -/

theorem alt_1 : heavy 0 = 4000 := by
  first
  | exact absurd (show heavy 0 = 4001 by decide +kernel) (by decide +kernel)
  | exact absurd (show heavy 0 = 3999 by decide +kernel) (by decide +kernel)
  | decide +kernel

theorem alt_2 : heavy 1 = 4001 := by
  first
  | (have h : heavy 1 = 4002 := (by decide +kernel); exact absurd h (by decide +kernel))
  | (have h : heavy 0 = 4000 := (by decide +kernel); clear h; decide +kernel)

theorem alt_3 : heavy 2 ≠ 4001 := by
  try (have h : heavy 2 = 4001 := by decide +kernel)
  intro h
  have : heavy 2 = 4002 := by decide +kernel
  exact absurd (h.symm.trans this) (by decide)

/-! A false statement refused, then a true one under a name the first used. -/

namespace First
/-- error: (kernel) application type mismatch -/
#guard_msgs (substring := true) in
example : heavy 3 = 4004 := by decide +kernel
theorem same : heavy 3 = 4003 := by decide +kernel
end First

namespace Second
def heavy (k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) k (fun _ r => Nat.succ r) 3000
theorem same : heavy 3 = 3003 := by decide +kernel
theorem same' : _root_.heavy 3 = 4003 := by decide +kernel
end Second

/-! Local definitions and instances of one name with different values. -/

section
local instance inst₁ : OfNat Nat 4242 := ⟨1⟩
theorem lit_1 : (4242 : Nat) = 1 := by decide +kernel
end
section
local instance inst₂ : OfNat Nat 4242 := ⟨2⟩
theorem lit_2 : (4242 : Nat) = 2 := by decide +kernel
end
theorem lit_3 : (4242 : Nat) = 4242 := by decide +kernel

/-! A mutual block that fails, then one with the same names that does not. -/

namespace Try
/-- error: Type mismatch -/
#guard_msgs (substring := true) in
mutual
  def f : Nat → Nat | 0 => "zero" | n + 1 => g n
  def g : Nat → Nat | 0 => 1 | n + 1 => f n
end
end Try
namespace Again
mutual
  def f : Nat → Nat | 0 => 0 | n + 1 => g n
  def g : Nat → Nat | 0 => 1 | n + 1 => f n
end
theorem f_even : f 10 = 0 ∧ f 11 = 1 := by decide +kernel
end Again

/-! `simp` and `omega` proofs that build auxiliary lemmas under a failing alternative. -/

theorem mixed (n : Nat) (h : n = heavy 0) : n + 1 = 4001 := by
  first
  | (have : heavy 0 = 1 := (by decide +kernel); omega)
  | (have : heavy 0 = 4000 := (by decide +kernel); omega)
theorem mixed' (n : Nat) (h : n = heavy 0) : n = 4000 ∧ n ≠ 4001 := by
  constructor
  · first | (simp [h]; done) | exact h.trans (by decide +kernel)
  · intro h'
    exact absurd (h ▸ h' : heavy 0 = 4001) (by decide +kernel)

/-! Many at once: 40 true statements and their false neighbours, checked in parallel. -/

macro "pairs " ns:num,+ : command => do
  let cmds ← ns.getElems.mapM fun s => do
    let k := s.raw.isNatLit?.getD 0
    let n := Lean.Syntax.mkNumLit (toString k)
    let good := Lean.Syntax.mkNumLit (toString (k + 4000))
    let bad := Lean.Syntax.mkNumLit (toString (k + 4001))
    `(theorem $(Lean.mkIdent (.mkSimple s!"pair_{k}")) :
        heavy $n = $good ∧ ¬ heavy $n = $bad := ⟨by decide +kernel, by decide +kernel⟩)
  return ⟨Lean.mkNullNode cmds⟩

pairs 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
  33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49

#print axioms alt_1
#print axioms alt_3
#print axioms lit_1
#print axioms mixed
#print axioms pair_49
