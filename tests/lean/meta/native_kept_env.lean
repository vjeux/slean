import Lean

/-!
spec 027 FR20, FR27, FR41: what the native engines keep from question to question (decoded
constants, reductions, types, instances, simp's lemma trees, name and hint lookups) answers only in
the environment it was found in. Each `branches` command asks the same commands after each of its
branches, which declare the same names differently or change an attribute, the environment going
back between them, and after the first branch once more. The output is reference Lean's.
-/

open Lean Elab Command Meta

syntax (name := inBranches) "branches" (" branch " command+)+ " ask " command+ " done" : command

/-- Elaborates the commands after `ask` after each `branch`'s, the environment as it was before the
command each time, and once more after the first branch's. -/
@[command_elab inBranches]
def elabBranches : CommandElab := fun stx => do
  let bs := stx[1].getArgs
  for b in bs.push bs[0]! do
    let env ← getEnv
    for c in b[1].getArgs ++ stx[3].getArgs do elabCommand c
    setEnv env

-- a constant's type and value
branches branch def c : Nat := 1 branch def c : Bool := true branch def c : Nat := 2
ask #check c #reduce c #check (rfl : c = c) example : c = 1 := rfl example : c = 2 := by decide
  #check (c, c).1 done

-- its value behind another constant declared before
def F (n : Nat) : Type := if n = 0 then Nat else Bool
branches branch def k : Nat := 0 branch def k : Nat := 1
ask example : F k := (0 : Nat) example : F k := true example : F k = Nat := rfl
  example : k = 0 := by simp [k] #reduce (types := true) F k done

-- reducibility
def Alias := Nat
branches branch attribute [reducible] Alias branch attribute [irreducible] Alias branch example : True := trivial
ask #synth Add Alias example : Alias = Nat := by with_reducible rfl example : Alias = Nat := rfl
  example (a : Alias) : a + 0 = a := by simp done

-- instances
class P (α : Type) where p : Nat
branches branch instance : P Nat := ⟨1⟩ branch instance : P Nat := ⟨2⟩ branch example : True := trivial
ask #synth P Nat #reduce P.p Nat example : P.p Nat = 1 := rfl example : P.p Nat = 1 := by simp [P.p] done

-- simp lemmas and simprocs
opaque g : Nat → Nat
axiom g1 : g 0 = 1
axiom g2 : g 0 = 2
branches branch attribute [simp] g1 branch attribute [simp] g2 branch example : True := trivial
ask example : g 0 = 1 := by simp example : g 0 = 2 := by simp example (h : g 0 = 5) : False := by simp at h done
branches branch theorem gl : g 0 = 1 := g1 branch theorem gl : g 0 = 2 := g2 branch theorem gl : 2 = g 0 := g2.symm
ask example : g 0 = 1 := by simp only [gl] example : g 0 = 2 := by simp only [gl]
  example : g (g 0) = g 2 := by rw [gl] example : g (g 0) = g 2 := by simp [← gl] done

-- unification hints
def D (_ : Nat) : Type := Nat
structure Bundle where
  carrier : Type
def natB : Bundle := ⟨Nat⟩
branches
  branch unif_hint (s : Bundle) where s ≟ natB ⊢ Bundle.carrier s ≟ Nat
  branch example : True := trivial
ask example : Bundle.carrier _ = Nat := rfl #check (rfl : Bundle.carrier _ = Nat) done

-- structures: fields, projections, eta
branches
  branch structure S where
    a : Nat
  branch structure S where
    a : Nat
    b : Bool
  branch structure S where
    b : Bool
    a : Nat
ask #check @S.a #check @S.mk example (s : S) : s = ⟨s.a⟩ := rfl example (s : S) : s = ⟨s.a, s.b⟩ := rfl
  example (s : S) : s = ⟨s.b, s.a⟩ := rfl #check fun s : S => s.1 #reduce fun s : S => s.a done

-- inductive types, their matchers and recursors
branches
  branch inductive E | x | y
    def e : E → Nat | .x => 1 | .y => 2
  branch inductive E | y | x
    def e : E → Nat | .x => 1 | .y => 2
  branch inductive E | x (n : Nat) | y
    def e : E → Nat | .x n => n | .y => 2
ask #check @E.x #reduce e E.y #print axioms e #check @e.match_1 #check @E.rec example : e .y = 2 := rfl
  example : e .y = 2 := by simp [e] example : e .y = 2 := by decide example : e .y = 2 := by unfold e; rfl done

-- structural and well-founded recursion, smart unfolding
branches
  branch def r : Nat → Nat | 0 => 0 | n + 1 => r n + 1
  branch def r : Nat → Nat | 0 => 5 | n + 1 => r n + 2
  branch def r (n : Nat) : Nat := if n = 0 then 7 else r (n - 1)
  termination_by n
ask example : r 3 = 3 := rfl example : r 3 = 11 := rfl example : r 3 = 7 := by simp [r] example : r 3 = 3 := by decide
  example (n : Nat) : r (n + 1) = r n + 1 := rfl example (n : Nat) : r (n + 1) = r n + 2 := by rw [r] done

-- a function's arguments: congruence, implicitness, instance-implicitness
branches
  branch opaque h (a : Nat) (b : a = a) : Nat
  branch opaque h {a : Nat} (b : a = a) : Nat
  branch opaque h (a : Nat) [Inhabited Nat] : Nat
ask #check h 0 rfl #check h (a := 0) rfl #check h 0 example (a b : Nat) (e : a = b) : h a rfl = h b rfl := by simp [e]
  example (a b : Nat) (e : a = b) : h a = h b := by simp [e] example (a b : Nat) (e : a = b) : h a = h b := by rw [e]
  example (a b : Nat) (e : a = b) : h a = h b := by congr done

-- names: resolution, dot notation and printing
namespace N
branches
  branch def q : Nat := 1
  branch def _root_.q : Nat := 2
  branch def q : Nat := 1
    def _root_.q : Nat := 2
ask #check q #check N.q #reduce q #check _root_.q #print q done
end N
branches
  branch def Nat.tw (n : Nat) := n + n
  branch def Nat.tw (n : Nat) (m : Nat := 1) := n * m
  branch example : True := trivial
ask #check (3 : Nat).tw #reduce (3 : Nat).tw #check fun n : Nat => n.tw example : (3 : Nat).tw = 3 := rfl done

-- grind and other tactics' tables
branches
  branch attribute [grind =] g1
  branch attribute [grind =] g2
  branch example : True := trivial
ask example : g 0 = 1 := by grind example : g 0 = 2 := by grind done
branches
  branch @[ext] theorem ex (f h : Nat → Nat) (e : ∀ x, f x = h x) : f = h := funext e
  branch example : True := trivial
ask example (f : Nat → Nat) : f = fun x => f x := by ext x; rfl done

-- `Decidable` instances and the kernel
branches
  branch instance dec : Decidable (g 0 = 1) := .isTrue g1
  branch instance dec : Decidable (g 0 = 1) := .isFalse (by simp [g2])
  branch example : True := trivial
ask example : g 0 = 1 := by decide example : ¬ g 0 = 1 := by decide #synth Decidable (g 0 = 1) example : g 0 = 1 := by simp done

-- default instances and coercions
structure W where
  n : Nat
branches
  branch instance : Coe Nat W := ⟨W.mk⟩
  branch instance : Coe Nat W := ⟨fun n => ⟨n + 1⟩⟩
  branch example : True := trivial
ask example : W := (3 : Nat) example : ((3 : Nat) : W) = ⟨3⟩ := rfl example : ((3 : Nat) : W) = ⟨4⟩ := rfl
  #check fun n : Nat => (n : W) done
