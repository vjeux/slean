import Std.Tactic.BVDecide
/-!
Adversarial tactic and meta test (spec 040 FR92, spec 023 FR1): what the trace, diagnostics and `pp`
options say. slean answers many questions natively, and a trace shows the way there, not only the answer:
the rewrites of `simp` and why others failed, instance resolution's tree, `isDefEq`'s steps, `whnf`,
E-matching and splits of `grind`, `omega`'s facts, elaboration steps, unfolding counts, and
the same terms printed under every option that changes how. Metavariables print without their numbers,
which are no part of an answer.
-/

set_option pp.mvars false
set_option pp.mvars.levels false

section
variable (a b c n : Nat) (p q r : Prop) (f g : Nat → Nat) (xs : List Nat)

/-! `simp`. -/

section
set_option trace.Meta.Tactic.simp true
example (h : ∀ x, 0 < x → f x = x) (h' : 0 < a) : f a + 0 = a := by simp [h, h']
example (h : ∀ x, 0 < x → f x = x) : f a = a := by simp [h]
example : (p ∧ True) ∨ False ↔ p := by simp
example : xs.map id ++ [] = xs := by simp
example : (if a = a then b else c) = b := by simp
example : a + 2 = 5 ↔ a = 3 := by simp
end
section
set_option trace.Meta.Tactic.simp.rewrite true
example (h : p → a = b) (hp : p) : f a = f b := by simp [h, hp]
example (h : p → q) : p ∧ q ↔ p := by simp +contextual [h]
end
section
set_option trace.Meta.Tactic.simp.discharge true
example (h : ∀ x, 0 < x → x < 9 → f x = x) : f 5 = 5 := by simp [h]
example (h : ∀ x, 0 < x → x < 9 → f x = x) : f 50 = 50 := by simp [h]
end
section
set_option trace.Meta.Tactic.simp.unify true
example (h : ∀ x, f (x + x) = x) : f (a + b) = 0 := by simp [h]
end
section
set_option trace.Meta.Tactic.simp.ground true
example : 2 + 3 = 5 := by simp +ground
end
section
set_option trace.Meta.Tactic.simp.congr true
example (h : p ↔ q) : (p ∧ r) ↔ (q ∧ r) := by simp only [h]
end
section
set_option trace.split.failure true
example : (if a = b then 1 else 2) > 0 := by split <;> simp
end

/-! Instances, unification, `whnf`. -/

section
set_option trace.Meta.synthInstance true
example : Inhabited (Nat × List Bool) := inferInstance
example : DecidableEq (Nat × Bool) := inferInstance
example (α : Type) [Add α] : HAdd α α α := inferInstance
example (α : Type) : Inhabited α := inferInstance
example : Monad (StateT Nat (ExceptT String IO)) := inferInstance
end
section
set_option trace.Meta.synthInstance.instances true
example : ToString (Nat × Bool) := inferInstance
end
section
set_option trace.Meta.synthInstance.newAnswer true
example : ToString (Nat × Bool) := inferInstance
end
section
set_option trace.Meta.isDefEq true
example : (fun x : Nat => x + 0) = fun x => x := rfl
example : a + 1 = Nat.succ a := rfl
example (v : Fin 3) : v = ⟨v.1, v.2⟩ := rfl
example : id a = a := by exact rfl
example : a + b = b + a := by first | rfl | exact Nat.add_comm a b
end
section
set_option trace.Meta.isDefEq.assign true
example : ∃ x, x = a := ⟨_, rfl⟩
example (h : ∀ x y : Nat, x + y = 5 → p) (h' : a + b = 5) : p := h _ _ h'
end
section
set_option trace.Meta.isDefEq.stuck true
example (h : ∀ x : Nat, f x = 1) : f a = 1 := by apply h
end
section
set_option trace.Meta.check true
example : a = a := by exact (rfl : a = a)
end
section
set_option trace.Meta.appBuilder true
example (h : a = b) : f a = f b := by simp [h]
end
section
set_option trace.Meta.realizeConst true
def newDef (n : Nat) : Nat := n + 1
example : newDef a = a + 1 := by simp [newDef]
end

/-! `grind`, `omega`, `bv_decide`. -/

section
set_option trace.grind.assert true
example (h : a = b) (h' : f a = c) : f b = c := by grind
end
section
set_option trace.grind.ematch.instance true
example (h : ∀ n, f (f n) = n) : f (f (f a)) = f a := by grind
end
section
set_option trace.grind.split true
example (h : p ∨ q) (h1 : p → r) (h2 : q → r) : r := by grind
end
section
set_option trace.grind.eqc true
example (h : a = b) (h' : f a = c) : f b = c := by grind
end
section
set_option trace.grind.lia true
example (h : 2 * a + 1 = 2 * b) : False := by grind
end
section
set_option trace.grind.ring true
example (x y : Int) (h : x = y + 1) : x * x = y * y + 2 * y + 1 := by grind
end
section
set_option trace.omega true
example (h : a < b) (h' : b < a + 2) : b = a + 1 := by omega
end
section
set_option trace.Meta.Tactic.bv true
example (u v : BitVec 4) : u &&& v = v &&& u := by bv_decide
end

/-! Elaboration. -/

section
set_option trace.Elab.definition true
def elabTrace (n : Nat) : Nat := n + 1
end
section
set_option trace.Elab.definition.wf true
def wfTrace (n : Nat) : Nat := if n = 0 then 0 else wfTrace (n / 2)
end
section
set_option trace.Elab.definition.structural true
def structTrace : Nat → Nat | 0 => 0 | n + 1 => structTrace n
end
section
set_option trace.Elab.match true
example : Nat → Bool → Nat | 0, true => 1 | _, _ => 2
end
section
set_option trace.Elab.coe true
example (n : Nat) (i : Int) : Int := n + i
end
section
set_option trace.Elab.app true
example : List Nat := List.map (· + 1) [1]
end
section
set_option trace.Elab.binop true
example (n : Nat) (i : Int) : Int := n + i * 2
end
section
set_option trace.Elab.do true
example : IO Nat := do
  let mut x := 1
  for i in [0:3] do x := x + i
  return x
end
section
set_option trace.Elab.instance.mkInstanceName true
instance : Inhabited (Nat → Nat) := ⟨id⟩
end
section
set_option trace.Elab.Deriving.repr true
structure Dr where (x : Nat) deriving Repr
end
section
set_option trace.Compiler.result true
def compiled (n : Nat) : Nat := n * 2 + 1
end
section
set_option trace.compiler.ir.result true
def compiledIr (xs : Array Nat) : Nat := xs.foldl (· + ·) 0
end

/-! Diagnostics. -/

section
set_option diagnostics true
set_option diagnostics.threshold 0
example : (List.range 5).length = 5 := by decide
example (h : ∀ x, f x = x) : f (f a) = a := by simp [h]
example : 10 + 20 = 30 := rfl
example : Inhabited (Nat × Nat × Nat) := inferInstance
end

/-! `pp`. -/

def shownTerm (α : Type) [Inhabited α] (g : α → Nat) (n : Nat) : Nat × Bool := (g default + n * 2, n == 3 && true)
#print shownTerm
set_option pp.all true in
#print shownTerm
set_option pp.explicit true in
#print shownTerm
set_option pp.notation false in
#print shownTerm
set_option pp.funBinderTypes true in
#print shownTerm
set_option pp.fullNames true in
#print shownTerm
set_option pp.universes true in
#check @List.map
set_option pp.fieldNotation false in
example : xs.length = 0 := by trace_state; sorry
set_option pp.fieldNotation.generalized false in
example : xs.length = 0 := by trace_state; sorry
set_option pp.proofs true in
#check (⟨3, by decide⟩ : Fin 5)
set_option pp.proofs.withType true in
#check (⟨3, by decide⟩ : Fin 5)
set_option pp.numericTypes true in
#check (3 : Int) + 4
set_option pp.natLit true in
#check (3 : Nat) + 4
set_option pp.unicode.fun true in
#check fun x : Nat => x
set_option pp.deepTerms false in
set_option pp.deepTerms.threshold 2 in
#check [[[[[[[[1]]]]]]]]
set_option pp.maxSteps 5 in
#check [1, 2, 3, 4, 5, 6, 7, 8]
set_option pp.oneline true in
#check fun x : Nat => match x with | 0 => 1 | n + 1 => n
set_option pp.structureInstances false in
#check ({ fst := 1, snd := 2 } : Nat × Nat)
set_option pp.match false in
#check fun x : Nat => match x with | 0 => 1 | n + 1 => n
set_option pp.coercions false in
#check fun (n : Nat) (i : Int) => (n : Int) + i
set_option pp.coercions.types true in
#check fun (n : Nat) (i : Int) => (n : Int) + i
set_option pp.letVarTypes true in
#check let x := 5; x + 1
set_option pp.mvars false in
#check (_ : Nat)
set_option pp.mvars.levels false in
#check Sort _
set_option pp.piBinderTypes false in
#check ∀ x : Nat, x = x
set_option pp.foralls false in
#check ∀ x : Nat, x = x
set_option pp.privateNames true in
#check shownTerm
set_option pp.safeShadowing false in
#check fun x : Nat => fun x : Nat => x
set_option pp.beta true in
#check (fun x : Nat => x + 1) 2
set_option pp.instantiateMVars false in
example : a = a := by have := a; trace_state; rfl
set_option pp.showLetValues false in
example : a = a := by let x := a; trace_state; rfl
set_option pp.auxDecls true in
def recShown : Nat → Nat | 0 => 0 | n + 1 => by trace_state; exact recShown n
set_option pp.implementationDetailHyps true in
def recShown2 : Nat → Nat | 0 => 0 | n + 1 => by trace_state; exact recShown2 n
set_option format.width 40 in
#print shownTerm
set_option format.indent 8 in
#print shownTerm
end
