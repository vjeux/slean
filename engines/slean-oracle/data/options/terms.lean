import Lean
/-!
`cargo xtask oracle options` (spec 040 FR127) asks this file with every value of every option. It says much about terms, types, goals and
errors, so that what an option changes there is seen.
-/
universe u v
section terms
structure Two (α : Type u) where
  fst : α
  snd : α := fst
  deriving Repr
structure Three (α : Type u) extends Two α where
  third : Nat := 3
  h : third = third := rfl
variable (x y : Nat) (f : Nat → Nat → Nat)
#check ({ fst := x, third := y } : Three Nat)
#check fun (n : Nat) (h : 0 < n) => (⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ : Fin n)
#check (Nat.rec (motive := fun n => Fin (n + 1)) 0 (fun _ ih => ih.succ) x)
#check (Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) x)
#check @Eq.rec
#check let z := x + y; have w := z + 1; f z w
#check ∀ x, ∃ y, x < y ∧ ∀ x : Nat, x ≤ y
#check (fun {α : Type} [Inhabited α] (a : α) => (default, a))
#check (inferInstanceAs (Add Nat))
#check List.map (· + 1) [1, 2, 3]
#check (OfNat.ofNat 5 : Nat)
#check nat_lit 5
#check (1.5 : Float)
#check ((x : Int) + 1)
#check show 1 = 1 from (rfl : 1 = 1)
#check ⟨x, y⟩ = (y, x)
#check (Type (max u v), Sort u, Prop)
#check fun (p : Nat × Nat) => match p with | (a, b) => a + b
#check fun (o : Option Nat) (h : o = some 1) => match o, h with | some n, _ => n
#check do let x ← some 1; let y ← some 2; return x + y
#check s!"a{x}b"
#check if x < y then x else y
#check ("a" ++ "b").length ≤ 2
#check List.foldl (fun a b => a * b + 1) 1 (List.map (fun a => a + a) (List.filter (fun a => a > 1) (List.range (x + y + x + y + x + y + x + y))))
#print Two
#print Three
#print Nat.add_comm
#print axioms Nat.add_comm
#print instances Add
end terms
section goals
example (a b : Nat) (h : a = b) (p : Nat → Prop) (hp : p a) : ∃ c, p c ∧ c = b := by
  let z := a + b
  have hz : z = a + b := rfl
  refine ⟨?w, ?_, ?_⟩
  trace_state
  all_goals sorry
example (a b : Nat) : a = b := by
  induction a with
  | zero => trace_state; sorry
  | succ n ih => cases b with
    | zero => trace_state; sorry
    | succ m => trace_state; sorry
example (p q : Prop) (h : p ∧ q) : q := by
  obtain ⟨_, _⟩ := h
  trace_state
  assumption
example (f : Nat → Nat) (h : ∀ x, f x = x) : f (f 2) = 2 := by
  conv => lhs; arg 1; rw [h]
  trace_state
  simp? [h]
example (a : Nat) (h : a ∈ [1, 2, 3]) : a < 4 := by simp at h; omega
example (x : Nat) : x = ?a := by trace_state; rfl
example : ∃ x : Nat, x * x = 4 := by refine ⟨?_, ?_⟩; exact 2; trace_state; rfl
end goals
section errors
#check (1 : String)
#check Nat.foo
#eval (fun (x : Nat) => x)
#check @id Nat "a"
example (a b : Nat) : a + b = b + a := by rw [Nat.mul_comm]
example (a : Nat) : a < a + 1 := by simp only
example (n : Nat) (h : n = n + 1) : False := by decide
#synth Inhabited (Fin 0)
def g (n : Nat) : Nat := g (n + 1)
theorem broken : 2 + 2 = 5 := by rfl
example : (2 : Nat) ^ 300 % 7 = 1 := by decide
example (x : α) : x = x := rfl
example (x : foo) : x = x := rfl
end errors
