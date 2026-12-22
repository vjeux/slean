import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 023 FR1): `kabstract`, `Expr.replace`-like walks and
`rewrite`. The pattern occurs under binders, in types, in proofs, in instances, inside metadata,
as an instance of a metavariable pattern whose first match fixes it, up to reducible unfolding, and
not at all; each `Occurrences` selects among them. `rw` and `rewrite` then meet motives that are not
type correct, hypotheses, both directions, repeated and conditional equations and side goals.
-/
open Lean Meta Elab Command Term

elab "#abstract " p:term " in " t:term : command => runTermElabM fun _ => do
  let e ← elabTerm t none
  let p ← withSynthesize (postpone := .no) <| elabTerm p none
  synthesizeSyntheticMVarsNoPostponing
  let (e, p) := (← instantiateMVars e, ← instantiateMVars p)
  let mut lines := #[m!"{p} in {e}"]
  for (name, occs) in [("all", Occurrences.all), ("1", .pos [1]), ("2", .pos [2]), ("1 3", .pos [1, 3]), ("not 1", .neg [1]), ("not 2", .neg [2]), ("9", .pos [9])] do
    for (mode, m) in [("instances", TransparencyMode.instances), ("default", .default)] do
      let r ← withNewMCtxDepth <| withTransparency m do
        let abs ← kabstract e p occs
        if !abs.hasLooseBVars then pure m!"unchanged" else
          pure m!"{Expr.lam `x (← inferType p) abs .default}"
      if mode == "instances" || occs matches .all then lines := lines.push m!"  {name} at {mode}: {r}"
  logInfo (.joinSep lines.toList "\n")

section
variable (n m k : Nat) (f : Nat → Nat) (g : Nat → Nat → Nat) (xs : List Nat) (h : n = m) (P : Nat → Prop)
@[reducible] def same (n : Nat) := n
def alias (n : Nat) := n
#abstract n in g n (g n n) + n
#abstract n + 1 in (n + 1) * (n + 1) + Nat.succ n
#abstract f n in f (f n) + f (same n) + f (alias n)
#abstract n in ∀ x : Fin (n + 1), x.val < n + 1 ∧ x.val ≠ n
#abstract n in fun y => y + n
#abstract n in (fun n => n + 1) n
#abstract (2 : Nat) in [2, 1 + 1, 2 + 0, 3].length + 2
#abstract f in f (f 1) + (fun x => f x) 2
#abstract Nat.add in n + m
#abstract (n + m) in m + n + (n + m)
#abstract xs in (xs ++ xs).length = xs.length + xs.length
#abstract Nat in (n, (rfl : (n : Nat) = n))
end

/-! `rw`, with the goal it leaves shown by the error it raises or by `trace_state`. -/

section
variable (a b c : Nat) (f : Nat → Nat) (P : (n : Nat) → Fin (n + 1) → Prop)
example (h : a = b) (hb : b + b + b = 0) : a + a + a = 0 := by rw [h]; trace_state; exact hb
example (h : a = b) : a + a + a = b + a + a := by rw (occs := .pos [1]) [h]
example (h : a = b) : a + a + a = a + b + b := by rw (occs := .neg [1]) [h]; trace_state; rfl
example (h : a = b) (hb : f a = a) : f b = b := by rw [← h]; exact hb
example (h : ∀ x, f x = x) : f (f a) + f b = a + b := by rw [h]; trace_state; rw [h, h]
example (h : ∀ x y, x + y = y + x) : a + b + c = c + (b + a) := by rw [h, h a]
example (h : a = b) (H : a + 0 = c) : b + 0 = c := by rw [h] at H; exact H
example (h : a = b) (H : a = c) (H' : a = 5) : b = c ∧ b = 5 := by rw [h] at H H'; exact ⟨H, H'⟩
example (h : a = b) (H : a = c) : b = c := by rw [h] at *; exact H
example (h : 0 < b → a = b) (hb : 0 < b) : a = b := by rw [h]; exact hb
example (h : a = b) (x : Fin (a + 1)) : P a x → True := by intro _; first | rw [h] | trivial
example (h : a = b) (x : Fin (a + 1)) (H : P a x) : False := by rw [h] at H
example (h : a = b) : c = c + 0 := by rw [h]
example (h : a = b) : (fun x => x + a) = (fun x => x + b) := by rw [h]
example (h : ∀ x, f x = x) : (fun x => f x) = id := by rw [h]
example (h : ∀ x, f x = x) : (fun x => f x) = id := by simp only [h]; rfl
example (h : a ↔ b) : True := trivial
example (p q : Prop) (h : p ↔ q) (hq : q ∧ q) : p ∧ p := by rw [h]; exact hq
example (p q : Prop) (h : p = q) (hq : q) : p := by rw [h]; exact hq
example (h : a = b) : b = a := by rw [h]
example (h : a = b) : a = b := by rewrite [h]; trace_state; rfl
example : ∃ n : Nat, n + 0 = n := by refine ⟨?w, ?_⟩; rw [Nat.add_zero]; exact 0
example (h : a = a) : a = a := by rw [h]
example (xs ys : List Nat) (h : xs = ys) (H : ys ≠ []) : xs.getLast (h ▸ H) = ys.getLast H := by rw [h]
example (xs ys : List Nat) (h : xs = ys) (H : ys ≠ []) : xs.getLast (h ▸ H) = ys.getLast H := by subst h; rfl
example (h : a = b) : a * 2 = b * 2 := by
  conv => lhs; rw [h]
example (h : ∀ n, n = n + 0) : a = a := by rw [h]
end
