import Lean
/-! `cbv` goes on with what a `match` gives without sharing it first, and compares by address: so whether it closes a goal, and by which
proof, goes by the object that each part of the answer is (spec 027 FR47). Lean takes a part of a definition's value from there, and one of
the goal from the goal, though the two may be equal. Each theorem's proof is said by its size and its hash; those that Lean's `cbv` doesn't
close are `sorry`. The first `match` in each has a discriminant that `cbv` can't rewrite, as the next one is about it: `Meta` reduces it. -/

/-! What a `match` gives is a part of a definition's value as it stands there: `Meta` unfolds `w n` itself, as `cbv` can't rewrite a discriminant that the next one is about. In Lean that's one object for every reduction.-/
namespace field
opaque f : Nat → Nat
inductive W where | mk (a b : Nat)
def w (n : Nat) : W := .mk (f 3) n
def w2 (n : Nat) : W := .mk (f 3) n
def v (n : Nat) : W := w n
def u (n : Nat) : W := v (n + 1)
theorem a (n : Nat) : (match w n, (rfl : w n = w n) with | .mk a _, _ => a) = (match w n, 0, (rfl : w n = w n) with | .mk a _, _, _ => a) := by cbv
theorem b (n m : Nat) : (match w n, (rfl : w n = w n) with | .mk a _, _ => a) = (match w m, (rfl : w m = w m) with | .mk a _, _ => a) := by cbv
theorem c (n : Nat) : (match w n, (rfl : w n = w n) with | .mk a _, _ => a) = (match w2 n, (rfl : w2 n = w2 n) with | .mk a _, _ => a) := by cbv
theorem d (n m : Nat) : (match v n, (rfl : v n = v n) with | .mk a _, _ => a) = (match v m, (rfl : v m = v m) with | .mk a _, _ => a) := by cbv
theorem e (n m : Nat) : (match u n, (rfl : u n = u n) with | .mk a _, _ => a) = (match u m, (rfl : u m = u m) with | .mk a _, _ => a) := by cbv
theorem g (n m : Nat) : (match w n, (rfl : w n = w n) with | .mk a _, _ => a) = (match w m, (rfl : w m = w m) with | .mk a _, _ => a) := by first | decide_cbv | sorry
theorem h (n m : Nat) : (if (match w n, (rfl : w n = w n) with | .mk a _, _ => a) = (match w m, (rfl : w m = w m) with | .mk a _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem i (n m : Nat) : (if (match u n, (rfl : u n = u n) with | .mk a _, _ => a) = (match u m, (rfl : u m = u m) with | .mk a _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem j (n m : Nat) : (if (match w n, (rfl : w n = w n) with | .mk a _, _ => a) = (match w2 m, (rfl : w2 m = w2 m) with | .mk a _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
end field

/-! As field.lean, for definitions at universe levels: Lean instantiates a value at its levels once and keeps it for the last levels (`Core.Cache.instLevelValue`), so a part of it is one object in two reductions in a row, too.-/
namespace levels
universe u v
inductive B (α : Type u) where | mk (a : List α) (b : Nat)
def w {α : Type u} (n : Nat) : B α := .mk [] n
def w2 {α : Type u} (n : Nat) : B α := .mk [] n
def v {α : Type u} (n : Nat) : B α := w n
opaque g.{w} : Type w → List Nat
def x {α : Type u} (n : Nat) : B Nat := .mk (g (PUnit.{u+1} × List.{u} PUnit)) n
theorem a (n m : Nat) : (match (w n : B Nat), (rfl : (w n : B Nat) = w n) with | .mk a _, _ => a) = (match (w m : B Nat), (rfl : (w m : B Nat) = w m) with | .mk a _, _ => a) := by cbv
theorem b (n m : Nat) : (if (match (w n : B Nat), (rfl : (w n : B Nat) = w n) with | .mk a _, _ => a) = (match (w m : B Nat), (rfl : (w m : B Nat) = w m) with | .mk a _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c (n m : Nat) : (if (match (x (α := Nat) n), (rfl : x (α := Nat) n = x n) with | .mk a _, _ => a) = (match (x (α := Nat) m), (rfl : x (α := Nat) m = x m) with | .mk a _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem d (n m : Nat) : (if (match (x (α := Type) n), (rfl : x (α := Type) n = x n) with | .mk a _, _ => a) = (match (x (α := Type) m), (rfl : x (α := Type) m = x m) with | .mk a _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem e (n m : Nat) : (if (match (v n : B Nat), (rfl : (v n : B Nat) = v n) with | .mk a _, _ => a) = (match (v m : B Nat), (rfl : (v m : B Nat) = v m) with | .mk a _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem h (n m : Nat) : (if (match (w n : B Nat), (rfl : (w n : B Nat) = w n) with | .mk a _, _ => a) = (match (w2 m : B Nat), (rfl : (w2 m : B Nat) = w2 m) with | .mk a _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
end levels

/-! A closed discriminant: `Meta` keeps its `whnf`, and what a definition's value became with arguments in it is that one object for all who ask later.-/
namespace kept
opaque f : Nat → Nat
def bar (n : Nat) : Option Nat := some (f n)
def foo : Option Nat := bar 3
def baz (n : Nat) : Option Nat := bar (n + 1)
def qux : Option Nat := baz 2
inductive W where | mk (a b : Nat)
def w (k n : Nat) : W := .mk (f k) n
theorem a : (match foo, (rfl : foo = foo) with | some y, _ => y | none, _ => 0) = (match foo, (rfl : foo = foo) with | some y, _ => y | none, _ => 1) := by cbv
theorem b : (if (match foo, (rfl : foo = foo) with | some y, _ => y | none, _ => 0) = (match foo, (rfl : foo = foo) with | some y, _ => y | none, _ => 1) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c : (match qux, (rfl : qux = qux) with | some y, _ => y | none, _ => 0) = (match qux, (rfl : qux = qux) with | some y, _ => y | none, _ => 1) := by first | decide_cbv | sorry
theorem d : (if (match qux, (rfl : qux = qux) with | some y, _ => y | none, _ => 0) = (match qux, (rfl : qux = qux) with | some y, _ => y | none, _ => 1) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem e : (if (match bar 7, (rfl : bar 7 = bar 7) with | some y, _ => y | none, _ => 0) = (match bar 7, (rfl : bar 7 = bar 7) with | some y, _ => y | none, _ => 1) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem g : (if (match foo, (rfl : foo = foo) with | some y, _ => y | none, _ => 0) = (match bar 3, (rfl : bar 3 = bar 3) with | some y, _ => y | none, _ => 1) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem h (n : Nat) : (if (match w 3 n, (rfl : w 3 n = w 3 n) with | .mk a _, _ => a) = (match w 3 n, (rfl : w 3 n = w 3 n) with | .mk a _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem i (n m : Nat) : (if (match w 3 n, (rfl : w 3 n = w 3 n) with | .mk a _, _ => a) = (match w 3 m, (rfl : w 3 m = w 3 m) with | .mk a _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem j (n m : Nat) : (if (match foo, n, (rfl : foo = foo) with | some y, _, _ => y | none, _, _ => 0) = (match foo, m, (rfl : foo = foo) with | some y, _, _ => y | none, _, _ => 1) then 1 else 2) = 1 := by first | (cbv; done) | sorry
end kept

/-! A term that stands in the goal and in a definition's value, too: two objects in Lean, and `cbv` goes by them.-/
namespace both
opaque f : Nat → Nat
inductive W where | mk (a b : Nat)
def w (n : Nat) : W := .mk (f 3) n
def w2 (n : Nat) : W := .mk (f 3) n
def v (n : Nat) : W := w n
theorem a (n : Nat) : (match w n, (rfl : w n = w n) with | .mk a _, _ => a) = f 3 := by cbv
theorem b (n : Nat) : (match w n, (rfl : w n = w n) with | .mk a _, _ => (a = f 3 : Prop)) := by cbv
theorem c (n : Nat) : (if (match w n, (rfl : w n = w n) with | .mk a _, _ => (a, f 3)).1 = f 3 then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem d (n : Nat) : (match w n, (rfl : w n = w n) with | .mk a _, _ => (a, f 3)) = (match w n, (rfl : w n = w n) with | .mk a _, _ => (f 3, a)) := by cbv
theorem e : (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => (a = b : Prop)) := by cbv
theorem g : (if (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a _, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk _ b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem h (n : Nat) : (if (match w n, (rfl : w n = w n) with | .mk a _, _ => (a = f 3 : Prop)) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem i (n : Nat) : (match v n, (rfl : v n = v n) with | .mk a _, _ => (a, f 3)) = (f 3, f 3) := by cbv
theorem j : (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => [a, b]) = [f 3, f 3] := by cbv
theorem k (n : Nat) : (match w n, w2 n, (rfl : w n = w n), (rfl : w2 n = w2 n) with | .mk a _, .mk b _, _, _ => (a = b : Prop)) := by cbv
theorem l (n : Nat) : (if (match w n, w2 n, (rfl : w n = w n), (rfl : w2 n = w2 n) with | .mk a _, .mk b _, _, _ => (a, b)).1 = f 3 then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem m : (if (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => a + b) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b + a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem o (n : Nat) : (if (match w n, (rfl : w n = w n) with | .mk a _, _ => a + f 3) = (match w n, (rfl : w n = w n) with | .mk a _, _ => f 3 + a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
end both

/-! The same closed term in a definition's value and in the goal itself. In Lean an answer has the object of the one that it came from: so two
answers can have one object though one of the goals has the term, too.-/
namespace two_sides
opaque f : Nat → Nat
inductive W where | mk (a b : Nat)
def w (n : Nat) : W := .mk (f 3) n
def v (n : Nat) : W := .mk (f 3) (n + 1)
def l (n : Nat) : List Nat × Nat := ([], n)
theorem a (n : Nat) : (if (match w n, (rfl : w n = w n) with | .mk a _, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b (n : Nat) : (match w n, (rfl : w n = w n) with | .mk a _, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a _, _ => a) := by first | (cbv; done) | sorry
theorem c (n : Nat) : (if (match w n, (rfl : w n = w n) with | .mk a _, _ => a) = (match w n, f 3, (rfl : w n = w n) with | .mk a _, _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem d (n : Nat) : (if (match w n, (rfl : w n = w n) with | .mk a _, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk _ b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem e (n : Nat) : (if (match v n, (rfl : v n = v n) with | .mk a _, _ => a) = (match v (f 3), (rfl : v (f 3) = v (f 3)) with | .mk a _, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem g (n : Nat) : (if (match l n, (rfl : l n = l n) with | (xs, _), _ => xs) = (match l ([] : List Nat).length, (rfl : l ([] : List Nat).length = l 0) with | (xs, _), _ => xs) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem h (n : Nat) : (match w n, (rfl : w n = w n) with | .mk a _, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a _, _ => a) := by first | decide_cbv | sorry
theorem i (n : Nat) : (if (match w n, (rfl : w n = w n) with | .mk a _, _ => some a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a _, _ => some a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
end two_sides


/-! Below `reducible`, Lean's step takes what `Meta` has kept for a closed discriminant: here after other tactics about the same terms, and in a
proof that has met the `match` before (a new one throws away what's kept). -/
namespace after_others
opaque f : Nat → Nat
@[match_pattern] def p (n : Nat) : Option (Nat × Nat) := some (f 3, n)
theorem a : (if (match p 1, (rfl : p 1 = p 1) with | some (a, _), _ => a | none, _ => 0) = (match p (f 3), (rfl : p (f 3) = p (f 3)) with | some (a, _), _ => a | none, _ => 1) then 1 else 2) = 1 := by
  have _r : (match p 9, (rfl : p 9 = p 9) with | some (a, _), _ => a | none, _ => 0) = f 3 := by with_reducible cbv
  first | (with_reducible cbv; done) | sorry
theorem b : (if (match p 1, (rfl : p 1 = p 1) with | some (a, _), _ => a | none, _ => 0) = (match p (f 3), (rfl : p (f 3) = p (f 3)) with | some (a, _), _ => a | none, _ => 1) then 1 else 2) = 1 := by
  have _r : (match p 9, (rfl : p 9 = p 9) with | some (a, _), _ => a | none, _ => 0) = f 3 := by with_reducible cbv
  have _h : p 1 = p 1 := by with_reducible rfl
  first | (with_reducible cbv; done) | sorry
theorem c : (if (match p 1, (rfl : p 1 = p 1) with | some (a, _), _ => a | none, _ => 0) = (match p (f 3), (rfl : p (f 3) = p (f 3)) with | some (a, _), _ => a | none, _ => 1) then 1 else 2) = 1 := by
  have _r : (match p 9, (rfl : p 9 = p 9) with | some (a, _), _ => a | none, _ => 0) = f 3 := by with_reducible cbv
  have _h : (match p 1 with | some (a, _) => a | none => 0) = (match p (f 3) with | some (a, _) => a | none => 0) := by with_reducible rfl
  first | (with_reducible cbv; done) | sorry
theorem d : (if (match p 1, (rfl : p 1 = p 1) with | some (a, _), _ => a | none, _ => 0) = (match p (f 3), (rfl : p (f 3) = p (f 3)) with | some (a, _), _ => a | none, _ => 1) then 1 else 2) = 1 := by
  have _r : (match p 9, (rfl : p 9 = p 9) with | some (a, _), _ => a | none, _ => 0) = f 3 := by with_reducible cbv
  have _h : (match p 1 with | some (a, _) => a | none => 0) = 5 := by first | (simp only; done) | sorry
  first | (with_reducible cbv; done) | sorry
theorem e : (if (match p 1, (rfl : p 1 = p 1) with | some (a, _), _ => a | none, _ => 0) = (match p (f 3), (rfl : p (f 3) = p (f 3)) with | some (a, _), _ => a | none, _ => 1) then 1 else 2) = 1 := by
  have _r : (match p 9, (rfl : p 9 = p 9) with | some (a, _), _ => a | none, _ => 0) = f 3 := by with_reducible cbv
  have _h : p 1 = p (f 3) := by first | with_reducible exact rfl | sorry
  first | (with_reducible cbv; done) | sorry
theorem g : (if (match p 1, (rfl : p 1 = p 1) with | some (a, _), _ => a | none, _ => 0) = (match p (f 3), (rfl : p (f 3) = p (f 3)) with | some (a, _), _ => a | none, _ => 1) then 1 else 2) = 1 := by
  have _r : (match p 9, (rfl : p 9 = p 9) with | some (a, _), _ => a | none, _ => 0) = f 3 := by with_reducible cbv
  have _h : (if (match p (f 3), (rfl : p (f 3) = p (f 3)) with | some (a, _), _ => a | none, _ => 2) = (match p 1, (rfl : p 1 = p 1) with | some (a, _), _ => a | none, _ => 3) then 1 else 2) = 1 := by first | (with_reducible cbv; done) | sorry
  first | (with_reducible cbv; done) | sorry
theorem h : (if (match p 1, (rfl : p 1 = p 1) with | some (a, _), _ => a | none, _ => 0) = (match p (f 3), (rfl : p (f 3) = p (f 3)) with | some (a, _), _ => a | none, _ => 1) then 1 else 2) = 1 := by
  have _r : (match p 9, (rfl : p 9 = p 9) with | some (a, _), _ => a | none, _ => 0) = f 3 := by with_reducible cbv
  have _h : (match p 1 with | some (a, _) => a | none => 0) = (match p (f 3) with | some (a, _) => a | none => 0) := by first | (split <;> rfl; done) | sorry
  first | (with_reducible cbv; done) | sorry
theorem i : (if (match p 1, (rfl : p 1 = p 1) with | some (a, _), _ => a | none, _ => 0) = (match p (f 3), (rfl : p (f 3) = p (f 3)) with | some (a, _), _ => a | none, _ => 1) then 1 else 2) = 1 := by
  have _r : (match p 9, (rfl : p 9 = p 9) with | some (a, _), _ => a | none, _ => 0) = f 3 := by with_reducible cbv
  have _h : ∃ z, (match p 1 with | some (a, _) => a | none => 0) = z := ⟨_, by with_reducible rfl⟩
  first | (with_reducible cbv; done) | sorry
end after_others

open Lean Elab Command in
run_cmd
  for (c, n) in (← getEnv).constants.map₂.toList.map (·.1) |>.filter (·.isStr) |>.map (fun n => (n.toString, n)) |>.toArray.qsort (·.1 < ·.1) do
    if let some (.thmInfo t) := (← getEnv).find? n then
      if n.getNumParts == 2 && !n.isInternal then
        IO.println s!"{c}: {t.value.sizeWithoutSharing} {t.value.hash}{if t.value.hasSorry then " sorry" else ""}"
