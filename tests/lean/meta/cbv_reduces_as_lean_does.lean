import Lean
/-! Every kind of step that `reduceRecMatcher?` takes on the way to a constructor, below `cbv`, which asks it of a `match` whose discriminant
the next one is about (spec 027 FR47): recursors, `K`, eta for structures, quotients, projections, `let`s, literals, numbers' functions,
smart unfolding, auxiliary recursors, class projections, a `match` in a `match`, universe levels. Each proof is said by its size and hash. -/
universe u
opaque f : Nat → Nat
opaque p : Nat → Prop
inductive W where | mk (a b : Nat)
structure S where (a : Nat) (b : Nat × Nat)
def w (n : Nat) : W := .mk (f 3) n

def byMatch (n : Nat) : W := match n with | 0 => w 1 | n + 1 => .mk (f n) (f 3)
def bySmart : Nat → W | 0 => w 0 | n + 1 => match bySmart n with | .mk a _ => .mk a (f 3)
def byCases (o : Option Nat) : W := Option.casesOn o (w 5) fun n => .mk n (f 3)
noncomputable def byRec (n : Nat) : W := Nat.rec (w 0) (fun n _ => .mk (f 3) n) n
def byEq (n : Nat) (h : n = n) : W := Eq.ndrec (motive := fun _ => W) (w n) h
def byEta (s : S) : W := S.casesOn s fun a b => .mk a b.1
def byProj (n : Nat) : W := .mk (f 3, n).1 (S.mk n (f 3, 2)).b.2
def byLet (n : Nat) : W := let x := f 3; have y := x; .mk y (x + n)
def byQuot (n : Nat) : W := Quot.lift (r := fun a b : Nat => a = b) (fun k => .mk (f 3) k) (fun _ _ h => by rw [h]) (Quot.mk _ n)
def byNumbers : W := match 2 ^ 5 % 7 + (12 - 3) / 2 * 4, Nat.ble 3 4, 7 <<< 2, 65 &&& 3 with | 20, true, 28, 1 => .mk (f 3) 20 | _, _, _, _ => .mk 0 0
def byText : W := match "ab", 'c' with | "ab", 'c' => .mk (f 3) 3 | _, _ => .mk 0 0
def byFin (i : Fin 3) : W := match i with | 0 => w 1 | 1 => .mk (f 3) 1 | 2 => .mk 2 (f 3)
def byInt (i : Int) : W := match i with | 5 => w 5 | -3 => .mk 3 (f 3) | _ => .mk 0 0
class Has (α : Type u) where get : α → W
instance : Has Nat := ⟨w⟩
instance [Has α] : Has (List α) := ⟨fun | [] => w 9 | a :: _ => Has.get a⟩
def byClass : W := Has.get [[3], []]
def byLevels {α : Type u} (xs : List.{u} α) : W := match xs with | [] => .mk (f 3) 0 | _ :: ys => .mk ys.length (f 3)
def byWF (n : Nat) : W := if h : n < 2 then w n else match byWF (n / 2) with | .mk a _ => .mk a (f 3)
termination_by n
def byVec : (xs : Vector Nat 2) → W | ⟨⟨[a, _]⟩, _⟩ => .mk a (f 3)
def byDite (n : Nat) [Decidable (p n)] : W := if _h : p n then w n else .mk (f 3) 0
axiom p1 : p 1
instance : Decidable (p 1) := isTrue p1

theorem a0 : (match byMatch 0, (rfl : byMatch 0 = byMatch 0) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a1 : (match byMatch 4, (rfl : byMatch 4 = byMatch 4) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a2 : (match bySmart 0, (rfl : bySmart 0 = bySmart 0) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a3 : (match bySmart 3, (rfl : bySmart 3 = bySmart 3) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a4 : (match byCases none, (rfl : byCases none = byCases none) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a5 : (match byCases (some (f 3)), (rfl : byCases (some (f 3)) = byCases (some (f 3))) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a6 : (match byRec 0, (rfl : byRec 0 = byRec 0) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a7 : (match byRec 2, (rfl : byRec 2 = byRec 2) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a8 : (match byEq 2 rfl, (rfl : byEq 2 rfl = byEq 2 rfl) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a9 : (match byEta ⟨f 3, (4, 5)⟩, (rfl : byEta ⟨f 3, (4, 5)⟩ = byEta ⟨f 3, (4, 5)⟩) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a10 : (match byProj 4, (rfl : byProj 4 = byProj 4) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a11 : (match byLet 4, (rfl : byLet 4 = byLet 4) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a12 : (match byQuot 4, (rfl : byQuot 4 = byQuot 4) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a13 : (match byNumbers, (rfl : byNumbers = byNumbers) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a14 : (match byText, (rfl : byText = byText) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a15 : (match byFin 1, (rfl : byFin 1 = byFin 1) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a16 : (match byFin 2, (rfl : byFin 2 = byFin 2) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a17 : (match byInt 5, (rfl : byInt 5 = byInt 5) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a18 : (match byInt (-3), (rfl : byInt (-3) = byInt (-3)) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a19 : (match byClass, (rfl : byClass = byClass) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a20 : (match byLevels ([] : List Nat), (rfl : byLevels ([] : List Nat) = byLevels ([] : List Nat)) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a21 : (match byLevels [Nat, Bool], (rfl : byLevels [Nat, Bool] = byLevels [Nat, Bool]) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a22 : (match byWF 0, (rfl : byWF 0 = byWF 0) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a23 : (match byVec #v[f 3, 1], (rfl : byVec #v[f 3, 1] = byVec #v[f 3, 1]) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem a24 : (match byDite 1, (rfl : byDite 1 = byDite 1) with | .mk a b, _ => a) = f 3 := by first | (cbv; done) | sorry
theorem b0 : (if (match byLevels [Nat, Bool], (rfl : byLevels [Nat, Bool] = byLevels [Nat, Bool]) with | .mk a b, _ => a + b) = (match byMatch 4, (rfl : byMatch 4 = byMatch 4) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b1 : (if (match byEta ⟨f 3, (4, 5)⟩, (rfl : byEta ⟨f 3, (4, 5)⟩ = byEta ⟨f 3, (4, 5)⟩) with | .mk a b, _ => b) = (match byEq 2 rfl, (rfl : byEq 2 rfl = byEq 2 rfl) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b2 : (if (match byFin 1, (rfl : byFin 1 = byFin 1) with | .mk a b, _ => a) = (match byNumbers, (rfl : byNumbers = byNumbers) with | .mk a b, _ => f 3) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b3 : (if (match byInt (-3), (rfl : byInt (-3) = byInt (-3)) with | .mk a b, _ => a + b) = (match byMatch 4, (rfl : byMatch 4 = byMatch 4) with | .mk a b, _ => f 3) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b4 : (if (match byEta ⟨f 3, (4, 5)⟩, (rfl : byEta ⟨f 3, (4, 5)⟩ = byEta ⟨f 3, (4, 5)⟩) with | .mk a b, _ => b) = (match byInt 5, (rfl : byInt 5 = byInt 5) with | .mk a b, _ => f 3) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b5 : (if (match byEta ⟨f 3, (4, 5)⟩, (rfl : byEta ⟨f 3, (4, 5)⟩ = byEta ⟨f 3, (4, 5)⟩) with | .mk a b, _ => a + b) = (match byDite 1, (rfl : byDite 1 = byDite 1) with | .mk a b, _ => f 3) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b6 : (if (match bySmart 3, (rfl : bySmart 3 = bySmart 3) with | .mk a b, _ => a) = (match byFin 1, (rfl : byFin 1 = byFin 1) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b7 : (if (match byNumbers, (rfl : byNumbers = byNumbers) with | .mk a b, _ => a) = (match byFin 2, (rfl : byFin 2 = byFin 2) with | .mk a b, _ => f 3) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b8 : (if (match bySmart 0, (rfl : bySmart 0 = bySmart 0) with | .mk a b, _ => b) = (match byInt (-3), (rfl : byInt (-3) = byInt (-3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b9 : (if (match byRec 0, (rfl : byRec 0 = byRec 0) with | .mk a b, _ => a + b) = (match byNumbers, (rfl : byNumbers = byNumbers) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b10 : (if (match byCases none, (rfl : byCases none = byCases none) with | .mk a b, _ => b) = (match byEta ⟨f 3, (4, 5)⟩, (rfl : byEta ⟨f 3, (4, 5)⟩ = byEta ⟨f 3, (4, 5)⟩) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b11 : (if (match byLet 4, (rfl : byLet 4 = byLet 4) with | .mk a b, _ => b) = (match byMatch 0, (rfl : byMatch 0 = byMatch 0) with | .mk a b, _ => f 3) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b12 : (if (match bySmart 0, (rfl : bySmart 0 = bySmart 0) with | .mk a b, _ => b) = (match byLevels ([] : List Nat), (rfl : byLevels ([] : List Nat) = byLevels ([] : List Nat)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b13 : (if (match byNumbers, (rfl : byNumbers = byNumbers) with | .mk a b, _ => b) = (match byMatch 0, (rfl : byMatch 0 = byMatch 0) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b14 : (if (match byDite 1, (rfl : byDite 1 = byDite 1) with | .mk a b, _ => a + b) = (match byRec 0, (rfl : byRec 0 = byRec 0) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b15 : (if (match byDite 1, (rfl : byDite 1 = byDite 1) with | .mk a b, _ => b) = (match byLevels [Nat, Bool], (rfl : byLevels [Nat, Bool] = byLevels [Nat, Bool]) with | .mk a b, _ => f 3) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b16 : (if (match byVec #v[f 3, 1], (rfl : byVec #v[f 3, 1] = byVec #v[f 3, 1]) with | .mk a b, _ => a) = (match byNumbers, (rfl : byNumbers = byNumbers) with | .mk a b, _ => f 3) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b17 : (if (match bySmart 3, (rfl : bySmart 3 = bySmart 3) with | .mk a b, _ => a) = (match bySmart 0, (rfl : bySmart 0 = bySmart 0) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b18 : (if (match byText, (rfl : byText = byText) with | .mk a b, _ => a + b) = (match byEta ⟨f 3, (4, 5)⟩, (rfl : byEta ⟨f 3, (4, 5)⟩ = byEta ⟨f 3, (4, 5)⟩) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b19 : (if (match byVec #v[f 3, 1], (rfl : byVec #v[f 3, 1] = byVec #v[f 3, 1]) with | .mk a b, _ => a + b) = (match byNumbers, (rfl : byNumbers = byNumbers) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b20 : (if (match byLevels ([] : List Nat), (rfl : byLevels ([] : List Nat) = byLevels ([] : List Nat)) with | .mk a b, _ => a) = (match byInt (-3), (rfl : byInt (-3) = byInt (-3)) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b21 : (if (match bySmart 0, (rfl : bySmart 0 = bySmart 0) with | .mk a b, _ => a) = (match byLevels [Nat, Bool], (rfl : byLevels [Nat, Bool] = byLevels [Nat, Bool]) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b22 : (if (match byLet 4, (rfl : byLet 4 = byLet 4) with | .mk a b, _ => a + b) = (match bySmart 0, (rfl : bySmart 0 = bySmart 0) with | .mk a b, _ => f 3) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b23 : (if (match byClass, (rfl : byClass = byClass) with | .mk a b, _ => a + b) = (match byProj 4, (rfl : byProj 4 = byProj 4) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b24 : (if (match byRec 0, (rfl : byRec 0 = byRec 0) with | .mk a b, _ => a) = (match byLevels [Nat, Bool], (rfl : byLevels [Nat, Bool] = byLevels [Nat, Bool]) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b25 : (if (match byVec #v[f 3, 1], (rfl : byVec #v[f 3, 1] = byVec #v[f 3, 1]) with | .mk a b, _ => a + b) = (match byQuot 4, (rfl : byQuot 4 = byQuot 4) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b26 : (if (match byLevels [Nat, Bool], (rfl : byLevels [Nat, Bool] = byLevels [Nat, Bool]) with | .mk a b, _ => b) = (match byCases (some (f 3)), (rfl : byCases (some (f 3)) = byCases (some (f 3))) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b27 : (if (match bySmart 0, (rfl : bySmart 0 = bySmart 0) with | .mk a b, _ => b) = (match byVec #v[f 3, 1], (rfl : byVec #v[f 3, 1] = byVec #v[f 3, 1]) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b28 : (if (match byInt (-3), (rfl : byInt (-3) = byInt (-3)) with | .mk a b, _ => a + b) = (match byRec 0, (rfl : byRec 0 = byRec 0) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b29 : (if (match byCases (some (f 3)), (rfl : byCases (some (f 3)) = byCases (some (f 3))) with | .mk a b, _ => b) = (match byProj 4, (rfl : byProj 4 = byProj 4) with | .mk a b, _ => f 3) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b30 : (if (match byCases (some (f 3)), (rfl : byCases (some (f 3)) = byCases (some (f 3))) with | .mk a b, _ => a) = (match byText, (rfl : byText = byText) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b31 : (if (match byDite 1, (rfl : byDite 1 = byDite 1) with | .mk a b, _ => b) = (match bySmart 0, (rfl : bySmart 0 = bySmart 0) with | .mk a b, _ => f 3) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b32 : (if (match byProj 4, (rfl : byProj 4 = byProj 4) with | .mk a b, _ => a) = (match byInt 5, (rfl : byInt 5 = byInt 5) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b33 : (if (match byQuot 4, (rfl : byQuot 4 = byQuot 4) with | .mk a b, _ => b) = (match byCases none, (rfl : byCases none = byCases none) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b34 : (if (match byMatch 0, (rfl : byMatch 0 = byMatch 0) with | .mk a b, _ => b) = (match byFin 2, (rfl : byFin 2 = byFin 2) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b35 : (if (match byProj 4, (rfl : byProj 4 = byProj 4) with | .mk a b, _ => a + b) = (match byQuot 4, (rfl : byQuot 4 = byQuot 4) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b36 : (if (match bySmart 0, (rfl : bySmart 0 = bySmart 0) with | .mk a b, _ => a + b) = (match byCases none, (rfl : byCases none = byCases none) with | .mk a b, _ => f 3) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b37 : (if (match byText, (rfl : byText = byText) with | .mk a b, _ => a) = (match byMatch 4, (rfl : byMatch 4 = byMatch 4) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b38 : (if (match byQuot 4, (rfl : byQuot 4 = byQuot 4) with | .mk a b, _ => a + b) = (match byLevels ([] : List Nat), (rfl : byLevels ([] : List Nat) = byLevels ([] : List Nat)) with | .mk a b, _ => a) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem b39 : (if (match bySmart 0, (rfl : bySmart 0 = bySmart 0) with | .mk a b, _ => b) = (match byLevels ([] : List Nat), (rfl : byLevels ([] : List Nat) = byLevels ([] : List Nat)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c00 (n : Nat) : (if (match byMatch (n), (rfl : byMatch (n) = byMatch (n)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c01 (n : Nat) : (if (match bySmart (n), (rfl : bySmart (n) = bySmart (n)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c02 (n : Nat) : (if (match byRec (n), (rfl : byRec (n) = byRec (n)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c03 (n : Nat) : (if (match byLet (n), (rfl : byLet (n) = byLet (n)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c04 (n : Nat) : (if (match byProj (n), (rfl : byProj (n) = byProj (n)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c05 (n : Nat) : (if (match byQuot (n), (rfl : byQuot (n) = byQuot (n)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c10 (n : Nat) : (if (match byMatch (n + 1), (rfl : byMatch (n + 1) = byMatch (n + 1)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c11 (n : Nat) : (if (match bySmart (n + 1), (rfl : bySmart (n + 1) = bySmart (n + 1)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c12 (n : Nat) : (if (match byRec (n + 1), (rfl : byRec (n + 1) = byRec (n + 1)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c13 (n : Nat) : (if (match byLet (n + 1), (rfl : byLet (n + 1) = byLet (n + 1)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c14 (n : Nat) : (if (match byProj (n + 1), (rfl : byProj (n + 1) = byProj (n + 1)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c15 (n : Nat) : (if (match byQuot (n + 1), (rfl : byQuot (n + 1) = byQuot (n + 1)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c20 (n : Nat) : (if (match byMatch (n + 5), (rfl : byMatch (n + 5) = byMatch (n + 5)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c21 (n : Nat) : (if (match bySmart (n + 5), (rfl : bySmart (n + 5) = bySmart (n + 5)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c22 (n : Nat) : (if (match byRec (n + 5), (rfl : byRec (n + 5) = byRec (n + 5)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c23 (n : Nat) : (if (match byLet (n + 5), (rfl : byLet (n + 5) = byLet (n + 5)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c24 (n : Nat) : (if (match byProj (n + 5), (rfl : byProj (n + 5) = byProj (n + 5)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry
theorem c25 (n : Nat) : (if (match byQuot (n + 5), (rfl : byQuot (n + 5) = byQuot (n + 5)) with | .mk a b, _ => a) = (match w (f 3), (rfl : w (f 3) = w (f 3)) with | .mk a b, _ => b) then 1 else 2) = 1 := by first | (cbv; done) | sorry

open Lean Elab Command in
run_cmd
  for n in [``a0, ``a1, ``a2, ``a3, ``a4, ``a5, ``a6, ``a7, ``a8, ``a9, ``a10, ``a11,
    ``a12, ``a13, ``a14, ``a15, ``a16, ``a17, ``a18, ``a19, ``a20, ``a21, ``a22, ``a23,
    ``a24, ``b0, ``b1, ``b2, ``b3, ``b4, ``b5, ``b6, ``b7, ``b8, ``b9, ``b10,
    ``b11, ``b12, ``b13, ``b14, ``b15, ``b16, ``b17, ``b18, ``b19, ``b20, ``b21, ``b22,
    ``b23, ``b24, ``b25, ``b26, ``b27, ``b28, ``b29, ``b30, ``b31, ``b32, ``b33, ``b34,
    ``b35, ``b36, ``b37, ``b38, ``b39, ``c00, ``c01, ``c02, ``c03, ``c04, ``c05, ``c10,
    ``c11, ``c12, ``c13, ``c14, ``c15, ``c20, ``c21, ``c22, ``c23, ``c24, ``c25] do
    let some c := (← getEnv).find? n | IO.println s!"{n}: none"
    let some v := c.value? (allowOpaque := true) | IO.println s!"{n}: no value"
    IO.println s!"{n}: {v.sizeWithoutSharing} {v.hash}{if v.hasSorry then " sorry" else ""}"
