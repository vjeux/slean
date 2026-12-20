/-!
spec 027 FR27: the native `simp` (Step 4a) gives Meta's result through the builtin simprocs it
runs (`simprocArrayCore`: the arrays in order, the first simproc that does anything answering, its
extra arguments put back): `reduceIte` and `reduceDIte` (the condition simplified to `True` or
`False`), `dreduceIte`/`dreduceDIte` (nothing outside `dsimp`), `reduceCtorEq` when no two
different constructors face each other (`constructorApp'?`: offsets, `Nat`/`Int`/`Fin` literals,
`whnf`), and `Nat`'s literal folding (`reduceAdd`, `reduceMul`, `reduceSub`, `reduceDiv`,
`reduceMod`, `reducePow`, `reduceGcd`, `reduceSucc`, `reduceBEq`, `reduceBNe`, `reduceSubDiff` of
two literals) and its comparison and offset simprocs (`decide` proofs: `mkDecide`'s instance by
the native resolution), `Int`'s literal simprocs (`reduceNeg`, `reduceAdd` … `reduceMod` with
Euclidean division, `reducePow`, comparisons), and `grind`'s simp set (`unfoldReducibleSimproc`,
also in `dsimp`, `pushNot`, `simpEq`, `simpOr`, `simpDIte`, `reduceCtorEqCheap`, `simpForall`,
`simpExists`, its arithmetic instance normalizers `normNatAddInst` … `normIntOfNatInst`,
`expandDiv` and `expandPow01`), `Fin.reduceFinMk`/`Fin.isValue`, and `reduceCtorEq`'s and
`reduceCtorEqCheap`'s `noConfusion` proofs of two different constructors' equations. A file
elaborated in a child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose
native result (the expression and the proof) differs from Meta's. (The reference prints no shadow
count.)
-/

def dir : System.FilePath := "simp_shadow_simprocs_dir"

def src : String := "
example : (2 + 3 : Nat) * 4 = 20 := by simp

example (f : Nat → Nat) : f (10 - 3) = f 7 := by simp

example (f : Nat → Nat) : f (17 / 5 + 17 % 5) = f 5 := by simp

example (f : Nat → Nat) : f (2 ^ 10) = f 1024 := by simp

example (f : Nat → Nat) : f (Nat.gcd 12 18) = f 6 := by simp

example (f : Nat → Nat) : f (Nat.succ 4) = f 5 := by simp

example (f : Bool → Nat) : f ((3 : Nat) == 3) = f true := by simp

example (f : Bool → Nat) : f ((3 : Nat) != 4) = f true := by simp

example (a b : Nat) (h : a = b) : (if True then a else b) = b := by simp [h]

example (a b : Nat) : (if False then a else b) = b := by simp

example (a b : Nat) (p : Prop) [Decidable p] (hp : p) : (if p then a else b) = a := by
  simp [hp]

example (p : Prop) [Decidable p] (hp : p) (f : p → Nat) (g : ¬ p → Nat) (h : ∀ x, f x = 0) :
    (if h : p then f h else g h) = 0 := by
  simp [hp, h]

example (x y : Nat) (f : Prop → Nat) (h : f (x = y) = 0) : f (x = y) = 0 := by simp [h]

example (xs : List Nat) (f : Prop → Nat) (h : f (xs = []) = 0) : f (xs = []) = 0 := by simp [h]

example (f : Nat → Nat) (a : Nat) (h : ∀ x, f x = x) : f (a + 2 * 3) = a + 6 := by simp [h]

example (g : Nat → Nat → Nat) (a : Nat) : g (1 + 1) a = g 2 a := by simp

example : (3 : Nat) < 5 := by simp

example : ¬ ((7 : Nat) > 9) := by simp

example (x : Nat) : x + 2 = 5 ↔ x = 3 := by simp

example (x : Nat) : ¬ (x + 3 = 1) := by simp

example (x y : Nat) : x + 3 = y + 5 ↔ x = y + 2 := by simp

example (x : Nat) : (x + 5 ≤ 7) ↔ x ≤ 2 := by simp

example (x : Nat) : 2 ≤ x + 5 := by simp

example (x : Nat) (f : Nat → Nat) : f (x + 5 - 2) = f (x + 3) := by simp

example (x : Nat) (f : Nat → Nat) : f (x + 2 - 5) = f (x - 3) := by simp

example (x : Nat) (f : Nat → Nat) : f (10 - (x + 3)) = f (7 - x) := by simp

example (x : Nat) (f : Bool → Nat) : f ((x + 2) == 1) = f false := by simp

example : (2 : Int) - 5 = -3 := by simp

example : (-(-4) : Int) = 4 := by simp

example (f : Int → Nat) : f (7 / -2) = f (-3) := by simp

example (f : Int → Nat) : f ((-7) % 3) = f 2 := by simp

example : (3 : Int) < 4 := by simp

example : ¬ ((3 : Int) = 4) := by simp

example (f : Int → Nat) : f ((-2) ^ 3) = f (-8) := by simp

example (a b : Nat) (h : a = b) : b = a := by grind

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by grind

example (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by grind

example (x : Nat) (h : x + 1 ≤ 3) : x ≤ 2 := by grind

example (p : Nat → Prop) (h : ∀ x, p x) : p 3 := by grind

example (p q : Nat → Prop) (h : ∀ x, p x ∨ q x) (hq : ∀ x, ¬ q x) : p 0 := by grind

example (p : Nat → Prop) (h : ∃ x, p x ∧ x = 2) : ∃ y, p y := by grind

example (a b : Nat) (h : a + b = 3) (h2 : b = 1) : a = 2 := by grind

example (a b : Int) (h : a - b = 3) (h2 : b = -1) : a = 2 := by grind

example (xs : List Nat) (h : xs = [1, 2]) : xs.length = 2 := by grind

example (f : Nat → Nat) (h : ∀ x, f x = x + 1) : f 2 = 3 := by grind

example (p : Prop) (q : Nat → Prop) (h : p → ∀ x, q x) (hp : p) : q 5 := by grind

example : (6 : Nat) ∣ 18 := by simp

example : ¬ ((4 : Nat) ∣ 18) := by simp

example : (-3 : Int) ∣ 12 := by simp

example (f : Int → Nat) : f (Int.negSucc 4) = f (-5) := by simp

example (f : Int → Nat) : f (Int.ofNat 3) = f 3 := by simp

example (f : Int → Nat) : f ((3 : Nat) : Int) = f 3 := by simp

example (f : Nat → Nat) : f (Int.natAbs (-7)) = f 7 := by simp

example (f : Nat → Nat) : f (Int.toNat (-7)) = f 0 := by simp

example (f : List Nat → Nat) : f (List.replicate 3 1) = f [1, 1, 1] := by simp

example (f : Fin 5 → Nat) : f ⟨3, by decide⟩ = f 3 := by simp

example (f : Fin 4 → Nat) : f (Fin.mk 1 (by decide)) = f 1 := by simp

example (a : Rat) (h : a ≠ 0) : a / a = 1 := by grind

example (a b : Rat) (h : a = 2 * b) (hb : b = 3) : a / 2 = 3 := by grind

example (a : Int) (h : a ^ 1 = 3) : a = 3 := by grind

example (a : Int) (h : a ^ 0 = a) : a = 1 := by grind

inductive Color where
  | red | green | blue

example (f : Prop → Nat) : f (some 1 = none) = f False := by simp

example (f : Prop → Nat) : f ([1] = []) = f False := by simp

example (f : Prop → Nat) : f (Color.red = Color.blue) = f False := by simp

example (x : Option Nat) (h : x = some 2) : x ≠ none := by grind

example (c : Color) (h : c = Color.green) : c ≠ Color.red := by grind

example (xs : List Nat) (h : xs = [1, 2]) : xs ≠ [] := by grind
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Simprocs.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-shadow")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match differing out.stderr with
  | [] => IO.println "no differing simp"
  | ls => IO.println s!"differing simp:\n{String.intercalate "\n" ls}"
