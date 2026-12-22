/-!
spec 002 FR29: `Init.Data.Random`'s compiled code is slean-init's Rust: `mkStdGen`, `stdNext`,
`stdSplit`, `randNat` and `randBool` over `StdGen` and over another `RandomGen` instance (the generic
entry, with an interpreted instance), the `StdGen` instances (`Repr`, `Inhabited`, `RandomGen`),
`stdRange`, and `IO.rand` with the saved generator `IO.setRandSeed` seeds. Everything prints what
reference Lean prints.
-/

#eval mkStdGen 0
#eval mkStdGen 2147483562
#eval mkStdGen (2 ^ 70 + 12345)
#eval stdNext (mkStdGen 42)
#eval stdNext ⟨1, 1⟩
#eval stdNext ⟨2 ^ 64, 2 ^ 65 + 7⟩
#eval stdSplit (mkStdGen 42)
#eval stdSplit ⟨2147483562, 1⟩
#eval stdRange
#eval (default : StdGen)
#eval (RandomGen.range (default : StdGen))
#eval (RandomGen.next (mkStdGen 9)).1
#eval (RandomGen.split (mkStdGen 9)).2
#eval (randNat (mkStdGen 7) 1 100).1
#eval (randNat (mkStdGen 7) 100 1).1
#eval (randNat (mkStdGen 7) 5 5).1
#eval (randNat (mkStdGen 7) 0 (2 ^ 80)).1
#eval (randBool (mkStdGen 3)).1
#eval (List.range 8).foldl (fun (acc : List Nat × StdGen) _ =>
  let (v, g) := randNat acc.2 0 9; (v :: acc.1, g)) ([], mkStdGen 11) |>.1

/-- A generator of another type, counting up: `randNat` runs through the instance. -/
structure Counter where
  n : Nat

instance : RandomGen Counter where
  range _ := (0, 9)
  next c := (c.n % 10, ⟨c.n + 1⟩)
  split c := (c, ⟨c.n + 100⟩)

#eval (randNat (Counter.mk 3) 0 99).1
#eval (randNat (Counter.mk 3) 0 99).2.n
#eval (randBool (Counter.mk 4)).1

#eval show IO Unit from do
  IO.setRandSeed 2024
  let a ← IO.rand 0 1000
  let b ← IO.rand 0 1000
  let c ← IO.rand 7 7
  IO.setRandSeed 2024
  let d ← IO.rand 0 1000
  IO.println s!"{a} {b} {c} {a == d}"
