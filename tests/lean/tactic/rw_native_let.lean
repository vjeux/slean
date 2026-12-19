/-!
spec 027 FR21: `kabstract`'s candidates whose head is a `let` body's variable (`toHeadIndex` and
`headNumArgs` read the `let`'s value): the native rewrite finds them as Meta does.
-/

example (n : Nat) (h : ∀ m, Nat.succ m = m + 1) : (let f := Nat.succ; f) n = n + 1 := by
  rw [h]

example (n : Nat) (h : ∀ m, Nat.add m 0 = m) : (let g := Nat.add; let f := g; f) n 0 = n := by
  rw [h]

example (n : Nat) (h : ∀ m k, Nat.add m k = k + m) :
    (let f := Nat.add n; f) 1 = 1 + n := by
  rw [h]
