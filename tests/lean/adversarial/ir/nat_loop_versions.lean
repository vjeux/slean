/-!
A loop over a byte array whose test is `i + 4 ≤ n`, a `Nat.decLe` of a sum with a literal. Compiled
code runs its body in a version knowing `i` small, with headroom 4, where `i + 4` is small, and in
the general one where it is not (spec 015 FR46). The runs cover small indices, reads past the end,
an index whose sum crosses `LEAN_MAX_SMALL_NAT` (2^63 - 1) during the loop (both versions in one
run), and an index past it from the start (the general version alone).
-/

@[noinline] partial def sum4 (b : ByteArray) (i n acc : Nat) : Nat :=
  if i + 4 ≤ n then
    sum4 b (i + 4) n (acc + (b.get! i).toNat + 2 * (b.get! (i + 1)).toNat +
      3 * (b.get! (i + 2)).toNat + 4 * (b.get! (i + 3)).toNat)
  else acc

def main : IO Unit := do
  let b : ByteArray := ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 255, 0, 7]⟩
  let m := 2 ^ 63 - 1
  IO.println [sum4 b 0 b.size 0, sum4 b 1 b.size 0, sum4 b 0 20 0, sum4 b 9 13 0]
  IO.println [sum4 b (m - 5) (m + 6) 0, sum4 b (m - 3) (m + 1) 5]
  IO.println [sum4 b (2 ^ 64) (2 ^ 64 + 9) 0, sum4 b (2 ^ 64) 3 1]

#eval main
