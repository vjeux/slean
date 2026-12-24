/-!
spec 027 FR19: past its tenth atom, `omega` proves that an atom whose head is a definition (here
the `if` that `max` becomes) is its coordinate of the atoms by looking it up in the list of atoms
(`IntList.get`, then `Option.getD_some`) instead of by `rfl`, which a kernel may check by unfolding the atom
itself. Both proofs are accepted; only the axioms are printed.
-/

theorem past_ten (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x y : Nat)
    (h0 : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 = 0) (h : max x y < x + a9) : False := by
  omega

theorem past_ten_int (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x y : Int)
    (h0 : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 = 0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) (h7 : 0 ≤ a7) (h8 : 0 ≤ a8)
    (h9 : 0 ≤ a9) (h : max x y < x + a0) : False := by
  omega

#print axioms past_ten
#print axioms past_ten_int
