/-! `adds._closed_2` is `4 ^ 40`, no small number. -/
@[noinline] def adds (n : Fin 100) : Nat := n.val + (Array.range 4).size ^ 40
def sums (n : Nat) : Nat :=
  (List.range n).foldl (fun s i => (s + adds (Fin.ofNat 100 i)) % 1000003) 0
