import Word
def length (n : Nat) : Nat := (List.range n).foldl (fun s i => s + (word i).length) 0
