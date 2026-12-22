import Word
def h (n : Nat) : Nat := (List.range n).foldl (fun s i => s + (word i).length) 0
def g (n : Nat) : Nat := (List.range n).foldl (fun s i => s + (word i).length) 1
