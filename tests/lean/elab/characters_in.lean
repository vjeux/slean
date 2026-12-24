import Lean
/-!
spec 042 FR11: whether the letters of a word stand in a name in their order (`charactersIn`), which completions ask, takes one pass over
both. A walk that reads the rest of the text for each letter takes minutes here.
-/
open Lean.String

def long : String := "".pushn '∀' 400000 ++ "xyz"
#eval (charactersIn long (long ++ "x"), charactersIn "xz" long, charactersIn "zx" long, charactersIn "∀∀x" long)

#eval ["", "a", "→", "a→b", "é𝔸"].map fun a => ["", "a→b", "xa→é𝔸b", "A→B"].map fun b => charactersIn a b
