/-!
spec 036 FR5 Layer 2 (v4.33): exercises `CacheableParserContext.forbiddenTk?` (`Option String` on
<= v4.33 vs `Array String` on >= v4.34), `withAntiquotFn` (`isCatAntiquot : Bool`), `inductive` /
`coinductive` without `monotonicityBy`, and `do` loops without `invariant`/`decreasing`.
-/
inductive MyTree (α : Type) where
  | leaf : α → MyTree α
  | node : MyTree α → MyTree α → MyTree α
deriving Repr

def sumDo (xs : List Nat) : Nat := Id.run do
  let mut acc := 0
  for x in xs do
    acc := acc + x
  return acc

#eval sumDo [1, 2, 3, 4, 5]

syntax "my_pair(" term "," term ")" : term
macro_rules
  | `(my_pair($a, $b)) => `(($a, $b))

#eval my_pair(10, 20)
