-- spec 015 FR56: constants built from literals alone, which compiled code lays out as static data:
-- constructors, strings (one with characters of two, three and four bytes), a pair of a string and
-- a number, nested lists, and a tree a function builds from one; each read many times, and copied
-- before it is changed (a static object is never exclusive), the original unchanged.
inductive T where
  | leaf
  | node (l r : T)

@[noinline] def size : T → Nat
  | .leaf => 1
  | .node l r => size l + size r

def small : T := .node .leaf .leaf
def greeting : String := "héllo, wörld ✓ 𝔸"
def pair : String × Nat := ("a", 7)
def nested : List (List Nat) := [[1, 2], [], [3]]

@[noinline] def build : Nat → T
  | 0 => .node .leaf .leaf
  | n + 1 => .node (build n) (.node .leaf .leaf)

def main : IO Unit := do
  IO.println (size small)
  IO.println greeting
  IO.println greeting.length
  IO.println greeting.utf8ByteSize
  IO.println pair
  IO.println nested
  IO.println (size (build 10))
  let mut acc := 0
  for _ in [0:1000] do
    acc := acc + size small + greeting.length + pair.2
  IO.println acc
  IO.println (nested.head! ++ [9])
  IO.println nested
  IO.println (greeting.push '!')
  IO.println greeting

#eval main
