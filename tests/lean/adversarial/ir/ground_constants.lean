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

-- Arrays, of numbers, of strings, of arrays, one with nothing in it, and one of bytes.
def numbers : Array Nat := #[3, 1, 2]
def words : Array String := #["b", "a", "b"]
def rows : Array (Array Nat) := #[#[1], #[], #[2, 3]]
def none' : Array Nat := #[]
def bytes : ByteArray := ⟨#[0, 127, 128, 255]⟩
def larger : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

-- Names, whose objects hold their hashes.
def name : Lean.Name := `a.b.c
def deep : Lean.Name := `a.b.c.d.e.f.g.h.i.j
def numbered : Lean.Name := .num (.num `x 3) 1000000007
/-- `n` made anew, part by part. -/
@[noinline] def again : Lean.Name → Lean.Name
  | .anonymous => .anonymous
  | .str p s => .str (again p) (s ++ "")
  | .num p n => .num (again p) (n + 0)
def names : List Lean.Name := [.anonymous, name, numbered, .str .anonymous "é"]

-- Functions, alone, with an argument, and with one that is a constant's object.
def twice : Nat → Nat := (2 * ·)
@[noinline] def addTo (xs : Array Nat) (n k : Nat) : Array Nat := xs.push (n * k)
def adds : Nat → Nat → Array Nat := addTo numbers
def three : Nat → Array Nat := addTo numbers 3
structure Ops where
  op : Nat → Nat
  label : String
def ops : List Ops := [⟨twice, "twice"⟩, ⟨Nat.succ, "succ"⟩, ⟨fun n => n * n, "square"⟩]
def adders : List (Nat → Array Nat) := [addTo numbers 3, addTo #[] 0, addTo larger 1]

-- Constructors with numbers beside their objects, and numbers in a box.
structure Mixed where
  word : USize
  big : UInt64
  half : UInt32
  quarter : UInt16
  byte : UInt8
  flag : Bool
  text : String
  char : Char
def mixed : Mixed := ⟨0xffffffff, 0xfedcba9876543210, 0x89abcdef, 0x1234, 0x56, true, "text", '𝔸'⟩
structure Bare where
  big : UInt64
  flag : Bool
def bare : Bare := ⟨0x8000000000000001, true⟩
def boxed : List UInt64 := [0, 0xffffffffffffffff]
def boxedWords : List USize := [1, 0xfffffffe]
def boxedSmall : List UInt32 × List UInt16 × List UInt8 × List Char × List Bool :=
  ([0xffffffff], [0xffff], [0xff], ['a', '𝔸'], [true, false])
def floats : List Float := [1.5, -0.0]

def Mixed.show (m : Mixed) : String :=
  s!"{m.word} {m.big} {m.half} {m.quarter} {m.byte} {m.flag} {m.text} {m.char}"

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
  -- (each changed in a copy, and read again)
  IO.println s!"{numbers.push 9} {numbers.set! 0 7} {numbers.qsort (· < ·)} {numbers}"
  IO.println s!"{words.push "c"} {words.map (· ++ "x")} {words.toList.mergeSort (· ≤ ·)} {words}"
  IO.println s!"{rows.push #[]} {rows.modify 0 (·.push 5)} {rows.size} {rows}"
  IO.println s!"{none'.push 1} {none'.size} {none'}"
  IO.println s!"{bytes.push 1} {bytes.set! 0 9} {bytes.size} {bytes.toList.foldr (fun b n => 256 * n + b.toNat) 0} {bytes}"
  IO.println s!"{larger.foldl (· + ·) 0} {larger.reverse.size} {larger.pop.size} {larger.size}"
  IO.println s!"{names} {deep}"
  IO.println s!"{name.hash == Lean.Name.hash (.str (.str (.str .anonymous "a") "b") "c")}"
  IO.println s!"{numbered.hash == Lean.Name.hash (.num (.num (.str .anonymous "x") 3) 1000000007)}"
  IO.println s!"{again deep == deep} {(again deep).hash == deep.hash} {(again numbered).hash == numbered.hash}"
  IO.println s!"{twice 21} {adds 2 5} {three 4} {adds 2 5} {numbers}"
  IO.println s!"{ops.map fun o => (o.label, o.op 6)}"
  IO.println s!"{[1, 2].map twice} {[1, 2].map three} {adders.map (· 4)} {adders.map (· 5)} {larger.size}"
  IO.println mixed.show
  IO.println { mixed with byte := 1, text := "other" }.show
  IO.println mixed.show
  IO.println s!"{bare.big} {bare.flag} {({ bare with flag := false } : Bare).big}"
  IO.println s!"{boxed} {boxedWords} {boxedSmall} {floats}"

#eval main
