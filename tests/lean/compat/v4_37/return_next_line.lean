/-!
spec 036 FR3: Lean v4.37.0's `return` (`Lean.Parser.Term.doReturn` and `Lean.Parser.Term.termReturn`,
Lean/Parser/Do.lean) takes a term that starts on a later line when that term starts in a column to
the right of `return` (`checkColGt`; v4.36's `checkLineEq` took a term on the same line only). A
next line in `return`'s column or to its left is the next element: `return` alone is
`return ()`.
-/

/-- The term on the next line, indented more than `return`: it is returned. -/
def nextLineMore (x : Nat) : Id Nat := do
  if x > 5 then
    return
      x * 2
  pure x

/-- info: 20 -/
#guard_msgs in #eval nextLineMore 10

/-- info: 3 -/
#guard_msgs in #eval nextLineMore 3

/-- The term's first token on the next line, the rest over more lines. -/
def nextLineSpread (xs : List Nat) : IO (List Nat) := do
  for x in xs do
    if x == 0 then
      return
        xs.map
          (· + 1)
  return xs

/-- info: [1, 2, 3] -/
#guard_msgs in #eval nextLineSpread [0, 1, 2]

/-- info: [4, 5] -/
#guard_msgs in #eval nextLineSpread [4, 5]

/-- The next line indented less than `return`: `return ()`, and that line is the next element. -/
def nextLineLess : IO Unit := do
  for i in [1, 2, 3] do
    if i == 2 then
      return
    IO.println i
  IO.println "done"

/-- info: 1 -/
#guard_msgs in #eval nextLineLess

/-- The next line in `return`'s own column: not its term either. -/
def nextLineSame (b : Bool) : IO Unit := do
  IO.println "start"
  unless b do
    return
  IO.println "end"

/--
info: start
end
-/
#guard_msgs in #eval nextLineSame true

/-- info: start -/
#guard_msgs in #eval nextLineSame false

/-- The term on the same line, as before. -/
def sameLine (x : Nat) : Id Nat := do
  if x > 5 then return x * 2
  pure x

/-- info: 14 -/
#guard_msgs in #eval sameLine 7

/-- `return` outside of `do` (`termReturn`), its term on the next line indented more. -/
def termLevel (x : Nat) : Id Nat :=
  return
    x + 1

/-- info: 4 -/
#guard_msgs in #eval termLevel 3

/-- `termReturn` as an argument, its term on the next line to the right of `return`. -/
def termArg (x : Nat) : Option Nat :=
  (return
    x * 3)

/-- info: some 6 -/
#guard_msgs in #eval termArg 2
