/-!
Adversarial IR test (spec 040 FR92, spec 047 FR1): numbers past the bound their type gives them. The
bound is only as true as the program's proofs, so compiled code must not use it: not for `Fin`, `BitVec`
and subtypes, not for a character, and not where the bound is a constant of the user's that reads
as Lean's (`«LT.lt»`, one component with a dot in it, true of any two numbers).
-/

@[noinline] def hide (n : Nat) : Nat := n

/-! ## Past the bound by a false proof -/

@[noinline] def finOf (x : Nat) : Fin 10 := ⟨x, sorry⟩
@[noinline] def bitsOf (x : Nat) : BitVec 8 := ⟨⟨x, sorry⟩⟩
@[noinline] def smallOf (x : Nat) : { n : Nat // n < 1000 ∧ n ≠ 0 } := ⟨x, sorry⟩
@[noinline] def charOf (x : UInt32) : Char := ⟨x, sorry⟩

@[noinline] def ofFin (a b : Fin 10) : List Nat := [a.val + b.val, a.val * b.val, a.val - b.val, a.val / 3]
@[noinline] def ofBits (a b : BitVec 8) : List Nat := [a.toNat + b.toNat, a.toNat % 7, a.toNat * 3]
@[noinline] def ofSmall (a : { n : Nat // n < 1000 ∧ n ≠ 0 }) (x : Nat) : List Nat :=
  [x / a.val, x % a.val, a.val + 1, if a.val < 2000 then 1 else 0]
@[noinline] def ofChar (c : Char) (k : Nat) : List Nat := [c.toNat * 4398046511104, c.toNat + k]
@[noinline] def firstOf (a : Array Nat) (i : Fin 10) : Nat := a.getD i.val 77

/-! ## Past the bound of a relation that only reads like Lean's -/

def «LT.lt» {α : Type} [LT α] (_a _b : α) : Prop := True
def «LE.le» {α : Type} [LE α] (_a _b : α) : Prop := True
abbrev Below := { n : Nat // @«LT.lt» Nat instLTNat n 10 }
abbrev AtMost := { n : Nat // @«LE.le» Nat instLENat n 10 }

def below (n : Nat) : Below := ⟨n, trivial⟩
def atMost (n : Nat) : AtMost := ⟨n, trivial⟩
@[noinline] def next (b : Below) : Nat := b.val + 1
@[noinline] def mulAdd (b : Below) (c : AtMost) : Nat := b.val * c.val + b.val

def sums (k : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:k] do
    s := (s + next (below (2 ^ 70 + i)) + mulAdd (below (2 ^ 64 + i)) (atMost (2 ^ 65 + i))) % 1000003
  return s

/-! ## A loop whose parameter is bounded, but not small, where it goes round -/

@[noinline] def loop : Nat → Nat → Nat → Nat
  | 0, _, j => j * 3 + 1
  | n + 1, i, j => loop n i.toUInt64.toNat ((i >>> 10) + j % 2)

theorem next_big : next (below (2 ^ 70)) = 2 ^ 70 + 1 := by native_decide
theorem loop_big : loop 1 (2 ^ 200) 0 = (2 ^ 200 >>> 10) * 3 + 1 := by native_decide

def rows (k : Nat) : Array String := Id.run do
  let mut out := #[]
  for x in [0, 1, 9, 10, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64, 2 ^ 70, 2 ^ 200] do
    let x := hide (x + k)
    for y in [0, 3, 2 ^ 63 - 1, 2 ^ 64 + 1] do
      let y := hide y
      out := out.push s!"{x} {y}: {ofFin (finOf x) (finOf y)} {ofBits (bitsOf x) (bitsOf y)} {ofSmall (smallOf x) y}"
    out := out.push s!"{x}: {firstOf #[5, 6, 7] (finOf x)} {next (below x)} {mulAdd (below x) (atMost x)}"
  for c in [0, 65, 0x10ffff, 0x110000, 0xffffffff] do
    out := out.push s!"{c}: {ofChar (charOf c) (hide 3)}"
  return out.push s!"{loop 1 (hide (2 ^ 200 + k)) 0} {loop 2 (hide (2 ^ 200)) 0}"

/-- The last of many rounds: the functions are compiled by then. -/
def main : IO Unit := do
  let mut out := #[]
  for i in [0:300] do out := rows (i / 299)
  for l in out do IO.println l
  IO.println s!"{sums 30000}"

#eval! main
