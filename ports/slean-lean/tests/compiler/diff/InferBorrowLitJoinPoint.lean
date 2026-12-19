/-!
Borrow inference (spec 023 FR69, spec 036 FR2): from v4.37 a join point parameter that a jump passes a
literal allocated at run time (a string, a `Nat` past `2^31 - 1`) stays owned, as nothing would
release the literal (`OwnReason.literalResult`); compiled byte for byte as the reference compiles
it, on each version. After Lean's tests/elab/inferBorrowLitJoinPoint.lean.
-/

set_option compiler.extract_closed false

@[noinline] def useBorrowed (s : @& String) : Nat := s.length

@[noinline] def useBorrowedNat (n : @& Nat) : Nat := n + 1

@[noinline] def strLit (b : Bool) (t : @& String) : Nat :=
  let s := if b then "t" else "f"
  useBorrowed s + useBorrowed t

@[noinline] def bigNatLit (b : Bool) (t : @& Nat) : Nat :=
  let n := if b then 100000000000000000000000 else t
  useBorrowedNat n + useBorrowedNat t

@[noinline] def smallNatLit (b : Bool) (t : @& Nat) : Nat :=
  let n := if b then 0 else t
  useBorrowedNat n + useBorrowedNat t
