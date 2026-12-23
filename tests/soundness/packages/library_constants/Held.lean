/-! Constants of unboxed types, which the library computes as it is loaded. -/

initialize held : IO.Ref UInt32 ← IO.mkRef 5
def atLoad : UInt32 := unsafe unsafeBaseIO held.get

initialize byte : UInt8 ← return 9
initialize short : UInt16 ← return 300
initialize flag : Bool ← return true
initialize letter : Char ← return 'q'
initialize half : Float ← return 2.5

/-! A constant with a body that its initializer sets to something else: the library's code reads what that made. -/

def nine : IO Nat := return 9
@[noinline] def written : Nat := 5
attribute [init nine] written
@[noinline] def orWritten (k : Nat) : Nat := if written == 5 then k else written + k

/-- The same, and the kernel doesn't know the value: a wrong one of the library's code is a proof of `False` that stock
Lean refuses. -/
@[noinline] opaque hidden : Nat := 5
attribute [init nine] hidden
@[noinline] def hiddenPlus (n : Nat) : Nat := hidden + n
