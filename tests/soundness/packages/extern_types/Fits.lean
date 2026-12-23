/-! The types of `lean.h` under other names of Lean's: a `Bool` is a byte, a `Char` is 32 bits, and a proof or
a type is no argument. -/
@[extern "lean_uint8_dec_eq"] def Fits.same (a b : Bool) : Bool := a == b
@[extern "lean_uint32_to_nat"] def Fits.code (c : Char) : Nat := c.val.toNat
@[extern "lean_nat_add"] def Fits.add {α : Type} (_ : Inhabited α → True) (a b : @& Nat) : Nat := a + b
/-- A function of the header's that slean's compiler has no code of its own for. -/
@[extern "lean_nat_lxor"] def Fits.xor (a b : @& Nat) : Nat := a ^^^ b
/-- Functions that are not in the header: one of Lean's libraries and one of C's. -/
@[extern "lean_string_isempty"] def Fits.empty (s : @& String) : Bool := s.isEmpty
@[extern "floor"] def Fits.floor (x : Float) : Float := x.floor

/-- Lean's IR calls the result `tagged`, and it may be a big number all the same: nobody goes by that but for counts. -/
@[extern "lean_nat_add", tagged_return] def Fits.plus (a b : @& Nat) : Nat := a + b
@[noinline] def Fits.less (a b : Nat) : Bool := decide (Fits.plus (2 ^ 65) a < Fits.plus (2 ^ 64) b)
def Fits.lessOften : Nat → Bool → Bool
  | 0, b => b
  | n + 1, _ => Fits.lessOften n (Fits.less n 0)

def Fits.loop (k : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:k] do
    s := Fits.xor (Fits.add (α := Nat) (fun _ => trivial) s i) (Fits.code 'a') % 1000003
    if Fits.same (i % 2 == 0) (s % 2 == 0) then s := s + 1
  return s
