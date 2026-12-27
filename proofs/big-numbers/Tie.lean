import BigNumbers
open BigNumbers

/-!
`tie TRACE`: what the runtime and `mag` computed (`numbers_are_the_proved_ones`, `engines/slean-rt/src/nat.rs`), computed again by the functions that
are proved here, limb for limb, and by Lean's own definitions of the operations. A line has the operation, its operands and the answer: numbers as their
limbs, the lowest one first, integers with `+` or `-` before them, and counts, bits and orders as numbers.
-/

def β : Nat := 2 ^ 64

def words (s : String) : List String := (s.splitOn " ").filter (· != "")

def nat! (w : String) : IO Nat := match w.toNat? with
  | some n => return n
  | none => throw (.userError s!"no number: {w}")

def limbs! (s : String) : IO (List Nat) := (words s).mapM nat!

def signed! (s : String) : IO (Bool × List Nat) := do
  match words s with
  | "+" :: ls => return (false, ← ls.mapM nat!)
  | "-" :: ls => return (true, ← ls.mapM nat!)
  | _ => throw (.userError s!"no sign: {s}")

def order : Ordering → Nat
  | .lt => 0 | .eq => 1 | .gt => 2

/-- The choices that the code makes, as far as they're asked here: its limits, and from where on the transform takes a product. -/
def code : Choices := .code (fun a b => a = b) (fun _ => 0) (fun _ => 0) (fun _ _ _ => 0)

/-- What's taken for the product here, the transform's: Lean's own, in as many limbs as both numbers have. -/
def given (a b : List Nat) : List Nat :=
  let p := limbsOf β (value β a * value β b)
  p ++ List.replicate (a.length + b.length - p.length) 0

/-- `mul_mag_into`, with `multiply` for the longer ones, of two numbers that are one slice or not. -/
def productOf (same : Bool) (a b : List Nat) : List Nat :=
  mulMag 64 code.limits code.takes given (fun a b => ofLength (2 ^ 64) code.limits a.length a b) (fun s a b => multiply 64 code.limits (toom3 64) (toom4 64) (toom6 64) (toom42 64) (toom32 64) (toom43 64) (toom53 64) (toom63 64) (toom54 64) a.length s a b) same a b

/-- An integer as `Int::from_parts` leaves it: without zeros above, and 0 without a sign. -/
def held (n : Bool × List Nat) : Bool × List Nat :=
  let m := norm n.2
  (n.1 && !m.isEmpty, m)

/-- An operation on numbers of `w` bits (or with a count `w`), which come as `w` and the limbs of the first one: what's proved, and what Lean's own function
gives. -/
def ofBits (op : String) (w : Nat) (a : String) (b r : String) : IO Bool := do
  let is (proved : Option Nat) (own : Nat) : IO Bool := do
    let r ← limbs! r
    return proved == some (value β r) && own == value β r && norm r == r
  let word (proved own : Nat) : IO Bool := return proved == own && toString own == (words r).headD ""
  let ints (proved : Option Int) (own : Int) : IO Bool := do
    let r ← signed! r
    return proved == some (toInt β r) && own == toInt β r && held r == r
  let sign (a : String) : IO (Bool × Nat) := do let (s, m) ← signed! a; return (s, value β m)
  if op.startsWith "int" then
    let (s, m) ← sign a
    let i := signed s m
    match op with
    | "int shl" => ints (intShl s m w) (i <<< w)
    | "int shr" => ints (intShr s m w) (i >>> w)
    | "int not" => ints (intNot s m) (~~~i)
    | "int sign" => ints (intSign s m) i.sign
    | "int zeros" => is (some (intZeros m)) (if m = 0 then 0 else i.trailingZeros)
    | _ => throw (.userError s!"no operation: {op}")
  else if op == "vec ofInt" then
    let (s, m) ← sign a
    is (ofInt w s m) (BitVec.ofInt w (signed s m)).toNat
  else
  let n := value β (← limbs! a)
  let x := BitVec.ofNat w n
  let k := (b.toNat?).getD 0
  let y : IO (BitVec w) := do return BitVec.ofNat w (value β (← limbs! b))
  match op with
  | "vec add" => do let y ← y; is (add w n y.toNat) (x + y).toNat
  | "vec sub" => do let y ← y; is (sub w n y.toNat) (x - y).toNat
  | "vec mul" => do let y ← y; is (mul w n y.toNat) (x * y).toNat
  | "vec neg" => is (neg w n) (-x).toNat
  | "vec not" => is (BigNumbers.not w n) (~~~x).toNat
  | "vec ones" => is (BigNumbers.not w 0) (BitVec.allOnes w).toNat
  | "vec reverse" => is (reversed w n) x.reverse.toNat
  | "vec clz" => is (clz w n) x.clz.toNat
  | "vec ctz" => is (ctz w n) x.ctz.toNat
  | "vec cpop" => is (cpop w n) x.cpop.toNat
  | "vec shl" => is (shiftLeft w n k) (x <<< k).toNat
  | "vec sshr" => is (sshiftRight w n k) (x.sshiftRight k).toNat
  | "vec rotl" => is (rotateLeft w n k) (x.rotateLeft k).toNat
  | "vec rotr" => is (rotateRight w n k) (x.rotateRight k).toNat
  | "vec ofNat" => is (ofNat w n) x.toNat
  | "vec extract" => is (extractLsb k w n) (BitVec.extractLsb' k w (BitVec.ofNat (n.log2 + 1) n)).toNat
  | "vec append" => do let y ← y; is (appendTo w n y.toNat) (BitVec.ofNat (n.log2 + 1) n ++ y).toNat
  | "vec extend" => is (signExtend w k n) (x.signExtend k).toNat
  | "vec toInt" => ints (toInt? w n) x.toInt
  | "vec slt" => do let y ← y; word (slt w n y.toNat).toNat (x.slt y).toNat
  | "vec sle" => do let y ← y; word (sle w n y.toNat).toNat (x.sle y).toNat
  | "vec msb" => word (msb w n).toNat x.msb.toNat
  | "vec hash" => word (hash w n).toNat x.hash.toNat
  | "vec adc 0" | "vec adc 1" => do
    let (y, c) := (← y, op.endsWith "1")
    let own := x.adc y c
    let r ← limbs! r
    return adc w n y.toNat c == some (r.head! == 1, value β r.tail) && own.1 == (r.head! == 1) && own.2.toNat == value β r.tail
  | "nat power" => is (some (nextPowerOfTwo n)) n.nextPowerOfTwo
  | "nat digits" => return toDigits w n == some r.toList && Nat.toDigits w n == r.toList
  | _ => throw (.userError s!"no operation: {op}")

/-- A product as Lean defines it, in as many limbs as both numbers have together. -/
def product (a b : List Nat) : List Nat :=
  let r := limbsOf β (value β a * value β b)
  r ++ List.replicate (a.length + b.length - r.length) 0

/-- `divide_by` and `quotient_by` with the inverse for very long numbers (`put_right`, `invert`, `by_inverse`, `takes_inverse`), `CUTS`, and all other
lengths at which another way begins, as the code has them. (The numbers here are too short for the inverse.) -/
def rows (n k : Nat) : Bool := n < 48 || k < 12
def longOnes : Nat → Nat → Bool := takesInverse 300 2000 3500 5000
def aloneOnes : Nat → Nat → Bool := takesInverse 300 3000 5000 6000
def putsRight : List Nat → List Nat → List Nat → List Nat × List Nat :=
  putRight β (fun a b m => wrappedF 64 96 (shapeF (fun _ => 4) 224 13) product (m + 1) m a (some b)) (lengthF fun _ => 0) 8
def inv : List Nat → List Nat := invert β 1800 (divideByAll β rows longOnes 1800 putsRight product 64 64 1) putsRight product 64
def halves (u d : List Nat) : List Nat × List Nat := divideBy β rows longOnes (byInverse β inv putsRight product) product (inverse β d) 64 u d
def finds (u d : List Nat) : List Nat × List Nat := quotientBy β 160 aloneOnes (quotientByInverse β inv putsRight product) halves u d (inverse β d)
def ways : Ways := ⟨160, 12, fun n k => k * k < 2 * n⟩

/-- The quotient, found alone, or the remainder. -/
def divided (rest : Bool) (a b : List Nat) : List Nat :=
  let r := divMag 64 (remLimb 64 14 64 22) (fun a b => if rest then ([], (both 64 ways halves finds product a b).1) else (quotient 64 ways finds product a b, [])) a b
  if rest then r.2 else r.1

/-- The quotient of a multiple. -/
def exactly (a b : List Nat) : List Nat :=
  let below := fun n k => let m := min n k; if k < 32 || m * m < 4 * k + 100 then k else min (k / 2 + 1) 48
  exactMag 64 finds below (fun k => if k < 4 then 0 else k / 2) a b

/-- Whether the answer `r` is what's proved, and what Lean defines. -/
def right (op a b r : String) : IO Bool := do
  let two (f : List Nat → List Nat → List Nat) (g : Nat → Nat → Nat) : IO Bool := do
    let (a, b, r) := (← limbs! a, ← limbs! b, ← limbs! r)
    return norm (f a b) == r && value β r == g (value β a) (value β b)
  let by_count (f : List Nat → Nat → List Nat) (g : Nat → Nat → Nat) : IO Bool := do
    let (a, k, r) := (← limbs! a, ← nat! b, ← limbs! r)
    return norm (f a k) == r && value β r == g (value β a) k
  let int (f : Bool × List Nat → Bool × List Nat → Bool × List Nat) (g : Int → Int → Int) : IO Bool := do
    let (a, b, r) := (← signed! a, ← signed! b, ← signed! r)
    return held (f a b) == r && toInt β r == g (toInt β a) (toInt β b)
  match op with
  | "add" => two (addMag β) (· + ·)
  | "sub" => two (natSub β) (· - ·)
  | "mul" => two (productOf false) (· * ·)
  | "sqr" => two (productOf true) (· * ·)
  | "and" => two andMag (· &&& ·)
  | "or" => two orMag (· ||| ·)
  | "xor" => two xorMag (· ^^^ ·)
  | "shl" => by_count (shlMag 64) (· <<< ·)
  | "shr" => by_count (shrMag 64) (· >>> ·)
  | "bit" => do
    let (a, i, r) := (← limbs! a, ← nat! b, ← nat! r)
    return (bit 64 a i).toNat == r && ((value β a).testBit i).toNat == r
  | "div" => two (fun a b => match log2Exact 64 b with
      | some k => shrMag 64 a k
      | none => divided false a b) (· / ·)
  | "mod" => two (fun a b => match log2Exact 64 b with
      | some k => lowMag 64 a k
      | none => divided true a b) (· % ·)
  | "exact" => two exactly (· / ·)
  | "pow" => by_count (fun a e => limbsOf β (powMag 64 a e)) (· ^ ·)
  | "sqrt" => do
    let (a, r) := (← limbs! a, ← limbs! r)
    return sqrt (value β a) == value β r && value β r == Nat.sqrt (value β a)
  | "gcd" => do
    let (a, b, r) := (← limbs! a, ← limbs! b, ← limbs! r)
    return gcdMag restByLimb Nat.gcd a b == value β r && value β r == Nat.gcd (value β a) (value β b)
  | "cmp" => do
    let (a, b, r) := (← limbs! a, ← limbs! b, ← nat! r)
    return order (cmpMag a b) == r && order (compare (value β a) (value β b)) == r
  | "repr" => do
    let n := value β (← limbs! a)
    return BigNumbers.repr n == (if r == "" then none else some r) && (r == "" || r == toString n)
  | "toNat?" => return ((sliceToNat? a.toSlice).map toString).getD "none" == r
  | "int add" => int (intSum β · · false) (· + ·)
  | "int sub" => int (intSum β · · true) (· - ·)
  | "int tdiv" => int (fun a b => (a.1 != b.1, limbsOf β (value β a.2 / value β b.2))) Int.tdiv
  | "int tmod" => int (fun a b => (a.1, limbsOf β (value β a.2 % value β b.2))) Int.tmod
  | "int ediv" => int (fun a b => let (m, n) := (value β a.2, value β b.2); (a.1 != b.1, limbsOf β (if a.1 && m % n != 0 then m / n + 1 else m / n))) (· / ·)
  | "int emod" => int (fun a b => let (m, n) := (value β a.2, value β b.2); (false, limbsOf β (if a.1 && m % n != 0 then n - m % n else m % n))) (· % ·)
  | "int exact" => int (fun a b => (a.1 != b.1, exactly a.2 b.2)) (· / ·)
  | "int neg" => int (fun a _ => (!a.1, a.2)) (fun a _ => -a)
  | "int cmp" => do
    let (a, b, r) := (← signed! a, ← signed! b, ← nat! r)
    return order (intCmpByLength a b) == r && order (compare (toInt β a) (toInt β b)) == r
  | _ => do
    let w :: a := words a | throw (.userError s!"no width: {a}")
    ofBits op (← nat! w) (" ".intercalate a) b r

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: tie TRACE")
  let mut (steps, wrong) := (0, 0)
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let [op, a, b, r] := line.splitOn "," | throw (.userError s!"what is {line}?")
    steps := steps + 1
    unless ← right op a b r do
      wrong := wrong + 1
      IO.println s!"wrong: {line}"
  IO.println s!"{steps} operations; {wrong} differ"
  return if wrong == 0 then 0 else 1
