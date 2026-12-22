/-!
Adversarial IR test (spec 006 FR16, spec 015 FR51, spec 010): the boundary values of the operations on arrays,
byte arrays and float arrays. Every operation runs at every index and every pair of bounds, below and past
the end and too big for a machine word, on a value nobody else holds (updated in place) and on one that is
shared, which must stay as it was. An index out of bounds panics, so the program runs itself with
`LEAN_BACKTRACE=0`: a backtrace (the native stack) differs between implementations.
-/

def big : List Nat := [2^31 - 1, 2^32, 2^62, 2^63 - 1, 2^63, 2^64 - 1, 2^64, 2^70]
def idxs (n : Nat) : List Nat := List.range (n + 3) ++ big

def line (what : String) (rs : List String) : IO Unit :=
  IO.println s!"{what}: {rs.length} {(", ".intercalate rs).hash} {(", ".intercalate rs).take 400}"

@[noinline] def nats (n : Nat) : Array Nat := Array.ofFn (n := n) fun i => (i.val * 7) % 5
@[noinline] def bytes (n : Nat) : ByteArray := ⟨(Array.ofFn (n := n) fun i => (i.val * 37).toUInt8)⟩
@[noinline] def floats (n : Nat) : FloatArray := ⟨(Array.ofFn (n := n) fun i => i.val.toFloat / 4)⟩

/-- `f` on an array nobody else holds, and on a shared one, which must stay as it was. -/
def both {α} (mk : Unit → α) (txt : α → String) (f : α → α) : String :=
  let own := txt (f (mk ()))
  let a := mk ()
  let r := txt (f a)
  let same := txt a == txt (mk ())
  if r == own && same then own else s!"DIFFERENT {own} {r} {same}"

def sizes : List Nat := [0, 1, 2, 3, 4, 5, 8, 9]

def operations : IO Unit := do
  for n in sizes do
    let t (a : Array Nat) := s!"{a}"
    let on (what : String) (f : Nat → Array Nat → Array Nat) : IO Unit :=
      line s!"array {n} {what}" ((idxs n).map fun i => both (fun _ => nats n) t (f i))
    let a := nats n
    line s!"array {n} get" ((idxs n).map fun i => s!"{a[i]?} {a.getD i 77} {(a[i]?).getD 5}")
    line s!"array {n} usize" ([0, 1, n - 1].map fun i => if h : (USize.ofNat i).toNat < a.size then s!"{a.uget (USize.ofNat i) h} {a.uset (USize.ofNat i) 8 h}" else "none")
    on "setIfInBounds" fun i a => a.setIfInBounds i 9
    on "set!" fun i a => a.set! i 9
    on "modify" fun i a => a.modify i (· + 10)
    on "insertIdxIfInBounds" fun i a => a.insertIdxIfInBounds i 9
    on "eraseIdxIfInBounds" fun i a => a.eraseIdxIfInBounds i
    on "shrink" fun i a => a.shrink i
    on "take" fun i a => a.take i
    on "drop" fun i a => a.drop i
    on "swap 0" fun i a => a.swapIfInBounds 0 i
    on "swap i i" fun i a => a.swapIfInBounds i i
    on "leftpad" fun i a => a.leftpad (i % 20) 3
    on "rightpad" fun i a => a.rightpad (i % 20) 3
    on "push pop" fun i a => (a.push i).pop
    on "pop push" fun i a => a.pop.push i
    on "append replicate" fun i a => a ++ Array.replicate (i % 7) 1
    for j in idxs n do
      on s!"extract to {j}" fun i a => a.extract i j
      on s!"swap {j}" fun i a => a.swapIfInBounds j i
      line s!"array {n} foldl to {j}" ((idxs n).map fun i => s!"{a.foldl (init := "") (fun s x => s ++ toString x) i j} {a.foldr (init := "") (fun x s => s ++ toString x) i j} {a.any (· == 4) i j} {a.all (· < 4) i j}")
      line s!"array {n} subarray to {j}" ((idxs n).map fun i => s!"{(a.toSubarray i j).toArray} {(a.toSubarray i j).start} {(a.toSubarray i j).stop}")
    line s!"array {n} whole" [s!"{a.size}", s!"{a.usize}", s!"{a.reverse}", s!"{a.qsort (· < ·)}", s!"{a.toList}", s!"{a.back?}", s!"{a.contains 4}", s!"{a.idxOf 4}", s!"{a.max?}", s!"{a == a.pop}", s!"{a.isPrefixOf (a.push 1)}", s!"{a.eraseReps}", s!"{a.zipIdx}", s!"{a.isEqv (nats n) (· == ·)}", s!"{(a.toList.toArray == a)}", s!"{a.toListRev}", s!"{a.binSearch 3 (· < ·)}"]
  for n in sizes do
    let t (a : ByteArray) := s!"{a}"
    let on (what : String) (f : Nat → ByteArray → ByteArray) : IO Unit :=
      line s!"bytes {n} {what}" ((idxs n).map fun i => both (fun _ => bytes n) t (f i))
    let a := bytes n
    line s!"bytes {n} get" ((idxs n).map fun i => s!"{a.get! i} {a[i]?} {a.data[i]?}")
    on "set!" fun i a => a.set! i 9
    on "push" fun i a => a.push i.toUInt8
    on "append" fun i a => a ++ bytes (i % 11)
    on "append self" fun _ a => a ++ a
    -- (`copySlice`, and `extract` by it, end the program for a number of 2^64 or more: `byte_array_too_long.lean`)
    let w (i : Nat) := min i (2 ^ 64 - 1)
    on "copySlice of itself" fun i a => a.copySlice (w i) a (w (i + 1)) 3
    for j in idxs n do
      on s!"extract to {j}" fun i a => a.extract (w i) (w j)
      line s!"bytes {n} foldl to {j}" ((idxs n).map fun i => s!"{a.foldl (init := 0) (fun s x => s * 3 + x.toNat) i j}")
      for k in [0, 1, 3, 2^32, 2^63, 2^64 - 1] do
        for exact in [false, true] do
          on s!"copySlice to {j} of {k} {exact}" fun i a => (bytes 6).copySlice (w i) a (w j) k exact
          on s!"copySlice from {j} of {k} {exact}" fun i a => (bytes 6).copySlice (w j) a (w i) k exact
    line s!"bytes {n} whole" [s!"{a.size}", s!"{a.usize}", s!"{a.hash}", s!"{a.toList}", s!"{a.data}", s!"{a == bytes n}", s!"{a == a.push 1}", s!"{a.isEmpty}",
      s!"{a.toUInt64LE!}", s!"{a.toUInt64BE!}", s!"{a.validateUTF8}", s!"{(ByteArray.mk a.data) == a}", s!"{a.foldl (init := 0) (fun s x => s + x.toNat)}"]
  for n in sizes do
    let t (a : FloatArray) := s!"{a.data}"
    let on (what : String) (f : Nat → FloatArray → FloatArray) : IO Unit :=
      line s!"floats {n} {what}" ((idxs n).map fun i => both (fun _ => floats n) t (f i))
    let a := floats n
    line s!"floats {n} get" ((idxs n).map fun i => s!"{a.get! i} {a[i]?} {a.data[i]?}")
    on "set!" fun i a => a.set! i (0.0 / 0.0)
    on "push" fun i a => a.push i.toFloat
    for j in idxs n do
      line s!"floats {n} foldl to {j}" ((idxs n).map fun i => s!"{a.foldl (init := 1) (fun s x => s * 3 + x) i j}")
    line s!"floats {n} whole" [s!"{a.size}", s!"{a.usize}", s!"{a.data}", s!"{a.isEmpty}", s!"{(FloatArray.mk a.data).data == a.data}"]
  for c in [0, 1, 7, 1000] do
    IO.println s!"capacity {c}: {(Array.emptyWithCapacity c : Array Nat).push 1} {(ByteArray.emptyWithCapacity c).push 1} {((FloatArray.emptyWithCapacity c).push 1).data}"
  IO.println s!"{(Array.range 0)} {Array.range 3} {Array.replicate 0 1} {Array.replicate 3 "x"} {#[1, 2].toList} {(#[] : Array Nat).back!} {(#[] : Array Nat)[0]!}"

/-- The messages of the panics, then what the operations gave. -/
def inChild (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args, env := #[("LEAN_BACKTRACE", "0")] }
  IO.print s!"exit code {out.exitCode}\n{out.stderr}{out.stdout}"

def main (args : List String) : IO Unit :=
  if args == ["operations"] then operations else inChild #["operations"]

#eval show IO Unit from do
  unless (← IO.getEnv "LEAN_BACKTRACE") == some "0" do
    inChild #["--run", "array_boundaries.lean", "operations"]
