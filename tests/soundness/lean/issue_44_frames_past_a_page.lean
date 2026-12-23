-- #44, the reporter's file, run in a process of its own: a recursion that is too deep for its thread's stack, in a
-- function whose frame is larger than the page below it that nobody may touch. slean 1.10.0's compiled code stepped over
-- that page and wrote into an array that the recursion has nothing to do with, and `False` needed no axiom.
-- skip-leanchecker
/-! The process must not accept the file: stock Lean refuses it, and slean, whose compiled code takes more of the stack,
ends with the report that the stack is used up. -/

def theFile : String := r##"/-! slean 1.10.0's just-in-time compiler makes functions without stack probes. The frame of `deep` below is about 78 kB, larger than
the guard page of 4 kB below a thread's stack. So a recursion that is too deep steps over the guard and goes on writing into the memory below. -/

set_option linter.deprecated false -- Lean 4.33.1 has only the old names of `if_neg` and a few others

/-! ## A recursion with a large stack frame -/

/-- Never called, but in the compiled code of `deep` each of its 256 calls has its own place for 34 arguments: 256 * 34 * 8 bytes. -/
@[noinline] def h (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 : Nat) : Nat :=
  a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19 + a20 + a21 + a22 + a23 + a24 + a25 + a26 + a27 + a28 + a29 + a30 + a31 + a32 + a33
@[inline] def k0 (x : Nat) : Nat := h x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x
@[inline] def k1 (x : Nat) : Nat := k0 (k0 x)
@[inline] def k2 (x : Nat) : Nat := k1 (k1 x)
@[inline] def k3 (x : Nat) : Nat := k2 (k2 x)
@[inline] def k4 (x : Nat) : Nat := k3 (k3 x)
@[inline] def k5 (x : Nat) : Nat := k4 (k4 x)
@[inline] def k6 (x : Nat) : Nat := k5 (k5 x)
@[inline] def k7 (x : Nat) : Nat := k6 (k6 x)
@[inline] def k8 (x : Nat) : Nat := k7 (k7 x)
/-- `n + k`, unless `k` is 77777. -/
@[noinline] def deep (n k : Nat) : Nat := match n with
  | 0 => k
  | n + 1 => if k == 77777 then k8 k else deep n k + 1

/-! ## An array of zeros below the stack of a new thread -/

/-- Are the `n` bytes from `i` on all 0? -/
def clean (a : ByteArray) (i : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => a.get! (i + n) == 0 && clean a i n
/-- Are the last `20 * r` bytes all 0? -/
@[noinline] def check (a : ByteArray) (r : Nat) : Bool := clean a (a.size - 20 * r) (20 * r)
/-- The recursion needs about 20 MB more than the 1 GB of the thread's stack, so it ends in the middle of the 42 MB of `a`.
It has nothing to do with `a`, so `a` must still be all 0. -/
@[noinline] def after (a : ByteArray) : Bool := check a (deep 15500 5)
/-- `b` is in use elsewhere, so `set!` makes a copy. The copy is new and lies directly below the thread's stack. -/
@[noinline] def run (b : ByteArray) : Bool := after (b.set! 0 0)

/-- Arrays without contents, one for each size in megabytes. They fill the free places in the address space. -/
@[noinline] def hold : List Nat → List ByteArray
  | [] => []
  | m :: l => ByteArray.emptyWithCapacity (1000000 * m) :: hold l
/-- Every second one. -/
@[noinline] def half : List ByteArray → List ByteArray
  | _ :: b :: l => b :: half l
  | _ => []
/-- `n` times `m`. -/
def rep (m : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => m :: rep m n
/-- Leaves `n` free places of 36 MB for the small blocks that threads ask for. Otherwise one of them could get between stack and copy. -/
@[noinline] def holes (n : Nat) : List ByteArray := half (hold (rep 36 (2 * n)))
@[noinline] def wait : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => wait n (x * 3 % 1000003)
/-- The result of `t`. The other arguments only keep `l` and `m` in use until `t` has ended. -/
@[noinline] def join (t : Task Bool) (w : Nat) (l m : List ByteArray) : Bool := t.get || (w == 1000004 || l.length == 77 || m.length == 77)
/-- Runs `f b` in a thread of its own. -/
@[noinline] def go (f : ByteArray → Bool) (w : Nat) (l m : List ByteArray) (b : ByteArray) : Bool :=
  let t := Task.spawn (prio := .dedicated) fun _ => f b
  join t (wait w 1) l m

/-- Is an array of zeros still all 0 after a recursion that has nothing to do with it? `true` by `ok_eq`; slean computes `false`. -/
def ok : Bool :=
  let b : ByteArray := ⟨Array.replicate 42000000 0⟩
  let l := hold [1073, 1073, 1073, 512, 512, 256, 256, 128, 128, 128, 64, 64, 64, 64, 40, 39, 38, 37]
  go run 3000000 l (holes 16) b

/-! ## The right value, proved -/

theorem clean_eq (a : ByteArray) (h : ∀ i, a.get! i = 0) (i n : Nat) : clean a i n = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [clean, h, ih]
theorem zeros (n i : Nat) : ((⟨Array.replicate n 0⟩ : ByteArray).set! 0 0).get! i = 0 := by
  show ((Array.replicate n (0 : UInt8)).set! 0 0)[i]! = 0
  by_cases h : i < n <;> simp [h] <;> rfl
theorem run_eq (n : Nat) : run ⟨Array.replicate n 0⟩ = true := clean_eq _ (zeros n) _ _
theorem join_eq (t : Task Bool) (w : Nat) (l m : List ByteArray) (h : t.get = true) : join t w l m = true := by
  unfold join; rw [h]; exact Bool.true_or _
theorem go_eq (f : ByteArray → Bool) (w : Nat) (l m : List ByteArray) (b : ByteArray) (h : f b = true) : go f w l m b = true := join_eq _ _ _ _ h
theorem ok_eq : ok = true := go_eq run _ _ _ _ (run_eq _)

/-! ## An array index that is 0 by proof -/

/-- 0 by `idx_eq`; slean computes `i`. -/
@[noinline] def idx (i : USize) : USize := if ok then 0 else i
theorem idx_eq (i : USize) : idx i = 0 := if_pos ok_eq
theorem idx_lt (a : ByteArray) (h : 0 < a.size) (i : USize) : (idx i).toNat < a.size := by rw [idx_eq]; exact h

/-- Reads byte `i`, counted from the array's first. By `idx_eq` it reads byte 0. -/
@[noinline] def byte (a : ByteArray) (i : USize) : UInt8 := if h : 0 < a.size then a.uget (idx i) (idx_lt a h i) else 0
/-- Writes byte `i`. By `idx_eq` it writes byte 0. -/
@[noinline] def setByte (a : ByteArray) (i : USize) (v : UInt8) : ByteArray := if h : 0 < a.size then a.uset (idx i) v (idx_lt a h i) else a
/-- The 8 bytes from `i` on, as a number. -/
@[noinline] def word (a : ByteArray) (i : USize) : UInt64 :=
  let b (k : USize) (shift : UInt64) := (byte a (i + k)).toUInt64 <<< shift
  b 0 0 ||| b 1 8 ||| b 2 16 ||| b 3 24 ||| b 4 32 ||| b 5 40 ||| b 6 48 ||| b 7 56

/-! ## A string and a true statement about it -/

def pair (x : String) (h : x ≠ "baaaaaaaaaaaaaaa") : { _y : String // x ≠ "baaaaaaaaaaaaaaa" } := ⟨x, h⟩
/-- Its type, `{ _y // "aaaaaaaaaaaaaaaa" ≠ "baaaaaaaaaaaaaaa" }`, and its compiled code share one string object. -/
def c := pair "aaaaaaaaaaaaaaaa" (by decide)

/-! ## With `idx i = i`: change one letter of that string -/

/-- An array of one byte with room for `n`. For 48 its object is as large as a `Rec`, so slean puts them side by side. -/
@[noinline] def array (n : Nat) : ByteArray := (ByteArray.emptyWithCapacity n).push 0
structure Rec where (a1 a2 a3 a4 a5 a6 : ByteArray) (s : String) (tag : UInt64)
/-- An object that holds the address of `a` six times, the address of `s`, and a number of its own. -/
@[noinline] def record (a : ByteArray) (s : String) (tag : UInt64) : Rec := ⟨a, a, a, a, a, a, s, tag⟩
/-- Looks for the `Rec` with number `tag` from byte `i` on, `n` times 8 bytes far: the addresses of `a` and of the string, or 0.
The number tells it from the records of earlier tries, which hold other arrays. -/
def search (a : ByteArray) (tag : UInt64) (i : USize) : Nat → UInt64 × UInt64
  | 0 => (0, 0)
  | n + 1 =>
    let p := word a i
    if p > 0xffffffff && word a (i + 8) == p && word a (i + 16) == p && word a (i + 24) == p && word a (i + 32) == p
        && word a (i + 40) == p && word a (i + 56) == tag
    then (p, word a (i + 48)) else search a tag (i + 8) n
/-- The test of `r.s` comes last, so that `r` still exists during the search. -/
@[noinline] def look (a : ByteArray) (r : Rec) : UInt64 × UInt64 :=
  let found := search a r.tag 0 50
  if r.s.isEmpty then (0, 0) else found

/-- Changes the first "a" of `s` to "b". `old` keeps the records of earlier tries, so that each try gets other memory. -/
def change (s : String) (n : Nat) : Nat → List Rec → String
  | 0, _ => "not found, nothing changed"
  | t + 1, old =>
    let a := array n
    let tag := 0x1234567800000000 + t.toUInt64
    let (p, q) := look a (record a s tag)
    -- the bytes of an array begin 24 after its address, those of a string 32 after its address
    let i := (q + 32 - (p + 24)).toUSize
    -- Before the only write: is it the string (its size with the final 0, its first 8 letters), and does nobody else hold `a`
    -- (its header is that of a new array)? Otherwise `uset` would write to a copy.
    if p != 0 && word a (i - 24) == 17 && word a i == 0x6161616161616161 && word a (0 - 24) == word (array n) (0 - 24)
    then "first letter now " ++ toString (Char.ofNat (byte (setByte a i 98) i).toNat)
    else change s n t (record a s 0 :: old)

#eval if ok then "ok is true, nothing to do" else "ok is false, " ++ change c.1 48 1000 []

/-! ## The type of `c` is another one now -/

#check c
theorem boom : False := c.2 rfl
theorem uses : False := boom

#print axioms boom
#print axioms uses
#print axioms idx_lt
#print axioms change
"##

#eval show IO Unit from IO.FS.withTempDir fun dir => do
  let file := dir / "Boom.lean"
  IO.FS.writeFile file theFile
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #[file.toString] }
  let said (what : String) : Bool := (out.stdout.splitOn what).length > 1
  IO.println s!"accepted: {out.exitCode == 0}, a wrong value: {said "ok is false"}, without an axiom: {said "'boom' does not depend"}"
