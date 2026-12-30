import Lean

/-!
Adversarial IR test (spec 046 FR10): calls in tail position with arguments of every shape. A platform's C compilers pass the first few in registers, which ones by the
argument's kind (on Windows by its number), and the rest on the stack. Two functions call each other, each with other arguments than the other one: in registers of the other
kind, narrower and wider ones, more and fewer. Each computes with all that it was given, so an argument that got lost shows in the result. And closures that call each
other, where the call goes by way of `lean_apply_<n>`.

As a program it runs those that stock Lean's program runs in constant stack once more, 300,000 turns with a stack of one MiB. (Up to 1.28.0 slean's ended with a stack overflow on
Windows and on ARM64 for each of them, and on x86-64 Linux where a function has more than six arguments.)
-/

open Lean

/-- A type whose values are made of a word's bits, and give some. -/
class Word (α : Type) where
  of : UInt64 → α
  bits : α → UInt64

@[inline] instance : Word UInt8 := ⟨(·.toUInt8), (·.toUInt64)⟩
@[inline] instance : Word UInt16 := ⟨(·.toUInt16), (·.toUInt64)⟩
@[inline] instance : Word UInt32 := ⟨(·.toUInt32), (·.toUInt64)⟩
@[inline] instance : Word UInt64 := ⟨id, id⟩
@[inline] instance : Word USize := ⟨(·.toUSize), (·.toUInt64)⟩
@[inline] instance : Word Float := ⟨fun n => (n % 1000).toFloat, (·.toUInt64)⟩
@[inline] instance : Word Float32 := ⟨fun n => (n % 1000).toFloat32, (·.toUInt64)⟩
/-- An object that nobody else has: the call gives it away. -/
@[inline] instance : Word (Array UInt64) := ⟨fun n => #[n], fun a => a[0]!⟩

/-- `both p q : As ; Bs`: `p`, with arguments of the types `As` between a counter and a sum, and `q`, with `Bs`, call each other. `p.run` begins with `p`. -/
macro "both " p:ident q:ident " : " as:term:max* " ; " bs:term:max* : command => do
  let one (me other : Ident) (mine its : TSyntaxArray `term) (k : Nat) := do
    let xs := (Array.range mine.size).map fun i => mkIdent (.mkSimple s!"x{i}")
    let mut sum ← `(n)
    for x in xs, i in [0:xs.size] do sum ← `($sum + $(quote (2 * i + k)) * Word.bits $x)
    let next ← (Array.range its.size).mapM fun i => `(Word.of (s * $(quote (i + k))))
    `(@[noinline] partial def $me (n : UInt64) $[($xs : $mine)]* (acc : UInt64) : UInt64 :=
        if n == 0 then acc else let s := $sum; $other (n - 1) $next* (acc * 31 + s))
  let first ← (Array.range as.size).mapM fun i => `(Word.of $(quote (i + 1)))
  `(mutual $(← one p q as bs 3) $(← one q p bs as 5) end
    def $(mkIdent (p.getId ++ `run)) (n : UInt64) : UInt64 := $p n $first* 1)

-- as many as there are registers, and fewer
both none none' : ;
both two two' : UInt64 UInt64 ; UInt64 UInt64
both small small' : UInt8 UInt32 ; UInt16 UInt64
both widths widths' : UInt8 UInt16 UInt32 ; UInt64 USize UInt64
both four four' : UInt64 UInt64 UInt64 UInt64 ; UInt64 UInt64 UInt64 UInt64
-- a float where the other one has an integer
both floats floats' : Float Float ; Float Float
both crossed crossed' : Float UInt64 ; UInt64 Float
both crossedSmall crossedSmall' : Float32 UInt64 ; Float Float32
-- objects
both objects objects' : (Array UInt64) (Array UInt64) ; (Array UInt64) (Array UInt64)
-- some of them on the stack
both six six' : UInt64 UInt64 UInt64 UInt64 UInt64 UInt64 ; UInt64 UInt64 UInt64 UInt64 UInt64 UInt64
both eight eight' : UInt64 UInt64 UInt64 UInt64 UInt64 UInt64 UInt64 UInt64 ; UInt64 UInt64 UInt64 UInt64 UInt64 UInt64 UInt64 UInt64
both eightSmall eightSmall' : UInt8 UInt16 UInt32 UInt8 UInt64 UInt8 UInt8 UInt16 ; UInt64 UInt8 UInt8 UInt8 UInt32 UInt16 UInt64 UInt8
both fourteen fourteen' : UInt8 UInt8 UInt8 UInt8 UInt8 UInt8 UInt8 UInt8 UInt8 UInt8 UInt8 UInt8 UInt8 UInt8 ;
  UInt8 UInt16 UInt8 UInt16 UInt8 UInt16 UInt8 UInt16 UInt8 UInt16 UInt8 UInt16 UInt8 UInt16
both tenFloats tenFloats' : Float Float Float Float Float Float Float Float Float Float ; Float Float Float Float Float Float Float Float Float Float
both mixed mixed' : Float UInt64 Float32 UInt8 Float UInt64 Float UInt16 UInt64 Float ; UInt64 Float UInt8 Float32 UInt64 Float Float Float UInt32 UInt64
both manyObjects manyObjects' : (Array UInt64) (Array UInt64) (Array UInt64) (Array UInt64) (Array UInt64) (Array UInt64) ;
  (Array UInt64) (Array UInt64) (Array UInt64) (Array UInt64) (Array UInt64) (Array UInt64)
-- more of them than the other one has
both more more' : UInt64 ; UInt64 UInt64 UInt64 UInt64 UInt64 UInt64 UInt64 UInt64
both moreFloats moreFloats' : UInt64 UInt64 UInt64 UInt64 UInt64 UInt64 ; Float

/-- `chain c s : n`: `c` calls the closure that it's given with `n` arguments; that's `s`, which lacks these, and calls `c` with a closure of itself. -/
macro "chain " c:ident s:ident " : " n:num : command => do
  let xs := (Array.range n.getNat).map fun i => mkIdent (.mkSimple s!"x{i}")
  let f ← xs.foldrM (fun _ t => `(UInt64 → $t)) (← `(Nat))
  let args ← (Array.range xs.size).mapM fun i => `(acc % $(quote (i + 7)))
  let mut sum ← `(acc * 31)
  for x in xs, i in [0:xs.size] do sum ← `($sum + $(quote (i + 2)) * $x)
  `(mutual
    @[noinline] partial def $c (k acc : UInt64) (f : $f) : Nat := if k == 0 then acc.toNat else f $args*
    @[noinline] partial def $s (k acc : UInt64) $[($xs : UInt64)]* : Nat := $c (k - 1) $sum ($s (k - 1) (acc + 1))
    end
    def $(mkIdent (c.getId ++ `run)) (n : UInt64) : UInt64 := ($c n 1 ($s n 2)).toUInt64)

chain one one' : 1
chain three three' : 3
chain five five' : 5
chain nine nine' : 9
chain seventeen seventeen' : 17

mutual
/-- A closure's call from a function whose own first argument is a float. -/
@[noinline] partial def floatThen (x : Float) (k : UInt64) (f : UInt64 → Float → Nat) : Nat :=
  if k == 0 then x.toUInt64.toNat else f (k * 3) (x + 1.5)
@[noinline] partial def thenFloat (k y : UInt64) (x : Float) : Nat :=
  floatThen (x - 0.5 + (y % 3).toFloat) (k - 1) (thenFloat (k - 1))
end

/-- A computation that hands its result to whoever is next. -/
def Next (α : Type) := (α → UInt64 → Nat) → UInt64 → Nat
@[noinline] def Next.pure (a : α) : Next α := fun k s => k a s
@[noinline] def Next.bind (x : Next α) (f : α → Next β) : Next β := fun k s => x (fun a s => f a k s) s
@[noinline] def tick : Next Unit := fun k s => k () (s * 3 + 1)
@[noinline] partial def loop (n : UInt64) : Next Unit := if n == 0 then .pure () else tick.bind fun _ => loop (n - 1)

/-- Each by its name, and whether stock Lean's program runs it in constant stack on every platform. (None of those that go by a closure: up to Lean 4.35 `lean_apply_<n>` frees it
after the call.) -/
def shapes : List (String × Bool × (UInt64 → UInt64)) :=
  [("none", true, none.run), ("two", true, two.run), ("small", true, small.run), ("widths", true, widths.run), ("four", true, four.run),
   ("floats", true, floats.run), ("crossed", true, crossed.run), ("crossedSmall", true, crossedSmall.run), ("objects", false, objects.run),
   ("six", true, six.run), ("eight", true, eight.run), ("eightSmall", true, eightSmall.run), ("fourteen", false, fourteen.run),
   ("tenFloats", false, tenFloats.run), ("mixed", false, mixed.run), ("manyObjects", false, manyObjects.run), ("more", true, more.run),
   ("moreFloats", true, moreFloats.run),
   ("one", false, one.run), ("three", false, three.run), ("five", false, five.run), ("nine", false, nine.run), ("seventeen", false, seventeen.run),
   ("floatThen", false, fun n => (floatThen 0.5 n (thenFloat n)).toUInt64), ("next", false, fun n => (loop n (fun _ s => s.toNat) 7).toUInt64)]

def all (n : UInt64) : IO Unit := do
  for (name, _, run) in shapes do IO.println s!"{name}: {run 0} {run 1} {run 2} {run n}"

#eval all 5000

/-- What a new process of this program says, which has these arguments and a stack of one MiB, and how it ends. -/
def ends (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args, env := #[("LEAN_STACK_SIZE_KB", some "1024")] }
  return s!"{args}: {out.exitCode} {out.stdout}{out.stderr}"

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    all 5000
    for (name, isConstant, _) in shapes do if isConstant then IO.print (← ends #[name])
  else
    for (name, _, run) in shapes do if args.contains name then IO.println s!"{run 300000}"
