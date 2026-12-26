/-!
Adversarial IR test (spec 006 FR16, spec 015 FR112): functions with more values at once than the machine has registers, so that compiled code
keeps some of them in its stack frame and moves them between the instructions: across calls, in loops within loops, on ways that part and meet
again, in functions that call themselves, with words of each width, floating-point numbers, objects and what is held by closures among them.
Every value comes from `id'`, so that nothing is computed beforehand, and each result depends on all of them.
-/

@[noinline] def id' (x : α) : α := x

@[noinline] def mix (h x : UInt64) : UInt64 := (h ^^^ x) * 1099511628211 + (h >>> (29 : UInt64))

/-- Twenty words, across calls and a way that uses other ones than the next. -/
@[noinline] def words (a b c d e f : UInt64) : UInt64 := Id.run do
  let g := a * 3 + 1; let h := b ^^^ c; let i := c + d; let j := d - e; let k := e * f; let l := f >>> 3
  let m := g + h; let n := i ^^^ j; let o := k - l; let p := a &&& n; let q := b ||| o; let r := c + p; let s := d ^^^ q; let t := e + r
  let mut out := mix a b
  if out &&& 1 == 1 then out := mix out (mix g t) else out := mix (mix h s) out
  if out &&& 2 == 2 then out := mix (mix i r) (mix j q) + t
  if out &&& 4 == 4 then out := out + k * l else out := out ^^^ (m - n)
  for x in [o, p, q, r, s, t] do
    if x > out then out := mix out x else out := mix x out - g
  return [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t].foldl mix out

/-- Loops within loops, each with its own state and that of the ones around it. -/
@[noinline] def loops (n : Nat) (seed : UInt64) : UInt64 × UInt32 × UInt8 × Nat := Id.run do
  let mut (a, b, c, d) := (seed, seed.toUInt32, seed.toUInt8, n)
  let mut (e, f, g, h) := (seed * 7, seed + 9, seed >>> 5, seed ^^^ 0xff)
  for i in [0:n] do
    let (x, y) := (e + f, g ^^^ h)
    for j in [i:n] do
      a := mix a (x + j.toUInt64)
      if a &&& 3 == 0 then
        b := b * 31 + a.toUInt32
        e := e + b.toUInt64
      else
        c := c + a.toUInt8
        f := f ^^^ y
      for k in [0:3] do
        g := g + e * k.toUInt64 + d.toUInt64
        d := d + (g &&& 7).toNat
        if g % 5 == 0 then h := mix h f
    if x > y then (e, f, g, h) := (h, g, f, e)
  return (mix (mix a e) (mix f (mix g h)), b, c, d)

/-- Values that live across the calls to itself. -/
partial def tree (depth : Nat) (a b c d e f g h : UInt64) : UInt64 :=
  if depth == 0 then mix (mix (mix a b) (mix c d)) (mix (mix e f) (mix g h)) else
    let i := a + b; let j := c ^^^ d; let k := e * f; let l := g - h
    let left := tree (depth - 1) b c d e f g h i
    let right := tree (depth - 1) (j + left) k l a (i ^^^ e) f (g + left) h
    mix (mix left right) (mix (a + i) (mix (j ^^^ k) (l + c + d)))

/-- Words, numbers with a point and objects in one function. -/
@[noinline] def kinds (a b : Nat) (x y : Float) (s : String) (l : List Nat) (o : Option UInt64) : String := Id.run do
  let c := a * b + 1; let d := a - b; let z := x * y + 0.5; let w := x - y; let u := a.toUInt64; let v := b.toUInt8
  let t := s ++ toString c; let m := d :: l; let r := l.map (· + c)
  let mut out := s!"{t} {z} {w}"
  if z > w then out := out ++ s!" {m.length + d} {u + v.toUInt64}" else out := s!"{r} " ++ out
  for i in m do
    if i % 2 == 0 then out := out.push '.' else out := out ++ t.take 1
    if let some k := o then out := out ++ s!"{k + u}"
  return s!"{out} {a} {b} {x} {y} {s} {l} {o} {c} {d} {z} {w} {u} {v} {t} {m} {r}"

/-- What a closure holds, and what is around the calls of it. -/
@[noinline] def held (f : UInt64 → UInt64 → UInt64) (a b c d : UInt64) : UInt64 :=
  let e := f a b; let g := f c d; let h := f e a; let i := f g b; let j := f h c; let k := f i d
  let l := f (a + j) (b + k); let m := f (c ^^^ e) (d ^^^ g); let n := f (h - l) (i - m)
  mix (mix (mix a b) (mix c d)) (mix (mix (mix e g) (mix h i)) (mix (mix j k) (mix l (mix m n))))

@[noinline] def twelve (f : UInt64) (a b c d e g h i j k l m : UInt64) : UInt64 × UInt64 :=
  let x := words a b c d e g
  let y := words h i j k l m
  (mix (mix (mix a b) (mix c d)) (mix (mix e g) (mix h x)), mix (mix (mix i j) (mix k l)) (mix m (mix f y)))

def main : IO Unit := do
  let ws : List UInt64 := id' [0, 1, 2, 7, 0x7fffffff, 0x100000000, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0x0123456789abcdef]
  for a in ws do
    let b := id' (a * 5 + 3)
    IO.println s!"{words a b (a + b) (b - a) (a ^^^ 1) (b * b)} {words b a b a b a}"
    IO.println s!"{loops 9 a} {loops 1 b} {loops 0 a}"
    IO.println s!"{tree 6 a b (a + 1) (b + 1) (a * 3) (b * 3) (a >>> 1) (b >>> 1)}"
    IO.println s!"{held (fun x y => mix (x + a) (y * b)) a b 3 4} {twelve a 1 2 3 4 5 6 7 8 9 10 a b}"
  IO.println (kinds (id' 7) 3 1.5 (-2.25) "text" [1, 2, 3] (some 5))
  IO.println (kinds (id' 100000000000000000000) 9 0.25 8 "ü" [] none)
  IO.println (kinds (id' 0) 0 (0 / 0) 1 "" [4, 4] (some 0xffffffffffffffff))
