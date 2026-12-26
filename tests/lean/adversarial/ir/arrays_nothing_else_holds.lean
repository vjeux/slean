/-!
Adversarial IR test (spec 006 FR16, spec 015 FR116, spec 048 FR18): arrays changed in place where nothing else
holds them. Compiled code doesn't ask at such a change whether the array has to be copied first; where something
else may hold it, it must. So each function here has several changes in a row, and something that keeps the
array, or hands it to somebody who may, between two of them: a copy in a pair or a list, a closure, a reference
that threads share, a caller's own copy, one of two ways into a loop. What was kept must stay as it was.
-/

@[noinline] def both {A : Type} (a : A) : A × A := (a, a)
@[noinline] def keep {A : Type} (a : A) : Unit → A := fun _ => a
@[noinline] def total (a : Array Nat) : Nat := a.foldl (· * 3 + ·) 1

/-! Straight on: one change after another, reads between them; and with the array kept behind the first. -/

@[noinline] def quarter (s : Vector UInt32 16) (a b c d : Fin 16) : Vector UInt32 16 :=
  let s := s.set a (s[a] + s[b])
  let s := s.set d ((s[d] ^^^ s[a]) <<< 16 ||| (s[d] ^^^ s[a]) >>> 16)
  let s := s.set c (s[c] + s[d])
  s.set b ((s[b] ^^^ s[c]) <<< 12 ||| (s[b] ^^^ s[c]) >>> 20)
@[noinline] def straight (n : Nat) (a : Array Nat) : List (Array Nat) :=
  let a := a.push n
  let b := a.set! 0 (n + 1)
  let b := b.set! 1 (b[0]! + b[2]!)
  let (c, d) := both (b.swapIfInBounds 0 2)
  let c := c.set! 2 77
  let e := keep c
  let c := (c.push 5).set! 0 (c[1]! * 2)
  let c := c.pop.setIfInBounds 100 3
  [a, b, c, d, e ()]
@[noinline] def numbers (n : Nat) (b : ByteArray) (f : FloatArray) : List ByteArray × List FloatArray :=
  let b := b.push n.toUInt8
  let c := b.set! 0 (b.get! 1 + 1)
  let d := (c.set! 1 (c.get! 0 * 3)).push 9
  let e := d.set! 50 1
  let g := (f.push n.toFloat).set! 0 0.5
  let h := (g.set! 1 (g.get! 0 + 1)).push 2.5
  ([b, c, d, e], [f, g, h.set! 2 8])

/-! In a loop that two ways lead into: with the function's own array, and with one that the caller keeps. -/

@[noinline] def turns (n : Nat) (mine : Bool) (yours : Array Nat) : Array Nat := Id.run do
  let mut a := if mine then Array.replicate 5 n else yours
  for i in [0:n] do
    a := a.setIfInBounds (i % 6) (a[(i + 1) % 5]! + i)
    a := a.swapIfInBounds (i % 5) ((i * 3) % 7)
    if i % 4 == 3 then a := a.push i
  return a
@[noinline] def history (n : Nat) (a : Array String) : Array (Array String) := Id.run do
  let mut a := a
  let mut all := #[]
  for i in [0:n] do
    a := a.set! (i % 4) (a[(i + 1) % 4]! ++ toString i)
    if i % 3 == 1 then all := all.push a
    a := a.modify (i % 3) (·.push '!')
  return all.push a

/-! In a reference that threads share: an array with one holder that threads may see is no array of one's own. -/

@[noinline] def fill (r : IO.Ref (Array (Array Nat))) (k : Nat) : IO Unit := do
  for i in [0:200] do
    r.modify fun a =>
      let row := (Array.range (i % 4)).push k |>.swapIfInBounds 0 1
      let a := a.push row
      a.swapIfInBounds (i * 7 % a.size) (i % 5)

def main : IO Unit := do
  let mut s : Vector UInt32 16 := Vector.ofFn fun i => i.val.toUInt32 * 0x9e3779b9
  let start := s
  for _ in [0:10] do
    s := quarter (quarter s 0 4 8 12) 1 5 9 13
  IO.println s!"{s.toArray}\n{start.toArray}"
  for n in [0, 1, 3, 2 ^ 63 - 1, 2 ^ 64] do
    let a := #[n, 2, 3]
    IO.println s!"{straight n a} {a}"
    let (b, f) := (ByteArray.mk #[250, 251], FloatArray.mk #[1.5])
    let (bs, fs) := numbers n b f
    IO.println s!"{bs.map (·.data)} {fs.map (·.data)} {b.data} {f.data}"
  for n in [0, 1, 6, 23] do
    let yours := #[n, n + 1, 2, 3, 4]
    IO.println s!"{turns n true yours} {turns n false yours} {yours}"
    let names := #["a", "b", "c", "d"]
    IO.println s!"{history n names} {names}"
  let r ← IO.mkRef #[]
  let tasks ← (List.range 8).mapM fun k => IO.asTask (fill r k)
  for t in tasks do
    let _ ← IO.ofExcept t.get
  let a ← r.get
  -- (in whatever order the threads came)
  IO.println s!"{a.size} {a.foldl (fun n row => n + total row) 0}"
