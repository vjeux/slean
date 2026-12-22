/-!
Adversarial IR test (spec 006 FR16, spec 015 FR23, FR69): an array of scalar structures deep inside
nested pairs. An executable may keep such an array's elements in one block, if every place the array
reaches agrees; the deeper the pairs around it, the further an analysis must follow it, and one that
stops early lets two places disagree, which reads zeros. Here chains of functions each wrap the
array of the one before in one more pair (each function with ten other branches, so none is
inlined). Each chain has a structure of its own, so that what one does to its array decides nothing
for another: `a`, 7 pairs, and `b`, 12, read directly; `c`, 9, read by a function that a closure
holds; `d`, 8, updated in place and read again.
-/

structure A where
  x : Float
  y : Float
  deriving Inhabited
@[noinline] def aMake (n : Nat) : Array A := Id.run do
  let mut a := Array.mkEmpty n
  for i in [0:n] do a := a.push ⟨i.toFloat, 0.5⟩
  return a
mutual
def a01 (k : Nat) : (((((((Array A × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (a02 k, 1) else
  if k == 200 then (a02 k, 2) else
  if k == 300 then (a02 k, 3) else
  if k == 400 then (a02 k, 4) else
  if k == 500 then (a02 k, 5) else
  if k == 600 then (a02 k, 6) else
  if k == 700 then (a02 k, 7) else
  if k == 800 then (a02 k, 8) else
  if k == 900 then (a02 k, 9) else
  if k == 1000 then (a02 k, 10) else
  (a02 k, k + 1)
def a02 (k : Nat) : ((((((Array A × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (a03 k, 1) else
  if k == 200 then (a03 k, 2) else
  if k == 300 then (a03 k, 3) else
  if k == 400 then (a03 k, 4) else
  if k == 500 then (a03 k, 5) else
  if k == 600 then (a03 k, 6) else
  if k == 700 then (a03 k, 7) else
  if k == 800 then (a03 k, 8) else
  if k == 900 then (a03 k, 9) else
  if k == 1000 then (a03 k, 10) else
  (a03 k, k + 2)
def a03 (k : Nat) : (((((Array A × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (a04 k, 1) else
  if k == 200 then (a04 k, 2) else
  if k == 300 then (a04 k, 3) else
  if k == 400 then (a04 k, 4) else
  if k == 500 then (a04 k, 5) else
  if k == 600 then (a04 k, 6) else
  if k == 700 then (a04 k, 7) else
  if k == 800 then (a04 k, 8) else
  if k == 900 then (a04 k, 9) else
  if k == 1000 then (a04 k, 10) else
  (a04 k, k + 3)
def a04 (k : Nat) : ((((Array A × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (a05 k, 1) else
  if k == 200 then (a05 k, 2) else
  if k == 300 then (a05 k, 3) else
  if k == 400 then (a05 k, 4) else
  if k == 500 then (a05 k, 5) else
  if k == 600 then (a05 k, 6) else
  if k == 700 then (a05 k, 7) else
  if k == 800 then (a05 k, 8) else
  if k == 900 then (a05 k, 9) else
  if k == 1000 then (a05 k, 10) else
  (a05 k, k + 4)
def a05 (k : Nat) : (((Array A × Nat) × Nat) × Nat) :=
  if k == 100 then (a06 k, 1) else
  if k == 200 then (a06 k, 2) else
  if k == 300 then (a06 k, 3) else
  if k == 400 then (a06 k, 4) else
  if k == 500 then (a06 k, 5) else
  if k == 600 then (a06 k, 6) else
  if k == 700 then (a06 k, 7) else
  if k == 800 then (a06 k, 8) else
  if k == 900 then (a06 k, 9) else
  if k == 1000 then (a06 k, 10) else
  (a06 k, k + 5)
def a06 (k : Nat) : ((Array A × Nat) × Nat) :=
  if k == 100 then (a07 k, 1) else
  if k == 200 then (a07 k, 2) else
  if k == 300 then (a07 k, 3) else
  if k == 400 then (a07 k, 4) else
  if k == 500 then (a07 k, 5) else
  if k == 600 then (a07 k, 6) else
  if k == 700 then (a07 k, 7) else
  if k == 800 then (a07 k, 8) else
  if k == 900 then (a07 k, 9) else
  if k == 1000 then (a07 k, 10) else
  (a07 k, k + 6)
def a07 (k : Nat) : (Array A × Nat) :=
  if k == 100 then (aMake (k + 3), 1) else
  if k == 200 then (aMake (k + 3), 2) else
  if k == 300 then (aMake (k + 3), 3) else
  if k == 400 then (aMake (k + 3), 4) else
  if k == 500 then (aMake (k + 3), 5) else
  if k == 600 then (aMake (k + 3), 6) else
  if k == 700 then (aMake (k + 3), 7) else
  if k == 800 then (aMake (k + 3), 8) else
  if k == 900 then (aMake (k + 3), 9) else
  if k == 1000 then (aMake (k + 3), 10) else
  (aMake (k + 3), k + 7)
end
@[noinline] def aRead (t : (((((((Array A × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat)) : Float := t.1.1.1.1.1.1.1[2]!.x + t.1.1.1.1.1.1.1[1]!.y

structure B where
  x : Float
  y : Float
  deriving Inhabited
@[noinline] def bMake (n : Nat) : Array B := Id.run do
  let mut a := Array.mkEmpty n
  for i in [0:n] do a := a.push ⟨i.toFloat, 0.5⟩
  return a
mutual
def b01 (k : Nat) : ((((((((((((Array B × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (b02 k, 1) else
  if k == 200 then (b02 k, 2) else
  if k == 300 then (b02 k, 3) else
  if k == 400 then (b02 k, 4) else
  if k == 500 then (b02 k, 5) else
  if k == 600 then (b02 k, 6) else
  if k == 700 then (b02 k, 7) else
  if k == 800 then (b02 k, 8) else
  if k == 900 then (b02 k, 9) else
  if k == 1000 then (b02 k, 10) else
  (b02 k, k + 1)
def b02 (k : Nat) : (((((((((((Array B × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (b03 k, 1) else
  if k == 200 then (b03 k, 2) else
  if k == 300 then (b03 k, 3) else
  if k == 400 then (b03 k, 4) else
  if k == 500 then (b03 k, 5) else
  if k == 600 then (b03 k, 6) else
  if k == 700 then (b03 k, 7) else
  if k == 800 then (b03 k, 8) else
  if k == 900 then (b03 k, 9) else
  if k == 1000 then (b03 k, 10) else
  (b03 k, k + 2)
def b03 (k : Nat) : ((((((((((Array B × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (b04 k, 1) else
  if k == 200 then (b04 k, 2) else
  if k == 300 then (b04 k, 3) else
  if k == 400 then (b04 k, 4) else
  if k == 500 then (b04 k, 5) else
  if k == 600 then (b04 k, 6) else
  if k == 700 then (b04 k, 7) else
  if k == 800 then (b04 k, 8) else
  if k == 900 then (b04 k, 9) else
  if k == 1000 then (b04 k, 10) else
  (b04 k, k + 3)
def b04 (k : Nat) : (((((((((Array B × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (b05 k, 1) else
  if k == 200 then (b05 k, 2) else
  if k == 300 then (b05 k, 3) else
  if k == 400 then (b05 k, 4) else
  if k == 500 then (b05 k, 5) else
  if k == 600 then (b05 k, 6) else
  if k == 700 then (b05 k, 7) else
  if k == 800 then (b05 k, 8) else
  if k == 900 then (b05 k, 9) else
  if k == 1000 then (b05 k, 10) else
  (b05 k, k + 4)
def b05 (k : Nat) : ((((((((Array B × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (b06 k, 1) else
  if k == 200 then (b06 k, 2) else
  if k == 300 then (b06 k, 3) else
  if k == 400 then (b06 k, 4) else
  if k == 500 then (b06 k, 5) else
  if k == 600 then (b06 k, 6) else
  if k == 700 then (b06 k, 7) else
  if k == 800 then (b06 k, 8) else
  if k == 900 then (b06 k, 9) else
  if k == 1000 then (b06 k, 10) else
  (b06 k, k + 5)
def b06 (k : Nat) : (((((((Array B × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (b07 k, 1) else
  if k == 200 then (b07 k, 2) else
  if k == 300 then (b07 k, 3) else
  if k == 400 then (b07 k, 4) else
  if k == 500 then (b07 k, 5) else
  if k == 600 then (b07 k, 6) else
  if k == 700 then (b07 k, 7) else
  if k == 800 then (b07 k, 8) else
  if k == 900 then (b07 k, 9) else
  if k == 1000 then (b07 k, 10) else
  (b07 k, k + 6)
def b07 (k : Nat) : ((((((Array B × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (b08 k, 1) else
  if k == 200 then (b08 k, 2) else
  if k == 300 then (b08 k, 3) else
  if k == 400 then (b08 k, 4) else
  if k == 500 then (b08 k, 5) else
  if k == 600 then (b08 k, 6) else
  if k == 700 then (b08 k, 7) else
  if k == 800 then (b08 k, 8) else
  if k == 900 then (b08 k, 9) else
  if k == 1000 then (b08 k, 10) else
  (b08 k, k + 7)
def b08 (k : Nat) : (((((Array B × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (b09 k, 1) else
  if k == 200 then (b09 k, 2) else
  if k == 300 then (b09 k, 3) else
  if k == 400 then (b09 k, 4) else
  if k == 500 then (b09 k, 5) else
  if k == 600 then (b09 k, 6) else
  if k == 700 then (b09 k, 7) else
  if k == 800 then (b09 k, 8) else
  if k == 900 then (b09 k, 9) else
  if k == 1000 then (b09 k, 10) else
  (b09 k, k + 8)
def b09 (k : Nat) : ((((Array B × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (b10 k, 1) else
  if k == 200 then (b10 k, 2) else
  if k == 300 then (b10 k, 3) else
  if k == 400 then (b10 k, 4) else
  if k == 500 then (b10 k, 5) else
  if k == 600 then (b10 k, 6) else
  if k == 700 then (b10 k, 7) else
  if k == 800 then (b10 k, 8) else
  if k == 900 then (b10 k, 9) else
  if k == 1000 then (b10 k, 10) else
  (b10 k, k + 9)
def b10 (k : Nat) : (((Array B × Nat) × Nat) × Nat) :=
  if k == 100 then (b11 k, 1) else
  if k == 200 then (b11 k, 2) else
  if k == 300 then (b11 k, 3) else
  if k == 400 then (b11 k, 4) else
  if k == 500 then (b11 k, 5) else
  if k == 600 then (b11 k, 6) else
  if k == 700 then (b11 k, 7) else
  if k == 800 then (b11 k, 8) else
  if k == 900 then (b11 k, 9) else
  if k == 1000 then (b11 k, 10) else
  (b11 k, k + 10)
def b11 (k : Nat) : ((Array B × Nat) × Nat) :=
  if k == 100 then (b12 k, 1) else
  if k == 200 then (b12 k, 2) else
  if k == 300 then (b12 k, 3) else
  if k == 400 then (b12 k, 4) else
  if k == 500 then (b12 k, 5) else
  if k == 600 then (b12 k, 6) else
  if k == 700 then (b12 k, 7) else
  if k == 800 then (b12 k, 8) else
  if k == 900 then (b12 k, 9) else
  if k == 1000 then (b12 k, 10) else
  (b12 k, k + 11)
def b12 (k : Nat) : (Array B × Nat) :=
  if k == 100 then (bMake (k + 3), 1) else
  if k == 200 then (bMake (k + 3), 2) else
  if k == 300 then (bMake (k + 3), 3) else
  if k == 400 then (bMake (k + 3), 4) else
  if k == 500 then (bMake (k + 3), 5) else
  if k == 600 then (bMake (k + 3), 6) else
  if k == 700 then (bMake (k + 3), 7) else
  if k == 800 then (bMake (k + 3), 8) else
  if k == 900 then (bMake (k + 3), 9) else
  if k == 1000 then (bMake (k + 3), 10) else
  (bMake (k + 3), k + 12)
end
@[noinline] def bRead (t : ((((((((((((Array B × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat)) : Float := t.1.1.1.1.1.1.1.1.1.1.1.1[2]!.x + t.1.1.1.1.1.1.1.1.1.1.1.1[1]!.y

structure C where
  x : Float
  y : Float
  deriving Inhabited
@[noinline] def cMake (n : Nat) : Array C := Id.run do
  let mut a := Array.mkEmpty n
  for i in [0:n] do a := a.push ⟨i.toFloat, 0.5⟩
  return a
mutual
def c01 (k : Nat) : (((((((((Array C × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (c02 k, 1) else
  if k == 200 then (c02 k, 2) else
  if k == 300 then (c02 k, 3) else
  if k == 400 then (c02 k, 4) else
  if k == 500 then (c02 k, 5) else
  if k == 600 then (c02 k, 6) else
  if k == 700 then (c02 k, 7) else
  if k == 800 then (c02 k, 8) else
  if k == 900 then (c02 k, 9) else
  if k == 1000 then (c02 k, 10) else
  (c02 k, k + 1)
def c02 (k : Nat) : ((((((((Array C × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (c03 k, 1) else
  if k == 200 then (c03 k, 2) else
  if k == 300 then (c03 k, 3) else
  if k == 400 then (c03 k, 4) else
  if k == 500 then (c03 k, 5) else
  if k == 600 then (c03 k, 6) else
  if k == 700 then (c03 k, 7) else
  if k == 800 then (c03 k, 8) else
  if k == 900 then (c03 k, 9) else
  if k == 1000 then (c03 k, 10) else
  (c03 k, k + 2)
def c03 (k : Nat) : (((((((Array C × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (c04 k, 1) else
  if k == 200 then (c04 k, 2) else
  if k == 300 then (c04 k, 3) else
  if k == 400 then (c04 k, 4) else
  if k == 500 then (c04 k, 5) else
  if k == 600 then (c04 k, 6) else
  if k == 700 then (c04 k, 7) else
  if k == 800 then (c04 k, 8) else
  if k == 900 then (c04 k, 9) else
  if k == 1000 then (c04 k, 10) else
  (c04 k, k + 3)
def c04 (k : Nat) : ((((((Array C × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (c05 k, 1) else
  if k == 200 then (c05 k, 2) else
  if k == 300 then (c05 k, 3) else
  if k == 400 then (c05 k, 4) else
  if k == 500 then (c05 k, 5) else
  if k == 600 then (c05 k, 6) else
  if k == 700 then (c05 k, 7) else
  if k == 800 then (c05 k, 8) else
  if k == 900 then (c05 k, 9) else
  if k == 1000 then (c05 k, 10) else
  (c05 k, k + 4)
def c05 (k : Nat) : (((((Array C × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (c06 k, 1) else
  if k == 200 then (c06 k, 2) else
  if k == 300 then (c06 k, 3) else
  if k == 400 then (c06 k, 4) else
  if k == 500 then (c06 k, 5) else
  if k == 600 then (c06 k, 6) else
  if k == 700 then (c06 k, 7) else
  if k == 800 then (c06 k, 8) else
  if k == 900 then (c06 k, 9) else
  if k == 1000 then (c06 k, 10) else
  (c06 k, k + 5)
def c06 (k : Nat) : ((((Array C × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (c07 k, 1) else
  if k == 200 then (c07 k, 2) else
  if k == 300 then (c07 k, 3) else
  if k == 400 then (c07 k, 4) else
  if k == 500 then (c07 k, 5) else
  if k == 600 then (c07 k, 6) else
  if k == 700 then (c07 k, 7) else
  if k == 800 then (c07 k, 8) else
  if k == 900 then (c07 k, 9) else
  if k == 1000 then (c07 k, 10) else
  (c07 k, k + 6)
def c07 (k : Nat) : (((Array C × Nat) × Nat) × Nat) :=
  if k == 100 then (c08 k, 1) else
  if k == 200 then (c08 k, 2) else
  if k == 300 then (c08 k, 3) else
  if k == 400 then (c08 k, 4) else
  if k == 500 then (c08 k, 5) else
  if k == 600 then (c08 k, 6) else
  if k == 700 then (c08 k, 7) else
  if k == 800 then (c08 k, 8) else
  if k == 900 then (c08 k, 9) else
  if k == 1000 then (c08 k, 10) else
  (c08 k, k + 7)
def c08 (k : Nat) : ((Array C × Nat) × Nat) :=
  if k == 100 then (c09 k, 1) else
  if k == 200 then (c09 k, 2) else
  if k == 300 then (c09 k, 3) else
  if k == 400 then (c09 k, 4) else
  if k == 500 then (c09 k, 5) else
  if k == 600 then (c09 k, 6) else
  if k == 700 then (c09 k, 7) else
  if k == 800 then (c09 k, 8) else
  if k == 900 then (c09 k, 9) else
  if k == 1000 then (c09 k, 10) else
  (c09 k, k + 8)
def c09 (k : Nat) : (Array C × Nat) :=
  if k == 100 then (cMake (k + 3), 1) else
  if k == 200 then (cMake (k + 3), 2) else
  if k == 300 then (cMake (k + 3), 3) else
  if k == 400 then (cMake (k + 3), 4) else
  if k == 500 then (cMake (k + 3), 5) else
  if k == 600 then (cMake (k + 3), 6) else
  if k == 700 then (cMake (k + 3), 7) else
  if k == 800 then (cMake (k + 3), 8) else
  if k == 900 then (cMake (k + 3), 9) else
  if k == 1000 then (cMake (k + 3), 10) else
  (cMake (k + 3), k + 9)
end
@[noinline] def cRead (t : (((((((((Array C × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat)) : Float := t.1.1.1.1.1.1.1.1.1[2]!.x + t.1.1.1.1.1.1.1.1.1[1]!.y
@[noinline] def cSize (t : (((((((((Array C × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat)) : Float := t.1.1.1.1.1.1.1.1.1.size.toFloat
@[noinline] def cPick (n : Nat) : (((((((((Array C × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) → Float := if n == 0 then cRead else cSize

structure D where
  x : Float
  y : Float
  deriving Inhabited
@[noinline] def dMake (n : Nat) : Array D := Id.run do
  let mut a := Array.mkEmpty n
  for i in [0:n] do a := a.push ⟨i.toFloat, 0.5⟩
  return a
mutual
def d01 (k : Nat) : ((((((((Array D × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (d02 k, 1) else
  if k == 200 then (d02 k, 2) else
  if k == 300 then (d02 k, 3) else
  if k == 400 then (d02 k, 4) else
  if k == 500 then (d02 k, 5) else
  if k == 600 then (d02 k, 6) else
  if k == 700 then (d02 k, 7) else
  if k == 800 then (d02 k, 8) else
  if k == 900 then (d02 k, 9) else
  if k == 1000 then (d02 k, 10) else
  (d02 k, k + 1)
def d02 (k : Nat) : (((((((Array D × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (d03 k, 1) else
  if k == 200 then (d03 k, 2) else
  if k == 300 then (d03 k, 3) else
  if k == 400 then (d03 k, 4) else
  if k == 500 then (d03 k, 5) else
  if k == 600 then (d03 k, 6) else
  if k == 700 then (d03 k, 7) else
  if k == 800 then (d03 k, 8) else
  if k == 900 then (d03 k, 9) else
  if k == 1000 then (d03 k, 10) else
  (d03 k, k + 2)
def d03 (k : Nat) : ((((((Array D × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (d04 k, 1) else
  if k == 200 then (d04 k, 2) else
  if k == 300 then (d04 k, 3) else
  if k == 400 then (d04 k, 4) else
  if k == 500 then (d04 k, 5) else
  if k == 600 then (d04 k, 6) else
  if k == 700 then (d04 k, 7) else
  if k == 800 then (d04 k, 8) else
  if k == 900 then (d04 k, 9) else
  if k == 1000 then (d04 k, 10) else
  (d04 k, k + 3)
def d04 (k : Nat) : (((((Array D × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (d05 k, 1) else
  if k == 200 then (d05 k, 2) else
  if k == 300 then (d05 k, 3) else
  if k == 400 then (d05 k, 4) else
  if k == 500 then (d05 k, 5) else
  if k == 600 then (d05 k, 6) else
  if k == 700 then (d05 k, 7) else
  if k == 800 then (d05 k, 8) else
  if k == 900 then (d05 k, 9) else
  if k == 1000 then (d05 k, 10) else
  (d05 k, k + 4)
def d05 (k : Nat) : ((((Array D × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (d06 k, 1) else
  if k == 200 then (d06 k, 2) else
  if k == 300 then (d06 k, 3) else
  if k == 400 then (d06 k, 4) else
  if k == 500 then (d06 k, 5) else
  if k == 600 then (d06 k, 6) else
  if k == 700 then (d06 k, 7) else
  if k == 800 then (d06 k, 8) else
  if k == 900 then (d06 k, 9) else
  if k == 1000 then (d06 k, 10) else
  (d06 k, k + 5)
def d06 (k : Nat) : (((Array D × Nat) × Nat) × Nat) :=
  if k == 100 then (d07 k, 1) else
  if k == 200 then (d07 k, 2) else
  if k == 300 then (d07 k, 3) else
  if k == 400 then (d07 k, 4) else
  if k == 500 then (d07 k, 5) else
  if k == 600 then (d07 k, 6) else
  if k == 700 then (d07 k, 7) else
  if k == 800 then (d07 k, 8) else
  if k == 900 then (d07 k, 9) else
  if k == 1000 then (d07 k, 10) else
  (d07 k, k + 6)
def d07 (k : Nat) : ((Array D × Nat) × Nat) :=
  if k == 100 then (d08 k, 1) else
  if k == 200 then (d08 k, 2) else
  if k == 300 then (d08 k, 3) else
  if k == 400 then (d08 k, 4) else
  if k == 500 then (d08 k, 5) else
  if k == 600 then (d08 k, 6) else
  if k == 700 then (d08 k, 7) else
  if k == 800 then (d08 k, 8) else
  if k == 900 then (d08 k, 9) else
  if k == 1000 then (d08 k, 10) else
  (d08 k, k + 7)
def d08 (k : Nat) : (Array D × Nat) :=
  if k == 100 then (dMake (k + 3), 1) else
  if k == 200 then (dMake (k + 3), 2) else
  if k == 300 then (dMake (k + 3), 3) else
  if k == 400 then (dMake (k + 3), 4) else
  if k == 500 then (dMake (k + 3), 5) else
  if k == 600 then (dMake (k + 3), 6) else
  if k == 700 then (dMake (k + 3), 7) else
  if k == 800 then (dMake (k + 3), 8) else
  if k == 900 then (dMake (k + 3), 9) else
  if k == 1000 then (dMake (k + 3), 10) else
  (dMake (k + 3), k + 8)
end
@[noinline] def dSet (t : ((((((((Array D × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat)) (i : Nat) : Float := let xs := t.1.1.1.1.1.1.1.1.set! i ⟨9, 0.25⟩; xs[i]!.x + xs[0]!.y + t.1.1.1.1.1.1.1.1[1]!.x

def main (args : List String) : IO Unit := do
  let z := args.length
  IO.println (toString (aRead (a01 z)))
  IO.println (toString (bRead (b01 z)))
  IO.println (toString (cPick z (c01 z)))
  IO.println (toString (dSet (d01 z) 1))

#eval main []
