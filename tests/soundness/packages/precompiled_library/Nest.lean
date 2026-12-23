structure V where
  x : Float
  y : Float
  deriving Inhabited
@[noinline] def build (n : Nat) : Array V := Id.run do
  let mut a := Array.mkEmpty n
  for i in [0:n] do a := a.push ⟨i.toFloat, 0.5⟩
  return a
mutual
def w01 (k : Nat) : (((((((((Array V × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (w02 k, 1) else
  if k == 200 then (w02 k, 2) else
  if k == 300 then (w02 k, 3) else
  if k == 400 then (w02 k, 4) else
  if k == 500 then (w02 k, 5) else
  if k == 600 then (w02 k, 6) else
  if k == 700 then (w02 k, 7) else
  if k == 800 then (w02 k, 8) else
  if k == 900 then (w02 k, 9) else
  if k == 1000 then (w02 k, 10) else
  (w02 k, k + 1)
def w02 (k : Nat) : ((((((((Array V × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (w03 k, 1) else
  if k == 200 then (w03 k, 2) else
  if k == 300 then (w03 k, 3) else
  if k == 400 then (w03 k, 4) else
  if k == 500 then (w03 k, 5) else
  if k == 600 then (w03 k, 6) else
  if k == 700 then (w03 k, 7) else
  if k == 800 then (w03 k, 8) else
  if k == 900 then (w03 k, 9) else
  if k == 1000 then (w03 k, 10) else
  (w03 k, k + 2)
def w03 (k : Nat) : (((((((Array V × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (w04 k, 1) else
  if k == 200 then (w04 k, 2) else
  if k == 300 then (w04 k, 3) else
  if k == 400 then (w04 k, 4) else
  if k == 500 then (w04 k, 5) else
  if k == 600 then (w04 k, 6) else
  if k == 700 then (w04 k, 7) else
  if k == 800 then (w04 k, 8) else
  if k == 900 then (w04 k, 9) else
  if k == 1000 then (w04 k, 10) else
  (w04 k, k + 3)
def w04 (k : Nat) : ((((((Array V × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (w05 k, 1) else
  if k == 200 then (w05 k, 2) else
  if k == 300 then (w05 k, 3) else
  if k == 400 then (w05 k, 4) else
  if k == 500 then (w05 k, 5) else
  if k == 600 then (w05 k, 6) else
  if k == 700 then (w05 k, 7) else
  if k == 800 then (w05 k, 8) else
  if k == 900 then (w05 k, 9) else
  if k == 1000 then (w05 k, 10) else
  (w05 k, k + 4)
def w05 (k : Nat) : (((((Array V × Nat) × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (w06 k, 1) else
  if k == 200 then (w06 k, 2) else
  if k == 300 then (w06 k, 3) else
  if k == 400 then (w06 k, 4) else
  if k == 500 then (w06 k, 5) else
  if k == 600 then (w06 k, 6) else
  if k == 700 then (w06 k, 7) else
  if k == 800 then (w06 k, 8) else
  if k == 900 then (w06 k, 9) else
  if k == 1000 then (w06 k, 10) else
  (w06 k, k + 5)
def w06 (k : Nat) : ((((Array V × Nat) × Nat) × Nat) × Nat) :=
  if k == 100 then (w07 k, 1) else
  if k == 200 then (w07 k, 2) else
  if k == 300 then (w07 k, 3) else
  if k == 400 then (w07 k, 4) else
  if k == 500 then (w07 k, 5) else
  if k == 600 then (w07 k, 6) else
  if k == 700 then (w07 k, 7) else
  if k == 800 then (w07 k, 8) else
  if k == 900 then (w07 k, 9) else
  if k == 1000 then (w07 k, 10) else
  (w07 k, k + 6)
def w07 (k : Nat) : (((Array V × Nat) × Nat) × Nat) :=
  if k == 100 then (w08 k, 1) else
  if k == 200 then (w08 k, 2) else
  if k == 300 then (w08 k, 3) else
  if k == 400 then (w08 k, 4) else
  if k == 500 then (w08 k, 5) else
  if k == 600 then (w08 k, 6) else
  if k == 700 then (w08 k, 7) else
  if k == 800 then (w08 k, 8) else
  if k == 900 then (w08 k, 9) else
  if k == 1000 then (w08 k, 10) else
  (w08 k, k + 7)
def w08 (k : Nat) : ((Array V × Nat) × Nat) :=
  if k == 100 then (w09 k, 1) else
  if k == 200 then (w09 k, 2) else
  if k == 300 then (w09 k, 3) else
  if k == 400 then (w09 k, 4) else
  if k == 500 then (w09 k, 5) else
  if k == 600 then (w09 k, 6) else
  if k == 700 then (w09 k, 7) else
  if k == 800 then (w09 k, 8) else
  if k == 900 then (w09 k, 9) else
  if k == 1000 then (w09 k, 10) else
  (w09 k, k + 8)
def w09 (k : Nat) : (Array V × Nat) :=
  if k == 100 then (build (k + 3), 1) else
  if k == 200 then (build (k + 3), 2) else
  if k == 300 then (build (k + 3), 3) else
  if k == 400 then (build (k + 3), 4) else
  if k == 500 then (build (k + 3), 5) else
  if k == 600 then (build (k + 3), 6) else
  if k == 700 then (build (k + 3), 7) else
  if k == 800 then (build (k + 3), 8) else
  if k == 900 then (build (k + 3), 9) else
  if k == 1000 then (build (k + 3), 10) else
  (build (k + 3), k + 9)
end
@[noinline] def read (t : (((((((((Array V × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat) × Nat)) : Float := t.1.1.1.1.1.1.1.1.1[2]!.x + t.1.1.1.1.1.1.1.1.1[1]!.y
def chkNest (n : Nat) : Bool := read (w01 n) == 2.5
