inductive P where
  | empty
  | mk (a b : Nat)
@[noinline] def mkP (n : Nat) : P := .mk n (n + 10)
mutual
def a01 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 1 else
  if k == 200 then .mk (k + 2) 1 else
  if k == 300 then .mk (k + 3) 1 else
  if k == 400 then .mk (k + 4) 1 else
  if k == 500 then .mk (k + 5) 1 else
  if k == 600 then .mk (k + 6) 1 else
  if k == 700 then .mk (k + 7) 1 else
  if k == 800 then .mk (k + 8) 1 else
  if k == 900 then .mk (k + 9) 1 else
  if k == 1000 then .mk (k + 10) 1 else
  a02 k p
def a02 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 2 else
  if k == 200 then .mk (k + 2) 2 else
  if k == 300 then .mk (k + 3) 2 else
  if k == 400 then .mk (k + 4) 2 else
  if k == 500 then .mk (k + 5) 2 else
  if k == 600 then .mk (k + 6) 2 else
  if k == 700 then .mk (k + 7) 2 else
  if k == 800 then .mk (k + 8) 2 else
  if k == 900 then .mk (k + 9) 2 else
  if k == 1000 then .mk (k + 10) 2 else
  a03 k p
def a03 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 3 else
  if k == 200 then .mk (k + 2) 3 else
  if k == 300 then .mk (k + 3) 3 else
  if k == 400 then .mk (k + 4) 3 else
  if k == 500 then .mk (k + 5) 3 else
  if k == 600 then .mk (k + 6) 3 else
  if k == 700 then .mk (k + 7) 3 else
  if k == 800 then .mk (k + 8) 3 else
  if k == 900 then .mk (k + 9) 3 else
  if k == 1000 then .mk (k + 10) 3 else
  a04 k p
def a04 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 4 else
  if k == 200 then .mk (k + 2) 4 else
  if k == 300 then .mk (k + 3) 4 else
  if k == 400 then .mk (k + 4) 4 else
  if k == 500 then .mk (k + 5) 4 else
  if k == 600 then .mk (k + 6) 4 else
  if k == 700 then .mk (k + 7) 4 else
  if k == 800 then .mk (k + 8) 4 else
  if k == 900 then .mk (k + 9) 4 else
  if k == 1000 then .mk (k + 10) 4 else
  a05 k p
def a05 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 5 else
  if k == 200 then .mk (k + 2) 5 else
  if k == 300 then .mk (k + 3) 5 else
  if k == 400 then .mk (k + 4) 5 else
  if k == 500 then .mk (k + 5) 5 else
  if k == 600 then .mk (k + 6) 5 else
  if k == 700 then .mk (k + 7) 5 else
  if k == 800 then .mk (k + 8) 5 else
  if k == 900 then .mk (k + 9) 5 else
  if k == 1000 then .mk (k + 10) 5 else
  a06 k p
def a06 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 6 else
  if k == 200 then .mk (k + 2) 6 else
  if k == 300 then .mk (k + 3) 6 else
  if k == 400 then .mk (k + 4) 6 else
  if k == 500 then .mk (k + 5) 6 else
  if k == 600 then .mk (k + 6) 6 else
  if k == 700 then .mk (k + 7) 6 else
  if k == 800 then .mk (k + 8) 6 else
  if k == 900 then .mk (k + 9) 6 else
  if k == 1000 then .mk (k + 10) 6 else
  a07 k p
def a07 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 7 else
  if k == 200 then .mk (k + 2) 7 else
  if k == 300 then .mk (k + 3) 7 else
  if k == 400 then .mk (k + 4) 7 else
  if k == 500 then .mk (k + 5) 7 else
  if k == 600 then .mk (k + 6) 7 else
  if k == 700 then .mk (k + 7) 7 else
  if k == 800 then .mk (k + 8) 7 else
  if k == 900 then .mk (k + 9) 7 else
  if k == 1000 then .mk (k + 10) 7 else
  a08 k p
def a08 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 8 else
  if k == 200 then .mk (k + 2) 8 else
  if k == 300 then .mk (k + 3) 8 else
  if k == 400 then .mk (k + 4) 8 else
  if k == 500 then .mk (k + 5) 8 else
  if k == 600 then .mk (k + 6) 8 else
  if k == 700 then .mk (k + 7) 8 else
  if k == 800 then .mk (k + 8) 8 else
  if k == 900 then .mk (k + 9) 8 else
  if k == 1000 then .mk (k + 10) 8 else
  a09 k p
def a09 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 9 else
  if k == 200 then .mk (k + 2) 9 else
  if k == 300 then .mk (k + 3) 9 else
  if k == 400 then .mk (k + 4) 9 else
  if k == 500 then .mk (k + 5) 9 else
  if k == 600 then .mk (k + 6) 9 else
  if k == 700 then .mk (k + 7) 9 else
  if k == 800 then .mk (k + 8) 9 else
  if k == 900 then .mk (k + 9) 9 else
  if k == 1000 then .mk (k + 10) 9 else
  a10 k p
def a10 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 10 else
  if k == 200 then .mk (k + 2) 10 else
  if k == 300 then .mk (k + 3) 10 else
  if k == 400 then .mk (k + 4) 10 else
  if k == 500 then .mk (k + 5) 10 else
  if k == 600 then .mk (k + 6) 10 else
  if k == 700 then .mk (k + 7) 10 else
  if k == 800 then .mk (k + 8) 10 else
  if k == 900 then .mk (k + 9) 10 else
  if k == 1000 then .mk (k + 10) 10 else
  a11 k p
def a11 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 11 else
  if k == 200 then .mk (k + 2) 11 else
  if k == 300 then .mk (k + 3) 11 else
  if k == 400 then .mk (k + 4) 11 else
  if k == 500 then .mk (k + 5) 11 else
  if k == 600 then .mk (k + 6) 11 else
  if k == 700 then .mk (k + 7) 11 else
  if k == 800 then .mk (k + 8) 11 else
  if k == 900 then .mk (k + 9) 11 else
  if k == 1000 then .mk (k + 10) 11 else
  a12 k p
def a12 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 12 else
  if k == 200 then .mk (k + 2) 12 else
  if k == 300 then .mk (k + 3) 12 else
  if k == 400 then .mk (k + 4) 12 else
  if k == 500 then .mk (k + 5) 12 else
  if k == 600 then .mk (k + 6) 12 else
  if k == 700 then .mk (k + 7) 12 else
  if k == 800 then .mk (k + 8) 12 else
  if k == 900 then .mk (k + 9) 12 else
  if k == 1000 then .mk (k + 10) 12 else
  p
end
@[noinline] def run (n : Nat) : P × P :=
  let p := mkP n
  let q := match a01 0 p with
    | .empty => P.empty
    | .mk _ b => P.mk 999 b
  (p, q)
def fst : P → Nat | .mk a _ => a | .empty => 0
def chkChain (n : Nat) : Bool := let (p, q) := run n; fst p == n && fst q == 999
