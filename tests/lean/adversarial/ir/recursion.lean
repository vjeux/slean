/-!
Adversarial IR test (spec 006 FR16, spec 015 FR22): recursion. Self tail calls and calls in tail
position of a match, of `&&`/`||`, of an `if` in a `let` must not use the stack; mutual recursion,
recursion that is not a tail call, and recursion through a nested type must return to the right
place with the right values. Arguments swap places, some change only on some paths, some are
unboxed and some are big numbers, and a result is used after the call.
-/

/-! Tail calls, a million deep. -/

@[noinline] def loop1 (n acc : Nat) : Nat := match n with | 0 => acc | n + 1 => loop1 n (acc + n % 7)
@[noinline] def swapArgs (n : Nat) (a b : UInt64) : UInt64 := match n with | 0 => a - b | n + 1 => swapArgs n b (a + 1)
@[noinline] def rotate5 (n : Nat) (a b c d e : Nat) : List Nat := match n with
  | 0 => [a, b, c, d, e]
  | n + 1 => if n % 3 == 0 then rotate5 n b c d e a else if n % 3 == 1 then rotate5 n e a b c (d + 1) else rotate5 n a a b c d
@[noinline] def viaAnd (n : Nat) (p : Nat → Bool) : Bool := match n with | 0 => true | n + 1 => p n && viaAnd n p
@[noinline] def viaOr (n : Nat) (p : Nat → Bool) : Bool := match n with | 0 => false | n + 1 => p n || viaOr n p
@[noinline] partial def viaLet (n : Nat) (acc : Float) : Float :=
  if n == 0 then acc else let acc := acc + n.toFloat; let m := n - 1; if acc > 1e12 then viaLet m (acc - 1e12) else viaLet m acc
@[noinline] def bigArgs (n : Nat) (a b : Nat) : Nat × Nat := match n with | 0 => (a, b) | n + 1 => bigArgs n b ((a + b) % (2^130 + 51))
@[noinline] def search (xs : Array Nat) (x lo hi : Nat) (fuel : Nat) : Option Nat := match fuel with
  | 0 => none
  | fuel + 1 =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let y := xs.getD mid 0
      if y == x then some mid else if y < x then search xs x (mid + 1) hi fuel else search xs x lo mid fuel
    else none
@[noinline] def tailList (xs acc : List Nat) : List Nat := match xs with
  | [] => acc
  | [x] => x :: acc
  | x :: y :: xs => if x < y then tailList (y :: xs) (x :: acc) else tailList xs (y :: x :: acc)

/-! Recursion that is not a tail call: values live across the call. -/

@[noinline] def sumTo (n : Nat) : Nat := match n with | 0 => 0 | n + 1 => let r := sumTo n; r + n * n
@[noinline] def fib (n : Nat) : Nat := match n with | 0 => 0 | 1 => 1 | n + 2 => fib (n + 1) + fib n
@[noinline] def mixDeep (n : Nat) (f : Float) (c : UInt8) : Float × UInt8 × Nat := match n with
  | 0 => (f, c, 0)
  | n + 1 => let (g, d, k) := mixDeep n (f * 0.5) (c + 3); (g + f, d ^^^ c, k + n)
@[noinline] def hanoi (n : Nat) (a b c : Char) : List (Char × Char) := match n with
  | 0 => []
  | n + 1 => hanoi n a c b ++ (a, b) :: hanoi n c b a
@[noinline] def ackermann : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ackermann m 1
  | m + 1, n + 1 => ackermann m (ackermann (m + 1) n)

/-! Mutual recursion, with different numbers and kinds of arguments. -/

mutual
  @[noinline] def ping (n : Nat) (a : UInt32) : UInt32 := match n with | 0 => a | n + 1 => pong n (a * 3) "x"
  @[noinline] def pong (n : Nat) (a : UInt32) (s : String) : UInt32 := match n with
    | 0 => a + s.length.toUInt32
    | n + 1 => if s.length > 5 then ping n (a + 1) else pong n (a + 7) (s ++ "y")
end
mutual
  @[noinline] def hof (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => n + 1 - mof (hof n) (n + 1)
  @[noinline] def mof (k bound : Nat) : Nat := match bound with | 0 => 0 | b + 1 => if k == 0 then 0 else if b + 1 < k then mof b b else k - hof' (mof (k - 1) b) b
  @[noinline] def hof' (k bound : Nat) : Nat := match bound with | 0 => k | b + 1 => if k == 0 then 1 else k - mof (k / 2) b
end

/-! Nested inductive types, and a recursion that returns early from deep inside. -/

inductive Json where
  | num (n : Int)
  | str (s : String)
  | arr (xs : Array Json)
  | obj (kvs : List (String × Json))
  deriving Repr, Inhabited
partial def Json.render : Json → String
  | .num n => toString n
  | .str s => "\"" ++ s ++ "\""
  | .arr xs => "[" ++ ",".intercalate (xs.map render).toList ++ "]"
  | .obj kvs => "{" ++ ",".intercalate (kvs.map fun (k, v) => k ++ ":" ++ v.render) ++ "}"
partial def Json.sum : Json → Except String Int
  | .num n => if n > 100 then throw s!"big {n}" else return n
  | .str _ => return 0
  | .arr xs => xs.foldlM (fun s x => return s + (← x.sum)) 0
  | .obj kvs => do
    let mut s := 0
    for (_, v) in kvs do s := s + (← v.sum)
    return s
@[noinline] def build (n : Nat) : Json := match n with
  | 0 => .num (-1)
  | n + 1 => if n % 3 == 0 then .arr #[build n, .num n, .str "s"] else if n % 3 == 1 then .obj [("a", build n), ("b", .num (n * 9))] else .arr #[.str "é", build n]

def main : IO Unit := do
  IO.println s!"{loop1 1000000 0} {swapArgs 1000001 5 9} {rotate5 100000 1 2 3 4 5} {viaLet 1000000 0.5}"
  IO.println s!"{viaAnd 1000000 (· < 2000000)} {viaAnd 1000000 (· != 5)} {viaOr 1000000 (· == 3)} {viaOr 1000000 (· > 2000000)}"
  IO.println s!"{bigArgs 1000 0 1} {bigArgs 300 (2^64) (2^129)}"
  let xs := (Array.range 1000).map (· * 3)
  IO.println s!"{[0, 3, 1500, 1501, 2997, 5000].map fun x => search xs x 0 xs.size 64} {search xs 9 0 1000 2}"
  IO.println s!"{tailList [1, 2, 3, 3, 2, 5, 9, 8] []} {(tailList (List.range 100001) []).length}"
  IO.println s!"{sumTo 5000} {fib 20} {mixDeep 40 8 1} {hanoi 4 'a' 'b' 'c'} {(hanoi 12 'x' 'y' 'z').length} {ackermann 2 9}"
  IO.println s!"{ping 1000000 1} {pong 7 2 ""} {(List.range 12).map hof} {(List.range 12).map (mof · 12)}"
  for n in [0, 1, 2, 3, 7, 12] do
    let j := build n
    IO.println s!"{j.render} {match j.sum with | .ok n => toString n | .error e => e}"
  IO.println (match (build 40).sum with | .ok n => toString n | .error e => e)

#eval main
