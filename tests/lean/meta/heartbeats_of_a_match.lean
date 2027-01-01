import Lean
/-! spec 001 FR5, spec 027 FR74: a `match` puts values into all of its branches and drops all but one. slean goes these steps with parts of terms that it doesn't make, and counts the terms that Lean
makes: each is a heartbeat, or a `simp` that stock Lean ends at its limit goes on here (`tests/elab/3554.lean` of Lean's). Each question is asked for 40 variables, for which nobody has the answer yet. slean
counts no more than stock Lean, as a proof that Lean accepts mustn't run out of heartbeats here, and not much less than it does now. (Where nobody counts these terms, 14 of the 22 are below. On 4.37 a definition's value counts none, since `Meta` keeps
some of its last unfoldings there: so these bounds are its own.) -/
open Lean Meta Elab

structure S where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat)
def g (x y : Nat) : Nat := x + y

inductive Op where
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | b0 (n : Nat) | b1 (n m : Nat) | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7

macro "large! " x:term:max i:num : term => do
  let args ← (Array.range 20).mapM fun k => `(g $x $(Syntax.mkNumLit (toString (k + 100 * i.getNat))))
  `(S.mk $args*)

def two (o : Option Nat) (x : Nat) : S := match o with
  | none => large! x 1
  | some y => large! (g x y) 2
def three (o : List Nat) (x : Nat) : S := match o with
  | [] => large! x 1
  | [y] => large! (g x y) 2
  | y :: z :: _ => large! (g (g x y) z) 3
def many (o : Op) (x : Nat) : S := match o with
  | .a0 => large! x 1 | .a1 => large! x 2 | .a2 => large! x 3 | .a3 => large! x 4 | .a4 => large! x 5 | .a5 => large! x 6 | .a6 => large! x 7
  | .a7 => large! x 8 | .a8 => large! x 9 | .a9 => large! x 10 | .b0 n => large! (g x n) 11 | .b1 n m => large! (g (g x n) m) 12
  | .c0 => large! x 13 | .c1 => large! x 14 | .c2 => large! x 15 | .c3 => large! x 16 | .c4 => large! x 17 | .c5 => large! x 18 | .c6 => large! x 19 | .c7 => large! x 20
def byRec (n : Nat) (x : Nat) : S := Nat.rec (large! x 1) (fun k _ => large! (g x k) 2) n

def down : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => down n x
def third (o : Option (Nat × Nat)) (x : Nat) : Nat := match o with
  | none => x
  | some (a, b) => match a, b with
    | 0, _ => x
    | _ + 1, 0 => x
    | _ + 1, _ + 1 => x
def nested (o : Option Nat) (x : Nat) : Nat :=
  match o with
  | none => x
  | some _ => match o with
    | none => x
    | some _ => match o with
      | none => x
      | some _ => match o with
        | none => x
        | some _ => match o with
          | none => x
          | some _ => x

def beats (x : MetaM Unit) : MetaM Nat := do
  let h0 ← IO.getNumHeartbeats
  x
  return (← IO.getNumHeartbeats) - h0

run_meta do
  let nat := mkConst ``Nat
  withLocalDeclsD (Array.replicate 40 (`x, fun _ => pure nat)) fun xs => do
    let some' (x : Expr) := mkApp2 (mkConst ``Option.some [0]) nat x
    let nil := mkApp (mkConst ``List.nil [0]) nat
    let cons (x l : Expr) := mkApp3 (mkConst ``List.cons [0]) nat x l
    let pair (a b : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat a b
    -- Of `whnf`, and of `whnfCore` of the definition's value: the least and the largest count of stock Lean 4.34.1 to 4.37.1, and how many hundredths of the least are enough here.
    let asks : List (String × (Nat × Nat × Nat) × (Nat × Nat × Nat) × (Expr → Expr)) := [
      ("two branches, the first", (36, 14242, 14379), (63, 11873, 12260), fun x => mkApp2 (mkConst ``two) (mkApp (mkConst ``Option.none [0]) nat) x),
      ("two branches, the second", (48, 18522, 19030), (67, 14862, 15287), fun x => mkApp2 (mkConst ``two) (some' x) x),
      ("three branches, the first", (36, 17934, 18412), (65, 15751, 16195), fun x => mkApp2 (mkConst ``three) nil x),
      ("three branches, the third", (44, 30171, 31443), (63, 25719, 26625), fun x => mkApp2 (mkConst ``three) (cons x (cons x nil)) x),
      ("twenty branches, one without a field", (9, 71965, 73676), (74, 69064, 70661), fun x => mkApp2 (mkConst ``many) (mkConst ``Op.a3) x),
      ("twenty branches, one with two", (23, 88753, 90305), (77, 72444, 74093), fun x => mkApp2 (mkConst ``many) (mkApp2 (mkConst ``Op.b1) x x) x),
      ("a recursor", (66, 12451, 12794), (94, 10561, 11004), fun x => mkApp2 (mkConst ``byRec) (mkApp (mkConst ``Nat.succ) x) x),
      ("a field of a match", (62, 28005, 34585), (62, 11938, 17700), fun x => mkProj ``S 3 (mkApp2 (mkConst ``two) (some' x) x)),
      ("a recursion over a number", (58, 321383, 348501), (73, 2091, 2587), fun x => mkApp2 (mkConst ``down) (mkRawNatLit 30) x),
      ("a pair in an option, two numbers", (44, 25525, 26357), (46, 22768, 23997), fun x => mkApp2 (mkConst ``third) (mkApp2 (mkConst ``Option.some [0]) (mkApp2 (mkConst ``Prod [0, 0]) nat nat) (pair (mkRawNatLit 3) (mkRawNatLit 2))) x),
      ("one in the other", (56, 46247, 51982), (71, 37408, 44799), fun x => mkApp2 (mkConst ``nested) (some' x) x)]
    let ask (what : String) : Nat × Nat × Nat → (Expr → MetaM Unit) → MetaM Unit := fun (enough, least, most) f => do
      let n ← beats (xs.forM f)
      let says := if n * 100 < least * enough then s!"{n}, too few" else if n * 100 > most * 101 then s!"{n}, too many" else "right"
      IO.println s!"{what}: {says}"
    for (what, whnfs, cores, e) in asks do
      ask s!"{what}, whnf" whnfs fun x => discard <| whnf (e x)
      ask s!"{what}, whnfCore" cores fun x => do discard <| whnfCore ((← delta? (e x)).getD (e x)).headBeta
