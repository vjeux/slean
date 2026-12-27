-- min-lean: 4.37.0 the rest of a path that only one pattern has is one node of a tree since then (`Trie.suffix`)
import Lean
/-! spec 027 FR66, spec 001 FR5: what a discrimination tree finds that may unify with a term, or matches it, what going through
the whole tree gives, and how many heartbeats each takes: Lean walks the rest of a path that only one pattern has without an object
for its parts. slean 1.23.0 made some for each key, up to 38 times stock Lean's count on Mathlib's instances, and files that start
thousands of searches ran out of heartbeats, which stock Lean accepts. The trees and the terms are made at random. What's found is
stock Lean's answer; its counts are in the file, and slean's aren't more than a twentieth above them. -/
open Lean Meta

namespace Lookups

axiom A : Type
axiom a : A
axiom b : A
axiom f : A → A
axiom g : A → A → A
axiom h : A → A → A → A
axiom R : A → A → Prop
@[reducible] noncomputable def red (x : A) : A := f x

abbrev Rand := StateT Nat MetaM

def below (n : Nat) : Rand Nat := modifyGet fun s =>
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  ((s >>> 33) % n, s)

/-- A term of `A`, with `hole` for some of its parts. -/
partial def term (hole : MetaM Expr) (deep : Nat) : Rand Expr := do
  let of (c : Name) (n : Nat) : Rand Expr := do
    let mut e := mkConst c
    for _ in [0:n] do e := mkApp e (← term hole (deep - 1))
    return e
  match ← below (if deep == 0 then 4 else 13) with
  | 0 | 1 => return mkConst ``a
  | 2 => return mkConst ``b
  | 3 => hole
  | 4 | 5 | 6 => of ``f 1
  | 7 | 8 | 9 => of ``g 2
  | 10 | 11 => of ``h 3
  | _ => of ``red 1

def related (hole : MetaM Expr) (deep : Nat) : Rand Expr :=
  return mkApp2 (mkConst ``R) (← term hole deep) (← term hole deep)

def hole : MetaM Expr := mkFreshExprMVar (mkConst ``A)

/-- `n` patterns, each by its number. -/
def tree (n deep : Nat) : Rand (DiscrTree Nat) := do
  let mut d := {}
  for i in [0:n] do d := d.insertKeyValue (← DiscrTree.mkPath (← related hole deep)) i
  return d

/-- What `act` counts, a second time (the first one may fill a cache). -/
def beats (act : MetaM α) : MetaM Nat := do
  discard act
  let start ← IO.getNumHeartbeats
  discard act
  return (← IO.getNumHeartbeats) - start

/-- 60 terms looked up in a tree, some with holes: the first ones and a hash of all that's found, and what `getUnify`, `getMatch`
and going through the whole tree four times count. -/
def looked (seed n deep : Nat) : MetaM (Nat × Nat × Nat) := do
  let act : Rand (Nat × Nat × Nat) := do
    let d ← tree n deep
    let mut (unify, fits, found) := (0, 0, #[])
    for i in [0:60] do
      let e ← related (if i % 3 == 0 then pure (mkConst ``b) else hole) deep
      let more := if i % 7 == 0 then mkApp e (mkConst ``a) else e
      let (u, m) := (← d.getUnify e, ← d.getMatch e)
      if i < 4 then logInfo m!"{e}: {u}, {m}"
      found := found.push (u, m, ← d.getMatchWithExtra more, ← d.getMatchLiberal e)
      unify := unify + (← beats (d.getUnify e))
      fits := fits + (← beats (d.getMatch e))
    logInfo m!"{n} patterns, {deep} deep: {hash (toString found)}"
    let tree ← IO.mkRef d
    let whole ← beats do
      let d ← tree.get
      return d.size + d.values.size + d.toArray.size + d.fold (fun n _ _ => n + 1) 0
    logInfo m!"{d.size} values: {hash (d.values, d.toArray)}"
    return (unify, fits, whole)
  act.run' seed

/-- Stock Lean's counts of the ones below. -/
def leans : List (Nat × Nat × Nat) := [(2111, 1835, 2), (6602, 5595, 31), (16502, 8606, 201), (5803, 4979, 31), (13244, 8268, 201),
  (38126, 10459, 1001)]

run_meta do
  let trees := [(1, 1), (30, 2), (200, 2), (30, 5), (200, 5), (1000, 4)]
  for ((n, deep), i) in trees.zipIdx do
    let (unify, fits, whole) ← looked (2026122700 + i) n deep
    let (u, m, w) := leans[i]!
    if unify * 20 > u * 21 || fits * 20 > m * 21 || whole * 20 > w * 21 then
      logInfo m!"stock Lean's counts are ({u}, {m}, {w}), not ({unify}, {fits}, {whole})"

end Lookups
