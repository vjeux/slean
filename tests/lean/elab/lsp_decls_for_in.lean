import Lean.Data.Lsp.Internal
open Lean Lsp

/-!
spec 001 FR1 (same messages): `for … in` over an ilean's `Decls` (`Std.TreeMap String DeclInfo`
with `deriving ForIn Id`; the instance's function is ported to Rust): every entry in key order with
the accumulator threaded through, an early `break` (`ForInStep.done`), a `break` that never comes,
and an empty map; both specialized at the call site and through the instance itself (the `Via`
functions are not specialized, so they call the instance's function).
-/

def info (n : Nat) : DeclInfo := ⟨n, n + 1, n + 2, n + 3, n + 4, n + 5, n + 6, n + 7⟩

def decls : Decls := Id.run do
  let mut m : Std.TreeMap String DeclInfo := {}
  for k in ["zeta", "alpha", "mu", "beta", "omega", "kappa", "eta"] do
    m := m.insert k (info k.length)
  return m

def keysOf (d : Decls) : List String := Id.run do
  let mut acc := []
  for (k, _) in d do
    acc := k :: acc
  return acc.reverse

def sumUntil (d : Decls) (stop : String) : Nat × List String := Id.run do
  let mut s := 0
  let mut seen := []
  for (k, v) in d do
    if k == stop then break
    s := s + v.rangeStartPosLine
    seen := seen ++ [k]
  return (s, seen)

def selectionTotal (d : Decls) : Nat := Id.run do
  let mut n := 0
  for (_, v) in d do
    n := n + v.selectionRangeEndPosCharacter
  return n

@[nospecialize] def keysVia {ρ} [ForIn Id ρ (String × DeclInfo)] (x : ρ) : List String := Id.run do
  let mut acc := []
  for (k, _) in x do
    acc := k :: acc
  return acc.reverse

@[nospecialize] def sumUntilVia {ρ} [ForIn Id ρ (String × DeclInfo)] (x : ρ) (stop : String) :
    Nat × List String := Id.run do
  let mut s := 0
  let mut seen := []
  for (k, v) in x do
    if k == stop then break
    s := s + v.rangeStartPosLine
    seen := seen ++ [k]
  return (s, seen)

#eval keysOf decls
#eval sumUntil decls "mu"
#eval sumUntil decls "alpha"
#eval sumUntil decls "nothing"
#eval selectionTotal decls
#eval keysOf (∅ : Decls)
#eval sumUntil (∅ : Decls) "mu"
#eval keysVia decls
#eval sumUntilVia decls "mu"
#eval sumUntilVia decls "alpha"
#eval sumUntilVia decls "nothing"
#eval keysVia (∅ : Decls)
