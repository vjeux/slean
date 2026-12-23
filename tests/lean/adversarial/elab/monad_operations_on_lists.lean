/-
Every operation a function that is generic over its monad asks of it, in order, written down by a
`Monad` that keeps no law, for lists, arrays, subarrays and ranges (spec 002 FR36).
Compiled code has such a function made for its own monad; these are called as they are.
-/
import Lean
import Std.Data.HashMap
import Std.Data.TreeMap
open Lean Std
/-- A `Monad` that writes down every operation: no law holds. -/
structure Log (α : Type) where
  log : String
  val : α
instance : Monad Log where
  pure x := ⟨"p", x⟩
  bind x f := let y := f x.val; ⟨s!"b({x.log},{y.log})", y.val⟩
  map f x := ⟨s!"m({x.log})", f x.val⟩
  mapConst a x := ⟨s!"c({x.log})", a⟩
  seq f x := let y := x (); ⟨s!"s({f.log},{y.log})", f.val y.val⟩
  seqLeft x y := let y := y (); ⟨s!"l({x.log},{y.log})", x.val⟩
  seqRight x y := let y := y (); ⟨s!"r({x.log},{y.log})", y.val⟩
def t (s : String) (a : α) : Log α := ⟨s, a⟩
class Tick (M : Type → Type) where
  tick {α : Type} : String → α → M α
instance : Tick Log := ⟨t⟩
export Tick (tick)
def say [ToString α] (w : String) (x : Log α) : IO Unit := IO.println s!"{w}: {x.val} {x.log}"
instance : ToString PUnit := ⟨fun _ => "()"⟩
instance [ToString α] [ToString β] : ToString (Except α β) := ⟨fun | .ok a => s!"ok {a}" | .error e => s!"error {e}"⟩

set_option linter.unusedVariables false
def l3 := [1, 2, 3]
def a3 := #[1, 2, 3]
def even (n : Nat) : Bool := n % 2 == 0
-- lists
@[noinline, nospecialize] def lforM {M : Type → Type} [Monad M] [Tick M] : List Nat → M PUnit := fun l => l.forM fun x => tick s!"{x}" ⟨⟩
@[noinline, nospecialize] def lforA {M : Type → Type} [Monad M] [Tick M] : List Nat → M PUnit := fun l => l.forA fun x => tick s!"{x}" ⟨⟩
@[noinline, nospecialize] def lfoldl {M : Type → Type} [Monad M] [Tick M] : List Nat → M Nat := fun l => l.foldlM (fun s x => tick s!"{x}" (s * 2 + x)) 0
@[noinline, nospecialize] def lfoldr {M : Type → Type} [Monad M] [Tick M] : List Nat → M Nat := fun l => l.foldrM (fun x s => tick s!"{x}" (s * 2 + x)) 0
@[noinline, nospecialize] def lany {M : Type → Type} [Monad M] [Tick M] : List Nat → M Bool := fun l => l.anyM fun x => tick s!"{x}" (even x)
@[noinline, nospecialize] def lall {M : Type → Type} [Monad M] [Tick M] : List Nat → M Bool := fun l => l.allM fun x => tick s!"{x}" (!even x)
@[noinline, nospecialize] def lmap {M : Type → Type} [Monad M] [Tick M] : List Nat → M (List Nat) := fun l => l.mapM fun x => tick s!"{x}" (x + 1)
@[noinline, nospecialize] def lmap' {M : Type → Type} [Monad M] [Tick M] : List Nat → M (List Nat) := fun l => l.mapM' fun x => tick s!"{x}" (x + 1)
@[noinline, nospecialize] def lmapA {M : Type → Type} [Monad M] [Tick M] : List Nat → M (List Nat) := fun l => l.mapA fun x => tick s!"{x}" (x + 1)
@[noinline, nospecialize] def lfilter {M : Type → Type} [Monad M] [Tick M] : List Nat → M (List Nat) := fun l => l.filterM fun x => tick s!"{x}" (even x)
@[noinline, nospecialize] def lfilterRev {M : Type → Type} [Monad M] [Tick M] : List Nat → M (List Nat) := fun l => l.filterRevM fun x => tick s!"{x}" (even x)
@[noinline, nospecialize] def lfilterMap {M : Type → Type} [Monad M] [Tick M] : List Nat → M (List Nat) := fun l => l.filterMapM fun x => tick s!"{x}" (if even x then some x else none)
@[noinline, nospecialize] def lflatMap {M : Type → Type} [Monad M] [Tick M] : List Nat → M (List Nat) := fun l => l.flatMapM fun x => tick s!"{x}" [x, x]
@[noinline, nospecialize] def lfind {M : Type → Type} [Monad M] [Tick M] : List Nat → M (Option Nat) := fun l => l.findM? fun x => tick s!"{x}" (even x)
@[noinline, nospecialize] def lfindSome {M : Type → Type} [Monad M] [Tick M] : List Nat → M (Option Nat) := fun l => l.findSomeM? fun x => tick s!"{x}" (if even x then some (x * 5) else none)
@[noinline, nospecialize] def lforIn {M : Type → Type} [Monad M] [Tick M] : List Nat → M Nat := fun l => do let mut s := 0; for x in l do { if x == 3 then break; s := s * 2 + (← tick s!"{x}" x) }; return s
@[noinline, nospecialize] def lforInC {M : Type → Type} [Monad M] [Tick M] : List Nat → M Nat := fun l => do let mut s := 0; for x in l do { if x == 2 then continue; s := s * 2 + (← tick s!"{x}" x) }; return s
@[noinline, nospecialize] def lforInR {M : Type → Type} [Monad M] [Tick M] : List Nat → M Nat := fun l => do let mut s := 0; for x in l do { if x == 2 then return 77; s := s * 2 + (← tick s!"{x}" x) }; return s
@[noinline, nospecialize] def lforIn' {M : Type → Type} [Monad M] [Tick M] : List Nat → M Nat := fun l => do let mut s := 0; for h : x in l do { s := s * 2 + (← tick s!"{x}" x) }; return s
@[noinline, nospecialize] def lmapIdx {M : Type → Type} [Monad M] [Tick M] : List Nat → M (List Nat) := fun l => l.mapIdxM fun i x => tick s!"{x}" (x + i)
@[noinline, nospecialize] def lmapFinIdx {M : Type → Type} [Monad M] [Tick M] : List Nat → M (List Nat) := fun l => l.mapFinIdxM fun i x _ => tick s!"{x}" (x + i)
def lists : IO Unit := do
  for l in ([[], [1], [1, 2], [2, 1], l3, [4, 4, 5, 6]] : List (List Nat)) do
    IO.println s!"{l}"
    say "forM" (lforM (M := Log) l); say "forA" (lforA (M := Log) l); say "foldlM" (lfoldl (M := Log) l); say "foldrM" (lfoldr (M := Log) l)
    say "anyM" (lany (M := Log) l); say "allM" (lall (M := Log) l); say "mapM" (lmap (M := Log) l); say "mapM'" (lmap' (M := Log) l); say "mapA" (lmapA (M := Log) l)
    say "filterM" (lfilter (M := Log) l); say "filterRevM" (lfilterRev (M := Log) l); say "filterMapM" (lfilterMap (M := Log) l); say "flatMapM" (lflatMap (M := Log) l)
    say "findM?" (lfind (M := Log) l); say "findSomeM?" (lfindSome (M := Log) l); say "forIn" (lforIn (M := Log) l); say "forIn continue" (lforInC (M := Log) l); say "forIn return" (lforInR (M := Log) l); say "forIn'" (lforIn' (M := Log) l)
    say "mapIdxM" (lmapIdx (M := Log) l); say "mapFinIdxM" (lmapFinIdx (M := Log) l)
#eval lists
-- arrays
@[noinline, nospecialize] def aforM {M : Type → Type} [Monad M] [Tick M] : Array Nat → M PUnit := fun l => l.forM fun x => tick s!"{x}" ⟨⟩
@[noinline, nospecialize] def aforM1 {M : Type → Type} [Monad M] [Tick M] : Array Nat → M PUnit := fun l => l.forM (start := 1) (stop := 9) fun x => tick s!"{x}" ⟨⟩
@[noinline, nospecialize] def aforRev {M : Type → Type} [Monad M] [Tick M] : Array Nat → M PUnit := fun l => l.forRevM fun x => tick s!"{x}" ⟨⟩
@[noinline, nospecialize] def afoldl {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Nat := fun l => l.foldlM (fun s x => tick s!"{x}" (s * 2 + x)) 0
@[noinline, nospecialize] def afoldl2 {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Nat := fun l => l.foldlM (fun s x => tick s!"{x}" (s * 2 + x)) 0 1 2
@[noinline, nospecialize] def afoldr {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Nat := fun l => l.foldrM (fun x s => tick s!"{x}" (s * 2 + x)) 0
@[noinline, nospecialize] def afoldr2 {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Nat := fun l => l.foldrM (fun x s => tick s!"{x}" (s * 2 + x)) 0 9 1
@[noinline, nospecialize] def aany {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Bool := fun l => l.anyM fun x => tick s!"{x}" (even x)
@[noinline, nospecialize] def aall {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Bool := fun l => l.allM fun x => tick s!"{x}" (!even x)
@[noinline, nospecialize] def amap {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Array Nat) := fun l => l.mapM fun x => tick s!"{x}" (x + 1)
@[noinline, nospecialize] def amapIdx {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Array Nat) := fun l => l.mapIdxM fun i x => tick s!"{x}" (x + i)
@[noinline, nospecialize] def amapFinIdx {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Array Nat) := fun l => l.mapFinIdxM fun i x _ => tick s!"{x}" (x + i)
@[noinline, nospecialize] def afilter {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Array Nat) := fun l => l.filterM fun x => tick s!"{x}" (even x)
@[noinline, nospecialize] def afilterRev {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Array Nat) := fun l => l.filterRevM fun x => tick s!"{x}" (even x)
@[noinline, nospecialize] def afilterMap {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Array Nat) := fun l => l.filterMapM fun x => tick s!"{x}" (if even x then some x else none)
@[noinline, nospecialize] def aflatMap {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Array Nat) := fun l => l.flatMapM fun x => tick s!"{x}" #[x, x]
@[noinline, nospecialize] def afind {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Option Nat) := fun l => l.findM? fun x => tick s!"{x}" (even x)
@[noinline, nospecialize] def afindIdx {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Option Nat) := fun l => l.findIdxM? fun x => tick s!"{x}" (even x)
@[noinline, nospecialize] def afindRev {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Option Nat) := fun l => l.findRevM? fun x => tick s!"{x}" (even x)
@[noinline, nospecialize] def afindSome {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Option Nat) := fun l => l.findSomeM? fun x => tick s!"{x}" (if even x then some (x * 5) else none)
@[noinline, nospecialize] def afindSomeRev {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Option Nat) := fun l => l.findSomeRevM? fun x => tick s!"{x}" (if even x then some (x * 5) else none)
@[noinline, nospecialize] def amodify {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Array Nat) := fun l => l.modifyM 1 fun x => tick s!"{x}" (x + 1)
@[noinline, nospecialize] def azip {M : Type → Type} [Monad M] [Tick M] : Array Nat → M (Array Nat) := fun l => l.zipWithM (fun x y => tick s!"{x}{y}" (x + y)) #[7, 8]
@[noinline, nospecialize] def aforIn {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Nat := fun l => do let mut s := 0; for x in l do { if x == 3 then break; s := s * 2 + (← tick s!"{x}" x) }; return s
@[noinline, nospecialize] def aforIn' {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Nat := fun l => do let mut s := 0; for h : x in l do { s := s * 2 + (← tick s!"{x}" x) }; return s
@[noinline, nospecialize] def aforInRev {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Nat := fun l => do let mut s := 0; for x in l.toSubarray 0 2 do { s := s * 2 + (← tick s!"{x}" x) }; return s
@[noinline, nospecialize] def sfoldl {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Nat := fun l => (l.toSubarray 1 9).foldlM (fun s x => tick s!"{x}" (s * 2 + x)) 0
@[noinline, nospecialize] def sfoldr {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Nat := fun l => (l.toSubarray 1 9).foldrM (fun x s => tick s!"{x}" (s * 2 + x)) 0
@[noinline, nospecialize] def sany {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Bool := fun l => (l.toSubarray 1 9).anyM fun x => tick s!"{x}" (even x)
@[noinline, nospecialize] def sall {M : Type → Type} [Monad M] [Tick M] : Array Nat → M Bool := fun l => (l.toSubarray 1 9).allM fun x => tick s!"{x}" (even x)
@[noinline, nospecialize] def sforM {M : Type → Type} [Monad M] [Tick M] : Array Nat → M PUnit := fun l => (l.toSubarray 1 9).forM fun x => tick s!"{x}" ⟨⟩
@[noinline, nospecialize] def sforRev {M : Type → Type} [Monad M] [Tick M] : Array Nat → M PUnit := fun l => (l.toSubarray 1 9).forRevM fun x => tick s!"{x}" ⟨⟩
def arrays : IO Unit := do
  for l in ([#[], #[1], #[1, 2], #[2, 1], a3, #[4, 4, 5, 6]] : List (Array Nat)) do
    IO.println s!"{l}"
    say "forM" (aforM (M := Log) l); say "forM 1" (aforM1 (M := Log) l); say "forRevM" (aforRev (M := Log) l); say "foldlM" (afoldl (M := Log) l); say "foldlM 1 2" (afoldl2 (M := Log) l); say "foldrM" (afoldr (M := Log) l); say "foldrM 9 1" (afoldr2 (M := Log) l)
    say "anyM" (aany (M := Log) l); say "allM" (aall (M := Log) l); say "mapM" (amap (M := Log) l); say "mapIdxM" (amapIdx (M := Log) l); say "mapFinIdxM" (amapFinIdx (M := Log) l)
    say "filterM" (afilter (M := Log) l); say "filterRevM" (afilterRev (M := Log) l); say "filterMapM" (afilterMap (M := Log) l); say "flatMapM" (aflatMap (M := Log) l)
    say "findM?" (afind (M := Log) l); say "findIdxM?" (afindIdx (M := Log) l); say "findRevM?" (afindRev (M := Log) l); say "findSomeM?" (afindSome (M := Log) l); say "findSomeRevM?" (afindSomeRev (M := Log) l)
    say "modifyM" (amodify (M := Log) l); say "zipWithM" (azip (M := Log) l); say "forIn" (aforIn (M := Log) l); say "forIn'" (aforIn' (M := Log) l); say "forIn subarray" (aforInRev (M := Log) l)
    say "subarray foldlM" (sfoldl (M := Log) l); say "subarray foldrM" (sfoldr (M := Log) l); say "subarray anyM" (sany (M := Log) l); say "subarray allM" (sall (M := Log) l); say "subarray forM" (sforM (M := Log) l); say "subarray forRevM" (sforRev (M := Log) l)
#eval arrays
