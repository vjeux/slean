import Lcnf.Read
import Lcnf.ExtractClosed

/-!
# The pass in Rust, held against the proved one

For each step of `extractClosed` in a dump: the choices are read off the new code (which `let`s it took out, what it called the constants, and what's
gone), the proved pass makes its code of the old code by these choices, and the two have to be the same, the constants' code included. A constant that was
there before (another function has the same value) is only held against its code where the dump has that.

Nothing is proved here. What this takes wrongly of a step makes the two differ, or is wrong of both codes alike.
-/

namespace Lcnf.Held
open Lcnf.Read

/-- What the new code has at each variable that it gives a value: a constant, something else, or a function. -/
def lets_ : Code → Std.HashMap Var (Option Glob) → Std.HashMap Var (Option Glob)
  | .let_ x v k, m => lets_ k (m.insert x (match v with | .const f [] => some f | _ => Option.none))
  | .func _ x _ b k, m => lets_ k (lets_ b (m.insert x Option.none))
  | .cases _ _ a, m => lets_ a m
  | .alt _ _ b r, m => lets_ r (lets_ b m)
  | .rest b, m => lets_ b m
  | _, m => m

/-- The code with its variables numbered as they come. -/
partial def plain (c : Code) : Code := (go c {} 0).1 where
  go (c : Code) (ρ : Std.HashMap Var Var) (n : Var) : Code × Var :=
    let to (x : Var) := ρ.getD x (1000000 + x)
    let arg : Arg → Arg | .var x => .var (to x) | a => a
    match c with
    | .let_ x v k =>
      let v := match v with | .proj i y => .proj i (to y) | .const f as => .const f (as.map arg) | .app y as => .app (to y) (as.map arg) | v => v
      let (k, m) := go k (ρ.insert x n) (n + 1); (.let_ n v k, m)
    | .func jp x ps b k =>
      let (σ, m, qs) := ps.foldl (fun (σ, m, qs) p => (σ.insert p m, m + 1, m :: qs)) (ρ, n, [])
      let (b, m) := go b σ m
      let (k, l) := go k (ρ.insert x m) (m + 1); (.func jp m qs.reverse b k, l)
    | .jmp j as => (.jmp (to j) (as.map arg), n)
    | .cases t x a => let (a, m) := go a ρ n; (.cases t (to x) a, m)
    | .alt c ys b r =>
      let (σ, m, qs) := ys.foldl (fun (σ, m, qs) p => (σ.insert p m, m + 1, m :: qs)) (ρ, n, [])
      let (b, m) := go b σ m
      let (r, m) := go r ρ m; (.alt c qs.reverse b r, m)
    | .rest b => let (b, m) := go b ρ n; (.rest b, m)
    | .ret x => (.ret (to x), n)
    | c => (c, n)

/-- Which `let`s were taken out of the code, and as what: where the new code has a constant in place of the value, that; and where it has nothing any
more, the function whose code is the constant's, if the dump has one. -/
partial def taken (b : Block) (before after : Std.HashMap Var (Option Glob)) (byCode : Std.HashMap Code Glob) :
    Code → Lets → Std.HashMap Var Glob → Std.HashMap Var Glob
  | .let_ x v k, Γ, m =>
    let as_ : Option Glob := match after[x]?, before[x]? with
      | some (some f), some g => if g = some f then Option.none else some f
      | some _, _ => Option.none
      | Option.none, _ => (closed Γ x v).bind (byCode[·]?)
    match as_ with
    | some f => taken b before after byCode k (Γ.insert x (.const f [])) (m.insert x f)
    | Option.none => taken b before after byCode k (Γ.insert x v) m
  | .func _ _ _ b' k, Γ, m => taken b before after byCode k Γ (taken b before after byCode b' Γ m)
  | .cases _ _ a, Γ, m => taken b before after byCode a Γ m
  | .alt _ _ b' r, Γ, m => taken b before after byCode r Γ (taken b before after byCode b' Γ m)
  | .rest b', Γ, m => taken b before after byCode b' Γ m
  | _, _, m => m

/-- What the test says of a step: why it isn't what the proved pass makes of its choices, `none` if it is; how many constants it took out, how many of these
were held against their code, and what they're called. -/
structure Said where
  why : Option String := Option.none
  taken : Nat := 0
  held : Nat := 0
  names : List String := []

def extractClosed (b : Block) : Said := Id.run do
  let before := lets_ b.old.2 {}
  let after := lets_ b.new.2 {}
  let byCode : Std.HashMap Code Glob := b.body.fold (fun m f (ps, c) => if ps.isEmpty && f != b.self then m.insert (plain c) f else m) {}
  let took := taken b before after byCode b.old.2 {} {}
  let take (x : Var) := took.contains x
  let name (x : Var) := took.getD x 0
  let goes (x : Var) := !after.contains x
  let (c, new) := Lcnf.extractClosed take name goes b.old.1 b.old.2
  if b.old.1 != b.new.1 then return { why := "other parameters" }
  if !b.old.2.fresh (insertAll {} b.old.1) then return { why := "a variable gets its value twice, or has none" }
  if c != b.new.2 then return { why := "another code" }
  let mut held := 0
  for (f, d) in new do
    let some (ps, e) := b.body[f]? | continue
    if !ps.isEmpty then return { why := s!"{b.names[f]?.getD "?"}: a constant with parameters" }
    if plain e != d then return { why := s!"{b.names[f]?.getD "?"}: another code for the constant" }
    held := held + 1
  return ⟨Option.none, new.length, held, new.map fun (f, _) => b.names[f]?.getD "?"⟩

/-- What it says of the steps of one run over functions that are compiled together, and which functions that the run made are nobody's constants. -/
def run (bs : Array Block) : Array Said × List String :=
  let said := bs.map extractClosed
  let known : Std.HashSet String := said.foldl (fun m s => m.insertMany s.names) {}
  let made : Std.HashSet String := bs.foldl (fun m b => m.insertMany (b.made.toList.map fun f => b.names[f]?.getD "?")) {}
  (said, if said.any (·.why.isSome) then [] else made.toList.filter (!known.contains ·))

end Lcnf.Held
