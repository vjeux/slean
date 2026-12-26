import Lcnf.Read

/-!
# Damage

The comparison is proved, its reader isn't: whatever that lost of both codes, nobody would see. So the new code is damaged in the text of the dump,
one word at a time, and what's said of it then is looked at. (Not every damage is one: a variable may be a copy of the other one.)
-/

namespace Lcnf.Read

/-- What a word of the code is. -/
inductive Spot where
  | var | field | number | text | con
  | fn (args : String)

/-- The words of the new code that can be damaged, and the variables that are there before each of them. -/
def spots (w : Array String) : Array (Nat × Spot × Nat) × Array String := Id.run do
  let mut i := 0
  let mut fns := 0
  let mut out := #[]
  let mut vars := #[]
  while fns < 2 && i < w.size do
    if w[i]! == "fn" then fns := fns + 1
    i := i + 1
  i := i - 1
  while i < w.size do
    let n (k : Nat) := (w[i + k]?.bind (·.toNat?)).getD 0
    match w[i]! with
    | "fn" => for k in [0:n 1] do vars := vars.push w[i + 2 + k]!
              i := i + 2 + n 1
    | "let" => vars := vars.push w[i + 1]!; i := i + 2
    | "fun" => vars := vars.push w[i + 1]!; for k in [0:n 2] do vars := vars.push w[i + 3 + k]!
               i := i + 3 + n 2
    | "jp" => for k in [0:n 2] do vars := vars.push w[i + 3 + k]!
              i := i + 3 + n 2
    | "nat" => out := out.push (i + 1, .number, vars.size); i := i + 2
    | "num" => out := out.push (i + 2, .number, vars.size); i := i + 3
    | "str" => out := out.push (i + 1, .text, vars.size); i := i + 2
    | "proj" => out := (out.push (i + 2, .field, vars.size)).push (i + 3, .var, vars.size); i := i + 4
    | "const" => out := out.push (i + 1, .fn w[i + 2]!, vars.size); i := i + 3
    | "app" => out := out.push (i + 1, .var, vars.size); i := i + 3
    | "v" => out := out.push (i + 1, .var, vars.size); i := i + 2
    | "jmp" => i := i + 3
    | "cases" => out := out.push (i + 2, .var, vars.size); i := i + 3
    | "alt" => out := out.push (i + 1, .con, vars.size); for k in [0:n 2] do vars := vars.push w[i + 3 + k]!
               i := i + 3 + n 2
    | "ret" => out := out.push (i + 1, .var, vars.size); i := i + 2
    | _ => i := i + 1
  return (out, vars)

def next (r : UInt64) : UInt64 := r * 6364136223846793005 + 1442695040888963407

/-- The lines of one step with one word of the new code damaged, and what was done; nothing if there's no other word for the one that came up. -/
def damaged (ls : List String) (seed : UInt64) : Option (List String × String) := do
  let l ← ls.find? (·.startsWith "change ")
  let w := (l.splitOn " ").toArray
  let (at_, vars) := spots w
  let r := next (next seed)
  if at_.isEmpty then Option.none
  let (i, what, seen) ← at_[(r >>> 20).toNat % at_.size]?
  let r := next r
  let old := w[i]!
  let pick (a : Array String) : Option String := let a := a.filter (· != old); a[(r >>> 20).toNat % (max a.size 1)]?
  let new ← match what with
    | .var => pick (vars.extract 0 seen)
    | .field => some (if old == "0" then "1" else "0")
    | .number => old.toNat?.map fun n => toString (n + 1)
    | .text => some (old ++ "x")
    | .con => (ls.findSome? fun l => match l.splitOn " " with | "type" :: _ :: _ :: cs => if cs.contains old then some cs else Option.none | _ => Option.none).bind (pick ·.toArray)
    | .fn k =>
      let all := (List.range w.size).filterMap fun j => if w[j]! == "const" && w[j + 2]? == some k then w[j + 1]? else Option.none
      pick all.toArray
  let kind := match what with | .var => "variable" | .field => "field" | .number => "number" | .text => "text" | .con => "alternative" | .fn _ => "function"
  let named (s : String) : String := match what with
    | .con | .fn _ => (ls.findSome? fun l => match l.splitOn " " with | ["name", f, n] => if f == s then some n else Option.none | _ => Option.none).getD s
    | _ => s
  return (ls.map fun m => if m == l then " ".intercalate (w.set! i new).toList else m, s!"{kind} {named old} -> {named new} at {i}")

/-- The code without what nobody uses, and with one name for each variable: two that are the same then differ in nothing that counts. The variables
that it uses, too. (Only to see which damages are none.) -/
partial def cleaned (ρ : Std.HashMap Var Var) : Code → Code × Std.HashSet Var
  | .let_ x v k =>
    let to (y : Var) := ρ.getD y y
    let arg : Arg → Arg | .var y => .var (to y) | a => a
    match v with
    | .app y [] => cleaned (ρ.insert x (to y)) k
    | _ =>
      let v := match v with | .proj i y => .proj i (to y) | .const f as => .const f (as.map arg) | .app y as => .app (to y) (as.map arg) | v => v
      let (k, u) := cleaned ρ k
      if u.contains x then (.let_ x v k, v.vars u) else (k, u)
  | .func jp x ps b k =>
    let (k, u) := cleaned ρ k
    if u.contains x then let (b, w) := cleaned ρ b; (.func jp x ps b k, w.fold (·.insert ·) u) else (k, u)
  | .jmp j as =>
    let as := as.map fun | .var y => .var (ρ.getD y y) | a => a
    (.jmp j as, as.foldl (fun u a => match a with | .var y => u.insert y | _ => u) (({} : Std.HashSet Var).insert j))
  | .cases t x alts => let (a, u) := cleaned ρ alts; (.cases t (ρ.getD x x) a, u.insert (ρ.getD x x))
  | .alt c ys b r => let (b, u) := cleaned ρ b; let (r, w) := cleaned ρ r; (.alt c ys b r, w.fold (·.insert ·) u)
  | .rest b => let (b, u) := cleaned ρ b; (.rest b, u)
  | .ret x => (.ret (ρ.getD x x), ({} : Std.HashSet Var).insert (ρ.getD x x))
  | c => (c, {})

/-- The lines of a dump's steps. -/
def steps (s : String) : Array (List String) := Id.run do
  let mut all := #[]
  let mut now : Array String := #[]
  -- (line by line: a name may end in `step`, too)
  for l in s.splitOn "\n" do
    if l == "step" then
      all := all.push now.toList
      now := #[]
    else if l != "" then now := now.push l
  return all.push now.toList

/-- Whether `unreachable` stands anywhere in it. -/
def _root_.Lcnf.Code.dead : Code → Bool
  | .unreach => true
  | .let_ _ _ k => k.dead
  | .func _ _ _ b k => b.dead || k.dead
  | .cases _ _ alts => alts.dead
  | .alt _ _ b r => b.dead || r.dead
  | .rest b => b.dead
  | _ => false

/-- The code with `unreachable` in place of one of its ends, for each of them. -/
def _root_.Lcnf.Code.ends : Code → List Code
  | .let_ x v k => k.ends.map (.let_ x v)
  | .func jp x ps b k => b.ends.map (.func jp x ps · k) ++ k.ends.map (.func jp x ps b)
  | .cases t x alts => alts.ends.map (.cases t x)
  | .alt c ys b r => b.ends.map (.alt c ys · r) ++ r.ends.map (.alt c ys b)
  | .rest b => b.ends.map .rest
  | .ret _ | .jmp .. => [.unreach]
  | _ => []

end Lcnf.Read
