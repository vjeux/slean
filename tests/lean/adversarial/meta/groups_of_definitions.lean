import Lean
/-!
`Lean.SCC.scc`, the groups of definitions that depend on each other: every graph of three vertices, larger ones by chance, and
keys whose `==` and hash say odd things of them (spec 002 FR36).

It's asked by its name. A call written out would run a copy, which the compiler makes for the types and instances given,
`nospecialize` or not.
-/
open Lean

def bit (r i : Nat) : Bool := r.testBit i
def noise (seed a b : Nat) : Nat :=
  let h := seed.toUInt64 * 6364136223846793005 + a.toUInt64 * 1442695040888963407 + b.toUInt64 * 4354685564936845319
  (((h ^^^ (h >>> 29)) * 0xbf58476d1ce4e5b9) >>> 40).toNat
def digest (ls : List (List Nat)) : Nat := ls.foldl (fun h l => l.foldl (fun h x => (h * 31 + x + 1) % 1000000007) (h * 7 + 3)) 1

/-- The library's own (`Unit` for the type, which is erased). -/
abbrev Scc := Unit → BEq Nat → Hashable Nat → List Nat → (Nat → List Nat) → List (List Nat)
unsafe def scc : CoreM Scc := do ofExcept ((← getEnv).evalConst Scc {} ``SCC.scc)
unsafe def groups (vs : List Nat) (next : Nat → List Nat) : CoreM (List (List Nat)) :=
  return (← scc) () inferInstance inferInstance vs next
/-- The same with an equality and a hash of the test's own. -/
unsafe def odd (eq : Nat → Nat → Bool) (code : Nat → UInt64) (vs : List Nat) (next : Nat → List Nat) :
    CoreM (List (List Nat)) :=
  return (← scc) () ⟨eq⟩ ⟨code⟩ vs next

-- every graph of three vertices, in every order of asking
def graph3 (r : Nat) (a : Nat) : List Nat := [0, 1, 2].filter fun b => bit r (a * 3 + b)
#eval return digest (← (List.range 512).flatMapM fun r =>
  [[0, 1, 2], [2, 1, 0], [1, 1, 2, 0]].flatMapM fun vs => groups vs (graph3 r))
#eval digest <| (List.range 512).flatMap fun r => SCC.scc [0, 1, 2] (graph3 r)

-- larger ones: `d` edges from each vertex on average, successors named twice, and ones that aren't among the vertices
def graph (seed n d : Nat) (a : Nat) : List Nat := (List.range d).filterMap fun k =>
  let b := noise seed (a * 100 + k) n % (n + n / 8 + 1)
  if noise (seed + 1) a k % 3 == 0 then none else some b
#eval [1, 2, 3, 5].mapM fun d => return digest (← (List.range 60).flatMapM fun n => groups (List.range n) (graph (n + d) n d))
#eval groups (List.range 30) (graph 11 30 2)
-- a chain and a circle of 3,000
#eval return (← groups (List.range 3000) fun a => if a < 2999 then [a + 1] else []).length
#eval return (← groups (List.range 3000) fun a => [(a + 1) % 3000]).map List.length

/-- To the next ones only, so that it ends whatever `==` says. -/
def later (seed n : Nat) (a : Nat) : List Nat := (graph seed n 3 a).filter (· > a)

-- one hash for all; hashes that differ in high bits alone; equal keys of other hashes; `==` that isn't symmetric, or holds of
-- nothing, or of neighbours, or of everything
#eval return digest (← odd (· == ·) (fun _ => 7) (List.range 20) (graph 3 20 3))
#eval return digest (← odd (· == ·) (fun n => n.toUInt64 <<< 60) (List.range 20) (graph 4 20 3))
#eval odd (fun a b => a % 5 == b % 5) (·.toUInt64) (List.range 20) (later 5 20)
#eval odd (fun a b => a % 5 == b % 5) (fun n => (n % 5).toUInt64) (List.range 20) (graph 5 20 3)
#eval odd (· ≤ ·) (fun n => (n / 4).toUInt64) (List.range 12) (later 6 12)
#eval odd (fun _ _ => false) (·.toUInt64) (List.range 8) (later 7 8)
#eval odd (fun a b => a / 2 == b / 2 || a + 1 == b) (fun _ => 1) (List.range 12) (later 8 12)
#eval odd (fun _ _ => true) (fun _ => 1) (List.range 12) (later 9 12)
-- a vertex is stored again where a neighbour has no data even after it was visited, which decides what is found later if
-- `==` doesn't hold of the vertex and itself
#eval odd (fun a b => [(0, 0), (2, 0), (2, 1)].contains (a, b)) (fun _ => 1) [1, 0] fun a => if a == 1 then [2, 2] else []
#eval odd (fun a b => [(2, 0), (2, 1)].contains (a, b)) (fun _ => 1) [0, 1] fun a => if a == 0 then [1, 2] else []
-- equalities and graphs by chance, to later vertices only
#eval return digest (← (List.range 3000).flatMapM fun s =>
  odd (fun a b => noise s a b % 5 < s % 6 || a == b && s % 2 == 0) (fun n => (noise s n 1 % (s % 3 + 1)).toUInt64)
    (List.range (s % 5 + 2)) (later s (s % 5 + 2)))
