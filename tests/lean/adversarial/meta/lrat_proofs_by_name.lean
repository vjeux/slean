import Lean
/-!
LRAT proofs that no solver writes: steps whose ids have gaps, repeat or go down, hints that name no step, numbers past
2^64, several empty clauses or none. `LRAT.trim` reads its tables with `!` and goes on after a panic, so what comes out
follows from its steps, and so do the two printers and the parser (spec 028 FR2, FR4). The library's functions are called
by their names, since the compiler copies some of them into what calls them.
-/
open Std.Tactic.BVDecide Lean.Meta.Tactic.BVDecide
abbrev Proof := Array LRAT.IntAction

structure Library where
  parse : ByteArray → Except String Proof
  text : Proof → String
  binary : Proof → ByteArray
  trim : Proof → Except String Proof
  check : Proof → Std.Sat.CNF Nat → Bool
unsafe def library : Lean.CoreM Library := do
  let the {α : Type} (f : Lean.Name) : Lean.CoreM α := do Lean.ofExcept ((← Lean.getEnv).evalConst α {} f)
  let (parse, check) := (← the ``LRAT.parseLRATProof, ← the ``LRAT.check)
  let (text, binary) := (← the ``LRAT.lratProofToString, ← the ``LRAT.lratProofToBinary)
  return { parse, text, binary, check, trim := ← the ``Lean.Meta.Tactic.BVDecide.LRAT.trim }

abbrev M := StateM UInt64
def below (n : Nat) : M Nat := do
  let mut x ← get
  x := x ^^^ (x <<< 13); x := x ^^^ (x >>> 7); x := x ^^^ (x <<< 17)
  set x
  return (x >>> 16).toNat % n
def pick [Inhabited α] (xs : Array α) : M α := return xs[← below xs.size]!

/-- A proof. Its hints name lower ids or none: `trim` doesn't end on a step past the end of its table that needs itself. -/
def odd (wild : Bool) : M Proof := do
  let mut id := 2 + (← below 9)
  let mut proof := #[]
  for _ in [0:1 + (← below 9)] do
    match ← below 8 with
    | 0 => if wild then id := 2 + (← below 12) else id := id + 1
    | 1 => if wild then id := id + 2 + (← below 3) else id := id + 1
    | _ => id := id + 1
    let last := id
    let hint : M Nat := do
      match ← below 24 with
      | 0 => if wild then pick #[2 ^ 62, 2 ^ 63, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 100] else return 1
      | 1 => if wild then return 40 + (← below 3) else return 1
      | _ => return 1 + (← below (last - 1))
    let hints (n : Nat) : M (Array Nat) := (Array.range n).mapM fun _ => hint
    let literal : M Int := do
      let v ← pick (#[1, 2, 3, 63, 64, 2 ^ 30, 2 ^ 31 - 1, 2 ^ 31] ++ if wild then #[2 ^ 63 - 1, 2 ^ 63, 2 ^ 64, 2 ^ 100] else #[])
      return if (← below 2) == 0 then v else -v
    let clause ← (Array.range (1 + (← below 3))).mapM fun _ => literal
    let few ← hints (← below 4)
    match ← below 6 with
    | 0 => proof := proof.push (.del few)
    | 1 | 2 => proof := proof.push (.addEmpty id few)
    | 3 =>
      let groups ← (Array.range (← below 3)).mapM fun n => do return (← hint, ← hints n)
      proof := proof.push (.addRat id clause (clause[0]!.natAbs, clause[0]! > 0) few groups)
    | _ => proof := proof.push (.addRup id clause few)
  return proof

def bytes (b : ByteArray) : String := toString b.toList
def answer (l : Library) : Except String Proof → String
  | .ok p => l.text p
  | .error e => s!"error: {e}\n"

/-- Everything that is asked about a proof. -/
def all (l : Library) (p : Proof) : String :=
  let text := l.text p
  let read := l.parse text.toUTF8
  -- a text that is cut, and one with another byte in it
  let cut := (Array.range (min text.utf8ByteSize 40)).map fun n => answer l (l.parse (text.toUTF8.extract 0 (text.utf8ByteSize - n)))
  let other := (Array.range (min text.utf8ByteSize 40)).map fun n => answer l (l.parse (text.toUTF8.set! (n * 7 % text.utf8ByteSize) 48))
  s!"{text}{bytes (l.binary p)}\n{answer l read}{answer l (l.parse (l.binary p))}{answer l (l.trim p)}{String.join cut.toList}{String.join other.toList}"

unsafe def run (seed count : Nat) (wild : Bool) (full : Nat) : Lean.CoreM Unit := do
  let l ← library
  let mut s : UInt64 := 0x9E3779B97F4A7C15 * (seed.toUInt64 + 1)
  let mut sum : UInt64 := 7
  for k in [0:count] do
    let (p, s') := (odd wild).run s
    s := s'
    let what := all l p
    if k < full then IO.println s!"{k}: {l.text p}trimmed:\n{answer l (l.trim p)}"
    sum := mixHash sum (hash what)
    if (k + 1) % 100 == 0 then IO.println s!"{k + 1} {sum}"

-- ids in a row, and hints of the steps before
#eval run 1 500 false 3
-- everything else, with the panics as they come
#eval run 2 100 true 6

/-- A formula on two or three atoms and the empty clause, and a proof of one to three steps, most of them RAT steps whose
groups name the clauses with the pivot's negation. The last step needs only the empty clause, so the proof is valid if
each step before it passes. -/
def tiny : M (Std.Sat.CNF Nat × Proof) := do
  let atoms := 2 + (← below 2)
  let literal : M (Nat × Bool) := return (← below atoms, (← below 2) == 0)
  let clause : M (List (Nat × Bool)) := (List.range (1 + (← below 3))).mapM fun _ => literal
  let int : Nat × Bool → Int := fun (a, b) => if b then a + 1 else -(a + 1 : Int)
  let mut clauses ← (Array.range (1 + (← below 4))).mapM fun _ => clause
  clauses := clauses.push []
  let formula : Std.Sat.CNF Nat := ⟨clauses.map .ofLiterals⟩
  let last := clauses.size
  let mut proof := #[]
  for _ in [0:1 + (← below 3)] do
    let n := clauses.size
    let hint : M Nat := do
      let h ← below (n + 2)
      return if h == last && (← below 8) != 0 then 1 else h
    let hints (most : Nat) : M (Array Nat) := do (Array.range (← below (most + 1))).mapM fun _ => hint
    let c ← clause
    match ← below 8 with
    | 0 => proof := proof.push (.del ((← hints 2).filter (· != last)))
    | 1 | 2 =>
      proof := proof.push (.addRup 0 (c.map int).toArray (← hints 3))
      clauses := clauses.push c
    | _ =>
      let (atom, sign) ← if (← below 12) == 0 then literal else pure c.head!
      let mut groups := #[]
      for i in [0:n] do
        let needed := clauses[i]!.contains (atom, !sign)
        let odd := (← below (if needed then 16 else 12)) == 0
        if needed != odd then groups := groups.push (i + 1, ← hints 2)
      proof := proof.push (.addRat 0 (c.map int).toArray (atom + 1, sign) (← hints 1) groups)
      clauses := clauses.push c
  return (formula, proof.push (.addEmpty 0 #[last]))
unsafe def steps (seed count : Nat) : Lean.CoreM Unit := do
  let l ← library
  let mut s : UInt64 := 0x9E3779B97F4A7C15 * (seed.toUInt64 + 1)
  let mut sum : UInt64 := 7
  let mut valid := 0
  for k in [0:count] do
    let ((formula, proof), s') := tiny.run s
    s := s'
    let verdict := l.check proof formula
    sum := mixHash sum (if verdict then 1 else 2)
    if verdict then valid := valid + 1
    if (k + 1) % 1000 == 0 then IO.println s!"{k + 1} {valid} {sum}"
#eval steps 3 10000

-- a certificate of the two formulas `x`, `¬x`, with each number that a hint, a literal and an atom can have
unsafe def checks : Lean.CoreM Unit := do
  let l ← library
  for v in #[0, 1, 2, 2 ^ 31 - 2, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 100] do
    let formula : Std.Sat.CNF Nat := ⟨#[.ofLiterals [(v, true)], .ofLiterals [(v, false)]]⟩
    let proofs : List Proof := [#[.addEmpty 3 #[1, 2]], #[.addEmpty 3 #[1, 1]], #[.addEmpty 3 #[1, v]], #[.addRup 3 #[(v : Int) + 1] #[1], .addEmpty 4 #[3, 2]],
      #[.addRup 3 #[-(v : Int) - 1] #[1], .addEmpty 4 #[3, 1]], #[.del #[v], .addEmpty 3 #[1, 2]]]
    IO.println s!"{v}: {proofs.map (l.check · formula)}"
#eval checks
