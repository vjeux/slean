/-!
What programs do with strings, one operation a line, timed by `cargo xtask op-bench` in stock Lean's
build and in slean's, compiled and with `lean --run` (spec 004 FR84).
-/
@[noinline] def mkS (k : Nat) : String := if k % 2 == 0 then "the quick brown fox jumps over the lazy dog, 1234567890 abcdefghijklmnopq" else "über die Größe der €-Zeichen: 𝔸𝔹ℂ und äöü, sowie ein ganz normaler Text dazu"
@[noinline] def walkRaw (s : String) (p : String.Pos.Raw) (acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => if p.atEnd s then acc else walkRaw s (p.next s) (acc + (p.get s).toNat) n
@[noinline] def walkBack (s : String) (p : String.Pos.Raw) (acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => if p.byteIdx == 0 then acc else let p := p.prev s; walkBack s p (acc + (p.get s).toNat) n
def walkPos (s : String) : Nat := Id.run do
  let mut p := s.startPos
  let mut n := 0
  while h : p ≠ s.endPos do
    n := n + (p.get h).toNat
    p := p.next h
  return n
@[noinline] def digits (n : Nat) : String := String.ofList ((List.range n).map fun i => Char.ofNat (49 + i))
@[noinline] def build (s : String) (n : Nat) : String := Id.run do
  let mut r := ""
  for i in [0:n] do r := r.push (if i % 3 == 0 then 'é' else 'x')
  return r ++ s
/-- Times the operation `name`, whose `i`th call is `f i`: prints the sum of its first 200 results, which
every build of this program gives, and the fewest hundredths of a nanosecond a call took in seven rounds.
With `OP_BENCH_ONLY` set, only the operations it names (separated by `;`) are timed; with `OP_BENCH_COUNT`
too, they are run that many times instead: for a profiler. -/
def op (name : String) (f : Nat → Nat) : IO Unit := do
  if let some only ← IO.getEnv "OP_BENCH_ONLY" then
    unless (only.splitOn ";").contains name do return
    if let some n := (← IO.getEnv "OP_BENCH_COUNT").bind String.toNat? then
      let mut s := 0
      for i in [0:n] do s := s + f i
      IO.println s!"{name}\t{s}\t0"
      return
  let t0 ← IO.monoNanosNow
  let mut check := 0
  for i in [0:200] do check := check + f i
  -- a round is 20 ms, 20 calls at least
  let n := min 20000 (max 20 (20000000 * 200 / max 1 ((← IO.monoNanosNow) - t0)))
  let mut best := 0
  let mut s := 0
  for round in [0:8] do
    let t0 ← IO.monoNanosNow
    for i in [0:n] do s := s + f i
    let t := (← IO.monoNanosNow) - t0
    -- (the first round compiles)
    if round == 1 || (round > 1 && t < best) then best := t
  if s == 1 then IO.println ""
  IO.println s!"{name}\t{check}\t{best * 100 / n}"
  (← IO.getStdout).flush

def main : IO Unit := do
  let d := digits 7
  let words := (mkS 0).splitOn " "
  for (w, s) in [("ascii", mkS 0), ("utf8", mkS 1)] do
    let n := s.length
    let t := mkS 0 ++ "x"
    op s!"{w}: get/next by raw position" fun i => walkRaw s 0 i n
    op s!"{w}: prev/get by raw position" fun i => walkBack s s.rawEndPos i n
    op s!"{w}: get/next by position" fun i => walkPos s + i
    op s!"{w}: foldl" fun i => s.foldl (fun n c => n + c.toNat) i
    op s!"{w}: toList foldl" fun i => s.toList.foldl (fun n c => n + c.toNat) i
    op s!"{w}: push 72, append" fun i => (build s (n + i - i)).length
    op s!"{w}: splitOn" fun i => (s.splitOn " ").length + i
    op s!"{w}: split" fun i => (s.split ' ').length + i
    op s!"{w}: map toUpper" fun i => (s.map Char.toUpper).length + i
    op s!"{w}: replace" fun i => (s.replace "e" "ee").length + i
    op s!"{w}: contains" fun i => if s.contains 'Q' then i else i + 1
    op s!"{w}: any" fun i => if s.any Char.isDigit then i else i + 1
    op s!"{w}: ==" fun i => if s == (if i % 2 == 0 then t else s) then i else i + 1
    op s!"{w}: <" fun i => if s < (if i % 2 == 0 then t else s) then i else i + 1
    op s!"{w}: hash" fun i => (hash s).toNat + i
    op s!"{w}: toList, ofList" fun i => (String.ofList s.toList).length + i
    op s!"{w}: drop/take" fun i => ((s.drop 5).take (10 + i % 10)).copy.length + i
    op s!"{w}: trimAscii" fun i => (s.trimAscii.copy).length + i
    op s!"{w}: isPrefixOf" fun i => if "the quick".isPrefixOf s then i else i + 1
    op s!"{w}: startsWith" fun i => if s.startsWith "the quick" then i else i + 1
    op s!"{w}: endsWith" fun i => if s.endsWith "dazu" then i else i + 1
    op s!"{w}: find" fun i => if (s.find? "dazu").isSome then i else i + 1
    op s!"{w}: interpolation" fun i => s!"{i} is {s} and {i + 1}".length
  op "toString Nat" fun i => (toString (i * 7919)).length
  op "toNat?" fun i => ((if i % 2 == 0 then d else "89").toNat?).getD 0 + i
  op "intercalate" fun i => (", ".intercalate (d :: words)).length + i
