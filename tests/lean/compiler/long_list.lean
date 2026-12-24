import Lean
/-!
spec 015 FR92: a definition with thousands of parts is compiled in time that grows with their number. Each number of a list is a function
of its own (`d._closed_7`), and after each pass the compiler asks of every function whether another one has its name. slean looked for
each in a list of all of them (Dec 23 and 24, 2026): 20,000 numbers took 73 s, where stock Lean takes 18.
-/
open Lean

/-- The processor time that this thread has taken, in milliseconds; 0 where the system has no such file. -/
def taken : IO Nat := do
  let path : System.FilePath := "/proc/thread-self/schedstat"
  unless ← path.pathExists do return 0
  return ((← IO.FS.readFile path).takeWhile Char.isDigit).toNat! / 1000000

/-- Defines `name` as the list of `n` numbers from `first` on, and says how long its compilation took. (A list of the numbers of another
one would take that one's functions, and make none.) -/
def once (name : Name) (first n : Nat) : CoreM Nat := do
  let nat := mkConst ``Nat
  let list := (List.range n).foldr (init := mkApp (mkConst ``List.nil [0]) nat) fun i l =>
    mkApp3 (mkConst ``List.cons [0]) nat (mkRawNatLit (first + i)) l
  let decl := .defnDecl { name, levelParams := [], type := mkApp (mkConst ``List [0]) nat, value := list, hints := .abbrev, safety := .safe }
  addDecl decl
  let before ← taken
  compileDecl decl
  return (← taken) - before

/-- The shorter of two times: what else the machine does makes one longer, never shorter. -/
def compiled (n : Nat) : CoreM Nat := do
  return min (← once (.num `first n) (1000000 * n) n) (← once (.num `second n) (1000000 * n + n) n)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

#eval show CoreM Unit from do
  let small ← compiled 2000
  let large ← compiled 8000
  -- (four times the numbers take about five times as long, in stock Lean too; the square would be sixteen times)
  logInfo m!"{if large ≤ 9 * small then "it grows with the numbers" else s!"{small} ms, then {large} ms"}"
