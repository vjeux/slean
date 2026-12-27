import KernelLevels.Right
import Std.Data.HashMap
open KernelLevels

/-!
`tie TRACE`: what the functions of the kernel's `level.rs` answered, asked again of the model that `KernelLevels/Right.lean` proves right;
and whether the kernel's store has each level once, which the model goes by. `the_levels_are_the_proved_ones`
(engines/slean-kernel/src/level.rs) writes the trace.
-/

deriving instance Hashable for Level

def nat! (w : String) : IO Nat := match w.toNat? with
  | some n => return n
  | none => throw (.userError s!"no number: {w}")

structure Trace where
  levels : Std.HashMap Nat Level := {}
  ids : Std.HashMap Level Nat := {}
  asked : Nat := 0
  wrong : Nat := 0

def Trace.level! (t : Trace) (w : String) : IO Level := do
  let some l := t.levels[(← nat! w)]? | throw (.userError s!"no level: {w}")
  return l

def Trace.node! (t : Trace) : List String → IO Level
  | ["zero"] => return .zero
  | ["succ", a] => return .succ (← t.level! a)
  | ["max", a, b] => return .max (← t.level! a) (← t.level! b)
  | ["imax", a, b] => return .imax (← t.level! a) (← t.level! b)
  | ["param", n] => return .param (← nat! n)
  | ["mvar", n] => return .mvar (← nat! n)
  | ws => throw (.userError s!"no level: {ws}")

/-- A form as the code says it: `condition:number:parameter+number,…` for each, the numbers of a condition between dots. The code has the
parameters by its store's numbers, so the order in which they stand says nothing: `said`. -/
def form! (w : String) : IO Form := (words w ";").mapM fun e => do
  let [p, n, vs] := e.splitOn ":" | throw (.userError s!"no form: {w}")
  let vars ← (words vs ",").mapM fun x => do
    let [v, k] := x.splitOn "+" | throw (.userError s!"no form: {w}")
    return (← nat! v, ← nat! k)
  return (← (words p ".").mapM nat!, { number := ← nat! n, vars })
where words (w sep : String) : List String := (w.splitOn sep).filter (· != "")

def said (f : Form) : List (List Var × Nat × List (Var × Nat)) :=
  let less (a b : List Var) : Bool := decide (a ≤ b)
  (f.map fun (p, x) => (p.mergeSort, x.number, x.vars.mergeSort fun a b => decide (a.1 ≤ b.1))).mergeSort fun a b => less a.1 b.1

/-- Whether the model answers what the kernel did, which is the word after the question's. -/
def Trace.same (t : Trace) : List String → IO Bool
  | ["level_equiv", r, a, b] => return levelEquiv (← t.level! a) (← t.level! b) == (r == "1")
  | ["level_geq", r, a, b] => return levelGeq (← t.level! a) (← t.level! b) == (r == "1")
  | ["form", r, a] => return said (form (← t.level! a)) == said (← form! r)
  | ["same", r, a, b] => return KernelLevels.same (form (← t.level! a)) (form (← t.level! b)) == (r == "1")
  | ["at_most", r, a, b] => return atMost (form (← t.level! a)) (form (← t.level! b)) == (r == "1")
  | ["is_norm_lt", r, a, b] => return isNormLt (← t.level! a) (← t.level! b) == (r == "1")
  | ["is_not_zero", r, a] => return isNotZero (← t.level! a) == (r == "1")
  | ["normalizes_to_zero", r, a] => return normalizesToZero (← t.level! a) == (r == "1")
  | "names_one_of" :: r :: a :: ps => return namesOneOf (← ps.mapM nat!) (← t.level! a) == (r == "1")
  | ["normalize", r, a] => return normalize (← t.level! a) == (← t.level! r)
  | ["mk_max_simp", r, a, b] => return mkMaxSimp (← t.level! a) (← t.level! b) == (← t.level! r)
  | ["mk_imax_simp", r, a, b] => return mkIMaxSimp (← t.level! a) (← t.level! b) == (← t.level! r)
  | ["mk_level_max_prime", r, a, b] => return mkLevelMax' (← t.level! a) (← t.level! b) == (← t.level! r)
  | ["mk_level_imax_prime", r, a, b] => return mkLevelIMax' (← t.level! a) (← t.level! b) == (← t.level! r)
  | "instantiate_level" :: r :: a :: by_ => instantiated false r a by_
  | "instantiate_level'" :: r :: a :: by_ => instantiated true r a by_
  | "undef_param" :: r :: a :: ps => return undefParam (← ps.mapM nat!) (← t.level! a) == r.toNat?
  | ws => throw (.userError s!"what is this? {ws}")
where
  instantiated (ofMeta : Bool) (r a : String) (by_ : List String) : IO Bool := do
    let (ps, ls) := by_.span (· != "by")
    return instantiateLevel (← ps.mapM nat!) (← (ls.drop 1).mapM t.level!) ofMeta (← t.level! a) == (← t.level! r)


def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: tie TRACE")
  let mut t : Trace := {}
  for line in (← IO.FS.readFile file).splitOn "\n" do
    let right ← match (line.splitOn " ").filter (· != "") with
      | [] => pure true
      | "level" :: id :: flag :: node =>
        let (id, l) := (← nat! id, ← t.node! node)
        let once := !t.ids.contains l && !t.levels.contains id
        t := { t with levels := t.levels.insert id l, ids := t.ids.insert l id }
        pure (once && hasParam l == (flag == "1"))
      | ws =>
        t := { t with asked := t.asked + 1 }
        t.same ws
    if !right then
      t := { t with wrong := t.wrong + 1 }
      if t.wrong ≤ 8 then IO.println s!"NOT AS THE MODEL SAYS: {line}"
  IO.println s!"{t.levels.size} levels, {t.asked} questions; {t.wrong} differ"
  return if t.wrong == 0 && t.asked > 0 then 0 else 1
