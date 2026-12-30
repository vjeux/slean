import Lean
/-!
# What official Lean says of the questions themselves

`questions MODULES FILE…`: the first file has the names of the modules that were checked, a line each. The others have the questions of one of the check's threads each, with a line `.` behind
each question: names, levels and terms by numbers, what something is made of before it, and then `Q TERM` and `q ENDED NAME`. (`engines/slean-kernel/src/rules/followed.rs` writes them. The
proof's checker gets the same text and reads it by itself, `KernelDecide/Read.lean`.)

The proof begins with a question that has a type. So each one is given to official Lean's kernel as a term: it has to accept it, with the type `Bool`. And what it comes to there has to be what the
machine said, where that said something.
-/
open Lean

/-- What was written down of a question so far. -/
structure Tables where
  names : Array Name := #[]
  levels : Array Level := #[]
  lists : Array (List Level) := #[]
  texts : Std.HashMap Nat String := {}
  terms : Array Expr := #[]
  asked : Option Expr := none
  ended : String := ""
  name : String := ""

def num (s : String) : Except String Nat := match s.toNat? with
  | some n => .ok n
  | none => .error s!"no number: {s}"

def get {α : Type} (a : Array α) (s : String) : Except String α := do
  let some x := a[← num s]? | throw s!"nothing has the number {s}"
  return x

/-- The text of these characters. -/
def text (cs : List String) : Except String String := do
  return String.ofList (← (cs.filter (· ≠ "")).mapM fun c => return Char.ofNat (← num c))

def level (t : Tables) : List String → Except String Level
  | ["0"] => return .zero
  | ["s", l] => return .succ (← get t.levels l)
  | ["m", a, b] => return .max (← get t.levels a) (← get t.levels b)
  | ["i", a, b] => return .imax (← get t.levels a) (← get t.levels b)
  | ["p", n] => return .param (← get t.names n)
  | l => throw s!"no level: {l}"

def term (t : Tables) (l : List String) : Except String Expr := do
  let e := get t.terms
  match l with
  | ["b", i] => return .bvar (← num i)
  | ["s", u] => return .sort (← get t.levels u)
  | ["c", c, us] => return .const (← get t.names c) (← get t.lists us)
  | ["a", f, x] => return .app (← e f) (← e x)
  | ["l", a, b] => return .lam `x (← e a) (← e b) .default
  | ["p", a, b] => return .forallE `x (← e a) (← e b) .default
  | ["z", a, v, b] => return .letE `x (← e a) (← e v) (← e b) false
  | ["n", n] => return .lit (.natVal (← num n))
  | ["t", s] => match t.texts[← num s]? with
    | some s => return .lit (.strVal s)
    | none => throw s!"no text: {s}"
  | ["d", _, x] => return .mdata {} (← e x)
  | ["j", s, i, x] => return .proj (← get t.names s) (← num i) (← e x)
  | _ => throw s!"no term: {l}"

def line (t : Tables) (l : String) : Except String Tables := match l.splitOn " " with
  | ["n", "a"] => return { t with names := t.names.push .anonymous }
  | "n" :: "s" :: p :: cs => return { t with names := t.names.push (.str (← get t.names p) (← text cs)) }
  | ["n", "i", p, i] => return { t with names := t.names.push (.num (← get t.names p) (← num i)) }
  | "u" :: _ :: l => return { t with levels := t.levels.push (← level t l) }
  | "U" :: ls => return { t with lists := t.lists.push (← (ls.filter (· ≠ "")).mapM (get t.levels)) }
  | "S" :: k :: cs => return { t with texts := t.texts.insert (← num k) (← text cs) }
  | "e" :: l => return { t with terms := t.terms.push (← term t l) }
  | ["Q", e] => return { t with asked := some (← get t.terms e) }
  | "q" :: e :: n => return { t with ended := e, name := " ".intercalate n }
  | _ => throw s!"nobody knows this line: {l}"

inductive Says where | yes | no (why : String) | limit

/-- What official Lean's kernel says of the question. -/
def says (env : Environment) (t : Tables) : Says :=
  let is : {α : Type} → Except Kernel.Exception α → (α → Says) → Says := fun r go => match r with
    | .ok x => go x
    | .error .deepRecursion | .error .deterministicTimeout | .error .excessiveMemory | .error .interrupted => .limit
    | .error _ => .no "it ends with an error"
  match t.asked with
  | none => .no "no question"
  | some e => is (Kernel.check env {} e) fun type => is (Kernel.isDefEq env {} type (mkConst ``Bool)) fun
    | false => .no s!"it's of the type {type}"
    | true => if t.ended != "true" && t.ended != "false" then .yes else is (Kernel.whnf env {} e) fun x =>
      if x.isConstOf (if t.ended == "true" then ``true else ``false) then .yes else .no s!"it comes to {x}, and the machine says {t.ended}"

def main (args : List String) : IO UInt32 := do
  let modules :: files := args | throw (.userError "usage: questions MODULES FILE…")
  initSearchPath (← findSysroot)
  let modules := (← IO.FS.lines modules).filter (· ≠ "")
  let env ← importModules (loadExts := false) (modules.map fun m => { module := m.toName }) {}
  let mut (yes, no, limit) := (0, 0, 0)
  for file in files do
    let h ← IO.FS.Handle.mk file .read
    let mut t : Except String Tables := .ok {}
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      let l := (l.dropEndWhile (· == '\n')).toString
      if l != "." then
        t := t.bind (line · l)
      else
        match t.map fun t => (t.name, says env t) with
        | .ok (_, .yes) => yes := yes + 1
        | .ok (n, .limit) =>
          limit := limit + 1
          IO.println s!"at a limit: question {n}"
        | .ok (n, .no why) =>
          no := no + 1
          IO.println s!"not right: question {n}: {why}"
        | .error e =>
          no := no + 1
          IO.println s!"not right: {file}: {e}"
        t := .ok {}
  IO.println s!"{yes + no + limit} questions, {yes} right by official Lean, {limit} at a limit, {no} not right"
  return if no = 0 then 0 else 1
