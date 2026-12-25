import KernelSaid
import Std.Data.HashMap
open KernelSaid

/-!
`tie TRACE`: what the kernel kept of the constants of `TRACE`, and what it answered about objects that were held against that, done again by
the model that `said_iff` and `shown_iff` are about: the model has to keep the same bytes, and to give the same answers.
`the_text_is_the_proved_one` (engines/slean-kernel/src/said.rs) writes the trace.
-/

instance : Hashable No := ⟨fun (k, n) => mixHash (hash k.ctorIdx) (hash n)⟩

abbrev Nodes := Std.HashMap No Entry

def nat! (w : String) : IO Nat := match w.toNat? with
  | some n => return n
  | none => throw (.userError s!"no number: {w}")

/-- `n3`, `l0`, `e12`. -/
def no! (w : String) : IO No := do
  let n ← nat! (w.drop 1).toString
  match w.front with
  | 'n' => return (.name, n)
  | 'l' => return (.level, n)
  | 'e' => return (.term, n)
  | _ => throw (.userError s!"no name, level or term: {w}")

def entry! : List String → IO Entry
  | ["anonymous"] => return ⟨.anonymous, []⟩
  | "str" :: h :: p :: s => return ⟨.str (← s.mapM nat!) (← nat! h), [← no! p]⟩
  | ["num", h, p, n] => return ⟨.num (.small (← nat! n)) (← nat! h), [← no! p]⟩
  | "big" :: h :: p :: n => return ⟨.num (.big (← n.mapM nat!)) (← nat! h), [← no! p]⟩
  | ["zero"] => return ⟨.zero, []⟩
  | ["succ", a] => return ⟨.succ, [← no! a]⟩
  | ["max", a, b] => return ⟨.max, [← no! a, ← no! b]⟩
  | ["imax", a, b] => return ⟨.imax, [← no! a, ← no! b]⟩
  | ["param", n] => return ⟨.param, [← no! n]⟩
  | ["lmvar", n] => return ⟨.levelMVar, [← no! n]⟩
  | ["bvar", i] => return ⟨.bvar (← nat! i), []⟩
  | ["mvar", n] => return ⟨.mvar, [← no! n]⟩
  | ["sort", l] => return ⟨.sort, [← no! l]⟩
  | "const" :: n :: ls => return ⟨.const, (← no! n) :: (← ls.mapM no!)⟩
  | ["app", f, a] => return ⟨.app, [← no! f, ← no! a]⟩
  | ["lam", i, t, b, n] => return ⟨.lam (← nat! i), [← no! t, ← no! b, ← no! n]⟩
  | ["pi", i, t, b, n] => return ⟨.pi (← nat! i), [← no! t, ← no! b, ← no! n]⟩
  | ["let", i, t, v, b, n] => return ⟨.letE (← nat! i), [← no! t, ← no! v, ← no! b, ← no! n]⟩
  | ["nat", n] => return ⟨.nat (.small (← nat! n)), []⟩
  | "bignat" :: n => return ⟨.nat (.big (← n.mapM nat!)), []⟩
  | "text" :: s => return ⟨.text (← s.mapM nat!), []⟩
  | ["mdata", e] => return ⟨.mdata, [← no! e]⟩
  | ["proj", i, e, s] => return ⟨.proj (← nat! i), [← no! e, ← no! s]⟩
  | ws => throw (.userError s!"no name, level or term: {ws}")

/-- `KIND FLAGS / LISTS / COUNTS / PARTS / VALUE`. -/
def constant! (ws : List String) : IO (Constant No) := do
  let [kind :: flags, lists, counts, parts, value] := ws.splitOn "/" | throw (.userError s!"no constant: {ws}")
  let value ← value.mapM no!
  return {
    shape := ⟨← nat! kind, ← flags.mapM nat!, ← lists.mapM nat!⟩
    counts := ← counts.mapM nat!
    parts := ← parts.mapM no!
    value := value.head? }

/-- `PARTS / COUNT BYTES / COUNT BYTES / COUNT BYTES`, of names, levels and terms, as the code has them. -/
def kept! (ws : List String) : IO Kept := do
  let [parts, names, levels, terms] := ws.splitOn "/" | throw (.userError "no text")
  let part (ws : List String) : IO (Nat × Bytes) := do
    let count :: bytes := ws | throw (.userError "no part of a text")
    -- (the model has the last byte first)
    return (← nat! count, (← bytes.mapM nat!).reverse)
  return { parts := ← parts.mapM no!, names := ← part names, levels := ← part levels, terms := ← part terms }

/-- (The code has the names in one list, and the terms in another.) -/
def Kept.is (a b : Kept) : Bool :=
  let parts (k : Kept) (of : Kind) := k.parts.filter (·.1 = of)
  parts a .name = parts b .name && parts a .term = parts b .term && a.names = b.names && a.levels = b.levels && a.terms = b.terms

/-- What came of the constants so far. -/
structure Tally where
  constants : Nat := 0
  entries : Nat := 0
  asked : Nat := 0
  yes : Nat := 0
  shown : Nat := 0
  wrong : Nat := 0

def Tally.say (t : Tally) (what : String) : IO Tally := do
  if t.wrong < 8 then IO.println s!"constant {t.constants}: {what}"
  return { t with wrong := t.wrong + 1 }

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: tie TRACE")
  let mut store : Nodes := {}
  let mut heap : Nodes := {}
  let mut said : Option Said := none
  let mut t : Tally := {}
  for l in (← IO.FS.readFile file).splitOn "\n" do
    match (l.splitOn " ").filter (· != "") with
    | ["store"] => store := {}
    | "is" :: n :: node => store := store.insert (← no! n) (← entry! node)
    | "constant" :: c =>
      t := { t with constants := t.constants + 1 }
      -- (as deep as any term here)
      said := keep (store[·]?) (store.size + 1) (← constant! c)
      if said.isNone then t ← t.say "the kernel kept it, and the model doesn't"
    | "statement" :: k => if let some s := said then
        t := { t with entries := t.entries + s.statement.names.1 + s.statement.levels.1 + s.statement.terms.1 }
        unless Kept.is s.statement (← kept! k) do t ← t.say "the kernel wrote another statement than the model"
    | "value" :: k => if let some s := said then
        unless s.value.any (Kept.is · (← kept! k)) do t ← t.say "the kernel wrote another value than the model"
    | ["novalue"] => if let some s := said then
        if s.value.isSome then t ← t.say "the kernel wrote no value, and the model did"
    | ["objects"] => heap := {}
    | "at" :: n :: node => heap := heap.insert (← no! n) (← entry! node)
    | "ask" :: isSaid :: isShown :: d => if let some s := said then
        let d ← constant! d
        let mine := (s.isSaid (heap[·]?) d, s.isShownBy (heap[·]?) d)
        t := { t with asked := t.asked + 1, yes := t.yes + mine.1.toNat, shown := t.shown + mine.2.toNat }
        unless mine = (isSaid == "1", isShown == "1") do t ← t.say s!"of its {t.asked}th objects the kernel says {isSaid} {isShown}, the model {mine}"
    | [] => pure ()
    | w => throw (.userError s!"what is this? {w.take 3}")
  IO.println s!"{t.constants} constants, {t.entries} entries; {t.asked} questions, {t.yes} yes, {t.shown} shown; {t.wrong} differ"
  return if t.wrong == 0 && t.constants > 0 then 0 else 1
