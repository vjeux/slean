import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1): names a lossy codec would merge. Each name
below gets a constant of its own, `def <name> : Nat := <its index>`: if two of them were one name
anywhere between the elaborator, the kernel and the `.olean`, the second declaration would fail as
already declared, or a theorem would read another constant's value. Numbers sit on every machine
width boundary and past the last one, 2^64; strings look like the sentinels an encoder might reserve,
NUL bytes included.
-/
open Lean

namespace Adv.Names

def nums : List Nat :=
  [0, 1, 255, 256, 65535, 65536, 2^31 - 1, 2^31, 2^32 - 1, 2^32, 2^53, 2^63 - 1, 2^63,
   2^64 - 1, 2^64, 2^64 + 1, 2^64 + 17, 2^65, 2^128]

def strs : List String :=
  ["", "\x00", "\x00\x00", "\x00anonymous", "anonymous", "[anonymous]", "_root_", "_private",
   "_hyg", "_uniq", "dontcare", "_inaccessible", "«", "»", "«»", "a.b", ".", "..", "0", "1",
   "18446744073709551616", "é", "𝔸", "\uFFFF", "\uFEFF", " ", "\t", "\n", "\\", "\"", "'", "a\x00b",
   "\x00a", "a\x00", "_", "✝"]

def base : Name := `Adv.Names.c

/-- Two-level names a codec could confuse with one another or with the ones above:
`n.1.2` against `n.12`, `n."1.2"` and `n."1"."2"`; a number under a string and a string under a
number; numbers and strings at the root. -/
def mixed : List Name :=
  [ (base.num 1).num 2, base.num 12, base.str "1.2", (base.str "1").str "2",
    (base.num 1).str "2", (base.str "1").num 2, (base.num (2^64 - 1)).num 0, (base.num 0).num (2^64 - 1),
    (base.str "\x00").str "anonymous", (base.str "\x00").num 0, .num .anonymous 0,
    .num .anonymous (2^64 - 1), .str .anonymous "\x00anonymous", .str .anonymous "\x00",
    (Name.str .anonymous "\x00anonymous").str "P", (Name.str .anonymous "_root_").str "P",
    (base.num (2^64)).str "x", (base.num (2^64)).num (2^64 + 1), .num .anonymous (2^64) ]

def all : List Name := nums.map base.num ++ strs.map base.str ++ mixed

def nat : Expr := .const ``Nat []
def lit (n : Nat) : Expr := .lit (.natVal n)

def defnDecl (n : Name) (v : Nat) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := nat, value := lit v, hints := .abbrev,
              safety := .safe }

def thmDecl (n : Name) (c : Name) (v : Nat) : Declaration :=
  .thmDecl { name := n, levelParams := [], type := mkApp3 (.const ``Eq [1]) nat (.const c []) (lit v),
             value := mkApp2 (.const ``Eq.refl [1]) nat (lit v) }

end Adv.Names

open Adv.Names in
/-- info: 74 names, 74 distinct -/
#guard_msgs in
#eval do
  let ns := all
  logInfo m!"{ns.length} names, {(ns.foldl (fun (s : NameSet) n => s.insert n) {}).size} distinct"

open Adv.Names in
/-- info: declared 74 of 74 -/
#guard_msgs in
run_meta do
  let mut ok : Nat := 0
  for (n, i) in all.zipIdx do
    try
      addDecl (defnDecl n i)
      ok := ok + 1
    catch e => logInfo m!"declaring {repr n}: {e.toMessageData}"
  logInfo m!"declared {ok} of {all.length}"

/-! Each constant holds its own value, and the kernel refuses anyone else's. -/

open Adv.Names in
/-- info: 74 own values accepted, 74 neighbours' values rejected, 74 values read back -/
#guard_msgs in
run_meta do
  let mut own : Nat := 0
  let mut other : Nat := 0
  let mut back : Nat := 0
  for (n, i) in all.zipIdx do
    match (← getEnv).addDeclCore 200000000 512 (thmDecl (Name.num `Adv.Names.own i) n i) none with
    | .ok env => setEnv env; own := own + 1
    | .error _ => logInfo m!"{repr n}: its own value {i} rejected"
    match (← getEnv).addDeclCore 200000000 512 (thmDecl (Name.num `Adv.Names.other i) n (i + 1)) none with
    | .ok _ => logInfo m!"{repr n}: the value {i + 1} accepted"
    | .error _ => other := other + 1
    match (← getEnv).find? n with
    | some (.defnInfo d) =>
      if d.name == n && d.value == lit i then back := back + 1
      else logInfo m!"{repr n}: reads back as {repr d.name} := {d.value}"
    | _ => logInfo m!"{repr n}: not found"
  logInfo m!"{own} own values accepted, {other} neighbours' values rejected, {back} values read back"

/-! Names made in the surface syntax: escaped and unescaped dots, and other look-alikes. -/

def «a.b» : Nat := 1
def a.b : Nat := 2
def «a».«b.c» : Nat := 3
def «a.b».c : Nat := 4
def «𝔸» : Nat := 5
def «x y» : Nat := 6
def «_root_x» : Nat := 7
def «anonymous» : Nat := 8
def «[anonymous]» : Nat := 9

theorem names_distinct : («a.b», a.b, «a».«b.c», «a.b».c, «𝔸», «x y», «_root_x», «anonymous»,
    «[anonymous]») = (1, 2, 3, 4, 5, 6, 7, 8, 9) := rfl

#check «a.b»
#check a.b
#check «a».«b.c»
#check «a.b».c
#check «x y»
#check «[anonymous]»
#print axioms names_distinct

open Lean in
/--
info: `«a.b»
---
info: `a.b
---
info: `a.«b.c»
---
info: `«a.b».c
---
info: `«x y»
-/
#guard_msgs in
#eval do
  for n in [``«a.b», ``a.b, ``«a».«b.c», ``«a.b».c, ``«x y»] do
    logInfo m!"{repr n}"
