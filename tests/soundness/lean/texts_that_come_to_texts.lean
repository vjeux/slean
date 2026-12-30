-- skip-leanchecker
import Lean

/-! spec 014 FR111: what a text comes to, over `String`s of one's own: `String.ofList` gives a constructor by its characters, what the rest of them
give, or another text's literal. Lean's kernel takes a literal apart once: one that comes to another literal is no constructor to it, so `isA "x"` is neither
`true` nor `false` there. The machine beside slean's kernel went through the second literal, too, and slean accepted what official Lean refuses (perf-jit
found it on Dec 29, 2026, before it had landed). All declarations go to the kernel by `Kernel.Environment.addDecl`, over an empty environment, and each
question is asked beside a short program and beside one that's long enough for the machine. -/

namespace TextsOfTexts
open Lean (Expr Level Name Declaration mkRawNatLit mkSort mkAppN mkEmptyEnvironment)

def c (n : Name) (ls : List Level := []) : Expr := .const n ls
def ar (a b : Expr) : Expr := .forallE `x a b .default
def fn (t b : Expr) : Expr := .lam `x t b .default
def v (i : Nat) : Expr := .bvar i
def one : Level := .succ .zero
def app (f : Expr) (as : List Expr) : Expr := mkAppN f as.toArray
def ind (n : Name) (type : Expr) (ctors : List (Name × Expr)) (us : List Name := []) (ps := 0) : Declaration :=
  .inductDecl us ps [{ name := n, type, ctors := ctors.map fun (name, type) => { name, type } }] false
def defn (n : Name) (type value : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
def thm (n : Name) (type value : Expr) : Declaration := .thmDecl { name := n, levelParams := [], type, value }

def tBool := c `Bool
def yes := c `Bool.true
def no := c `Bool.false
def tNat := c `Nat
def tStr := c `String
def chars := app (c `List [.zero]) [c `Char]
def text (s : String) : Expr := .lit (.strVal s)
def eqB (a b : Expr) : Expr := app (c `Eq [one]) [tBool, a, b]
def reflB (a : Expr) : Expr := app (c `Eq.refl [one]) [tBool, a]
def isA (s : Expr) : Expr := app (c `isA) [s]
def and_ (x y : Expr) : Expr := app (c `and) [x, y]
def spin (n : Nat) : Expr := app (c `spin) [mkRawNatLit n]

def nameOf : Declaration → Name
  | .thmDecl v => v.name
  | .defnDecl v => v.name
  | .inductDecl _ _ (t :: _) _ => t.name
  | _ => .anonymous

/-- `String.ofList`'s value, `String`'s constructors, and what `isA` says of each. -/
structure Kind where
  name : String
  ctors : List (Name × Expr)
  minors : List Expr
  value : Expr

def u0 : Level := .zero
def recList (none any : Expr) : Expr :=
  fn chars (app (c `List.rec [one, .zero]) [c `Char, fn chars tStr, none, any, v 0])
/-- `fun c cs ih => e` -/
def f3 (e : Expr) : Expr := fn (c `Char) (fn chars (fn tStr e))
def two : List (Name × Expr) := [(`String.a, ar chars tStr), (`String.b, ar chars tStr)]
def m2 : List Expr := [fn chars yes, fn chars no]

def kinds : List Kind :=
  [ ⟨"two constructors", two, m2, recList (app (c `String.a) [v 0]) (f3 (app (c `String.b) [v 3]))⟩,
    ⟨"any text comes to the empty text's literal", two, m2, recList (app (c `String.a) [v 0]) (f3 (text ""))⟩,
    ⟨"any text comes to a literal of another one's constructor", two, m2, recList (app (c `String.b) [v 0]) (f3 (text ""))⟩,
    ⟨"every text comes to itself", two, m2, fn chars (text "x")⟩,
    ⟨"the empty text has no field", [(`String.a, tStr), (`String.b, ar chars tStr)], [yes, fn chars no],
      recList (c `String.a) (f3 (app (c `String.b) [v 3]))⟩,
    ⟨"no text has a field", [(`String.a, tStr), (`String.b, tStr)], [yes, no], recList (c `String.a) (f3 (c `String.b))⟩,
    ⟨"a text is what its rest is", two, m2, recList (app (c `String.a) [v 0]) (f3 (v 0))⟩,
    ⟨"every other text", two, m2, recList (app (c `String.a) [v 0]) (f3 (app (c `String.rec [one]) [fn tStr tStr, fn chars (app (c `String.b) [v 0]), fn chars (app (c `String.a) [v 0]), v 0]))⟩,
    ⟨"one constructor", [(`String.a, ar chars tStr)], [fn chars yes], fn chars (app (c `String.a) [v 0])⟩,
    ⟨"one constructor, and any text comes to the empty one's literal", [(`String.a, ar chars tStr)], [fn chars yes], recList (app (c `String.a) [v 0]) (f3 (text ""))⟩ ]

def decls (kd : Kind) : List Declaration :=
  let u := Level.param `u
  let sort1 := mkSort (.succ u)
  let list (a : Expr) := app (c `List [u]) [a]
  let eq (a x y : Expr) := app (c `Eq [u]) [a, x, y]
  [ ind `Bool (mkSort one) [(`Bool.false, tBool), (`Bool.true, tBool)],
    ind `Nat (mkSort one) [(`Nat.zero, tNat), (`Nat.succ, ar tNat tNat)],
    ind `List (ar sort1 sort1) [(`List.nil, ar sort1 (list (v 0))), (`List.cons, ar sort1 (ar (v 0) (ar (list (v 1)) (list (v 2)))))] [`u] 1,
    ind `Char (mkSort one) [(`Char.mk, ar tNat (c `Char))],
    ind `String (mkSort one) kd.ctors,
    ind `Eq (ar (mkSort u) (ar (v 0) (ar (v 1) (mkSort .zero)))) [(`Eq.refl, ar (mkSort u) (ar (v 0) (eq (v 1) (v 0) (v 0))))] [`u] 2,
    defn `Char.ofNat (ar tNat (c `Char)) (fn tNat (app (c `Char.mk) [v 0])),
    defn `String.ofList (ar chars tStr) kd.value,
    defn `isA (ar tStr tBool) (fn tStr (app (c `String.rec [one]) ([fn tStr tBool] ++ kd.minors ++ [v 0]))),
    defn `and (ar tBool (ar tBool tBool)) (fn tBool (fn tBool (app (c `Bool.rec [one]) [fn tBool tBool, no, v 0, v 1]))),
    defn `spin (ar tNat tBool) (fn tNat (app (c `Nat.rec [one]) [fn tNat tBool, yes, fn tNat (fn tBool (v 0)), v 0])),
    defn `not (ar tBool tBool) (fn tBool (app (c `Bool.rec [one]) [fn tBool tBool, yes, no, v 0])),
    -- whether two texts are the same constructor, by one recursor within the other
    defn `same (ar tStr (ar tStr tBool)) (fn tStr (fn tStr (app (c `Bool.rec [one]) [fn tBool tBool, app (c `not) [isA (v 0)], isA (v 0), isA (v 1)]))) ]

def questions (n : Nat) : List (String × Expr) :=
  let same (a b : String) := app (c `same) [text a, text b]
  let texts := ["", "x", "xy", "xyz"]
  let long (e : Expr) := and_ (spin n) e
  (texts.map fun a => (s!"isA {repr a}", long (isA (text a))))
  ++ (texts.flatMap fun a => texts.map fun b => (s!"{repr a} and {repr b} both", and_ (isA (text a)) (long (isA (text b)))))
  ++ (texts.flatMap fun a => texts.map fun b => (s!"{repr a} and {repr b} the same", long (same a b)))

def ask (n : Nat) : IO Unit := do
  for kd in kinds do
    let mut k := (← mkEmptyEnvironment).toKernelEnv
    let mut ok := true
    for d in decls kd do
      match k.addDecl {} d with
      | .ok k' => k := k'
      | .error e => ok := false; IO.println s!"{kd.name}: REFUSED {nameOf d}: {((← (e.toMessageData {}).toString).replace "\n" " ").take 200}"
    if !ok then continue
    for (name, e) in questions n do
      let mut said := ""
      for (b, w) in [(yes, "true"), (no, "false")] do
        match k.addDecl {} (thm `q (eqB e b) (reflB b)) with
        | .ok _ => said := said ++ " " ++ w
        | .error _ => pure ()
      IO.println s!"{kd.name}, spin {n}: {name}:{if said == "" then " NEITHER" else said}"

#eval ask 10
#eval ask 2000
end TextsOfTexts
