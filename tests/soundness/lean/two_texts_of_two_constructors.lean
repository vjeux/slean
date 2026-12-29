-- skip-leanchecker
import Lean

/-! spec 014 FR111: a `String` of one's own with two constructors, `a` and `b`; `String.ofList` gives `a` for the empty text and `b` for any other one, so
`isA "" && (spin n && isA "x")` is `false`. The machine beside slean's kernel once took all texts for the first one's constructor: it said `true`, and
`boom : False` was accepted (soundness-redteam found it on Dec 29, 2026, before it had landed). `spin 2000` is long enough for the machine to be asked, and short enough
for Lean's kernel to say "no" and not "too deep". All declarations go to the kernel by `Kernel.Environment.addDecl`, over an empty environment. -/

namespace TwoTexts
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

/-- `false` in Lean: `"x"` is a `b`. -/
def rest (n : Nat) := and_ (spin n) (isA (text "x"))
def q (n : Nat) := and_ (isA (text "")) (rest n)

def decls (n : Nat) : List Declaration :=
  let u := Level.param `u
  let sort1 := mkSort (.succ u)
  let list (a : Expr) := app (c `List [u]) [a]
  let eq (a x y : Expr) := app (c `Eq [u]) [a, x, y]
  [ ind `Bool (mkSort one) [(`Bool.false, tBool), (`Bool.true, tBool)],
    ind `Nat (mkSort one) [(`Nat.zero, tNat), (`Nat.succ, ar tNat tNat)],
    ind `False (mkSort .zero) [],
    ind `True (mkSort .zero) [(`True.intro, c `True)],
    ind `List (ar sort1 sort1) [(`List.nil, ar sort1 (list (v 0))), (`List.cons, ar sort1 (ar (v 0) (ar (list (v 1)) (list (v 2)))))] [`u] 1,
    ind `Char (mkSort one) [(`Char.mk, ar tNat (c `Char))],
    ind `String (mkSort one) [(`String.a, ar chars tStr), (`String.b, ar chars tStr)],
    ind `Eq (ar (mkSort u) (ar (v 0) (ar (v 1) (mkSort .zero)))) [(`Eq.refl, ar (mkSort u) (ar (v 0) (eq (v 1) (v 0) (v 0))))] [`u] 2,
    defn `Char.ofNat (ar tNat (c `Char)) (fn tNat (app (c `Char.mk) [v 0])),
    defn `String.ofList (ar chars tStr) (fn chars (app (c `List.rec [one, .zero]) [c `Char, fn chars tStr, app (c `String.a) [v 0],
      fn (c `Char) (fn chars (fn tStr (app (c `String.b) [v 3]))), v 0])),
    defn `isA (ar tStr tBool) (fn tStr (app (c `String.rec [one]) [fn tStr tBool, fn chars yes, fn chars no, v 0])),
    defn `and (ar tBool (ar tBool tBool)) (fn tBool (fn tBool (app (c `Bool.rec [one]) [fn tBool tBool, no, v 0, v 1]))),
    defn `spin (ar tNat tBool) (fn tNat (app (c `Nat.rec [one]) [fn tNat tBool, yes, fn tNat (fn tBool (v 0)), v 0])),
    -- right, and short: this kernel's own way
    thm `good (eqB (isA (text "x")) no) (reflB no),
    -- wrong, and long enough that the machine is asked
    thm `bad (eqB (q n) yes) (reflB yes),
    -- `False` from the two
    thm `ne (ar (eqB no yes) (c `False)) (fn (eqB no yes) (app (c `Eq.rec [.zero, one])
      [tBool, no, fn tBool (fn (eqB no (v 0)) (app (c `Bool.rec [one]) [fn tBool (mkSort .zero), c `True, c `False, v 1])), c `True.intro, yes, v 0])),
    thm `and_right (ar tBool (ar tBool (ar (eqB (and_ (v 1) (v 0)) yes) (eqB (v 1) yes))))
      (fn tBool (fn tBool (app (c `Bool.rec [.zero]) [fn tBool (ar (eqB (and_ (v 0) (v 1)) yes) (eqB (v 2) yes)),
        fn (eqB (and_ no (v 0)) yes) (app (c `False.rec [.zero]) [fn (c `False) (eqB (v 2) yes), app (c `ne) [v 0]]),
        fn (eqB (and_ yes (v 0)) yes) (v 0), v 1]))),
    thm `boom (c `False)
      (let k := app (c `and_right) [spin n, isA (text "x"), app (c `and_right) [isA (text ""), rest n, c `bad]]
       app (c `ne) [app (c `Eq.rec [.zero, one]) [tBool, isA (text "x"), fn tBool (fn (eqB (isA (text "x")) (v 0)) (eqB (v 1) yes)), k, no, c `good]]) ]

def nameOf : Declaration → Name
  | .thmDecl v => v.name
  | .defnDecl v => v.name
  | .inductDecl _ _ (t :: _) _ => t.name
  | _ => .anonymous

def ask (n : Nat) : IO Unit := do
  let mut k := (← mkEmptyEnvironment).toKernelEnv
  for d in decls n do
    match k.addDecl {} d with
    | .ok k' =>
      k := k'
      if d matches .thmDecl _ then
        IO.println s!"spin {n}: accepted {nameOf d}"
    | .error e =>
      let why ← (e.toMessageData {}).toString
      IO.println s!"spin {n}: REFUSED  {nameOf d}: {(why.replace "\n" " ").take 160}"

#eval ask 10
#eval ask 2000
end TwoTexts
