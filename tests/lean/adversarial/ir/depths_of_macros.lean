/-! `Macro.withIncRecDepth` at every depth and limit: since Lean 4.37.0 a limit of 0 is none; before, a depth of 0 with a limit of
0 was an error (GitHub #48). `evalPrec`, `evalPrio` and `expandMacros` have it inlined, and the macros of `Init` for precedences and
priorities ask them. Each answer is what the function gives or its error, with the macro's state after it. -/

open Lean

/-- `wrapped` is the kind that a macro takes away; no other has one. -/
def methods : Macro.Methods where
  expandMacro? := fun stx => match stx with
    | .node _ `wrapped #[x] => pure (some x)
    | _ => pure none
  getCurrNamespace := pure .anonymous
  hasDecl := fun _ => pure false
  resolveNamespace := fun _ => pure []
  resolveGlobalName := fun _ => pure []

def context (depth limit : Nat) : Macro.Context :=
  { methods := Macro.mkMethods methods, quotContext := `x, currMacroScope := 7, currRecDepth := depth, maxRecDepth := limit, ref := .missing }

def num (s : String) : Syntax := .node .none `num #[.atom .none s]
def wrapped (x : Syntax) : Syntax := .node .none `wrapped #[x]
def deep : Nat → Syntax → Syntax | 0, x => x | n + 1, x => .node .none `deep #[.atom .none "(", deep n x, .atom .none ")"]
/-- `a + b` and `a - b` as a precedence or a priority. -/
def sum (kind : Name) (op : String) (a b : Syntax) : Syntax := .node .none kind #[a, .atom .none op, b]

def shown {α : Type} [ToString α] (x : MacroM α) (c : Macro.Context) : String :=
  match x c default with
  | .ok a s => s!"{a} ({s.macroScope}, {s.traceMsgs.length})"
  | .error e s =>
    let e := match e with | .error r m => s!"error {m} at {r.getKind}" | .unsupportedSyntax => "unsupported"
    s!"{e} ({s.macroScope})"

def text (s : Syntax) : String := toString (s.formatStx (showInfo := false))

def asked : List (String × (Macro.Context → String)) := [
  ("evalPrec 5", shown (evalPrec (num "5"))),
  ("evalPrec wrapped", shown (evalPrec (wrapped (wrapped (num "0x1f"))))),
  ("evalPrec of no number", shown (evalPrec (.atom .none "x"))),
  ("evalPrec deep", shown (evalPrec (deep 3 (num "1")))),
  ("evalPrio 5", shown (evalPrio (num "5"))),
  ("evalPrio wrapped", shown (evalPrio (wrapped (num "1000")))),
  ("evalPrio of no number", shown (evalPrio .missing)),
  ("evalOptPrio none", shown (evalOptPrio none)),
  ("evalOptPrio some", shown (evalOptPrio (some ⟨num "12"⟩))),
  ("expandMacros atom", shown (text <$> expandMacros (.atom .none "x"))),
  ("expandMacros num", shown (text <$> expandMacros (num "5"))),
  ("expandMacros deep", shown (text <$> expandMacros (deep 3 (wrapped (num "5"))))),
  ("expandMacros but some", shown (text <$> expandMacros (deep 2 (wrapped (num "5"))) (· != `deep)))]

-- a depth is a number like any other: past the limit it's no error
def depths : List Nat := [0, 1, 2, 3, 4, 5, 511, 512, 2^31, 2^32, 2^63 - 1, 2^63, 2^64 - 1, 2^64, 2^64 + 1]
def limits : List Nat := [0, 1, 2, 4, 512, 2^32, 2^63, 2^64, 2^64 + 1]

/-- The answers of one function under one limit, the depths that have the same one on one line. -/
def lines (name : String) (ask : Macro.Context → String) (limit : Nat) : List String :=
  let answers := depths.map fun d => (d, ask (context d limit))
  (answers.map (·.2)).eraseDups.map fun k =>
    s!"{name}, limit {limit}: {(answers.filter (·.2 == k)).map (·.1)}: {k}"

def main : IO Unit := IO.println ("\n".intercalate (asked.flatMap fun (name, ask) => limits.flatMap (lines name ask)))
#eval main

/-! The macros of `Init` that evaluate precedences and priorities, by their notations. -/
macro "prec_of " p:prec : term => do return quote (← evalPrec p)
macro "prio_of " p:prio : term => do return quote (← evalPrio p)
#eval [prec_of max, prec_of arg, prec_of lead, prec_of min, prec_of min1, prec_of max + 5, prec_of (max - 1), prec_of 7]
#eval [prio_of default, prio_of low, prio_of mid, prio_of high, prio_of default + 1, prio_of (high - 3), prio_of 7]
set_option maxRecDepth 0 in
#eval [prec_of max + 5, prec_of (max - 1), eval_prec max + 1, prio_of default + 1, eval_prio high - 1]
