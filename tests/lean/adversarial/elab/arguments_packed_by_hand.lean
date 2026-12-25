import Lean
/-!
spec 002 FR36: the functions that pack the arguments of functions defined by well-founded recursion, called with what no
recursion gives them: no functions, more or fewer names than arguments, types that aren't functions, permutations that are missing or
of another length. Lean's code says `xs[0]!`, `assert!` or `unreachable!` there and goes on, or throws. `WF.packMutual` and
`wfRecursion` ended slean's process without any function.
-/
open Lean Meta Elab ArgsPacker

/-- What an action gives, or throws. -/
def told (name : String) (x : MetaM String) : MetaM Unit := do
  let s ← try x catch e => pure s!"throws {(← e.toMessageData.toString).take 120}"
  IO.println s!"{name}: {s}"
def e (x : MetaM Expr) : MetaM String := return s!"{← x}"
def es (x : MetaM (Array Expr)) : MetaM String := return s!"{← x}"

def n := mkConst ``Nat
def lit := mkNatLit
def succ := mkConst ``Nat.succ
def add := mkConst ``Nat.add
def arrow (a b : Expr) := mkForall `x .default a b
def fn (a b : Expr) := mkLambda `x .default a b
def sigma := mkApp2 (mkConst ``PSigma [1, 1]) n (fn n n)
def flat := mkApp2 (mkConst ``PSigma [1, 1]) n n
def sum := mkApp2 (mkConst ``PSum [1, 1]) n n
def pairs := mkApp2 (mkConst ``PSum [1, 1]) sigma n
def packers : List (String × ArgsPacker) := [("no function", { varNamess := #[] }), ("()", { varNamess := #[#[]] }), ("(a)", { varNamess := #[#[`a]] }),
  ("(a b)", { varNamess := #[#[`a, `b]] }), ("(a), (b)", { varNamess := #[#[`a], #[`b]] }), ("(a b), (c)", { varNamess := #[#[`a, `b], #[`c]] }),
  ("(a), (b), (c)", { varNamess := #[#[`a], #[`b], #[`c]] })]

/-! The packer's own functions, on one function's arguments and on several functions. -/

run_meta do
  for (name, ts) in [("[]", #[]), ("[N]", #[n]), ("[N, N]", #[n, n]), ("[N → N]", #[arrow n n]), ("[N → N, N → N]", #[arrow n n, arrow n n]),
      ("[N → N, N]", #[arrow n n, n]), ("three", #[arrow n n, arrow n n, arrow n n]), ("dependent", #[arrow n (mkApp (mkConst ``Fin) (.bvar 0)), arrow n n])] do
    told s!"Mutual.packType {name}" (e (Mutual.packType ts))
    told s!"Mutual.mkCodomain {name} 0" (e (Mutual.mkCodomain ts (lit 0)))
    told s!"Mutual.uncurryType {name}" (e (Mutual.uncurryType ts))
    told s!"Mutual.uncurryTypeND {name}" (e (Mutual.uncurryTypeND ts))
    told s!"Unary.packType {name}" (e (Unary.packType ts))
  for (name, fs) in [("[]", #[]), ("[succ]", #[succ]), ("[succ, succ]", #[succ, succ]), ("[0]", #[lit 0]), ("[add, succ]", #[add, succ])] do
    told s!"Mutual.uncurry {name}" (e (Mutual.uncurry fs))
    told s!"Mutual.uncurryND {name}" (e (Mutual.uncurryND fs))
    for (r, t) in [("N", n), ("N → N", arrow n n), ("N ⊕' N → N", arrow sum n)] do
      told s!"Mutual.uncurryWithType ({r}) {name}" (e (Mutual.uncurryWithType t fs))
  for (d, t) in [("N", n), ("N ⊕' N", sum), ("N ⊗' N", sigma), ("PSigma N N", flat)] do
    for k in [0, 1, 2, 3] do
      for i in [0, 1, 5] do told s!"Mutual.pack {k} ({d}) {i}" (e (Mutual.pack k t i (lit 0)))
      told s!"Mutual.curryType {k} ({d} → N)" (es (Mutual.curryType k (arrow t n)))
      told s!"Unary.pack ({d}), {k} arguments" (return s!"{Unary.pack t ((Array.range k).map lit)}")
      told s!"Mutual.unpack {k} of {d}, Unary.unpack" (return s!"{Mutual.unpack k t} {Unary.unpack k t}")
  for (name, t) in [("N", n), ("N → N", arrow n n), ("N → N → N", arrow n (arrow n n))] do
    for vs in [#[], #[`a], #[`a, `b], #[`a, `b, `c]] do
      told s!"Unary.uncurryType {vs} ({name})" (e (Unary.uncurryType vs t))
  for (name, f) in [("0", lit 0), ("succ", succ), ("add", add)] do
    for vs in [#[], #[`a], #[`a, `b], #[`a, `b, `c]] do told s!"Unary.uncurry {vs} {name}" (e (Unary.uncurry vs f))

/-! With an `ArgsPacker`. -/

run_meta do
  for (k, p) in packers do
    told s!"{k}: numFuncs, arities, onlyOneUnary" (return s!"{p.numFuncs} {p.arities} {p.onlyOneUnary}")
    for (d, t) in [("N", n), ("N ⊕' N", sum), ("N ⊗' N ⊕' N", pairs)] do
      for i in [0, 1, 7] do
        for a in [0, 1, 2] do told s!"{k}: pack ({d}) {i}, {a} arguments" (e (p.pack t i ((Array.range a).map lit)))
      told s!"{k}: unpack of {d}" (return s!"{p.unpack t}")
      told s!"{k}: curryType ({d} → N)" (es (p.curryType (arrow t n)))
      told s!"{k}: curryParam ({d} → N)" (p.curryParam (lit 0) (arrow (arrow t n) n) fun ms v t => return s!"{ms} {v} {t}")
    for (name, fs) in [("[]", #[]), ("[succ]", #[succ]), ("[succ, succ]", #[succ, succ]), ("[add, succ]", #[add, succ]), ("[0]", #[lit 0])] do
      told s!"{k}: uncurry {name}" (e (p.uncurry fs))
      told s!"{k}: uncurryND {name}" (e (p.uncurryND fs))
      told s!"{k}: uncurryWithType N {name}" (e (p.uncurryWithType n fs))
      told s!"{k}: uncurryType {name}" (e (do p.uncurryType (← fs.mapM inferType)))
    for (name, f) in [("succ", succ), ("0", lit 0), ("add", add)] do
      for i in [0, 1, 9] do told s!"{k}: curryProj {name} {i}" (e (p.curryProj f i))
      told s!"{k}: curry {name}" (e (p.curry f))
    told s!"{k}: curryType N, curryParam N" (es (p.curryType n))

/-! What's built on it: the functions of a mutual block packed into one, and taken out of it again. -/

def pd (name : Name) (type value : Expr) : PreDefinition :=
  { ref := .missing, kind := .def, levelParams := [], modifiers := {}, declName := name, binders := .missing, type, value, termination := .none }
def f1 := pd `the.f1 (arrow n n) (fn n (lit 1))
def f2 := pd `the.f2 (arrow n n) (fn n (mkApp (mkConst `the.f1) (.bvar 0)))
def f3 := pd `the.f3 (arrow n (arrow n n)) (fn n (fn n (mkApp2 (mkConst `the.f3) (.bvar 1) (.bvar 0))))
def dep := pd `the.dep (arrow n (mkApp (mkConst ``Fin) (mkApp succ (.bvar 0)))) (fn n (mkApp (mkConst ``Fin.last) (.bvar 0)))
def c := pd `the.c n (lit 3)
def perms (ps : Array (Array (Option Nat))) : FixedParamPerms := { numFixed := 0, perms := ps, revDeps := #[] }
def groups : List (String × Array PreDefinition × FixedParamPerms) := [
  ("no function", #[], perms #[]), ("no function, a permutation", #[], perms #[#[none]]), ("f1", #[f1], perms #[#[none]]),
  ("f1, no permutation", #[f1], perms #[]), ("f1, a permutation too long", #[f1], perms #[#[none, none]]),
  ("f1 f2", #[f1, f2], perms #[#[none], #[none]]), ("f1 f2, one permutation", #[f1, f2], perms #[#[none]]),
  ("f3", #[f3], perms #[#[none, none]]), ("f3 f1", #[f3, f1], perms #[#[none, none], #[none]]),
  ("f3, the first fixed", #[f3], perms #[#[some 0, none]]), ("f3, the second fixed", #[f3], perms #[#[none, some 0]]),
  ("dep f1", #[dep, f1], perms #[#[none], #[none]]), ("dep c", #[dep, c], perms #[#[none], #[]]), ("c", #[c], perms #[#[]]),
  ("f1 f2 f1", #[f1, f2, f1], perms #[#[none], #[none], #[none]])]
/-- `x` with the functions there, as axioms. -/
def among (defs : Array PreDefinition) (x : MetaM String) : MetaM String := withoutModifyingEnv do
  for d in defs do try addAsAxiom d catch _ => pure ()
  x

run_meta do
  for (g, defs, ps) in groups do
    for (k, p) in packers do
      told s!"packMutual {g}, {k}" (among defs do
        let r ← WF.packMutual ps p defs
        return s!"{r.declName} : {r.type} := {r.value}")
      told s!"packCalls {g}, {k}" (among defs do es (defs.mapM fun d => WF.packCalls ps p (defs.map (·.declName)) succ d.value))
      told s!"preDefsFromUnaryNonRec {g}, {k}" (es do return (← WF.preDefsFromUnaryNonRec ps p defs { f1 with declName := `u }).map (·.value))
    for i in [0, 1, 5] do
      told s!"varyingVarNames {g} {i}" (among defs do return s!"{← defs.mapM fun d => WF.varyingVarNames ps i d}")

run_elab do
  let down := pd `the.down (arrow n n) (fn n (mkApp4 (mkConst ``Nat.rec [1]) (fn n n) (lit 0) (fn n (fn n (mkApp (mkConst `the.down) (.bvar 1)))) (.bvar 0)))
  for (g, defs) in [("no function", #[]), ("c", #[c]), ("f1", #[f1]), ("f3", #[f3]), ("f1 f2", #[f1, f2]), ("f1 c", #[f1, c]), ("dep f1", #[dep, f1]),
      ("f1 f1", #[f1, f1]), ("down", #[down])] do
    for ms in [#[], #[none], #[none, none]] do
      let s ← withoutModifyingEnv do
        try
          wfRecursion ({}, #[]) defs ms
          let shown ← defs.mapM fun d => return s!"{d.declName} := {((← getEnv).find? d.declName).bind (·.value?)}"
          pure s!"done, {shown}"
        catch e => pure s!"throws {(← e.toMessageData.toString).take 200}"
      IO.println s!"wfRecursion {g}, {ms.size} measures: {s}"
