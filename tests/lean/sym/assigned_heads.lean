import Lean
/-!
spec 023 FR111: a term whose head is an assigned metavariable, given to `Sym`'s functions. A `match_expr e with` and a `let_expr … ← e`
of a `do` block put the metavariable's value in first (`instantiateMVarsIfMVarApp`); what they call afterwards has the term as it was,
and a `match_expr` outside of one matches the term as it is. Forms: the term as it is, a metavariable with the term as its value, one with
its head, or with all but the last argument, one inside the last argument, where nobody looks, and annotations around these. 8,012 answers,
one number for those of a term's form.
-/
open Lean Meta Sym

/-- Whether every answer is printed, besides the number for a group of them. -/
def whole := false

/-- A group's answers so far: how many, and one number for them. -/
abbrev Group := IO.Ref (Nat × UInt64)
def Group.add (g : Group) (what answer : String) : IO Unit := do
  if whole then IO.println s!"{what} ⟹ {answer}"
  g.modify fun (n, h) => (n + 1, mixHash h (hash answer))
def Group.print (g : Group) (name : String) : IO Unit := do
  let (n, h) ← g.get
  IO.println s!"{name}: {n} answers, {h}"

def assigned (e : Expr) : MetaM Expr := do
  let m ← mkFreshExprMVar (← inferType e)
  m.mvarId!.assign e
  return m

def forms (e : Expr) : MetaM (List (String × Expr)) := do
  let mut r := [("plain", e), ("value", ← assigned e), ("value twice", ← assigned (← assigned e)), ("mdata of value", .mdata {} (← assigned e)),
    ("value mdata", ← assigned (.mdata {} e))]
  if e.isApp then
    let (f, args) := (e.getAppFn, e.getAppArgs)
    r := r ++ [("head", mkAppN (← assigned f) args), ("but one", mkApp (← assigned e.appFn!) e.appArg!), ("argument", mkApp e.appFn! (← assigned e.appArg!)),
      ("head of mdata", mkAppN (.mdata {} (← assigned f)) args)]
  return r

def Group.ask (g : Group) (what : String) (x : MetaM MessageData) : MetaM Unit := do
  let s ← saveState
  let r ← try x catch e => pure m!"throws {e.toMessageData}"
  let t ← (← addMessageContext r).toString
  s.restore
  g.add what (t.replace "\n" "⏎")

def result (e : Expr) : Sym.Simp.Result → MessageData
  | .rfl done _ => m!"rfl {done}"
  | .step e' h done _ => m!"{e} to {e'} by {h} {done}"

run_meta do
  let nat := mkConst ``Nat
  let int := mkConst ``Int
  withLocalDeclD `x nat fun x => withLocalDeclD `y int fun y => withLocalDeclD `p (mkSort 0) fun p => withLocalDeclD `xs (mkApp (mkConst ``List [0]) nat) fun xs => do
    let two := mkNatLit 2
    let itwo := mkIntLit 2
    let nats : List (String × Expr) := [("2 + 3", ← mkAdd two (mkNatLit 3)), ("x + 2", ← mkAdd x two), ("succ 2", mkApp (mkConst ``Nat.succ) two), ("succ x", mkApp (mkConst ``Nat.succ) x),
      ("2 * 3", ← mkMul two (mkNatLit 3)), ("7 - 2", ← mkSub (mkNatLit 7) two), ("7 / 2", ← mkAppM ``HDiv.hDiv #[mkNatLit 7, two]), ("7 % 2", ← mkAppM ``HMod.hMod #[mkNatLit 7, two]),
      ("2 ^ 3", ← mkAppM ``HPow.hPow #[two, mkNatLit 3]), ("2", two), ("raw 2", mkRawNatLit 2), ("zero", mkConst ``Nat.zero), ("natAbs 2", mkApp (mkConst ``Int.natAbs) itwo),
      ("toNat 2", mkApp (mkConst ``Int.toNat) itwo), ("length", ← mkAppM ``List.length #[xs])]
    let cast (i : Expr) := mkApp3 (mkConst ``Nat.cast [0]) int i two
    let ncast (i : Expr) := mkApp3 (mkConst ``NatCast.natCast [0]) int i two
    let ints : List (String × Expr) := [("i2 + 3", ← mkAdd itwo (mkIntLit 3)), ("y + 2", ← mkAdd y itwo), ("-2", ← mkAppM ``Neg.neg #[itwo]), ("i2", itwo), ("i7 / 2", ← mkAppM ``HDiv.hDiv #[mkIntLit 7, itwo]),
      ("i2 ^ 3", ← mkAppM ``HPow.hPow #[itwo, mkNatLit 3]), ("cast 2", cast (mkConst ``instNatCastInt)), ("cast 2, instance assigned", cast (← assigned (mkConst ``instNatCastInt))),
      ("natCast 2", ncast (mkConst ``instNatCastInt)), ("natCast 2, instance assigned", ncast (← assigned (mkConst ``instNatCastInt)))]
    let bv (n v : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit n) (mkNatLit v)
    let fin5 := mkApp (mkConst ``Fin) (mkNatLit 5)
    let lits : List (String × Expr) := [("7#4", bv 4 7), ("fin 3", ← mkNumeral fin5 3), ("char", mkApp (mkConst ``Char.ofNat) (mkNatLit 97)), ("string", mkStrLit "ab"),
      ("fin ofNat", ← mkAppOptM ``Fin.ofNat #[some (mkNatLit 5), none, some (mkNatLit 8)])]
    let dec ← synthInstance (mkApp (mkConst ``Decidable) (← mkEq x two))
    let terms : List (String × Expr) := [("ite", ← mkAppOptM ``ite #[none, some (← mkEq x two), some dec, some x, some two]), ("cond", ← mkAppM ``cond #[mkConst ``true, x, two]),
      ("ite True", ← mkAppOptM ``ite #[none, some (mkConst ``True), some (mkConst ``instDecidableTrue), some x, some two]),
      ("nested decidable", mkApp2 (mkConst ``Lean.Grind.nestedDecidable) (← mkEq x two) dec), ("nested proof", mkApp2 (mkConst ``Lean.Grind.nestedProof) (← mkEq x x) (← mkEqRefl x)),
      ("pair", ← mkAppM ``Prod.mk #[x, two]), ("map", ← mkAppM ``List.map #[← withLocalDeclD `z nat fun z => do mkLambdaFVars #[z] (← mkAdd z two), xs])]
    let props : List (String × Expr) := [("x = 2", ← mkEq x two), ("x + 2 = 0", ← mkEq (← mkAdd x two) (mkNatLit 0)), ("0 = x + 2", ← mkEq (mkNatLit 0) (← mkAdd x two)), ("x + 2 ≤ 0", ← mkLe (← mkAdd x two) (mkNatLit 0)),
      ("0 ≤ x", ← mkLe (mkNatLit 0) x), ("y + 1 < y + 2", ← mkLt (← mkAdd y (mkIntLit 1)) (← mkAdd y itwo)), ("2 ∣ 2 * y", ← mkAppM ``Dvd.dvd #[itwo, ← mkMul itwo y]), ("iff", mkApp2 (mkConst ``Iff) p (mkConst ``True)),
      ("not", mkNot p), ("ne", ← mkAppM ``Ne #[x, x]), ("and", mkAnd p p), ("p", p), ("implies", .forallE `h p p .default), ("all", ← withLocalDeclD `n nat fun n => do mkForallFVars #[n] (← mkEq n x)),
      ("exists", ← mkAppM ``Exists #[← withLocalDeclD `n nat fun n => do mkLambdaFVars #[n] (← mkEq n x)]), ("have", .letE `v nat two (← mkEq x x) true), ("eq of have", ← mkEq (.letE `v nat two (.bvar 0) true) x)]
    for (n, e) in nats ++ ints ++ lits ++ terms ++ props do
      for (form, e) in ← forms e do
        let w := s!"{n}, {form}"
        let g : Group ← IO.mkRef (0, 7)
        g.ask s!"{w}: evalNat?" do return m!"{← SymM.run (Arith.evalNat? e)}"
        g.ask s!"{w}: evalInt?" do return m!"{← SymM.run (Arith.evalInt? e)}"
        g.ask s!"{w}: isOffset?" do return m!"{← SymM.run (Arith.isOffset? e).run}"
        g.ask s!"{w}: normNumLit?" do return m!"{← Canon.normNumLit? e}"
        g.ask s!"{w}: canon" do return m!"{← SymM.run (canon e)}"
        g.ask s!"{w}: canon, shared" do return m!"{← SymM.run do canon (← shareCommon e)}"
        g.ask s!"{w}: simpNatRel" do return result e (← SymM.run (Simp.SimpM.run' (Simp.simpNatRel e)))
        g.ask s!"{w}: simpArith" do return result e (← SymM.run do let e ← shareCommon e; Simp.SimpM.run' (Sym.Simp.simpArith (d := Sym.Simp.dischargeNone) (lhsOnly := false) (distrib := true) (maxChar? := none) e))
        g.ask s!"{w}: evalGround" do return result e (← SymM.run (Simp.SimpM.run' (Simp.evalGround {} e)))
        g.ask s!"{w}: simp" do return result e (← SymM.run do let e ← shareCommon e; Sym.simp e { pre := Simp.simpControl, post := Simp.evalGround })
        g.print w
    -- an arithmetic term inside another one, by a metavariable of its own
    let bin (f : Name) (a b : Expr) := mkAppM f #[a, b]
    let rat := mkConst ``Rat
    withLocalDeclD `q rat fun q => do
    let insides : List (String × Expr × Expr) := [("x + _", x, ← mkAdd x two), ("x + _*", x, ← mkMul x two), ("y - _", y, ← mkSub y itwo), ("y + -_", y, ← mkAppM ``Neg.neg #[y]),
      ("x + _^", x, ← bin ``HPow.hPow x two), ("y * _", y, ← mkMul y (← mkAdd y itwo)), ("x + smul", x, ← mkAppM ``HSMul.hSMul #[two, x]), ("y + smul", y, ← mkAppM ``HSMul.hSMul #[itwo, y]),
      ("q + _⁻¹", q, ← mkAppM ``Inv.inv #[q]), ("q + _ / _", q, ← bin ``HDiv.hDiv q q), ("x + succ", x, mkApp (mkConst ``Nat.succ) x), ("y + cast", y, cast (mkConst ``instNatCastInt)), ("x + 2", x, two)]
    for (n, a, b) in insides do
      for (form, b) in ← forms b do
        let g : Group ← IO.mkRef (0, 7)
        for (o, op) in [("+", ``HAdd.hAdd), ("*", ``HMul.hMul), ("=", ``Eq), ("≤", ``LE.le), ("<", ``LT.lt), ("∣", ``Dvd.dvd)] do
          for (swap, a, b) in [("", a, b), ("swapped", b, a)] do
            let e ← try bin op a b catch _ => continue
            g.ask s!"{n}, {form}, {o} {swap}: simpArith" do return result e (← SymM.run do let e ← shareCommon e; Simp.SimpM.run' (Sym.Simp.simpArith (d := Sym.Simp.dischargeNone) (lhsOnly := false) (distrib := true) (maxChar? := none) e))
            g.ask s!"{n}, {form}, {o} {swap}: canon" do return m!"{← SymM.run do canon (← shareCommon e)}"
        g.print s!"{n}, {form}"
    let pow (ty exp : Expr) := do let e ← mkAppM ``HPow.hPow #[two, mkNatLit 3]; return mkAppN e.getAppFn (e.getAppArgs.set! 0 ty |>.set! 1 exp)
    let g : Group ← IO.mkRef (0, 7)
    for (w, e) in [("2 ^ 3, type", ← pow (← assigned nat) nat), ("2 ^ 3, exponent's", ← pow nat (← assigned nat)), ("2 ^ 3, both", ← pow (← assigned nat) (← assigned nat))] do
      g.ask s!"{w}: evalGround" do return result e (← SymM.run (Simp.SimpM.run' (Simp.evalGround {} e)))
    g.print "2 ^ 3, its types"
    for (n, t) in props do
      for (form, t) in ← forms t do
        let w := s!"{n}, {form}"
        let g : Group ← IO.mkRef (0, 7)
        withLocalDeclD `h t fun h => do
          g.ask s!"{w}: preprocessType" do return m!"{← preprocessType t}"
          g.ask s!"{w}: preprocessType, left side" do return m!"{← preprocessType t (zetaReduceLHSOnly := true)}"
          g.ask s!"{w}: pattern" do let p ← mkPatternFromExpr h; return m!"{p.pattern} {p.varTypes}"
          g.ask s!"{w}: theorem" do let t ← Simp.mkTheoremFromExpr h; return m!"{t.expr} {t.pattern.pattern} {t.rhs} {t.perm}"
          g.ask s!"{w}: rule" do let r ← mkBackwardRuleFromExpr h; return m!"{r.expr} {r.pattern.pattern}"
        g.print s!"{w}, as a rule"
