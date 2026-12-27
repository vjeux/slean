import Lean

/-!
What Lean's own code does for a program that imports it, with big numbers, terms and goals, one operation a line, timed by
`cargo xtask op-bench` in stock Lean's build and in slean's, compiled and with `lean --run` (spec 004 FR84). A release of slean is
compiled with the counts of a training, and this is what that training needn't have seen (spec 004 FR21).
-/
open Lean Meta

/-- Times the operation `name`, whose `i`th call is `f i`: prints the sum of its first 10 results, which
every build of this program gives, and the fewest hundredths of a nanosecond a call took in seven rounds.
With `OP_BENCH_ONLY` set, only the operations it names (separated by `;`) are timed; with `OP_BENCH_COUNT`
too, they are run that many times instead: for a profiler. -/
def op (name : String) (f : Nat → IO Nat) : IO Unit := do
  if let some only ← IO.getEnv "OP_BENCH_ONLY" then
    unless (only.splitOn ";").contains name do return
    if let some n := (← IO.getEnv "OP_BENCH_COUNT").bind String.toNat? then
      let mut s := 0
      for i in [0:n] do s := s + (← f i)
      IO.println s!"{name}\t{s}\t0"
      return
  let mut check := 0
  for i in [0:10] do check := check + (← f i)
  let t0 ← IO.monoNanosNow
  for i in [0:3] do check := check + (← f i)
  -- a round is 10 ms, 2 calls at least
  let n := min 20000 (max 2 (10000000 * 3 / max 1 ((← IO.monoNanosNow) - t0)))
  let mut best := 0
  let mut s := 0
  for round in [0:8] do
    let t0 ← IO.monoNanosNow
    for i in [0:n] do s := s + (← f i)
    let t := (← IO.monoNanosNow) - t0
    -- (the first round compiles)
    if round == 1 || (round > 1 && t < best) then best := t
  if s == 1 then IO.println ""
  IO.println s!"{name}\t{check}\t{best * 100 / n}"
  (← IO.getStdout).flush

/-- An odd number of `b` binary digits, not one with a short form. -/
@[noinline] def odd (b : Nat) : Nat := 2 ^ b - 2 ^ (b / 2) - 189

open Elab Term in
/-- `Nat.powMod`, or by squares where this version of Lean doesn't have it. -/
elab "powMod%" : term => do
  if (← getEnv).contains `Nat.powMod then elabTerm (mkIdent `Nat.powMod) none
  else elabTerm (← `(fun b e m : Nat => Id.run do
    let mut (r, x, k) := (1, b, e)
    while k > 0 do
      if k % 2 == 1 then r := r * x % m
      x := x * x % m; k := k / 2
    return r % m)) none

/-- `e`'s value by the kernel, its last digits. -/
def kernelValue (env : Environment) (e : Expr) : IO Nat :=
  match Kernel.whnf env {} e with
  | .ok (.lit (.natVal n)) => return n % 1000003
  | .ok e => throw <| .userError s!"{e}: no numeral"
  | .error _ => throw <| .userError "the kernel gives none"

/-- The sum of `f x y`, 40 times, `x` and `y` numerals of `2 * b` and `b` binary digits, others each time. -/
def sumOf (f : Name) (b i : Nat) : Expr := Id.run do
  let m := odd b
  let mut e := mkRawNatLit i
  for j in [0:40] do
    let one := mkApp2 (mkConst f) (mkRawNatLit (m * (m / 3 + 7) + i + j)) (mkRawNatLit (m + j))
    let one := if f == ``Nat.ble || f == ``Nat.beq then mkApp (mkConst ``Bool.toNat) one else one
    e := mkApp2 (mkConst ``Nat.add) one e
  return e

/-- Whether the kernel takes `a` and `b` for the same. -/
def kernelSame (env : Environment) (a b : Expr) : IO Nat :=
  match Kernel.isDefEq env {} a b with
  | .ok r => return r.toNat
  | .error _ => throw <| .userError "the kernel can't say"

def nat (n : Nat) : Expr := mkNatLit n
def natType : Expr := mkConst ``Nat
/-- `[k, k + 1, …]`, `n` of them, as a term. -/
def listOf (k n : Nat) : Expr :=
  (List.range n).foldr (fun i l => mkApp3 (mkConst ``List.cons [0]) natType (nat (k + i)) l) (mkApp (mkConst ``List.nil [0]) natType)
/-- `x + 0 + 0 … = x` for a variable of the type `Nat`, closed. -/
def zeros (n : Nat) : MetaM Expr :=
  withLocalDeclD `x natType fun x => do
    let mut e := x
    for _ in [0:n] do e := mkNatAdd e (nat 0)
    mkForallFVars #[x] (← mkEq e x)

/-- `text`'s commands, elaborated one after another over `env`: how many messages they give. -/
def elaborated (env : Environment) (text : String) : IO Nat := do
  let s ← Elab.IO.processCommands (Parser.mkInputContext text "<input>") {} (Elab.Command.mkState env {} {})
  for m in s.commandState.messages.toList do
    if m.severity == .error then throw <| .userError (← m.toString)
  return s.commandState.messages.toList.length + 1

unsafe def main : IO Unit := do
  enableInitializersExecution
  for b in [100, 256, 521, 1024, 4096] do
    let m := odd b; let a := m / 3 + 7; let e := m - 2; let s := toString a; let of := s!"numbers of {b} digits: "
    op (of ++ "+, -") fun i => return ((a + m + i) - (a + i)) % 1000003
    op (of ++ "*") fun i => return ((a + i) * (a + 3 * i)) % 1000003
    op (of ++ "/, %") fun i => return ((a * a + i) / (m + i) + (a * a + i) % (m + i)) % 1000003
    op (of ++ "gcd") fun i => return Nat.gcd (a + i) (m + i)
    op (of ++ "<, ==") fun i => return (decide (a + i < m)).toNat + (a + i == m).toNat
    op (of ++ "&&&, |||, ^^^, shifts") fun i => return (((a + i) &&& m) + ((a + i) ||| m) + ((a + i) ^^^ m) + ((a + i) <<< 70) + (m >>> 70)) % 1000003
    op (of ++ "toString") fun i => return (toString (a + i)).length
    op (of ++ "toNat?") fun i => return ((s ++ toString i).toNat?.getD 0) % 1000003
    if b < 4096 then
      op (of ++ "a ^ e % m") fun i => return powMod% (a + i) e m % 1000003
      op (of ++ "a ^ e % m, m even") fun i => return powMod% (a + i) e (m + 1) % 1000003
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {} (loadExts := true)
  op "kernel: one sum" fun i => kernelValue env (mkApp2 (mkConst ``Nat.add) (mkRawNatLit i) (mkRawNatLit 7))
  for b in [30, 256, 1024, 4096] do
    let of := s!"kernel, 40 with {b} digits: "
    for (f, what) in [(``Nat.add, "+"), (``Nat.mul, "*"), (``Nat.div, "/"), (``Nat.mod, "%"), (``Nat.gcd, "gcd"), (``Nat.ble, "≤"), (``Nat.beq, "="), (``Nat.land, "&&&")] do
      op (of ++ what) fun i => kernelValue env (sumOf f b i)
  op "kernel: powers" fun i => kernelValue env (mkApp2 (mkConst ``Nat.mod) (mkApp2 (mkConst ``Nat.pow) (mkRawNatLit (odd 200 + i)) (mkRawNatLit 40)) (mkRawNatLit (odd 256)))
  let core (x : CoreM Nat) : IO Nat := return (← x.toIO { fileName := "", fileMap := default } { env }).1
  let inMeta (x : MetaM Nat) : IO Nat := core x.run'
  op "kernel: numerals by constructors" fun i => kernelSame env (mkApp (mkConst ``Nat.succ) (nat (i + 40))) (nat (i + 41))
  op "kernel: a list's length" fun i => kernelSame env (mkApp2 (mkConst ``List.length [0]) natType (listOf i 60)) (nat 60)
  op "kernel: a list reversed twice" fun i =>
    let rev := mkApp (mkConst ``List.reverse [0]) natType
    kernelSame env (mkApp rev (mkApp rev (listOf i 40))) (listOf i 40)
  op "kernel: a list sorted" fun i => do
    let le := mkLambda `a .default natType <| mkLambda `b .default natType <| mkApp2 (mkConst ``Nat.ble) (.bvar 1) (.bvar 0)
    kernelSame env (mkApp2 (mkConst ``List.length [0]) natType (mkApp3 (mkConst ``List.mergeSort [0]) natType (listOf i 12) le)) (nat 12)
  op "kernel: a string's characters" fun i => kernelSame env (mkApp (mkConst ``String.length) (mkStrLit s!"abcdefghij{i}")) (nat (10 + (toString i).length))
  op "terms: instantiate, abstract" fun i => return Id.run do
    let x := mkFVar ⟨.num `x i⟩
    let body := listOf i 60 |>.replace fun e => if e == nat (i + 7) then some (.bvar 0) else none
    return ((body.instantiate1 x).abstract #[x] == body).toNat
  op "terms: hash, ==, lt" fun i => return Id.run do
    let (a, b) := (listOf i 60, listOf (i + 1) 60)
    return (a == b).toNat + (a.lt b).toNat + (a.hash == b.hash).toNat
  op "terms: printed" fun i => inMeta do return (← ppExpr (listOf i 20)).pretty.length
  op "goals: a sum with zeros, inferType" fun _ => inMeta do return (← inferType (← zeros 30)).hash.toNat % 7
  op "goals: a sum with zeros, isDefEq" fun _ => inMeta do forallTelescope (← zeros 30) fun _ e => return (← isDefEq e.appFn!.appArg! e.appArg!).toNat
  op "goals: instances" fun i => inMeta do
    let n := mkApp (mkConst ``Fin) (nat (i + 2))
    let prod := mkApp2 (mkConst ``Prod [0, 0]) n (mkApp2 (mkConst ``Prod [0, 0]) natType n)
    return (← synthInstance (mkApp (mkConst ``DecidableEq [1]) prod)).hash.toNat % 7
  op "goals: simp" fun _ => inMeta do
    let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← simp (← zeros 30) ctx
    return r.expr.isTrue.toNat
  op "text: a term parsed" fun i =>
    match Parser.runParserCategory env `term s!"fun (x : Nat) (h : x + {i} < 12) => ⟨x, by omega, [a, b, c].map (· * 2 + {i}), if x = 3 then f x else g (x - 1)⟩" with
    | .ok stx => return stx.getNumArgs
    | .error e => throw <| .userError e
  op "a file: by decide" fun i => elaborated env s!"example : (List.range {10 + i % 7}).foldl (· + ·) 0 < 1000 := by decide"
  op "a file: by omega" fun i => elaborated env s!"example (a b c d : Nat) (h : a < b) (h' : 2 * b + {i} ≤ c) (h'' : c < d) : 2 * a + {i} + 1 < d := by omega"
  op "a file: by simp" fun i => elaborated env s!"example (xs ys : List Nat) (h : xs.length = {i}) : (xs ++ ys.map (· + 1)).length = {i} + ys.length := by simp [h]"
  op "a file: by grind" fun i => elaborated env s!"example (f : Nat → Nat) (a b c : Nat) (h : a = b) (h' : b = c) (h'' : f c = {i}) : f a = {i} := by grind"
  op "a file: by bv_omega" fun i => elaborated env s!"example (x y : BitVec 8) (h : x.toNat < {i % 200 + 1}) (h' : y < x) : y.toNat < {i % 200 + 1} := by bv_omega"
  op "a file: by induction, rw" fun i => elaborated env s!"theorem t{i} (n : Nat) : 0 + n = n := by\n  induction n with\n  | zero => rfl\n  | succ n ih => rw [← Nat.add_assoc, ih]"
  op "a file: a structure, deriving" fun i => elaborated env s!"structure P{i} where\n  a : Nat\n  b : String\n  c : List Nat := []\nderiving Repr, BEq, DecidableEq, Hashable"
  op "a file: a recursion on a tree" fun i => elaborated env
    s!"inductive T{i} where\n  | leaf (n : Nat) | node (l r : T{i})\ndef T{i}.sum : T{i} → Nat\n  | .leaf n => n + {i}\n  | .node l r => l.sum + r.sum"
  op "a file: a do block" fun i => elaborated env
    s!"def f{i} (xs : Array Nat) : IO Nat := do\n  let mut s := {i}\n  for x in xs do\n    if x % 2 == 0 then continue\n    s := s + x\n  IO.println s!\"\{s}\"\n  return s"
  op "modules: a small import" fun _ => withImportModules #[{ module := `Init.Core }] {} fun env => return env.header.moduleNames.size
