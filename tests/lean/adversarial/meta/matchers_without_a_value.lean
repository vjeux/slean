import Lean
/-!
spec 027 FR65: a program can register a matcher that is no definition, by a name of theirs. Whatever reduces matchers throws
Lean's error at one, where it would put the value of an `opaque` one, or a theorem's proof, in its place.
-/
open Lean Meta Elab
opaque match_hidden (a : Nat → Type) (n : Nat) (k : (n : Nat) → a n) : a n := k n
def match_plain (a : Nat → Type) (n : Nat) (k : (n : Nat) → a n) : a n := k n
theorem match_thm (a : Nat → Prop) (n : Nat) (k : (n : Nat) → a n) : a n := k n
axiom match_ax (a : Nat → Type) (n : Nat) (k : (n : Nat) → a n) : a n
@[irreducible] def match_sealed (a : Nat → Type) (n : Nat) (k : (n : Nat) → a n) : a n := k n
run_meta do
  let info : MatcherInfo := { numParams := 0, numDiscrs := 1, altInfos := #[{ numFields := 1, numOverlaps := 0, hasUnitThunk := false }], uElimPos? := none, discrInfos := #[{}], overlaps := {} }
  for (c, prop) in [(``match_hidden, false), (``match_plain, false), (``match_thm, true), (``match_ax, false), (``match_sealed, false)] do
    modifyEnv fun env => Match.Extension.addMatcherInfo env c info
    let motive := .lam `n (mkConst ``Nat) (if prop then mkConst ``True else mkConst ``Nat) .default
    let k := .lam `n (mkConst ``Nat) (if prop then mkConst ``True.intro else mkApp (mkConst ``Nat.succ) (.bvar 0)) .default
    let e := mkApp3 (.const c []) motive (mkNatLit 2) k
    let acts : List (String × MetaM MessageData) := [("reduceMatcher?", do match ← reduceMatcher? e with | .reduced r => return m!"reduced {r}" | .stuck r => return m!"stuck {r}" | .notMatcher => return "no matcher" | .partialApp => return "partial"),
        ("whnfCore", do return m!"{← whnfCore e}"), ("whnf", do return m!"{← whnf e}"), ("whnfR", do return m!"{← whnfR e}"), ("reduce", do return m!"{← reduce e}"), ("simp", do return m!"{(← simp e (← Simp.mkContext)).1.expr}"),
        ("simp +ground", do return m!"{(← simp e (← Simp.mkContext { ground := true })).1.expr}"), ("dsimp", do return m!"{(← dsimp e (← Simp.mkContext)).1}"),
        ("isDefEq", do return m!"{← isDefEq e (if prop then mkConst ``True.intro else mkNatLit 3)}"), ("unfoldDefinition?", do return m!"{← unfoldDefinition? e}"), ("smart", do return m!"{← smartUnfoldingReduce? e}")]
    for (n, act) in acts do
      let s ← tryCatchRuntimeEx (do let m ← act; m.toString) fun e => return s!"error: {(← e.toMessageData.toString).take 100}"
      IO.println s!"{c} {n}: {s}"
