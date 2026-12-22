import Lean
/-!
Adversarial elaborator test (spec 040 FR92, spec 023 FR1): syntax, both ways. What the parser makes of a text
(precedence, associativity, longest match, ambiguity, tokens that swallow others, white space that
counts), what is printed for a term under each `pp` option, and whether the printed text parses back
to the same term; user notations, `syntax` categories, unexpanders and delaborators, scoped and
local ones, `binop%`-like trees, numerals and strings in every form, and what a parse error says and
where parsing goes on.
-/
open Lean Meta Elab Command Term PrettyPrinter

/-- The tree of a term's syntax, without positions. -/
partial def shape : Syntax → String
  | .node _ k args => s!"({k.toString.replace "Lean.Parser.Term." "T."} {" ".intercalate (args.map shape).toList})"
  | .atom _ s => s!"{repr s}" | .ident _ raw n _ => s!"{raw}{if raw.toString == n.toString then "" else s!"={n}"}" | .missing => "missing"

def parses (cat : Name) (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) cat s with
  | .ok stx => logInfo m!"{s} ⇒ {shape stx}"
  | .error e => logInfo m!"{s} ⇒ {e}"

#eval show CommandElabM Unit from do
  for s in ["a + b * c", "a + b + c", "a - b - c", "a ^ b ^ c", "-a ^ 2", "a * -b", "-a * b", "a :: b :: c", "a = b = c", "a ∧ b ∨ c → d ↔ e", "¬ a ∧ b", "¬ a = b", "f a b c", "f (a) (b := c) d", "f a.b.c", "f a |>.b c",
      "f <| g <| h", "a |> f |> g", "x.1.2", "x.1.2.3", "1.2", "1.2.3", "1..2", "[1,2,]", "[1, 2, 3]", "#[]", "()", "(a)", "(a,)", "(a, b)", "(a, b, c)", "(· + 1)", "(f · ·)", "fun x => x", "fun x y : Nat => x", "fun (x : Nat) {y} [z] => x", "fun | 0 => 1 | n => n",
      "∀ x, p", "∀ x y : Nat, p", "∃ x, p", "∃ x ∈ s, p", "∃ (x : Nat) (y : Bool), p", "{x // p}", "{x | p}", "{x}", "{ a := 1, b }", "{ s with a := 1 }", "{ a := 1 : S }", "if a then b else c", "if h : a then b else c", "if let some x := a then b else c",
      "match a with | b => c", "match a, b with | c, d => e | _, _ => f", "let x := 1; x", "let x := 1\nx", "have : a := b; c", "show a from b", "show a by b", "do a; b", "by simp", "a[1]", "a [1]", "a[1]!", "a[1]?", "a[1]'h", "f a[1]", "a.b[1].c", "@f", "@f a", "@[simp] a",
      "a!", "f!", "!a", "a !b", "a && !b", "‹a›", "«a b»", "«a».b", "a.«b.c»", "a.{u}", "a.{u, v+1, max u v}", "Type", "Type u", "Type (u+1)", "Type max u v", "Sort", "Sort*", "Prop", "?a", "?_", "_", "sorry", "..", "f ..", "s!\"{a} b {c}\"", "s!\"{{a}}\"", "m!\"a\"", "'a'", "'\\n'", "'\\x41'", "'ab'",
      "\"a\\nb\"", "\"\\u{1F600}\"", "\"a\\\n   b\"", "r\"a\\n\"", "r#\"a\"b\"#", "0x1F", "0b101", "0o17", "0xg", "1e5", "1.5e-3", "1e", "1_000", "1__0", "0x", "00", ".5", "1.", "a.1", "a.1.b", "a →b", "a → b → c", "(a : b) → c", "{a : b} → c", "[a : b] → c", "a × b × c", "a ⊕ b", "a ∘ b ∘ c",
      "a <$> b <*> c", "a >>= b >>= c", "a <|> b <|> c", "a ++ b ++ c", "a ∣ b", "a % b", "a / b / c", "a < b < c", "a ≤ b", "a <= b", "a != b", "a == b", "a ∈ b", "a ∉ b", "a ||| b &&& c", "a <<< b", "~~~a", "a \\ b", "nomatch a", "nofun", "a matches b", "a ▸ b", "h ▸ a ▸ b", "⟨a, b⟩", "⟨⟩", "⟨a, ⟨b, c⟩⟩",
      "calc a = b := c\n     _ = d := e", "‹_›", "a <;> b", "a; b", "", "  ", "(", "(a", "a)", "a b)", "[a", "{", "fun", "fun =>", "let x", "if a then b", "match a with", "a +", "+ a", "a + + b", "a b +", "∀", "α", "αβγ", "a'", "a''", "a?", "a!b", "1a", "a1", "_a", "a.", ".a", ".a.b", ".a b", "(.a)",
      "-- c\na", "a -- c", "/- c -/ a", "/- /- c -/ a", "/-- c -/ a", "a/-c-/b", "` a", "`a", "``a", "`(a)", "`(tactic| simp)", "`a.b", "$a", "$(a)", "termination_by", "at", "in", "a at", "do", "then"] do
    parses `term s
  for s in ["simp", "simp [a, ← b] at h ⊢", "simp only [a] with b", "rw [a, ← b c]", "rw a", "intro", "intro a b", "exact", "exact a; b", "· simp", "case a => b", "cases a with | b c => d", "induction a generalizing b", "constructor <;> simp", "first | a | b", "(a; b)", "{ a }", "have := a", "obtain ⟨a, b⟩ := c", "omega", "decide", "simp at", "simp [", "rw [a", "conv => rfl", "conv at h in x => rfl"] do
    parses `tactic s

/-! ## Printing -/
structure Pt where (x : Nat) (y : Nat) deriving Repr
def Pt.add (a b : Pt) : Pt := ⟨a.x + b.x, a.y + b.y⟩
instance : Add Pt := ⟨Pt.add⟩
instance : Inhabited Pt := ⟨⟨0, 0⟩⟩
inductive Op | plus | minus deriving Repr
opaque fam (n : Nat) (h : n > 0) (s : String := "d") : Nat
opaque withInst {α : Type} [Add α] [Inhabited α] (a b : α) : α
infixl:65 " ⊞ " => Pt.add
notation:max "‖" a "‖" => Pt.x a
notation "sum" xs " over " f => List.foldl f 0 xs
syntax "[[" term,* "]]" : term
macro_rules | `([[ $xs,* ]]) => `([$xs,*])
syntax (name := semi) "⟪" term " ; " term "⟫" : term
macro_rules (kind := semi) | `(⟪$x ; $y⟫) => `(Pt.mk $x $y)
@[app_unexpander Pt.mk] def unexpandPt : Unexpander | `($_ $x $y) => `(⟪$x ; $y⟫) | _ => throw ()

/-- What each option prints for a term, and whether it comes back as the same term. -/
def prints (stx : TSyntax `term) (opts : List (String × Options)) : TermElabM Unit := do
  let e ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let mut out := #[]
  for (name, o) in opts do
    let shown ← withOptions (fun _ => o) do
      let s := toString (← Meta.ppExpr e)
      let back ← try
          match Parser.runParserCategory (← getEnv) `term s with
          | .error _ => pure "does not parse"
          | .ok stx =>
            let e' ← withoutErrToSorry (elabTerm stx (some (← inferType e)))
            synthesizeSyntheticMVarsNoPostponing
            let e' ← instantiateMVars e'
            if e' == e then pure "same" else pure (if ← isDefEq e' e then "equal" else "another")
        catch _ => pure "does not elaborate"
      return s!"{name}: {s}  [{back}]"
    out := out.push shown
  logInfo ("\n".intercalate out.toList)

def every : List (String × Options) :=
  let on (n : Name) := ({} : Options).setBool n true
  let off (n : Name) := ({} : Options).setBool n false
  [("default", {}), ("all", on `pp.all), ("explicit", on `pp.explicit), ("no notation", off `pp.notation), ("universes", on `pp.universes), ("full names", on `pp.fullNames), ("private names", on `pp.privateNames), ("fun types", on `pp.funBinderTypes),
   ("no pi types", off `pp.piBinderTypes), ("parens", on `pp.parens), ("no field notation", off `pp.fieldNotation), ("no generalized", off `pp.fieldNotation.generalized), ("no structure instances", off `pp.structureInstances), ("instance types", on `pp.structureInstanceTypes),
   ("numeric types", on `pp.numericTypes), ("nat literals", on `pp.natLit), ("proofs", on `pp.proofs), ("no unicode", off `pp.unicode.fun), ("beta", on `pp.beta), ("let types", on `pp.letVarTypes), ("no coercions", off `pp.coercions), ("motives", on `pp.motive.all), ("no match", off `pp.match), ("sanitized", on `pp.sanitizeNames),
   ("anonymous", off `pp.anonymousConstructorNotation), ("shallow", ({} : Options).setBool `pp.deepTerms false |>.set `pp.deepTerms.threshold 2), ("few steps", ({} : Options).set `pp.maxSteps 8), ("safe shadowing", off `pp.safeShadowing), ("mvars", off `pp.mvars)]

run_cmd liftTermElabM do
  for t in [← `((Pt.mk 1 2).add (Pt.mk 3 4)), ← `(‖Pt.mk 1 2‖ + 1), ← `(fun x : Nat => fun x : Nat => x + 1), ← `(fun (x y : Nat) (h : x = y) => h.symm), ← `(∀ x : Nat, ∀ y : Nat, x = y → y = x), ← `(∃ x : Nat, ∃ y, x < y ∧ y < 5), ← `(fam 3 (by decide)), ← `(fam 3 (by decide) "e"),
      ← `((3 : Int) - 5), ← `((2 : Nat)), ← `((2.5 : Float)), ← `(-3 + (4 : Int)), ← `((-3 : Int) ^ 2), ← `(-((3 : Int) ^ 2)), ← `(2 ^ (3 ^ 4)), ← `((2 ^ 3) ^ 4), ← `(1 - (2 - 3)), ← `(1 - 2 - 3), ← `((1 :: [2]).map (· + 1)), ← `(List.map Nat.succ [1, 2]), ← `(#[1, 2].size),
      ← `(if 1 = 1 then 2 else 3), ← `(if h : 1 = 1 then fam 1 (by omega) else 3), ← `(match (3 : Nat) with | 0 => 1 | n + 1 => n), ← `(match (1, 2) with | (a, b) => a + b), ← `(let x := 5; x + x), ← `(have x := 5; x + 1), ← `(fun (n : Nat) => (n : Int)), ← `(fun (s : { n : Nat // n > 0 }) => (s : Nat)),
      ← `(withInst 1 2), ← `(@withInst Nat _ _ 1), ← `(@withInst Pt), ← `(Nat → Nat → Nat), ← `((Nat → Nat) → Nat), ← `((n : Nat) → Fin (n + 1)), ← `({n : Nat} → [Inhabited (Fin n)] → Nat), ← `(∀ {n : Nat} [NeZero n], n = n), ← `(Type 2 → Prop), ← `(fun (p : Nat × Nat) => p.1 + p.2), ← `(fun (x : Pt) => { x with y := 1 }),
      ← `((⟨1, by decide⟩ : { n : Nat // n > 0 })), ← `((⟨1, 2⟩ : Nat × Nat)), ← `(fun x => sum [x, 2] over Nat.add), ← `([[1, 2]]), ← `(¬ (1 = 2 ∧ 2 = 3)), ← `(1 ≠ 2), ← `(fun p q : Prop => (p → q) → ¬ q → ¬ p), ← `(fun (α : Type) (s : List α) (x : α) => x ∈ s ∧ x ∉ s), ← `("a\n\"b\"" ++ "é"), ← `('\n'), ← `(((1 : Nat), "b", 'c')), ← `(Op.plus),
      ← `((do let x ← some 1; let y := x; return x + y : Option Nat)), ← `(Nat.rec (motive := fun _ => Nat) 0 (fun _ n => n + 1) 3), ← `((rfl : 1 = 1)), ← `(Eq.mpr rfl 1), ← `(fun (x : Nat) (_ : x > 0) => x), ← `(fun («a b» : Nat) => «a b»), ← `(∀ x ∈ [1, 2], x > 0), ← `(fun (f : Nat → Nat) => f (f 1)), ← `(id (fun x => x) 1), ← `((fun x => x + 1) 2), ← `(Pt.x), ← `(Pt.add ⟨1, 2⟩),
      ← `(fun a b : Pt => a + b), ← `(fun (h : 1 = 2) => (h ▸ rfl : 1 = 2)), ← `(100000000000000000000), ← `((5 : Fin 7)), ← `(0xff#8), ← `(fun (a : Array Nat) (h : 0 < a.size) => a[0]), ← `(fun (a : Array Nat) => a[0]!), ← `(fun (a : Array Nat) => a[0]?)] do
    try prints t every catch e => logInfo m!"{t}: {e.toMessageData}"

/-! ## Notations: scoped, local, overlapping, ambiguous -/
namespace Sc
scoped infix:50 " ≈≈ " => Nat.beq
scoped notation "‹‹" x "››" => Nat.succ x
#check 1 ≈≈ 2
end Sc
#check 1 ≈≈ 2
open Sc in
#check ‹‹1 ≈≈ 2››
open Sc in
#check ‹‹1››
#check ‹‹1››
section
local infixr:80 " ⋆ " => Nat.pow
#check 2 ⋆ 3 ⋆ 4
#check (2 ⋆ 3) ⋆ 4 + 1
end
#check 2 ⋆ 3
notation "amb" x => Nat.succ x
notation "amb" x => String.length x
#check amb 1
#check amb "a"
#check amb true
infix:50 " ~~ " => Nat.add
infix:50 " ~~ " => Nat.mul
#check 1 ~~ 2
notation:65 a " plus " b:66 => Nat.add a b
notation:70 a " times " b:71 => Nat.mul a b
#check 1 plus 2 times 3 plus 4
#check (1 plus 2) times 3
#check 1 plus (2 plus 3)
prefix:max "√√" => Nat.sqrt
postfix:max "!!" => Nat.succ
#check √√4!!
#check 3!! + 1
declare_syntax_cat cute
syntax "one" : cute
syntax cute " and " cute : cute
syntax:max "<" cute ">" : cute
syntax "cute[" cute "]" : term
macro_rules
  | `(cute[ one ]) => `(1)
  | `(cute[ $a and $b ]) => `(cute[$a] + cute[$b])
  | `(cute[ <$a> ]) => `(cute[$a] * 10)
#check cute[one and one and <one and one>]
#eval cute[one and <one and one> and one]
#check cute[two]
#check cute[one and]
macro "twice " t:term : term => `($t + $t)
macro "opt" x:(num)? : term => match x with | some x => `($x) | none => `(0)
macro "many" xs:term,+ : term => `([$xs,*])
#check twice 3
#check (opt, opt 5)
#check many 1, 2, 3
#check many
macro "bad" t:term : term => `($t + $y)
elab "ty_of " t:term : term => do inferType (← elabTerm t none)
#check (ty_of 3 : Type)
example : (ty_of 3) = Nat := rfl

/-! ## After a parse error, the next command is read -/
def broken (x : Nat := := 5
#check Nat
theorem unfinished : 1 = 1 := by (
#check Nat.succ
def after := (1 + )
#eval 1 +
#eval 2
)
#eval 3
end NoSuch
#eval 4
example : 1 = 1 := by simp; }
#eval 5
def «» := 1
def a.«b c».d := 6
#check a.«b c».d
#eval «a».«b c».d
@[simp def x := 1
#eval 7
namespace A.B
def c := 1
end B
end A
#eval A.B.c
section S end S
#eval 8
