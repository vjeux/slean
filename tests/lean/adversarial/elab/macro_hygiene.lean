import Lean
/-!
Adversarial elaborator test (spec 040 FR92, spec 023 FR1): macros and hygiene. A name a macro introduces
never captures, nor is captured by, the user's, at any depth of macros calling macros, in binders,
`let`, `do`, `match`, tactics, commands, instances and declaration names; a name in a macro's text
means what it meant where the macro was written, whatever is open or shadowed where it is used. Then
the machinery itself: overlapping and recursive rules, optional and repeated parts, splices of
every kind, failures that try the next rule, precedence, scoped and local syntax, and syntax that
changes what earlier text means.
-/

/-! Introduced binders. -/

macro "with_x " e:term : term => `(let x := 1; x + $e)
macro "bind_y " e:term : term => `((fun y => y + $e) 10)
macro "both " e:term : term => `(with_x (bind_y $e))
macro "capture! " e:term : term => do let x := Lean.mkIdent `x; `(let $x := 100; $e)
#eval let x := 5; with_x x
#eval let x := 5; let y := 7; both (x * y)
#eval let x := 5; capture! x
#eval let x := 5; with_x (with_x x)
#eval let y := 1; bind_y (bind_y y)
macro "swap! " a:ident b:ident : term => `(let t := ($a, $b); (t.2, t.1))
#eval let t := 1; let u := 2; swap! t u
macro "sum_to " n:term " as " i:ident ", " e:term : term => `(((List.range $n).map fun $i => $e).sum)
#eval let acc := 3; sum_to 4 as i, i + acc
macro "pair_match " e:term : term => `(match ($e) with | (a, b) => (b, a, $e))
#eval let a := 1; let b := 2; pair_match (a, b)

/-! Names mean what they meant where the macro stands. -/

def helper := "outer"
macro "call_helper" : term => `(helper)
macro "call_root" : term => `(_root_.helper)
namespace Inner
def helper := "inner"
#eval (call_helper, call_root, helper)
macro "call_inner" : term => `(helper)
end Inner
#eval (Inner.helper, call_inner, helper)
example : String := let helper := "local"; call_helper
#eval let helper := "local"; (call_helper, helper)
open Nat in macro "open_succ" : term => `(succ 4)
#eval open_succ
private def hidden := 42
macro "use_hidden" : term => `(hidden)
#eval use_hidden

/-! Declarations a macro makes: their names are hygienic unless the user gave them. -/

macro "make_def " n:ident v:term:max : command => `(def $n := $v def auxiliary := $v)
make_def one 1
make_def two 2
#eval (one, two)
#check auxiliary
macro "make_ns " n:ident v:ident : command => `(namespace $n def $v := 1 def other := $v + 1 end $n)
make_ns Made val
#check Made.val
#check Made.other
macro "make_struct " n:ident f:ident : command => `(structure $n where ($f : Nat) (n : Nat := $f + 1) deriving Repr)
make_struct St val
#eval (St.mk 3 4)
macro "make_inductive " a:ident b:ident : command => `(inductive Hyg | $a:ident | $b:ident deriving Repr)
make_inductive a b
#check Hyg
macro "make_thm " n:ident : command => `(theorem $n (x : Nat) : x = x := by induction x with | zero => rfl | succ x ih => rfl)
make_thm refl_thm
#check @refl_thm
macro "variable_and_use " n:ident : command => `(section variable (z : Nat) def $n := z + 1 end)
variable_and_use usesZ
#check usesZ
macro "make_instance " t:term:max v:term:max : command => `(instance : Inhabited $t := ⟨$v⟩)
structure Has where v : Nat
make_instance Has (⟨7⟩)
#eval (default : Has).v

/-! `do`, tactics and `match` inside macros. -/

macro "count! " xs:term : term => `((Id.run do
  let mut n := 0
  for x in ($xs : List Nat) do n := n + x
  return n : Nat))
#eval let n := 100; count! [n, 1, 2]
macro "assign! " x:ident e:term : doElem => `(doElem| $x:ident := $x + $e)
#eval Id.run do let mut x := 1; assign! x 5; assign! x x; return x
macro "guard_pos " e:term : doElem => `(doElem| if $e == 0 then return "zero")
def early (n : Nat) : String := Id.run do guard_pos n; return "positive"
#eval (early 0, early 1)
macro "intro_all" : tactic => `(tactic| (intro h; exact h))
example (p : Prop) : p → p := by intro_all
example (p : Prop) (h : True) : p → p := by intro_all
macro "bad_intro" : tactic => `(tactic| intro h)
example (p : Prop) : p → p := by bad_intro; exact h
example (p : Prop) : p → p := by bad_intro; assumption
macro "named_intro " h:ident : tactic => `(tactic| intro $h:ident)
example (p : Prop) : p → p := by named_intro h; exact h
macro "cases_and " t:term : tactic => `(tactic| rcases $t:term with ⟨a, b⟩)
example (p q : Prop) (h : p ∧ q) : p := by cases_and h; assumption
example (p q : Prop) (h : p ∧ q) : p := by cases_and h; exact a

/-! Overlapping rules, failures and recursion. -/

syntax "rules " term:max : term
macro_rules | `(rules $_) => `("any")
macro_rules | `(rules $_:num) => `("number")
macro_rules | `(rules 0) => `("zero") | `(rules 1) => Lean.Macro.throwUnsupported
macro_rules | `(rules ($x)) => `(rules $x)
#eval (rules x, rules 5, rules 0, rules 1, rules (0), rules ((1)), rules "s", rules (x))
syntax "nest " num : term
macro_rules | `(nest $n) => if n.getNat == 0 then `([]) else `($n :: nest $(Lean.quote (n.getNat - 1)))
#eval (nest 4 : List Nat)
syntax "opt " (&"a" <|> &"b")? (num)? : term
macro_rules
  | `(opt a $n:num) => `(("a", $n)) | `(opt a) => `(("a", 0)) | `(opt b $n:num) => `(("b", $n)) | `(opt $[$n:num]?) => `(("none", $(n.getD (Lean.quote 9))))
#eval (opt a 1, opt a, opt b 2, opt 3, opt)
syntax "many " "[" sepBy(term, ", ", ", ", allowTrailingSep) "]" : term
macro_rules | `(many [$xs,*]) => do
  let ys := xs.getElems
  `([$[($xs, $ys)],*])
#eval many [1, 2, 3,]
#eval (many [] : List (Nat × Nat))
syntax "tree " ident (" {" term,* "}")* : term
macro_rules | `(tree $f $[{$args,*}]*) => do
  let mut s ← `($(Lean.quote (toString f.getId)))
  for a in args do s ← `($s ++ "/" ++ toString ([$a,*] : List Nat))
  return s
#eval tree x {1, 2} {} {3}
macro "fails" : term => Lean.Macro.throwError "this macro fails"
#eval fails
syntax "loops" : term
macro_rules | `(loops) => `(loops)
#eval loops

/-! Precedence, scope and tokens. -/

notation:50 a:51 " ≺ " b:51 => a + 10 < b
infixr:67 " ⟫ " => fun a b => a * 10 + b
infixl:67 " ⟪ " => fun a b => a * 10 + b
prefix:max "½" => fun n => n / 2
postfix:max "‼" => fun n => n * n
#eval ((1 ⟫ 2 ⟫ 3 : Nat), (1 ⟪ 2 ⟪ 3 : Nat), (1 + 2 ⟪ 3 : Nat), (2 * 3‼ : Nat), decide (1 ≺ 12), (5 ⟪ 1 + 1 : Nat), (½ 8 + 1 : Nat))
#check fun a b : Nat => a ≺ b
#check fun a b : Nat => (a ≺ b) = (a + 10 < b)
section
local notation "loc" => 5
#eval loc
end
#check loc
namespace Sc
scoped notation "sc%" => 6
#eval sc%
end Sc
#eval let sc := 3; sc % 2
open Sc in
#eval sc%
def f (n : Nat) := n
macro "f%" n:num : term => `($n + 1000)
#eval (f 1, f% 1, f%1)
macro:max "$$" x:ident : term => `(($x + 1))
#eval let v := 1; $$v * 2
macro "twice " t:tactic : tactic => `(tactic| ($t; $t))
example : True ∧ True := by constructor; twice (first | exact trivial | skip)
example : True ∧ True := by twice constructor
example (p : Prop) (h : p) : p ∧ p := by constructor; twice (exact h)
example (p : Prop) (h : p) : p ∧ p := by constructor <;> first | twice (exact h) | exact h
section
local macro_rules | `($a + $b) => `($a - $b)
#eval 5 + 3
end
#eval 5 + 3

/-! What a macro's text remembers of the place it was written in. -/

section
variable (w : Nat)
local macro "the_w" : term => `(w)
def usesW := the_w + 1
#check usesW
def shadowsW (w : Nat) := the_w * w
#check shadowsW
end
namespace Reopened
def later := 1
macro "get_later" : term => `(later)
end Reopened
def later := 2
namespace Reopened.Again
def later := 3
#eval (get_later, later, _root_.later)
end Reopened.Again
macro "forward" : term => `(definedAfter)
#eval forward
def definedAfter := 5
#eval forward
