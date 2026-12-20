/-!
spec 023 FR86: the LCNF simplifier on the flat arena. Inlining (an instance's methods through
`inlineProjInst?`, a local function, a `do` block's binds), join points `Code.bind` makes, a
`for` loop's specialization and a `match` on a known list: the simplifier's traces of each step
(the declaration before and after, the counts, the inlined constants, the join point cases) are
Lean's, binder names included.
-/

set_option trace.Compiler.simp.step true in
set_option trace.Compiler.simp.step.new true in
set_option trace.Compiler.simp.stat true in
set_option trace.Compiler.simp.inline true in
set_option trace.Compiler.simp.jpCases true in
def k (n : Nat) (xs : List Nat) : StateM Nat Nat := do
  for x in xs do
    if x > n then modify (· + x) else modify (· * 2)
  let s ← get
  match xs with
  | [] => return s
  | y :: _ => return s + y

set_option trace.Compiler.simp.step.new true in
def pick (b : Bool) (p : Nat × Nat) : Nat :=
  let f := fun (q : Nat × Nat) => if b then q.1 else q.2
  f p + f (p.2, p.1)
