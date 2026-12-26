-- spec 043 FR31: what is worked out of a definition later is worked out under the options that it had, and says so in the
-- command that asks: a trace that was on there.
set_option trace.Meta.Match.matchEqs true in
set_option trace.Elab.definition.structural.eqns true in
def f (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => f n + 2

theorem between : 1 + 1 = 2 := rfl
theorem uses : f 0 = 1 := by rw [f.eq_1]
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
set_option trace.Meta.Match.matchEqs true in
set_option trace.Elab.definition.structural.eqns false in
def f (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => f n + 2

theorem between : 1 + 1 = 2 := rfl
theorem uses : f 0 = 1 := by rw [f.eq_1]
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
set_option trace.Meta.Match.matchEqs true in
set_option trace.Elab.definition.structural.eqns true in
def f (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => f n + 2

theorem between : 1 + 1 = 2 := rfl
theorem uses : f 0 = 1 := by rw [f.eq_1]
theorem last (n : Nat) : n + 0 = n := rfl
