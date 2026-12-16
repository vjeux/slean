-- spec 030 FR18: an edit that only moves the syntax a scope holds (a blank line after a
-- `variable`, which becomes its binder's trailing whitespace) leaves the scopes the same up to
-- source positions: the later commands are not elaborated again.
namespace Foo
variable (n : Nat)

theorem a : n = n := rfl

theorem b : n + 0 = n := by simp

#check b
end Foo
-- daemon-check: next version, answered fast
-- spec 030 FR18: an edit that only moves the syntax a scope holds (a blank line after a
-- `variable`, which becomes its binder's trailing whitespace) leaves the scopes the same up to
-- source positions: the later commands are not elaborated again.
namespace Foo
variable (n : Nat)


theorem a : n = n := rfl

theorem b : n + 0 = n := by simp

#check b
end Foo
-- daemon-check: next version
-- spec 030 FR18: an edit that only moves the syntax a scope holds (a blank line after a
-- `variable`, which becomes its binder's trailing whitespace) leaves the scopes the same up to
-- source positions: the later commands are not elaborated again.
namespace Foo
variable (m : Nat)


theorem a : m = m := rfl

theorem b : m + 0 = m := by simp

#check b
end Foo
