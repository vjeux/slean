-- spec 031 FR99: `native_decide` and `#eval` answer by the code they run: an edit of a function that code
-- calls (one named by `@[implemented_by]`, one never inlined, one behind a constant's value), of whose
-- body the theorem's statement says nothing, elaborates them again.
def impl (_ : Nat) : Nat := 1

@[noinline] def helper (_ : Nat) : Nat := 1

def size : Nat := 3

@[implemented_by Nat.succ] def next (n : Nat) : Nat := n + 1

@[implemented_by impl] def one (_ : Nat) : Nat := 1

@[noinline] def also (n : Nat) : Nat := helper n

def table : Array Nat := (Array.range size).map (· * 2)

theorem byImpl : one 0 = 1 := by native_decide

theorem byHelper : also 0 = 1 := by native_decide

theorem byTable : table.size = 3 := by native_decide

theorem byAttribute : next 1 = 2 := by native_decide

#print axioms byImpl

#eval (one 0, also 0, table, next 1)
-- lsp-edits: next version
-- spec 031 FR99: `native_decide` and `#eval` answer by the code they run: an edit of a function that code
-- calls (one named by `@[implemented_by]`, one never inlined, one behind a constant's value), of whose
-- body the theorem's statement says nothing, elaborates them again.
def impl (_ : Nat) : Nat := 2

@[noinline] def helper (_ : Nat) : Nat := 1

def size : Nat := 3

@[implemented_by Nat.succ] def next (n : Nat) : Nat := n + 1

@[implemented_by impl] def one (_ : Nat) : Nat := 1

@[noinline] def also (n : Nat) : Nat := helper n

def table : Array Nat := (Array.range size).map (· * 2)

theorem byImpl : one 0 = 1 := by native_decide

theorem byHelper : also 0 = 1 := by native_decide

theorem byTable : table.size = 3 := by native_decide

theorem byAttribute : next 1 = 2 := by native_decide

#print axioms byImpl

#eval (one 0, also 0, table, next 1)
-- lsp-edits: next version
-- spec 031 FR99: `native_decide` and `#eval` answer by the code they run: an edit of a function that code
-- calls (one named by `@[implemented_by]`, one never inlined, one behind a constant's value), of whose
-- body the theorem's statement says nothing, elaborates them again.
def impl (_ : Nat) : Nat := 1

@[noinline] def helper (_ : Nat) : Nat := 1

def size : Nat := 3

@[implemented_by Nat.succ] def next (n : Nat) : Nat := n + 1

@[implemented_by impl] def one (_ : Nat) : Nat := 1

@[noinline] def also (n : Nat) : Nat := helper n

def table : Array Nat := (Array.range size).map (· * 2)

theorem byImpl : one 0 = 1 := by native_decide

theorem byHelper : also 0 = 1 := by native_decide

theorem byTable : table.size = 3 := by native_decide

theorem byAttribute : next 1 = 2 := by native_decide

#print axioms byImpl

#eval (one 0, also 0, table, next 1)
-- lsp-edits: next version
-- spec 031 FR99: `native_decide` and `#eval` answer by the code they run: an edit of a function that code
-- calls (one named by `@[implemented_by]`, one never inlined, one behind a constant's value), of whose
-- body the theorem's statement says nothing, elaborates them again.
def impl (_ : Nat) : Nat := 1

@[noinline] def helper (_ : Nat) : Nat := 2

def size : Nat := 3

@[implemented_by Nat.succ] def next (n : Nat) : Nat := n + 1

@[implemented_by impl] def one (_ : Nat) : Nat := 1

@[noinline] def also (n : Nat) : Nat := helper n

def table : Array Nat := (Array.range size).map (· * 2)

theorem byImpl : one 0 = 1 := by native_decide

theorem byHelper : also 0 = 1 := by native_decide

theorem byTable : table.size = 3 := by native_decide

theorem byAttribute : next 1 = 2 := by native_decide

#print axioms byImpl

#eval (one 0, also 0, table, next 1)
-- lsp-edits: next version
-- spec 031 FR99: `native_decide` and `#eval` answer by the code they run: an edit of a function that code
-- calls (one named by `@[implemented_by]`, one never inlined, one behind a constant's value), of whose
-- body the theorem's statement says nothing, elaborates them again.
def impl (_ : Nat) : Nat := 1

@[noinline] def helper (_ : Nat) : Nat := 1

def size : Nat := 3

@[implemented_by Nat.succ] def next (n : Nat) : Nat := n + 1

@[implemented_by impl] def one (_ : Nat) : Nat := 1

@[noinline] def also (n : Nat) : Nat := helper n

def table : Array Nat := (Array.range size).map (· * 2)

theorem byImpl : one 0 = 1 := by native_decide

theorem byHelper : also 0 = 1 := by native_decide

theorem byTable : table.size = 3 := by native_decide

theorem byAttribute : next 1 = 2 := by native_decide

#print axioms byImpl

#eval (one 0, also 0, table, next 1)
-- lsp-edits: next version
-- spec 031 FR99: `native_decide` and `#eval` answer by the code they run: an edit of a function that code
-- calls (one named by `@[implemented_by]`, one never inlined, one behind a constant's value), of whose
-- body the theorem's statement says nothing, elaborates them again.
def impl (_ : Nat) : Nat := 1

@[noinline] def helper (_ : Nat) : Nat := 1

def size : Nat := 4

@[implemented_by Nat.succ] def next (n : Nat) : Nat := n + 1

@[implemented_by impl] def one (_ : Nat) : Nat := 1

@[noinline] def also (n : Nat) : Nat := helper n

def table : Array Nat := (Array.range size).map (· * 2)

theorem byImpl : one 0 = 1 := by native_decide

theorem byHelper : also 0 = 1 := by native_decide

theorem byTable : table.size = 3 := by native_decide

theorem byAttribute : next 1 = 2 := by native_decide

#print axioms byImpl

#eval (one 0, also 0, table, next 1)
-- lsp-edits: next version
-- spec 031 FR99: `native_decide` and `#eval` answer by the code they run: an edit of a function that code
-- calls (one named by `@[implemented_by]`, one never inlined, one behind a constant's value), of whose
-- body the theorem's statement says nothing, elaborates them again.
def impl (_ : Nat) : Nat := 1

@[noinline] def helper (_ : Nat) : Nat := 1

def size : Nat := 3

@[implemented_by Nat.succ] def next (n : Nat) : Nat := n + 1

@[implemented_by impl] def one (_ : Nat) : Nat := 1

@[noinline] def also (n : Nat) : Nat := helper n

def table : Array Nat := (Array.range size).map (· * 2)

theorem byImpl : one 0 = 1 := by native_decide

theorem byHelper : also 0 = 1 := by native_decide

theorem byTable : table.size = 3 := by native_decide

theorem byAttribute : next 1 = 2 := by native_decide

#print axioms byImpl

#eval (one 0, also 0, table, next 1)
-- lsp-edits: next version
-- spec 031 FR99: `native_decide` and `#eval` answer by the code they run: an edit of a function that code
-- calls (one named by `@[implemented_by]`, one never inlined, one behind a constant's value), of whose
-- body the theorem's statement says nothing, elaborates them again.
def impl (_ : Nat) : Nat := 1

@[noinline] def helper (_ : Nat) : Nat := 1

def size : Nat := 3

@[implemented_by Nat.pred] def next (n : Nat) : Nat := n + 1

@[implemented_by impl] def one (_ : Nat) : Nat := 1

@[noinline] def also (n : Nat) : Nat := helper n

def table : Array Nat := (Array.range size).map (· * 2)

theorem byImpl : one 0 = 1 := by native_decide

theorem byHelper : also 0 = 1 := by native_decide

theorem byTable : table.size = 3 := by native_decide

theorem byAttribute : next 1 = 2 := by native_decide

#print axioms byImpl

#eval (one 0, also 0, table, next 1)
-- lsp-edits: next version
-- spec 031 FR99: `native_decide` and `#eval` answer by the code they run: an edit of a function that code
-- calls (one named by `@[implemented_by]`, one never inlined, one behind a constant's value), of whose
-- body the theorem's statement says nothing, elaborates them again.
def impl (_ : Nat) : Nat := 2

@[noinline] def helper (_ : Nat) : Nat := 2

def size : Nat := 4

@[implemented_by Nat.succ] def next (n : Nat) : Nat := n + 1

@[implemented_by impl] def one (_ : Nat) : Nat := 1

@[noinline] def also (n : Nat) : Nat := helper n

def table : Array Nat := (Array.range size).map (· * 2)

theorem byImpl : one 0 = 1 := by native_decide

theorem byHelper : also 0 = 1 := by native_decide

theorem byTable : table.size = 3 := by native_decide

theorem byAttribute : next 1 = 2 := by native_decide

#print axioms byImpl

#eval (one 0, also 0, table, next 1)
-- lsp-edits: next version
-- spec 031 FR99: `native_decide` and `#eval` answer by the code they run: an edit of a function that code
-- calls (one named by `@[implemented_by]`, one never inlined, one behind a constant's value), of whose
-- body the theorem's statement says nothing, elaborates them again.
def impl (_ : Nat) : Nat := 1

@[noinline] def helper (_ : Nat) : Nat := 1

def size : Nat := 3

@[implemented_by Nat.succ] def next (n : Nat) : Nat := n + 1

@[implemented_by impl] def one (_ : Nat) : Nat := 1

@[noinline] def also (n : Nat) : Nat := helper n

def table : Array Nat := (Array.range size).map (· * 2)

theorem byImpl : one 0 = 1 := by native_decide

theorem byHelper : also 0 = 1 := by native_decide

theorem byTable : table.size = 3 := by native_decide

theorem byAttribute : next 1 = 2 := by native_decide

#print axioms byImpl

#eval (one 0, also 0, table, next 1)
