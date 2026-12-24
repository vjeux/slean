-- spec 043 FR12, FR27: a proof is edited above functions whose equations Lean works out when `simp` asks for them. Each
-- version gives all commands below it back, 40, so that the next one can too. The last undoes an edit while the server
-- still works on that: it goes by the version before the edit, which has the same text. (Until Dec 23, 2026 the whole
-- file was elaborated again then.)
theorem edited (a : Nat) (h : a = 1) : 1 = a := by exact h.symm

def f0 : Nat → Nat
  | 0 => 0
  | n + 1 => f0 n + 1
theorem t0 : f0 2 = 0 + 2 := by simp [f0]

def f1 : Nat → Nat
  | 0 => 1
  | n + 1 => f1 n + 1
theorem t1 : f1 2 = 1 + 2 := by simp [f1]

def f2 : Nat → Nat
  | 0 => 2
  | n + 1 => f2 n + 1
theorem t2 : f2 2 = 2 + 2 := by simp [f2]

def f3 : Nat → Nat
  | 0 => 3
  | n + 1 => f3 n + 1
theorem t3 : f3 2 = 3 + 2 := by simp [f3]

def f4 : Nat → Nat
  | 0 => 4
  | n + 1 => f4 n + 1
theorem t4 : f4 2 = 4 + 2 := by simp [f4]

def f5 : Nat → Nat
  | 0 => 5
  | n + 1 => f5 n + 1
theorem t5 : f5 2 = 5 + 2 := by simp [f5]

def f6 : Nat → Nat
  | 0 => 6
  | n + 1 => f6 n + 1
theorem t6 : f6 2 = 6 + 2 := by simp [f6]

def f7 : Nat → Nat
  | 0 => 7
  | n + 1 => f7 n + 1
theorem t7 : f7 2 = 7 + 2 := by simp [f7]

def f8 : Nat → Nat
  | 0 => 8
  | n + 1 => f8 n + 1
theorem t8 : f8 2 = 8 + 2 := by simp [f8]

def f9 : Nat → Nat
  | 0 => 9
  | n + 1 => f9 n + 1
theorem t9 : f9 2 = 9 + 2 := by simp [f9]

def f10 : Nat → Nat
  | 0 => 10
  | n + 1 => f10 n + 1
theorem t10 : f10 2 = 10 + 2 := by simp [f10]

def f11 : Nat → Nat
  | 0 => 11
  | n + 1 => f11 n + 1
theorem t11 : f11 2 = 11 + 2 := by simp [f11]

def f12 : Nat → Nat
  | 0 => 12
  | n + 1 => f12 n + 1
theorem t12 : f12 2 = 12 + 2 := by simp [f12]

def f13 : Nat → Nat
  | 0 => 13
  | n + 1 => f13 n + 1
theorem t13 : f13 2 = 13 + 2 := by simp [f13]

def f14 : Nat → Nat
  | 0 => 14
  | n + 1 => f14 n + 1
theorem t14 : f14 2 = 14 + 2 := by simp [f14]

def f15 : Nat → Nat
  | 0 => 15
  | n + 1 => f15 n + 1
theorem t15 : f15 2 = 15 + 2 := by simp [f15]

def f16 : Nat → Nat
  | 0 => 16
  | n + 1 => f16 n + 1
theorem t16 : f16 2 = 16 + 2 := by simp [f16]

def f17 : Nat → Nat
  | 0 => 17
  | n + 1 => f17 n + 1
theorem t17 : f17 2 = 17 + 2 := by simp [f17]

def f18 : Nat → Nat
  | 0 => 18
  | n + 1 => f18 n + 1
theorem t18 : f18 2 = 18 + 2 := by simp [f18]

def f19 : Nat → Nat
  | 0 => 19
  | n + 1 => f19 n + 1
theorem t19 : f19 2 = 19 + 2 := by simp [f19]

-- lsp-edits: next version, spliced 40
-- spec 043 FR12, FR27: a proof is edited above functions whose equations Lean works out when `simp` asks for them. Each
-- version gives all commands below it back, 40, so that the next one can too. The last undoes an edit while the server
-- still works on that: it goes by the version before the edit, which has the same text. (Until Dec 23, 2026 the whole
-- file was elaborated again then.)
theorem edited (a : Nat) (h : a = 1) : 1 = a := by exact Eq.symm h

def f0 : Nat → Nat
  | 0 => 0
  | n + 1 => f0 n + 1
theorem t0 : f0 2 = 0 + 2 := by simp [f0]

def f1 : Nat → Nat
  | 0 => 1
  | n + 1 => f1 n + 1
theorem t1 : f1 2 = 1 + 2 := by simp [f1]

def f2 : Nat → Nat
  | 0 => 2
  | n + 1 => f2 n + 1
theorem t2 : f2 2 = 2 + 2 := by simp [f2]

def f3 : Nat → Nat
  | 0 => 3
  | n + 1 => f3 n + 1
theorem t3 : f3 2 = 3 + 2 := by simp [f3]

def f4 : Nat → Nat
  | 0 => 4
  | n + 1 => f4 n + 1
theorem t4 : f4 2 = 4 + 2 := by simp [f4]

def f5 : Nat → Nat
  | 0 => 5
  | n + 1 => f5 n + 1
theorem t5 : f5 2 = 5 + 2 := by simp [f5]

def f6 : Nat → Nat
  | 0 => 6
  | n + 1 => f6 n + 1
theorem t6 : f6 2 = 6 + 2 := by simp [f6]

def f7 : Nat → Nat
  | 0 => 7
  | n + 1 => f7 n + 1
theorem t7 : f7 2 = 7 + 2 := by simp [f7]

def f8 : Nat → Nat
  | 0 => 8
  | n + 1 => f8 n + 1
theorem t8 : f8 2 = 8 + 2 := by simp [f8]

def f9 : Nat → Nat
  | 0 => 9
  | n + 1 => f9 n + 1
theorem t9 : f9 2 = 9 + 2 := by simp [f9]

def f10 : Nat → Nat
  | 0 => 10
  | n + 1 => f10 n + 1
theorem t10 : f10 2 = 10 + 2 := by simp [f10]

def f11 : Nat → Nat
  | 0 => 11
  | n + 1 => f11 n + 1
theorem t11 : f11 2 = 11 + 2 := by simp [f11]

def f12 : Nat → Nat
  | 0 => 12
  | n + 1 => f12 n + 1
theorem t12 : f12 2 = 12 + 2 := by simp [f12]

def f13 : Nat → Nat
  | 0 => 13
  | n + 1 => f13 n + 1
theorem t13 : f13 2 = 13 + 2 := by simp [f13]

def f14 : Nat → Nat
  | 0 => 14
  | n + 1 => f14 n + 1
theorem t14 : f14 2 = 14 + 2 := by simp [f14]

def f15 : Nat → Nat
  | 0 => 15
  | n + 1 => f15 n + 1
theorem t15 : f15 2 = 15 + 2 := by simp [f15]

def f16 : Nat → Nat
  | 0 => 16
  | n + 1 => f16 n + 1
theorem t16 : f16 2 = 16 + 2 := by simp [f16]

def f17 : Nat → Nat
  | 0 => 17
  | n + 1 => f17 n + 1
theorem t17 : f17 2 = 17 + 2 := by simp [f17]

def f18 : Nat → Nat
  | 0 => 18
  | n + 1 => f18 n + 1
theorem t18 : f18 2 = 18 + 2 := by simp [f18]

def f19 : Nat → Nat
  | 0 => 19
  | n + 1 => f19 n + 1
theorem t19 : f19 2 = 19 + 2 := by simp [f19]

-- lsp-edits: next version
-- spec 043 FR12, FR27: a proof is edited above functions whose equations Lean works out when `simp` asks for them. Each
-- version gives all commands below it back, 40, so that the next one can too. The last undoes an edit while the server
-- still works on that: it goes by the version before the edit, which has the same text. (Until Dec 23, 2026 the whole
-- file was elaborated again then.)
theorem edited (a : Nat) (h : a = 1) : 1 = a := by exact (Eq.symm h)

def f0 : Nat → Nat
  | 0 => 0
  | n + 1 => f0 n + 1
theorem t0 : f0 2 = 0 + 2 := by simp [f0]

def f1 : Nat → Nat
  | 0 => 1
  | n + 1 => f1 n + 1
theorem t1 : f1 2 = 1 + 2 := by simp [f1]

def f2 : Nat → Nat
  | 0 => 2
  | n + 1 => f2 n + 1
theorem t2 : f2 2 = 2 + 2 := by simp [f2]

def f3 : Nat → Nat
  | 0 => 3
  | n + 1 => f3 n + 1
theorem t3 : f3 2 = 3 + 2 := by simp [f3]

def f4 : Nat → Nat
  | 0 => 4
  | n + 1 => f4 n + 1
theorem t4 : f4 2 = 4 + 2 := by simp [f4]

def f5 : Nat → Nat
  | 0 => 5
  | n + 1 => f5 n + 1
theorem t5 : f5 2 = 5 + 2 := by simp [f5]

def f6 : Nat → Nat
  | 0 => 6
  | n + 1 => f6 n + 1
theorem t6 : f6 2 = 6 + 2 := by simp [f6]

def f7 : Nat → Nat
  | 0 => 7
  | n + 1 => f7 n + 1
theorem t7 : f7 2 = 7 + 2 := by simp [f7]

def f8 : Nat → Nat
  | 0 => 8
  | n + 1 => f8 n + 1
theorem t8 : f8 2 = 8 + 2 := by simp [f8]

def f9 : Nat → Nat
  | 0 => 9
  | n + 1 => f9 n + 1
theorem t9 : f9 2 = 9 + 2 := by simp [f9]

def f10 : Nat → Nat
  | 0 => 10
  | n + 1 => f10 n + 1
theorem t10 : f10 2 = 10 + 2 := by simp [f10]

def f11 : Nat → Nat
  | 0 => 11
  | n + 1 => f11 n + 1
theorem t11 : f11 2 = 11 + 2 := by simp [f11]

def f12 : Nat → Nat
  | 0 => 12
  | n + 1 => f12 n + 1
theorem t12 : f12 2 = 12 + 2 := by simp [f12]

def f13 : Nat → Nat
  | 0 => 13
  | n + 1 => f13 n + 1
theorem t13 : f13 2 = 13 + 2 := by simp [f13]

def f14 : Nat → Nat
  | 0 => 14
  | n + 1 => f14 n + 1
theorem t14 : f14 2 = 14 + 2 := by simp [f14]

def f15 : Nat → Nat
  | 0 => 15
  | n + 1 => f15 n + 1
theorem t15 : f15 2 = 15 + 2 := by simp [f15]

def f16 : Nat → Nat
  | 0 => 16
  | n + 1 => f16 n + 1
theorem t16 : f16 2 = 16 + 2 := by simp [f16]

def f17 : Nat → Nat
  | 0 => 17
  | n + 1 => f17 n + 1
theorem t17 : f17 2 = 17 + 2 := by simp [f17]

def f18 : Nat → Nat
  | 0 => 18
  | n + 1 => f18 n + 1
theorem t18 : f18 2 = 18 + 2 := by simp [f18]

def f19 : Nat → Nat
  | 0 => 19
  | n + 1 => f19 n + 1
theorem t19 : f19 2 = 19 + 2 := by simp [f19]

-- lsp-edits: next version, after 50 ms, spliced 40
-- spec 043 FR12, FR27: a proof is edited above functions whose equations Lean works out when `simp` asks for them. Each
-- version gives all commands below it back, 40, so that the next one can too. The last undoes an edit while the server
-- still works on that: it goes by the version before the edit, which has the same text. (Until Dec 23, 2026 the whole
-- file was elaborated again then.)
theorem edited (a : Nat) (h : a = 1) : 1 = a := by exact Eq.symm h

def f0 : Nat → Nat
  | 0 => 0
  | n + 1 => f0 n + 1
theorem t0 : f0 2 = 0 + 2 := by simp [f0]

def f1 : Nat → Nat
  | 0 => 1
  | n + 1 => f1 n + 1
theorem t1 : f1 2 = 1 + 2 := by simp [f1]

def f2 : Nat → Nat
  | 0 => 2
  | n + 1 => f2 n + 1
theorem t2 : f2 2 = 2 + 2 := by simp [f2]

def f3 : Nat → Nat
  | 0 => 3
  | n + 1 => f3 n + 1
theorem t3 : f3 2 = 3 + 2 := by simp [f3]

def f4 : Nat → Nat
  | 0 => 4
  | n + 1 => f4 n + 1
theorem t4 : f4 2 = 4 + 2 := by simp [f4]

def f5 : Nat → Nat
  | 0 => 5
  | n + 1 => f5 n + 1
theorem t5 : f5 2 = 5 + 2 := by simp [f5]

def f6 : Nat → Nat
  | 0 => 6
  | n + 1 => f6 n + 1
theorem t6 : f6 2 = 6 + 2 := by simp [f6]

def f7 : Nat → Nat
  | 0 => 7
  | n + 1 => f7 n + 1
theorem t7 : f7 2 = 7 + 2 := by simp [f7]

def f8 : Nat → Nat
  | 0 => 8
  | n + 1 => f8 n + 1
theorem t8 : f8 2 = 8 + 2 := by simp [f8]

def f9 : Nat → Nat
  | 0 => 9
  | n + 1 => f9 n + 1
theorem t9 : f9 2 = 9 + 2 := by simp [f9]

def f10 : Nat → Nat
  | 0 => 10
  | n + 1 => f10 n + 1
theorem t10 : f10 2 = 10 + 2 := by simp [f10]

def f11 : Nat → Nat
  | 0 => 11
  | n + 1 => f11 n + 1
theorem t11 : f11 2 = 11 + 2 := by simp [f11]

def f12 : Nat → Nat
  | 0 => 12
  | n + 1 => f12 n + 1
theorem t12 : f12 2 = 12 + 2 := by simp [f12]

def f13 : Nat → Nat
  | 0 => 13
  | n + 1 => f13 n + 1
theorem t13 : f13 2 = 13 + 2 := by simp [f13]

def f14 : Nat → Nat
  | 0 => 14
  | n + 1 => f14 n + 1
theorem t14 : f14 2 = 14 + 2 := by simp [f14]

def f15 : Nat → Nat
  | 0 => 15
  | n + 1 => f15 n + 1
theorem t15 : f15 2 = 15 + 2 := by simp [f15]

def f16 : Nat → Nat
  | 0 => 16
  | n + 1 => f16 n + 1
theorem t16 : f16 2 = 16 + 2 := by simp [f16]

def f17 : Nat → Nat
  | 0 => 17
  | n + 1 => f17 n + 1
theorem t17 : f17 2 = 17 + 2 := by simp [f17]

def f18 : Nat → Nat
  | 0 => 18
  | n + 1 => f18 n + 1
theorem t18 : f18 2 = 18 + 2 := by simp [f18]

def f19 : Nat → Nat
  | 0 => 19
  | n + 1 => f19 n + 1
theorem t19 : f19 2 = 19 + 2 := by simp [f19]

