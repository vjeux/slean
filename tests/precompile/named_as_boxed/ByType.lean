module
import Exported
public import Init
set_option compiler.checkMeta false

/-! What a file that sees the types of an exported library's functions alone gets by their names: called, closed over, and in code of its own. -/

theorem called : (Exported.g [], Exported.g._boxed [], Exported.c, Exported.c._boxed) = ([1], [2], [1], [2]) := by native_decide
theorem closed_over : ([[]].map Exported.g, [[]].map Exported.g._boxed) = ([[1]], [[2]]) := by native_decide
theorem others : (Exported.h [], [[]].map Exported.h, Exported.w 1, [1].map Exported.w) = ([3], [[3]], 2, [2]) := by native_decide

theorem late : (Exported.late [], Exported.late._boxed [], [[]].map Exported.late, [[]].map Exported.late._boxed) = ([1], [2], [[1]], [[2]]) := by
  native_decide
theorem late_others : (Exported.lateWord 1, [1].map Exported.lateWord, Exported.lateConstant, Exported.lateConstant._boxed) = (2, [2], [1], [2]) := by
  native_decide

def often (f : List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, x => x
  | n + 1, x => often f n (Exported.g ((f x).take 1) ++ Exported.c)
example : often Exported.g 3000 [] = [1, 1, 1] := by native_decide

example : True := by
  fail_if_success have wrong : Exported.g [] = [2] := by native_decide
  fail_if_success have wrong : Exported.late [] = [2] := by native_decide
  trivial
