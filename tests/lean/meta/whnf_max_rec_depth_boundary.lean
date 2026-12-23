/-! spec 027 FR15: the native `whnf` charges `maxRecDepth` as Meta's `whnfImp` does, its outermost
call being the `withIncRecDepth` frame `whnfImp` already entered. `decide` reduces this
proposition (a modular exponentiation over a 44-bit list, as Lucas certificates write it) within
555 frames, and not within 554, as stock Lean; the native `whnf` stopped one frame early. -/

set_option maxRecDepth 555 in
theorem pow_bits_ne_one : [true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false].foldl (fun x bit => if bit then (x * x % 67280421310721) * (3 % 67280421310721) % 67280421310721 else x * x % 67280421310721) 1 % 67280421310721 ≠ 1 % 67280421310721 := by decide

set_option maxRecDepth 554 in
theorem pow_bits_ne_one' : [true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false].foldl (fun x bit => if bit then (x * x % 67280421310721) * (3 % 67280421310721) % 67280421310721 else x * x % 67280421310721) 1 % 67280421310721 ≠ 1 % 67280421310721 := by decide
