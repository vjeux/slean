/-!
spec 001 FR1 (same messages), spec 004 FR9: the literal-folding simprocs of `BuiltinSimprocs`
(Nat, Int, UInt*, Int*, BitVec, `ite`/`dite`, constructor disequalities, `List.replicate`, `Array`
lookups) on the edges of their semantics: wrapping, division and remainder by zero, shifts past
the width, signed rounding, `MIN / -1`, conversions of big and negative numbers. Each `example`
either closes or reports the goal `simp` leaves, so any difference in a fold shows.
-/

example : (200 : UInt8) + 100 = 44 := by simp
example : (3 : UInt8) - 5 = 254 := by simp
example : (16 : UInt8) * 17 = 16 := by simp
example : (7 : UInt8) / 0 = 0 := by simp
example : (7 : UInt8) % 0 = 7 := by simp
example : (1 : UInt8) <<< 9 = 2 := by simp
example : (128 : UInt8) >>> 15 = 1 := by simp
example : ~~~(5 : UInt8) = 250 := by simp
example : (300 : UInt8) = 44 := by simp
example : (5 : UInt16) < 7 := by simp
example : ¬ ((70000 : UInt32) ≤ 69999) := by simp
example : UInt8.ofNat 1000 = 232 := by simp
example : (UInt64.ofNat (2^64 + 5)) = 5 := by simp
example : (250 : UInt8).toNat = 250 := by simp
example : (0xFFFFFFFFFFFFFFFF : UInt64) + 2 = 1 := by simp
example : (12 : UInt32) &&& 10 = 8 := by simp
example : (12 : UInt32) ||| 10 = 14 := by simp
example : (12 : UInt32) ^^^ 10 = 6 := by simp
example : (USize.toNat 7) = 7 := by simp

example : (100 : Int8) + 100 = -56 := by simp
example : (-128 : Int8) / -1 = -128 := by simp
example : (-7 : Int8) / 2 = -3 := by simp
example : (-7 : Int8) % 2 = -1 := by simp
example : (7 : Int8) % -2 = 1 := by simp
example : (5 : Int8) / 0 = 0 := by simp
example : (5 : Int8) % 0 = 5 := by simp
example : (-1 : Int8) >>> 3 = -1 := by simp
example : (1 : Int8) <<< 7 = -128 := by simp
example : (1 : Int8) <<< (-1) = -128 := by simp
example : ~~~(0 : Int16) = -1 := by simp
example : (-3 : Int32) < 2 := by simp
example : Int8.ofInt (-129) = 127 := by simp
example : Int16.ofNat 40000 = -25536 := by simp
example : (-5 : Int64).toInt = -5 := by simp
example : (-5 : Int32).toNatClampNeg = 0 := by simp
example : (9 : Int32).toNatClampNeg = 9 := by simp
example : ISize.toNatClampNeg 5 = 5 := by simp
example : ISize.toNatClampNeg (-5) = 0 := by simp

example : (-7 : Int) / 2 = -4 := by simp
example : (-7 : Int) % 2 = 1 := by simp
example : Int.tdiv (-7) 2 = -3 := by simp
example : Int.tmod (-7) 2 = -1 := by simp
example : Int.fdiv 7 (-2) = -4 := by simp
example : Int.fmod 7 (-2) = -1 := by simp
example : Int.bmod 7 4 = -1 := by simp
example : Int.bdiv 7 4 = 2 := by simp
example : (-3 : Int) ^ 3 = -27 := by simp
example : (-(-(3 : Int))) = 3 := by simp
example : Int.natAbs (-9) = 9 := by simp
example : Int.toNat (-9) = 0 := by simp
example : Int.negSucc 4 = -5 := by simp
example : ((7 : Nat) : Int) = 7 := by simp
example : (-2 : Int) ≤ -2 := by simp
example : ((-2 : Int) == -3) = false := by simp

example : (10 : Nat) - 20 = 0 := by simp
example : (10 : Nat) / 0 = 0 := by simp
example : Nat.gcd 12 18 = 6 := by simp
example : (2 : Nat) ^ 10 = 1024 := by simp
example : Nat.succ 4 = 5 := by simp

example (a b : Nat) : (if 2 < 3 then a else b) = a := by simp
example (a b : Nat) : (if 3 < 2 then a else b) = b := by simp
example (f : 2 < 3 → Nat) (g : ¬ 2 < 3 → Nat) : (if h : 2 < 3 then f h else g h) = f (by decide) := by simp
example : (some 1 = none) = False := by simp
example : ([1, 2] = []) = False := by simp
example : List.replicate 3 'a' = ['a', 'a', 'a'] := by simp
example : #[1, 2, 3][1]? = some 2 := by simp
example : #[1, 2, 3][5]? = none := by simp
example : #[1, 2, 3][1]! = 2 := by simp
example : (#[1, 2, 3] : Array Nat)[7]! = 0 := by simp

example : 'A'.toLower = 'a' := by simp
example : 'é'.toUpper = 'é' := by simp
example : 'z'.toUpper = 'Z' := by simp
example : 'x'.toNat = 120 := by simp
example : ' '.isWhitespace = true := by simp
example : 'Q'.isLower = false := by simp
example : '7'.isAlphanum = true := by simp
example : toString 'λ' = "λ" := by simp
example : 'a'.val = 97 := by simp
example : 'a' < 'b' := by simp
example : ('a' == 'a') = true := by simp
example : Char.ofNat 0xd800 = Char.ofNat 0 := by simp
example : (default : Char) = 'A' := by simp
example (n : Nat) : (Nat.digitChar n = 'z') = False := by simp
example (n : Nat) : ('z' = Nat.digitChar n) = False := by simp

example : "ab" ++ "cd" = "abcd" := by simp
example : String.ofList ['h', 'i'] = "hi" := by simp
example : "hé".toList = ['h', 'é'] := by simp
example : "ab".push 'c' = "abc" := by simp
example : String.singleton 'q' = "q" := by simp
example : "abc" < "abd" := by simp
example : ¬ ("b" ≤ "a") := by simp
example : ("x" = "y") = False := by simp
example : ("x" ≠ "x") = False := by simp
example : ("x" == "x") = true := by simp

example : (3 : Fin 5) + 4 = 2 := by simp
example : (1 : Fin 5) - 3 = 3 := by simp
example : (3 : Fin 5) * 4 = 2 := by simp
example : (3 : Fin 5) / 0 = 0 := by simp
example : (3 : Fin 5) % 0 = 3 := by simp
example : (3 : Fin 7) ^ 4 = 4 := by simp
example : (6 : Fin 7) &&& 3 = 2 := by simp
example : (6 : Fin 8) <<< 1 = 4 := by simp
example : (2 : Fin 5) < 3 := by simp
example : Fin.succ (2 : Fin 3) = 3 := by simp
example : Fin.rev (1 : Fin 4) = 2 := by simp
example : Fin.last 4 = 4 := by simp
example : (7 : Fin 5) = 2 := by simp
example : (⟨7, by decide⟩ : Fin 9) = 7 := by simp
example : Fin.ofNat 4 9 = 1 := by simp
example : Fin.castSucc (2 : Fin 3) = 2 := by simp
example : Fin.addNat (2 : Fin 3) 4 = 6 := by simp
example : Fin.natAdd 4 (2 : Fin 3) = 6 := by simp
example : Fin.castLT (2 : Fin 5) (by decide : 2 < 3) = 2 := by simp
example : Fin.pred (2 : Fin 5) (by decide) = 1 := by simp

example (x : Nat) : (x + 3 = 5) = (x = 2) := by simp
example (x : Nat) : (x + 7 = 5) = False := by simp
example (x y : Nat) : (x + 2 = y + 5) = (x = y + 3) := by simp
example (x : Nat) : (x + 2 ≤ 5) = (x ≤ 3) := by simp
example (x : Nat) : (3 ≤ x + 5) = True := by simp
example (x : Nat) : x + 5 - 2 = x + 3 := by simp
example (x : Nat) : ((x + 3) == 5) = (x == 2) := by simp
example (x : Nat) : ((x + 7) != 5) = true := by simp
example : (12 : Nat) &&& 10 = 8 := by simp
example : (12 : Nat) ||| 3 = 15 := by simp
example : (12 : Nat) ^^^ 10 = 6 := by simp
example : (1 : Nat) <<< 70 = 1180591620717411303424 := by simp
example : (1180591620717411303424 : Nat) >>> 69 = 2 := by simp
example : (0xFFFFFFFFFFFFFFFFFF : Nat) &&& 0xF0F0F0F0F0F0F0F0F0 = 0xF0F0F0F0F0F0F0F0F0 := by simp
example : Nat.log2 1000 = 9 := by simp
example : Nat.powMod 3 200 7 = 2 := by simp
example : (3 : Nat) ∣ 12 := by simp
example : ¬ ((5 : Int) ∣ 12) := by simp

example : (5#8) + 255#8 = 4#8 := by simp
example : (5#8) - 7#8 = 254#8 := by simp
example : -(1#4) = 15#4 := by simp
example : ~~~(0#4) = 15#4 := by simp
example : (13#8) * 20#8 = 4#8 := by simp
example : (13#8) / 0#8 = 0#8 := by simp
example : (13#8) % 0#8 = 13#8 := by simp
example : BitVec.sdiv (250#8) (3#8) = 254#8 := by simp
example : BitVec.smod (250#8) (3#8) = 0#8 := by simp
example : BitVec.smod (251#8) (3#8) = 1#8 := by simp
example : BitVec.srem (250#8) (3#8) = 0#8 := by simp
example : BitVec.srem (251#8) (3#8) = 254#8 := by simp
example : (12#8) &&& 10#8 = 8#8 := by simp
example : (1#8) <<< 3 = 8#8 := by simp
example : (128#8) >>> 7 = 1#8 := by simp
example : BitVec.sshiftRight (128#8) 7 = 255#8 := by simp
example : BitVec.rotateLeft (129#8) 1 = 3#8 := by simp
example : (3#4) ++ (1#4) = 49#8 := by simp
example : (200#8).toNat = 200 := by simp
example : (200#8).toInt = -56 := by simp
example : BitVec.ofInt 8 (-1) = 255#8 := by simp
example : BitVec.ofNat 4 20 = 4#4 := by simp
example : (5#8) < 7#8 := by simp
example : BitVec.slt (200#8) (5#8) = true := by simp
example : (5#8).getLsbD 0 = true := by simp
example : (5#8).getMsbD 0 = false := by simp
example : BitVec.extractLsb' 2 3 (0b11100#5) = 7#3 := by simp
example : BitVec.signExtend 8 (8#4) = 248#8 := by simp
example : BitVec.zeroExtend 8 (8#4) = 8#8 := by simp
example : BitVec.allOnes 3 = 7#3 := by simp
example : BitVec.replicate 2 (2#2) = 10#4 := by simp
example : BitVec.clz (1#8) = 7#8 := by simp
example (x : BitVec 8) : x <<< 2 <<< 3 = x <<< 5 := by simp
