-- spec 046 FR17, spec 010 FR60: functions of 15, 16, 17 and 33 parameters, of objects alone and of every kind, called
-- directly and through closures that hold some of the arguments: 16 is the most that a closure's code takes one by one,
-- more come as one array. Each answer has every argument at its place, so that two that change places show.

@[noinline] def objects15 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Nat) : List Nat :=
  [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15]

@[noinline] def mixed15
    (x1 : Nat) (x2 : UInt8) (x3 : String) (x4 : Float) (x5 : Bool) (x6 : UInt64) (x7 : Nat) (x8 : Char)
    (x9 : Nat) (x10 : UInt8) (x11 : String) (x12 : Float) (x13 : Bool) (x14 : UInt64) (x15 : Nat)
    : List Nat :=
  [x1, x2.toNat, x3.length, x4.toUInt64.toNat, x5.toNat, x6.toNat, x7, x8.toNat, x9, x10.toNat, x11.length,
  x12.toUInt64.toNat, x13.toNat, x14.toNat, x15]

@[noinline] def objects16 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : Nat) : List Nat :=
  [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16]

@[noinline] def mixed16
    (x1 : Nat) (x2 : UInt8) (x3 : String) (x4 : Float) (x5 : Bool) (x6 : UInt64) (x7 : Nat) (x8 : Char)
    (x9 : Nat) (x10 : UInt8) (x11 : String) (x12 : Float) (x13 : Bool) (x14 : UInt64) (x15 : Nat)
    (x16 : Char) : List Nat :=
  [x1, x2.toNat, x3.length, x4.toUInt64.toNat, x5.toNat, x6.toNat, x7, x8.toNat, x9, x10.toNat, x11.length,
  x12.toUInt64.toNat, x13.toNat, x14.toNat, x15, x16.toNat]

@[noinline] def objects17 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : Nat) : List Nat :=
  [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]

@[noinline] def mixed17
    (x1 : Nat) (x2 : UInt8) (x3 : String) (x4 : Float) (x5 : Bool) (x6 : UInt64) (x7 : Nat) (x8 : Char)
    (x9 : Nat) (x10 : UInt8) (x11 : String) (x12 : Float) (x13 : Bool) (x14 : UInt64) (x15 : Nat)
    (x16 : Char) (x17 : Nat) : List Nat :=
  [x1, x2.toNat, x3.length, x4.toUInt64.toNat, x5.toNat, x6.toNat, x7, x8.toNat, x9, x10.toNat, x11.length,
  x12.toUInt64.toNat, x13.toNat, x14.toNat, x15, x16.toNat, x17]

@[noinline] def objects33 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
    x26 x27 x28 x29 x30 x31 x32 x33 : Nat) : List Nat :=
  [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23,
  x24, x25, x26, x27, x28, x29, x30, x31, x32, x33]

@[noinline] def mixed33
    (x1 : Nat) (x2 : UInt8) (x3 : String) (x4 : Float) (x5 : Bool) (x6 : UInt64) (x7 : Nat) (x8 : Char)
    (x9 : Nat) (x10 : UInt8) (x11 : String) (x12 : Float) (x13 : Bool) (x14 : UInt64) (x15 : Nat)
    (x16 : Char) (x17 : Nat) (x18 : UInt8) (x19 : String) (x20 : Float) (x21 : Bool) (x22 : UInt64)
    (x23 : Nat) (x24 : Char) (x25 : Nat) (x26 : UInt8) (x27 : String) (x28 : Float) (x29 : Bool)
    (x30 : UInt64) (x31 : Nat) (x32 : Char) (x33 : Nat) : List Nat :=
  [x1, x2.toNat, x3.length, x4.toUInt64.toNat, x5.toNat, x6.toNat, x7, x8.toNat, x9, x10.toNat, x11.length,
  x12.toUInt64.toNat, x13.toNat, x14.toNat, x15, x16.toNat, x17, x18.toNat, x19.length, x20.toUInt64.toNat,
  x21.toNat, x22.toNat, x23, x24.toNat, x25, x26.toNat, x27.length, x28.toUInt64.toNat, x29.toNat,
  x30.toNat, x31, x32.toNat, x33]

-- A closure applied as the last thing that a function does: its code is jumped to.
@[noinline] def last2 (f : Nat → Nat → List Nat) (a b : Nat) : List Nat := f b (a + b)

@[noinline] def last3 (f : Nat → Nat → Nat → List Nat) (a b c : Nat) : List Nat := f c (a + b) b

@[noinline] def last5 (f : Nat → Nat → Nat → Nat → Nat → List Nat) (a b c d e : Nat) : List Nat :=
  f e (a + d) c b a

-- And one whose answer is looked at.
@[noinline] def first3 (f : Nat → Nat → Nat → List Nat) (a b c : Nat) : List Nat := 0 :: f a c b

@[noinline] def objects15After1
    (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat) : List Nat :=
  f 2 3 4 5 6 7 8 9 10 11 12 13 14 15

@[noinline] def mixed15After1
    (f : UInt8 → String → Float → Bool → UInt64 → Nat → Char → Nat → UInt8 → String → Float → Bool → UInt64 → Nat → List Nat) : List Nat :=
  f 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014 45

@[noinline] def objects15After7 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat) : List Nat :=
  f 8 9 10 11 12 13 14 15

@[noinline] def mixed15After7
    (f : Char → Nat → UInt8 → String → Float → Bool → UInt64 → Nat → List Nat) : List Nat :=
  f 'i' 27 10 "sssss" 12.5 true 1000000000014 45

@[noinline] def objects15After14 (f : Nat → List Nat) : List Nat :=
  f 15

@[noinline] def mixed15After14 (f : Nat → List Nat) : List Nat :=
  f 45

@[noinline] def objects16After1
    (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat) : List Nat :=
  f 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16

@[noinline] def mixed16After1
    (f : UInt8 → String → Float → Bool → UInt64 → Nat → Char → Nat → UInt8 → String → Float → Bool → UInt64 → Nat → Char → List Nat) : List Nat :=
  f 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014 45 'q'

@[noinline] def objects16After8 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat) : List Nat :=
  f 9 10 11 12 13 14 15 16

@[noinline] def mixed16After8
    (f : Nat → UInt8 → String → Float → Bool → UInt64 → Nat → Char → List Nat) : List Nat :=
  f 27 10 "sssss" 12.5 true 1000000000014 45 'q'

@[noinline] def objects16After15 (f : Nat → List Nat) : List Nat :=
  f 16

@[noinline] def mixed16After15 (f : Char → List Nat) : List Nat :=
  f 'q'

@[noinline] def objects17After1
    (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat) : List Nat :=
  f 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17

@[noinline] def mixed17After1
    (f : UInt8 → String → Float → Bool → UInt64 → Nat → Char → Nat → UInt8 → String → Float → Bool → UInt64 → Nat → Char → Nat → List Nat) : List Nat :=
  f 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014 45 'q' 51

@[noinline] def objects17After8
    (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat) : List Nat :=
  f 9 10 11 12 13 14 15 16 17

@[noinline] def mixed17After8
    (f : Nat → UInt8 → String → Float → Bool → UInt64 → Nat → Char → Nat → List Nat) : List Nat :=
  f 27 10 "sssss" 12.5 true 1000000000014 45 'q' 51

@[noinline] def objects17After16 (f : Nat → List Nat) : List Nat :=
  f 17

@[noinline] def mixed17After16 (f : Nat → List Nat) : List Nat :=
  f 51

@[noinline] def objects33After1
    (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat) : List Nat :=
  f 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33

@[noinline] def mixed33After1
    (f : UInt8 → String → Float → Bool → UInt64 → Nat → Char → Nat → UInt8 → String → Float → Bool → UInt64 → Nat → Char → Nat → UInt8 → String → Float → Bool → UInt64 → Nat → Char → Nat → UInt8 → String → Float → Bool → UInt64 → Nat → Char → Nat → List Nat) : List Nat :=
  f 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014 45 'q' 51 18 "ssssss" 20.5
  true 1000000000022 69 'y' 75 26 "sssssss" 28.5 true 1000000000030 93 'g' 99

@[noinline] def objects33After16
    (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat) : List Nat :=
  f 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33

@[noinline] def mixed33After16
    (f : Nat → UInt8 → String → Float → Bool → UInt64 → Nat → Char → Nat → UInt8 → String → Float → Bool → UInt64 → Nat → Char → Nat → List Nat) : List Nat :=
  f 51 18 "ssssss" 20.5 true 1000000000022 69 'y' 75 26 "sssssss" 28.5 true 1000000000030 93 'g' 99

@[noinline] def objects33After32 (f : Nat → List Nat) : List Nat :=
  f 33

@[noinline] def mixed33After32 (f : Nat → List Nat) : List Nat :=
  f 99

def say (what : String) (answer : List Nat) : IO Unit :=
  IO.println s!"{what}: {answer}"

def main : IO Unit := do
  say "objects15" <|
    objects15 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15
  say "mixed15" <|
    mixed15 3 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014 45
  say "objects16" <|
    objects16 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16
  say "mixed16" <|
    mixed16 3 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014 45 'q'
  say "objects17" <|
    objects17 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17
  say "mixed17" <|
    mixed17 3 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014 45 'q' 51
  say "objects33" <|
    objects33 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33
  say "mixed33" <|
    mixed33 3 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014 45 'q' 51 18
    "ssssss" 20.5 true 1000000000022 69 'y' 75 26 "sssssss" 28.5 true 1000000000030 93 'g' 99
  say "objects15After1" <|
    objects15After1 <| objects15 1
  say "mixed15After1" <|
    mixed15After1 <| mixed15 3
  say "objects15After7" <|
    objects15After7 <| objects15 1 2 3 4 5 6 7
  say "mixed15After7" <|
    mixed15After7 <| mixed15 3 2 "ssss" 4.5 true 1000000000006 21
  say "objects15After14" <|
    objects15After14 <| objects15 1 2 3 4 5 6 7 8 9 10 11 12 13 14
  say "mixed15After14" <|
    mixed15After14 <| mixed15 3 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014
  say "objects16After1" <|
    objects16After1 <| objects16 1
  say "mixed16After1" <|
    mixed16After1 <| mixed16 3
  say "objects16After8" <|
    objects16After8 <| objects16 1 2 3 4 5 6 7 8
  say "mixed16After8" <|
    mixed16After8 <| mixed16 3 2 "ssss" 4.5 true 1000000000006 21 'i'
  say "objects16After15" <|
    objects16After15 <| objects16 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15
  say "mixed16After15" <|
    mixed16After15 <| mixed16 3 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014
    45
  say "objects17After1" <|
    objects17After1 <| objects17 1
  say "mixed17After1" <|
    mixed17After1 <| mixed17 3
  say "objects17After8" <|
    objects17After8 <| objects17 1 2 3 4 5 6 7 8
  say "mixed17After8" <|
    mixed17After8 <| mixed17 3 2 "ssss" 4.5 true 1000000000006 21 'i'
  say "objects17After16" <|
    objects17After16 <| objects17 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16
  say "mixed17After16" <|
    mixed17After16 <| mixed17 3 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014
    45 'q'
  say "objects33After1" <|
    objects33After1 <| objects33 1
  say "mixed33After1" <|
    mixed33After1 <| mixed33 3
  say "objects33After16" <|
    objects33After16 <| objects33 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16
  say "mixed33After16" <|
    mixed33After16 <| mixed33 3 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014
    45 'q'
  say "objects33After32" <|
    objects33After32 <| objects33 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28
    29 30 31 32
  say "mixed33After32" <|
    mixed33After32 <| mixed33 3 2 "ssss" 4.5 true 1000000000006 21 'i' 27 10 "sssss" 12.5 true 1000000000014
    45 'q' 51 18 "ssssss" 20.5 true 1000000000022 69 'y' 75 26 "sssssss" 28.5 true 1000000000030 93 'g'
  say "last2 of 15" <|
    last2 (objects15 1 2 3 4 5 6 7 8 9 10 11 12 13) 14 15
  say "last2 of 17" <|
    last2 (objects17 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15) 16 17
  say "last3 of 16" <|
    last3 (objects16 1 2 3 4 5 6 7 8 9 10 11 12 13) 14 15 16
  say "last5 of 5" <|
    last5 (fun a b c d e => [a, b, c, d, e]) 1 2 3 4 5
  say "last5 of 17" <|
    last5 (objects17 1 2 3 4 5 6 7 8 9 10 11 12) 13 14 15 16 17
  say "first3 of 7" <|
    first3 ((fun a b c d e f g => [a, b, c, d, e, f, g]) 1 2 3 4) 5 6 7

#eval main
