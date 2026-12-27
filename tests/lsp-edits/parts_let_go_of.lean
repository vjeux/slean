import Lean
-- spec 043 FR20, FR23, FR30: programs that let go of what a value held, one part after the other, and write the next one into its place. Each value has the
-- shape of a structure whose reads are told, since they say where something stands in the file: nobody may look into it then, for a part that was let go
-- of is no memory of the process's any more. (Longer arrays than the C library keeps for later.)
theorem edited (n : Nat) : n + 0 = n := by simp
/-- Longer than 32 MB: what it had is no memory of the process's any more once it's gone. -/
@[noinline] def long (n : Nat) : Array Nat := Array.replicate (5000000 + n) 0

-- a text and an array (`FileMap`)
inductive Two where
  | mk (a : String) (b : Array Nat)
  | none
@[noinline] def Two.next : Two → Nat → Two
  | .mk _ _, n => .mk (toString n) #[n]
  | .none, n => .mk "" #[n]
def Two.a : Two → String | .mk a _ => a | .none => "none"
def twos : Nat → Two → Two
  | 0, t => t
  | n + 1, _ => twos n (.next (.mk "a text" (long n)) n)
#eval (twos 5 .none).a

-- three values, an array among them (`Substring.Raw`, `TokenCacheEntry`)
inductive Three where
  | mk (a b : Nat) (c : Array Nat)
  | none
@[noinline] def Three.next : Three → Nat → Three
  | .mk _ _ _, n => .mk (n + 1) n #[n]
  | .none, n => .mk n n #[n]
def Three.a : Three → Nat | .mk a _ _ => a | .none => 0
def threes : Nat → Three → Three
  | 0, t => t
  | n + 1, _ => threes n (.next (.mk 1 2 (long n)) n)
#eval (threes 5 .none).a

-- two texts, an array and a number (`InputContext`)
inductive Four where
  | mk (a b : String) (c : Array Nat) (d : Nat)
  | none
@[noinline] def Four.next : Four → Nat → Four
  | .mk _ b _ _, n => .mk (toString n) b #[n] n
  | .none, n => .mk "" "" #[n] n
def Four.a : Four → String | .mk a _ _ _ => a | .none => "none"
def fours : Nat → Four → Four
  | 0, t => t
  | n + 1, _ => fours n (.next (.mk "a text" "its name" (long n) 7) n)
#eval (fours 5 .none).a

-- a pair, a number, an array and a number (`DeclarationRange`)
inductive Range4 where
  | mk (a : Nat × Nat) (b : Nat) (c : Array Nat) (d : Nat)
  | none
@[noinline] def Range4.next : Range4 → Nat → Range4
  | .mk _ b _ _, n => .mk (n, n) b #[n] n
  | .none, n => .mk (n, n) n #[n] n
def Range4.a : Range4 → Nat | .mk a _ _ _ => a.1 | .none => 0
def ranges : Nat → Range4 → Range4
  | 0, t => t
  | n + 1, _ => ranges n (.next (.mk (n, n) 3 (long n) 7) n)
#eval (ranges 5 .none).a

-- a list, two numbers and an array (`ParserCacheEntry`)
inductive Answer4 where
  | mk (a : List Nat) (b c : Nat) (d : Array Nat)
  | none
@[noinline] def Answer4.next : Answer4 → Nat → Answer4
  | .mk a _ _ _, n => .mk a n n #[n]
  | .none, n => .mk [] n n #[n]
def Answer4.a : Answer4 → Nat | .mk _ b _ _ => b | .none => 0
def answers : Nat → Answer4 → Answer4
  | 0, t => t
  | n + 1, _ => answers n (.next (.mk [] 3 4 (long n)) n)
#eval (answers 5 .none).a

-- a number, an option, a number and an array (`SnapshotTask`)
inductive Task4 where
  | mk (a : Nat) (b : Option Nat) (c : Nat) (d : Array Nat)
  | none
@[noinline] def Task4.next : Task4 → Nat → Task4
  | .mk a _ _ _, n => .mk a (some n) n #[n]
  | .none, n => .mk n (some n) n #[n]
def Task4.a : Task4 → Nat | .mk _ _ c _ => c | .none => 0
def tasks : Nat → Task4 → Task4
  | 0, t => t
  | n + 1, _ => tasks n (.next (.mk 1 (some n) 4 (long n)) n)
#eval (tasks 5 .none).a

-- a text, a pair, an option, an array, a value and three bits (`BaseMessage`)
inductive Message5 where
  | mk (a : String) (b : Nat × Nat) (c : Option Nat) (d : Array Nat) (e : Nat) (f g h : Bool)
  | none
@[noinline] def Message5.next : Message5 → Nat → Message5
  | .mk a _ _ _ _ f g h, n => .mk a (n, n) (some n) #[n] n f g h
  | .none, n => .mk "" (n, n) (some n) #[n] n true true true
def Message5.e : Message5 → Nat | .mk _ _ _ _ e _ _ _ => e | .none => 0
def messages : Nat → Message5 → Message5
  | 0, t => t
  | n + 1, _ => messages n (.next (.mk "a file" (n, n) (some n) (long n) 4 true false true) n)
#eval (messages 5 .none).e

-- a pair, four numbers and an array (`ParserState`)
inductive State6 where
  | mk (a : Array Nat × Nat) (b c d e : Nat) (f : Array Nat)
  | none
@[noinline] def State6.next : State6 → Nat → State6
  | .mk a b _ d e _, n => .mk a b n d e #[n]
  | .none, n => .mk (#[], n) n n n n #[n]
def State6.c : State6 → Nat | .mk _ _ c _ _ _ => c | .none => 0
def states : Nat → State6 → State6
  | 0, t => t
  | n + 1, _ => states n (.next (.mk (#[], 1) n 2 3 4 (long n)) n)
#eval (states 5 .none).c

-- an option, an array and a word (`WidgetInstance`)
inductive Widget2 where
  | mk (a : Option Nat) (b : Array Nat) (c : UInt64)
  | none
@[noinline] def Widget2.next : Widget2 → Nat → Widget2
  | .mk _ _ c, n => .mk (some n) #[n] c
  | .none, n => .mk (some n) #[n] 3
def Widget2.b : Widget2 → Nat | .mk _ b _ => b.size | .none => 0
def widgets : Nat → Widget2 → Widget2
  | 0, t => t
  | n + 1, _ => widgets n (.next (.mk (some n) (long n) 5) n)
#eval (widgets 5 .none).b

-- an array, two numbers and a bit (`AsyncConst`)
inductive Async3 where
  | mk (a : Array Nat) (b c : Nat) (d : Bool)
  | none
@[noinline] def Async3.next : Async3 → Nat → Async3
  | .mk _ _ _ d, n => .mk #[n] n n d
  | .none, n => .mk #[n] n n true
def Async3.b : Async3 → Nat | .mk _ b _ _ => b | .none => 0
def asyncs : Nat → Async3 → Async3
  | 0, t => t
  | n + 1, _ => asyncs n (.next (.mk (long n) 3 4 true) n)
#eval (asyncs 5 .none).b

#eval "the last command"
-- lsp-edits: next version
import Lean
-- spec 043 FR20, FR23, FR30: programs that let go of what a value held, one part after the other, and write the next one into its place. Each value has the
-- shape of a structure whose reads are told, since they say where something stands in the file: nobody may look into it then, for a part that was let go
-- of is no memory of the process's any more. (Longer arrays than the C library keeps for later.)
theorem edited (n : Nat) : n + 0 = n := by simp only [Nat.add_zero]
/-- Longer than 32 MB: what it had is no memory of the process's any more once it's gone. -/
@[noinline] def long (n : Nat) : Array Nat := Array.replicate (5000000 + n) 0

-- a text and an array (`FileMap`)
inductive Two where
  | mk (a : String) (b : Array Nat)
  | none
@[noinline] def Two.next : Two → Nat → Two
  | .mk _ _, n => .mk (toString n) #[n]
  | .none, n => .mk "" #[n]
def Two.a : Two → String | .mk a _ => a | .none => "none"
def twos : Nat → Two → Two
  | 0, t => t
  | n + 1, _ => twos n (.next (.mk "a text" (long n)) n)
#eval (twos 5 .none).a

-- three values, an array among them (`Substring.Raw`, `TokenCacheEntry`)
inductive Three where
  | mk (a b : Nat) (c : Array Nat)
  | none
@[noinline] def Three.next : Three → Nat → Three
  | .mk _ _ _, n => .mk (n + 1) n #[n]
  | .none, n => .mk n n #[n]
def Three.a : Three → Nat | .mk a _ _ => a | .none => 0
def threes : Nat → Three → Three
  | 0, t => t
  | n + 1, _ => threes n (.next (.mk 1 2 (long n)) n)
#eval (threes 5 .none).a

-- two texts, an array and a number (`InputContext`)
inductive Four where
  | mk (a b : String) (c : Array Nat) (d : Nat)
  | none
@[noinline] def Four.next : Four → Nat → Four
  | .mk _ b _ _, n => .mk (toString n) b #[n] n
  | .none, n => .mk "" "" #[n] n
def Four.a : Four → String | .mk a _ _ _ => a | .none => "none"
def fours : Nat → Four → Four
  | 0, t => t
  | n + 1, _ => fours n (.next (.mk "a text" "its name" (long n) 7) n)
#eval (fours 5 .none).a

-- a pair, a number, an array and a number (`DeclarationRange`)
inductive Range4 where
  | mk (a : Nat × Nat) (b : Nat) (c : Array Nat) (d : Nat)
  | none
@[noinline] def Range4.next : Range4 → Nat → Range4
  | .mk _ b _ _, n => .mk (n, n) b #[n] n
  | .none, n => .mk (n, n) n #[n] n
def Range4.a : Range4 → Nat | .mk a _ _ _ => a.1 | .none => 0
def ranges : Nat → Range4 → Range4
  | 0, t => t
  | n + 1, _ => ranges n (.next (.mk (n, n) 3 (long n) 7) n)
#eval (ranges 5 .none).a

-- a list, two numbers and an array (`ParserCacheEntry`)
inductive Answer4 where
  | mk (a : List Nat) (b c : Nat) (d : Array Nat)
  | none
@[noinline] def Answer4.next : Answer4 → Nat → Answer4
  | .mk a _ _ _, n => .mk a n n #[n]
  | .none, n => .mk [] n n #[n]
def Answer4.a : Answer4 → Nat | .mk _ b _ _ => b | .none => 0
def answers : Nat → Answer4 → Answer4
  | 0, t => t
  | n + 1, _ => answers n (.next (.mk [] 3 4 (long n)) n)
#eval (answers 5 .none).a

-- a number, an option, a number and an array (`SnapshotTask`)
inductive Task4 where
  | mk (a : Nat) (b : Option Nat) (c : Nat) (d : Array Nat)
  | none
@[noinline] def Task4.next : Task4 → Nat → Task4
  | .mk a _ _ _, n => .mk a (some n) n #[n]
  | .none, n => .mk n (some n) n #[n]
def Task4.a : Task4 → Nat | .mk _ _ c _ => c | .none => 0
def tasks : Nat → Task4 → Task4
  | 0, t => t
  | n + 1, _ => tasks n (.next (.mk 1 (some n) 4 (long n)) n)
#eval (tasks 5 .none).a

-- a text, a pair, an option, an array, a value and three bits (`BaseMessage`)
inductive Message5 where
  | mk (a : String) (b : Nat × Nat) (c : Option Nat) (d : Array Nat) (e : Nat) (f g h : Bool)
  | none
@[noinline] def Message5.next : Message5 → Nat → Message5
  | .mk a _ _ _ _ f g h, n => .mk a (n, n) (some n) #[n] n f g h
  | .none, n => .mk "" (n, n) (some n) #[n] n true true true
def Message5.e : Message5 → Nat | .mk _ _ _ _ e _ _ _ => e | .none => 0
def messages : Nat → Message5 → Message5
  | 0, t => t
  | n + 1, _ => messages n (.next (.mk "a file" (n, n) (some n) (long n) 4 true false true) n)
#eval (messages 5 .none).e

-- a pair, four numbers and an array (`ParserState`)
inductive State6 where
  | mk (a : Array Nat × Nat) (b c d e : Nat) (f : Array Nat)
  | none
@[noinline] def State6.next : State6 → Nat → State6
  | .mk a b _ d e _, n => .mk a b n d e #[n]
  | .none, n => .mk (#[], n) n n n n #[n]
def State6.c : State6 → Nat | .mk _ _ c _ _ _ => c | .none => 0
def states : Nat → State6 → State6
  | 0, t => t
  | n + 1, _ => states n (.next (.mk (#[], 1) n 2 3 4 (long n)) n)
#eval (states 5 .none).c

-- an option, an array and a word (`WidgetInstance`)
inductive Widget2 where
  | mk (a : Option Nat) (b : Array Nat) (c : UInt64)
  | none
@[noinline] def Widget2.next : Widget2 → Nat → Widget2
  | .mk _ _ c, n => .mk (some n) #[n] c
  | .none, n => .mk (some n) #[n] 3
def Widget2.b : Widget2 → Nat | .mk _ b _ => b.size | .none => 0
def widgets : Nat → Widget2 → Widget2
  | 0, t => t
  | n + 1, _ => widgets n (.next (.mk (some n) (long n) 5) n)
#eval (widgets 5 .none).b

-- an array, two numbers and a bit (`AsyncConst`)
inductive Async3 where
  | mk (a : Array Nat) (b c : Nat) (d : Bool)
  | none
@[noinline] def Async3.next : Async3 → Nat → Async3
  | .mk _ _ _ d, n => .mk #[n] n n d
  | .none, n => .mk #[n] n n true
def Async3.b : Async3 → Nat | .mk _ b _ _ => b | .none => 0
def asyncs : Nat → Async3 → Async3
  | 0, t => t
  | n + 1, _ => asyncs n (.next (.mk (long n) 3 4 true) n)
#eval (asyncs 5 .none).b

#eval "the last command"
-- lsp-edits: next version
import Lean
-- spec 043 FR20, FR23, FR30: programs that let go of what a value held, one part after the other, and write the next one into its place. Each value has the
-- shape of a structure whose reads are told, since they say where something stands in the file: nobody may look into it then, for a part that was let go
-- of is no memory of the process's any more. (Longer arrays than the C library keeps for later.)
theorem edited (n : Nat) : n + 0 = n := by simp

-- a line that wasn't there
/-- Longer than 32 MB: what it had is no memory of the process's any more once it's gone. -/
@[noinline] def long (n : Nat) : Array Nat := Array.replicate (5000000 + n) 0

-- a text and an array (`FileMap`)
inductive Two where
  | mk (a : String) (b : Array Nat)
  | none
@[noinline] def Two.next : Two → Nat → Two
  | .mk _ _, n => .mk (toString n) #[n]
  | .none, n => .mk "" #[n]
def Two.a : Two → String | .mk a _ => a | .none => "none"
def twos : Nat → Two → Two
  | 0, t => t
  | n + 1, _ => twos n (.next (.mk "a text" (long n)) n)
#eval (twos 5 .none).a

-- three values, an array among them (`Substring.Raw`, `TokenCacheEntry`)
inductive Three where
  | mk (a b : Nat) (c : Array Nat)
  | none
@[noinline] def Three.next : Three → Nat → Three
  | .mk _ _ _, n => .mk (n + 1) n #[n]
  | .none, n => .mk n n #[n]
def Three.a : Three → Nat | .mk a _ _ => a | .none => 0
def threes : Nat → Three → Three
  | 0, t => t
  | n + 1, _ => threes n (.next (.mk 1 2 (long n)) n)
#eval (threes 5 .none).a

-- two texts, an array and a number (`InputContext`)
inductive Four where
  | mk (a b : String) (c : Array Nat) (d : Nat)
  | none
@[noinline] def Four.next : Four → Nat → Four
  | .mk _ b _ _, n => .mk (toString n) b #[n] n
  | .none, n => .mk "" "" #[n] n
def Four.a : Four → String | .mk a _ _ _ => a | .none => "none"
def fours : Nat → Four → Four
  | 0, t => t
  | n + 1, _ => fours n (.next (.mk "a text" "its name" (long n) 7) n)
#eval (fours 5 .none).a

-- a pair, a number, an array and a number (`DeclarationRange`)
inductive Range4 where
  | mk (a : Nat × Nat) (b : Nat) (c : Array Nat) (d : Nat)
  | none
@[noinline] def Range4.next : Range4 → Nat → Range4
  | .mk _ b _ _, n => .mk (n, n) b #[n] n
  | .none, n => .mk (n, n) n #[n] n
def Range4.a : Range4 → Nat | .mk a _ _ _ => a.1 | .none => 0
def ranges : Nat → Range4 → Range4
  | 0, t => t
  | n + 1, _ => ranges n (.next (.mk (n, n) 3 (long n) 7) n)
#eval (ranges 5 .none).a

-- a list, two numbers and an array (`ParserCacheEntry`)
inductive Answer4 where
  | mk (a : List Nat) (b c : Nat) (d : Array Nat)
  | none
@[noinline] def Answer4.next : Answer4 → Nat → Answer4
  | .mk a _ _ _, n => .mk a n n #[n]
  | .none, n => .mk [] n n #[n]
def Answer4.a : Answer4 → Nat | .mk _ b _ _ => b | .none => 0
def answers : Nat → Answer4 → Answer4
  | 0, t => t
  | n + 1, _ => answers n (.next (.mk [] 3 4 (long n)) n)
#eval (answers 5 .none).a

-- a number, an option, a number and an array (`SnapshotTask`)
inductive Task4 where
  | mk (a : Nat) (b : Option Nat) (c : Nat) (d : Array Nat)
  | none
@[noinline] def Task4.next : Task4 → Nat → Task4
  | .mk a _ _ _, n => .mk a (some n) n #[n]
  | .none, n => .mk n (some n) n #[n]
def Task4.a : Task4 → Nat | .mk _ _ c _ => c | .none => 0
def tasks : Nat → Task4 → Task4
  | 0, t => t
  | n + 1, _ => tasks n (.next (.mk 1 (some n) 4 (long n)) n)
#eval (tasks 5 .none).a

-- a text, a pair, an option, an array, a value and three bits (`BaseMessage`)
inductive Message5 where
  | mk (a : String) (b : Nat × Nat) (c : Option Nat) (d : Array Nat) (e : Nat) (f g h : Bool)
  | none
@[noinline] def Message5.next : Message5 → Nat → Message5
  | .mk a _ _ _ _ f g h, n => .mk a (n, n) (some n) #[n] n f g h
  | .none, n => .mk "" (n, n) (some n) #[n] n true true true
def Message5.e : Message5 → Nat | .mk _ _ _ _ e _ _ _ => e | .none => 0
def messages : Nat → Message5 → Message5
  | 0, t => t
  | n + 1, _ => messages n (.next (.mk "a file" (n, n) (some n) (long n) 4 true false true) n)
#eval (messages 5 .none).e

-- a pair, four numbers and an array (`ParserState`)
inductive State6 where
  | mk (a : Array Nat × Nat) (b c d e : Nat) (f : Array Nat)
  | none
@[noinline] def State6.next : State6 → Nat → State6
  | .mk a b _ d e _, n => .mk a b n d e #[n]
  | .none, n => .mk (#[], n) n n n n #[n]
def State6.c : State6 → Nat | .mk _ _ c _ _ _ => c | .none => 0
def states : Nat → State6 → State6
  | 0, t => t
  | n + 1, _ => states n (.next (.mk (#[], 1) n 2 3 4 (long n)) n)
#eval (states 5 .none).c

-- an option, an array and a word (`WidgetInstance`)
inductive Widget2 where
  | mk (a : Option Nat) (b : Array Nat) (c : UInt64)
  | none
@[noinline] def Widget2.next : Widget2 → Nat → Widget2
  | .mk _ _ c, n => .mk (some n) #[n] c
  | .none, n => .mk (some n) #[n] 3
def Widget2.b : Widget2 → Nat | .mk _ b _ => b.size | .none => 0
def widgets : Nat → Widget2 → Widget2
  | 0, t => t
  | n + 1, _ => widgets n (.next (.mk (some n) (long n) 5) n)
#eval (widgets 5 .none).b

-- an array, two numbers and a bit (`AsyncConst`)
inductive Async3 where
  | mk (a : Array Nat) (b c : Nat) (d : Bool)
  | none
@[noinline] def Async3.next : Async3 → Nat → Async3
  | .mk _ _ _ d, n => .mk #[n] n n d
  | .none, n => .mk #[n] n n true
def Async3.b : Async3 → Nat | .mk _ b _ _ => b | .none => 0
def asyncs : Nat → Async3 → Async3
  | 0, t => t
  | n + 1, _ => asyncs n (.next (.mk (long n) 3 4 true) n)
#eval (asyncs 5 .none).b

#eval "the last command"
