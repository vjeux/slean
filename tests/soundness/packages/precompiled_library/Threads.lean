/-- A module that defines `main`, in a library: `lean`, which loads it, calls the rest. `par` still
uses a list after another thread has read it, so that the list is counted as one threads share. -/
@[noinline] def threadsMk (d n : Nat) : List Nat := match d with
  | 0 => [n, n + 1, n + 2]
  | d + 1 => threadsMk d n
@[noinline] def threadsBump (d : Nat) (xs : List Nat) (k : Nat) : List Nat := match d with
  | 0 => match xs with
    | [] => []
    | x :: r => (x + k) :: r
  | d + 1 => threadsBump d xs k
@[noinline] def threadsSum (d : Nat) (xs : List Nat) : Nat := match d with
  | 0 => xs.foldl (· + ·) 0
  | d + 1 => threadsSum d xs
@[noinline] def par (n : Nat) : Nat × Nat × Nat :=
  let xs := threadsMk 1 n
  let t := Task.spawn fun _ => threadsSum 1 xs
  let a := t.get
  let k := threadsSum 1 (threadsBump 1 xs a)
  let ws := threadsMk 2 (k + 50)
  (a, threadsSum k xs, threadsSum 0 ws)
@[noinline] def chkThreads (n : Nat) : Bool := let (a, b, _) := par n; a == b
def main : IO Unit := IO.println "hello"
