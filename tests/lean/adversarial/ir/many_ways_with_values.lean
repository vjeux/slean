/-!
Adversarial IR test (spec 006 FR16, spec 015 FR125): functions with many ways through them, each of which keeps values of its own across calls and
then goes on where others do, too. Compiled code has what is kept in its stack frame, and one place there for values that are never needed at the
same time. So a value that is written where another one is still needed would show in the results, which depend on every value. And a recursion takes
no more of the stack for each way that it doesn't go: as deep as stock Lean's goes in a thread's stack, this has to go, too. That's also so for the
first code that slean makes of a function while it runs, by the quick register allocator, which gives each variable a place of its own.
-/

@[noinline] def id' (x : α) : α := x

inductive V where
  | num (n : Nat)
  | str (s : String)
  | arr (l : List V)
  | neg (v : V)
  | add (a b : V)
  | cat (a b : V)
  | cond (c a b : V)
  | bind (x : Nat) (v b : V)
  | var (x : Nat)
  deriving Inhabited

structure Env where
  names : List (Nat × V) := []
  depth : Nat := 0
  seen : Nat := 0

@[noinline] def V.size : V → Nat
  | .num n => n % 7 + 1
  | .str s => s.length
  | .arr l => l.length + 2
  | _ => 3

@[noinline] def note (e : Env) (n : Nat) : Env := { e with seen := (e.seen * 31 + n) % 1000003 }

@[noinline] def mixed (n m : Nat) (s t : String) (w : List Nat) : Nat := (n * 7 + m * 11 + s.length * t.length + w.length) % 1009

mutual
/-- Each way has names, numbers and strings that it needs again behind its calls, and gives others on to where they meet. -/
partial def eval (e : Env) (v : V) : StateM (Nat × List String) (Option (V × Env)) := do
  let before := e.depth
  let e := { e with depth := before + 1 }
  let (r, n, m, s, t, w) ← match v with
    | .num n => do
      let a := id' n; let b := id' (n + before); let c := toString (a + b)
      modify fun (k, l) => (k + a, c :: l.take 3)
      pure (some (V.num (a + b % 2), note e (a + c.length)), 1, a, c, "num", [b])
    | .str s => do
      let a := id' s.length; let t := id' (s ++ "!"); let b := V.str t |>.size
      modify fun (k, l) => (k + b, t :: l.take 2)
      pure (if a % 5 == 4 then none else some (V.str t, note e (a * b)), 2, b, t, "str", [])
    | .arr l => do
      let n := id' l.length; let first := l.head?.map V.size; let m := id' (n * 3 + before); let s := toString m; let i := id' (m + 7)
      let r ← evals e l
      let k := first.getD 0 + m
      modify fun (i, l) => (i + k, l)
      pure (r.map fun (l, e) => (V.arr l, note e (k + n)), 3 + n, k, s, "arr", [i, m])
    | .neg v => do
      let n := id' v.size; let m := id' (n + 5); let s := toString m; let i := id' (n * m); let t := toString i
      let r ← eval e v
      modify fun (k, l) => (k + s.length + n, l)
      pure (r.map fun (v, e) => (match v with | .num k => .num (k + m) | v => .arr [v, .str s], note e (n * m)), 4, i, t, s, [n, m])
    | .add a b => do
      let n := id' a.size; let m := id' b.size; let s := toString (n * m); let u := id' (before * 2 + 1); let t := toString u
      let x ← eval e a
      let y ← eval (note e n) b
      modify fun (k, l) => (k + u * m, s :: l.take 4)
      pure (match x, y with
        | some (.num x, e), some (.num y, _) => some (V.num ((x + y * n) % 1000), note e (u + s.length))
        | some (x, e), some (y, e') => some (V.arr [x, y, .num m], note e (e'.seen + n))
        | _, _ => none, 5 + u, m * n, t, s, [u, m, n])
    | .cat a b => do
      let n := id' b.size; let s := id' "+"; let m := id' (n + before); let t := toString (m * 3); let i := id' (m * n)
      let y ← eval e b
      let x ← eval (note e m) a
      modify fun (k, l) => (k + m, s :: l.take 1)
      pure (match x, y with
        | some (.str x, e), some (.str y, _) => some (V.str (x ++ s ++ y), note e n)
        | some (x, e), none => some (x, note e (n + m))
        | none, some (y, e) => some (y, note e m)
        | x, _ => x, 6, i, t ++ s, t, [m])
    | .cond c a b => do
      let n := id' a.size; let m := id' b.size; let i := id' (n * 7 + m)
      let w := toString i; let t := toString (n + before)
      match ← eval e c with
      | some (.num k, e) => do
        let r ← eval (note e i) (if k % 2 == 0 then a else b)
        modify fun (j, l) => (j + i + n, w :: l.take 2)
        pure (r, 7 + m, k + i, w, t, [n, k % 10])
      | some (v, e) => pure (some (V.arr [v, .str w], note e n), 8, n, t, w, [i])
      | none => do
        let r ← eval e b
        modify fun (j, l) => (j + n * m, l)
        pure (r.map fun (v, e) => (v, note e i), 9 + i, m, w ++ t, w, [])
    | .bind x v b => do
      let n := id' (x * 2 + before); let m := id' v.size; let s := toString (n + m); let i := id' (n * 5); let t := toString i
      let r ← eval e v
      let e' : Env := match r with
        | some (v, e') => { note e' n with names := (x, v) :: e.names }
        | none => note e m
      let r ← eval e' b
      modify fun (k, l) => (k + s.length * n, s :: l.take 2)
      pure (r.map fun (v, e'') => (v, { e'' with names := e.names, seen := e''.seen + m }), 10, i + n, s, t, [m, i])
    | .var x => do
      let n := id' (x + before); let s := toString n
      modify fun (k, l) => (k + n, s :: l.take 1)
      pure ((e.names.lookup x).map fun v => (v, note e n), 11, n, s, "var", [x])
  let i := mixed n m s t w
  modify fun (k, l) => ((k * 3 + n + i + before) % 1000003, if (m + i) % 5 == 0 then s :: l.take 3 else if w.length > 2 then t :: l.take 2 else l)
  return r.map fun (v, e) => (v, { e with depth := before, seen := (e.seen + i * m) % 1000003 })

partial def evals (e : Env) : List V → StateM (Nat × List String) (Option (List V × Env))
  | [] => return some ([], e)
  | v :: l => do
    let n := id' v.size; let m := id' l.length
    match ← eval e v with
    | none => do
      modify fun (k, s) => (k + n, s)
      evals (note e m) l
    | some (v, e) =>
      let r ← evals (note e n) l
      modify fun (k, s) => (k + m, s)
      return r.map fun (l, e) => (v :: l, note e (n + m))
end

partial def V.show : V → String
  | .num n => toString n
  | .str s => s.quote
  | .arr l => "[" ++ ", ".intercalate (l.map V.show) ++ "]"
  | _ => "?"

/-- A term of the shape that the numbers from `seed` on say. -/
partial def make (seed size : Nat) : V :=
  let next := (seed * 1103515245 + 12345) % 2147483648
  let (a, b, c) := (next / 7 % 1000, next / 5000, next / 77)
  if size == 0 then (match a % 3 with | 0 => .num a | 1 => .str (toString b) | _ => .var (a % 5)) else
    let n := size - 1
    match a % 8 with
    | 0 => .neg (make b n)
    | 1 => .add (make b n) (make c n)
    | 2 => .cat (make b n) (make c n)
    | 3 => .cond (make b n) (make c n) (make (b + c) (n / 2))
    | 4 => .bind (a % 5) (make b (n / 2)) (make c n)
    | 5 => .arr [make b n, make c (n / 2), make (b * c % 65536) (n / 3)]
    | 6 => .add (.num b) (make c n)
    | _ => .bind (a % 3) (make c n) (.add (.var (a % 3)) (make b (n / 2)))

def tells (v : V) : String :=
  let (r, k, l) := (eval {} v).run (0, [])
  s!"{r.map fun (v, e) => (v.show.take 60, e.seen, e.depth, e.names.length)} {k} {l}"

/-- `n` terms, one in the other, of each kind that calls itself last or not. -/
def deep (n : Nat) : V := Id.run do
  let mut v := .num 3
  for i in [0:n] do
    v := match i % 7 with
      | 0 => .neg v
      | 1 => .add v (.num i)
      | 2 => .add (.num i) v
      | 3 => .cond (.num i) v v
      | 4 => .bind 1 v (.var 1)
      | 5 => .bind 2 (.num i) v
      | _ => .cat v (.str "x")
  return v

/-- A list's elements as numbers, or nothing if one isn't a number: each level waits for the next one. -/
@[noinline] def numbers : List V → Option (List Nat)
  | [] => some []
  | .num n :: l => (numbers l).map (n :: ·)
  | .str s :: l => match numbers l with
    | some r => some (s.length :: r)
    | none => none
  | .neg (.num n) :: l => match numbers l with
    | some r => if n == 0 then none else some ((n - 1) :: r)
    | none => some [n]
  | _ => none

def all : IO Unit := do
  for seed in [0:60] do
    IO.println (tells (make (seed * 7919 + 1) (seed % 9)))

#eval all

/-- What a new process says whose stack has 32 MiB, once it has evaluated `what` with the functions above, and how it ends. -/
def ends (what : String) : IO String := IO.FS.withTempDir fun dir => do
  let file := dir / "Deep.lean"
  let text := ((← IO.FS.readFile "many_ways_with_values.lean").splitOn "\ndef all ").head?.getD ""
  IO.FS.writeFile file s!"{text}\n#eval {what}\n"
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString, args := #[file.toString], env := #[("LEAN_STACK_SIZE_KB", some "32768")] }
  return s!"{what}: {out.exitCode}\n{out.stdout}"

-- (stock Lean interprets these, and takes some 700 bytes of the stack for a call: 47,000 levels fit)
#eval do
  IO.println (← ends "tells (deep 40000)")
  IO.println (← ends "(Task.spawn (prio := .dedicated) fun _ => tells (deep 40000)).get")
  IO.println (← ends "(numbers ((List.range 40000).map .num)).map fun l => l.foldl (· + ·) 0")

/-- As a program: once more in a process whose stack has 32 MiB, as deep as stock Lean's program goes there with some room left, on Windows too, where each call takes at least 32 bytes
more. (There 340,000 levels of `numbers` fit by stock Lean, 520,000 on Linux.) -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then
    all
    let out ← IO.Process.output {
      cmd := (← IO.appPath).toString, args := #["deep"], env := #[("LEAN_STACK_SIZE_KB", some "32768")] }
    IO.println s!"{out.exitCode} {out.stdout}{out.stderr}"
  else
    IO.println (tells (deep 115000))
    let l := (List.range 240000).map fun i => match i % 3 with
      | 0 => V.num i
      | 1 => .str (toString i)
      | _ => .neg (.num (i + 1))
    IO.println s!"{(numbers l).map fun l => (l.length, l.foldl (· + ·) 0)}"
