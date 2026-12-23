/-!
spec 010 FR70: `Array.markLinear`, `ByteArray.markLinear`, `FloatArray.markLinear` and `String.markLinear`:
under `LEAN_ABORT_ON_NONLINEAR` a marked value that is copied because something else holds it ends the
program, and the value an update in place gives is still marked. Each case is one run of a compiled
program: `shared` updates a marked value that is used again afterwards, `kept` updates a marked value
nobody else holds, then uses the result twice.

slean lost the mark of a string whose character `String.set` replaced by, or in place of, one outside
ASCII, and copied marked arrays without a word in the functions of `Init` it has in Rust.
-/

def prog : String := r#"
@[noinline] def nats (n : Nat) : Array Nat := Array.ofFn (n := n + 5) fun i => (i.val * 7) % 5
@[noinline] def bytes (n : Nat) : ByteArray := ⟨(nats n).map (·.toUInt8)⟩
@[noinline] def floats (n : Nat) : FloatArray := ⟨(nats n).map (·.toFloat)⟩
@[noinline] def text (n : Nat) : String := String.ofList (List.replicate (n + 2) 'a') ++ "éb"

def arrays : List (String × (Array Nat → Array Nat)) := [
  ("set", (·.set! 1 9)), ("setIfInBounds", (·.setIfInBounds 1 9)), ("push", (·.push 9)),
  ("push twice", fun a => (a.push 9).push 8), ("pop", (·.pop)), ("swap", (·.swapIfInBounds 0 2)),
  ("modify", (·.modify 1 (· + 1))), ("reverse", (·.reverse)), ("map", (·.map (· + 1))),
  ("mapIdx", (·.mapIdx fun i x => i + x)), ("insertIdx", (·.insertIdx! 1 9)),
  ("eraseIdx", (·.eraseIdx! 1)), ("append", (· ++ #[7, 8])), ("appendList", (· ++ [7, 8])),
  ("shrink", (·.shrink 2)), ("take", (·.take 2)), ("qsort", (·.qsort (· < ·))),
  ("insertionSort", (·.insertionSort (· < ·))), ("filter", (·.filter (· > 1))),
  ("extract", (·.extract 1 3)), ("sum", fun a => #[a.foldl (· + ·) 0]), ("erase", (·.erase 2)),
  ("leftpad", (·.leftpad 9 1)), ("rightpad", (·.rightpad 9 1)), ("replace", (·.replace 2 6)),
  ("popWhile", (·.popWhile (· > 1))), ("zipWith", fun a => a.zipWith (· + ·) #[1, 2]),
  ("swapAt", fun a => (a.swapAt! 1 9).2), ("fill", fun a => Id.run do
    let mut b := a
    for i in [0:b.size] do b := b.set! i 3
    return b)]

def byteArrays : List (String × (ByteArray → ByteArray)) := [
  ("set", (·.set! 1 9)), ("push", (·.push 9)), ("push twice", fun a => (a.push 9).push 8),
  ("append", fun a => a ++ a.extract 0 1), ("append other", fun a => a ++ ⟨#[1, 2]⟩),
  ("copySlice", fun a => (ByteArray.mk #[5, 6]).copySlice 0 a 1 2), ("extract", (·.extract 1 3))]

def floatArrays : List (String × (FloatArray → FloatArray)) := [
  ("set", (·.set! 1 9)), ("push", (·.push 9)), ("push twice", fun a => (a.push 9).push 8)]

def strings : List (String × (String → String)) := [
  ("push", (·.push 'x')), ("push é", (·.push 'é')), ("append", (· ++ "xy")), ("append é", (· ++ "é")),
  ("set", (String.Pos.Raw.set · ⟨1⟩ 'x')), ("set é", (String.Pos.Raw.set · ⟨1⟩ 'é')),
  ("set of é", (String.Pos.Raw.set · ⟨2⟩ 'x')), ("set é of é", (String.Pos.Raw.set · ⟨2⟩ 'ê')),
  ("set beyond", (String.Pos.Raw.set · ⟨99⟩ 'x')), ("set inside é", (String.Pos.Raw.set · ⟨3⟩ 'x')),
  ("map", (·.map Char.toUpper)), ("pushn", (·.pushn 'x' 3)), ("capitalize", (·.capitalize)),
  ("set twice", fun s => String.Pos.Raw.set (String.Pos.Raw.set s ⟨1⟩ 'é') ⟨0⟩ 'x')]

@[noinline] def run {α : Type} (mark : α → α) (again : α → α) (toText : α → String) (x : α)
    (f : α → α) (how : String) : IO Unit := do
  if how == "shared" then
    let x := mark x
    let y := f x
    IO.println s!"{toText x} {toText y}"
  else
    let y := f (mark x)
    let z := again y
    IO.println s!"{toText y} {toText z}"

def main (args : List String) : IO UInt32 := do
  let how := args.getD 1 ""
  let i := (args.getD 2 "").toNat!
  let n := args.length - 3
  match args.getD 0 "" with
  | "array" => run (·.markLinear) (·.push 1) (s!"{·}") (nats n) (arrays[i]!).2 how
  | "bytes" => run (·.markLinear) (·.push 1) (s!"{·}") (bytes n) (byteArrays[i]!).2 how
  | "floats" => run (·.markLinear) (·.push 1) (fun a => s!"{a.data}") (floats n) (floatArrays[i]!).2 how
  | "string" => run (·.markLinear) (·.push '1') (s!"{·.toList}") (text n) (strings[i]!).2 how
  | _ =>
    IO.println <| "\n".intercalate <|
      (arrays.map ("array " ++ ·.1)) ++ (byteArrays.map ("bytes " ++ ·.1)) ++
      (floatArrays.map ("floats " ++ ·.1)) ++ (strings.map ("string " ++ ·.1))
  return 0
"#

#eval show IO Unit from do
  IO.FS.writeFile "linear_mark_prog.lean" prog
  let lean ← IO.appPath
  let some bin := lean.parent | throw <| .userError "no toolchain bin directory"
  let compile ← IO.Process.output {
    cmd := lean.toString
    args := #["-c", "linear_mark_prog.c", "linear_mark_prog.lean"]
  }
  let link ← IO.Process.output {
    cmd := (bin / "leanc").toString
    args := #["-O3", "-DNDEBUG", "-o", "linear_mark_prog", "linear_mark_prog.c"]
  }
  IO.println s!"lean -c: {compile.exitCode} {compile.stdout}, leanc: {link.exitCode} {link.stderr}"
  let program := "./linear_mark_prog"
  let names := (← IO.Process.run { cmd := program, args := #["", "", "0"] }).trimAscii.toString.splitOn "\n"
  let mut kind := ""
  let mut i := 0
  for name in names do
    let of := (name.splitOn " ").headD ""
    if of != kind then
      kind := of
      i := 0
    for how in ["shared", "kept"] do
      let r ← IO.Process.output {
        cmd := program
        args := #[of, how, toString i]
        env := #[("LEAN_ABORT_ON_NONLINEAR", some "1"), ("LEAN_BACKTRACE", some "0")]
      }
      IO.println s!"{name}, {how}: {r.exitCode} {r.stdout.trimAscii} {r.stderr.trimAscii}"
    i := i + 1
