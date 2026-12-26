//! spec 023 FR130: a call takes the copy of a function that another module made only if that's right for it, whichever compiler made that
//! module's file. A module's file says of a copy the key that Lean finds it by, and that doesn't say all that the copy was made for.

use std::path::Path;
use std::process::Command;

/// Each of its copies is right for its own call.
const MAKES: &str = r#"
def Rd (α : Type) : Type := (Nat → Nat) → α
instance : Monad Rd where
  pure a := fun _ => a
  bind x f := fun r => f (x r) r
def ask : Rd (Nat → Nat) := fun r => r
def loop [Monad m] (env : m (Nat → Nat)) : Nat → (Nat → Nat) → m Nat
  | 0, k => do let r ← env; return k 1 * 10 + r 1
  | n+1, k => loop env n (k ∘ k)
def both (k r : Nat → Nat) : Nat × Rd Nat := (loop ask 0 k r, loop ask 0 (· + 5))

inductive T (n : Nat) where
  | a | b | c
def Val (b : Bool) : Type := match b with | true => Nat | false => T 42
@[specialize, noinline] def apply {α : Type} (f : T 42 → α) (x : T 42) : α := f x
@[noinline] def byDefault (b : Bool) (hb : b = false) (g : Nat → Val b) : Val b :=
  let third : T 42 := T.c
  let v : Val b := hb ▸ third
  apply (fun x => match x with | T.a => g 1 | T.b => g 2 | _ => v) T.c

@[noinline] def far (n : Nat) : Nat := n + 2 ^ 70
@[specialize, noinline] def applied (f : Nat → Nat) (x : Nat) : Nat := f x
@[noinline] def odd (h : (Nat → Nat) = (Nat → UInt8)) (h2 : UInt8 = Nat) : Nat :=
  let one : Nat := 1
  let f : Nat → UInt8 := h ▸ far
  let v : UInt8 := f one
  applied (fun _ => h2 ▸ v) 1

@[noinline] def run (f : Nat → Nat) (x : Nat) : Nat := f x
@[specialize, noinline] def ran (f : Nat → Nat) (b : Bool) (h : b = true → (Nat → Nat) = (Nat → UInt8)) (h2 : b = true → UInt8 = Nat) (x : Nat) : Nat :=
  if hb : b = true then
    let one : Nat := 1
    let g : Nat → UInt8 := h hb ▸ far
    let v : UInt8 := g one
    run (fun _ => h2 hb ▸ v) x + 1
  else run f x
@[noinline] def oddTwice (h : (Nat → Nat) = (Nat → UInt8)) (h2 : UInt8 = Nat) (b : Bool) : Nat :=
  let one : Nat := 1
  let g : Nat → UInt8 := h ▸ far
  let v : UInt8 := g one
  ran (fun _ => h2 ▸ v) b (fun _ => h) (fun _ => h2) 1

@[specialize, noinline] def shared (f : Nat → Nat) (xs : List Nat) : List Nat := xs.map f
def first (xs : List Nat) : List Nat := shared (fun x => x * 7 + 1) xs
@[specialize, noinline] unsafe def recast (f : Nat → Nat) (n : Nat) : Array Nat := unsafeCast (#[f n].map (unsafeCast ·) : Array NonScalar)
unsafe def firstCast (n : Nat) : Array Nat := recast (fun x => x * 11 + 1) n
"#;

/// Calls with the same keys: a function of two parameters given in the other one's place, the third alternative by its name and not by
/// default, and a number where the hypothesis said that it's a byte, also where the function itself says the same elsewhere; and two calls that
/// each other module's copy is right for.
const CALLS: &str = r#"
import Makes
def given : Nat := loop ask 0 (· + 3) (· + 5)
@[noinline] def byName (b : Bool) (hb : b = true) (g : Nat → Val b) : Val b :=
  let n : Nat := 42
  let v : Val b := hb ▸ n
  apply (fun x => match x with | T.a => g 1 | T.b => g 2 | T.c => v) T.c
def named : Nat := byName true rfl (fun n => n)
@[noinline] def usual (_ : Unit) : Nat :=
  let one : Nat := 1
  let v : Nat := far one
  applied (fun _ => v) 1
@[noinline] def usualTwice (b : Bool) (hb : b = false) : Nat :=
  let one : Nat := 1
  let v : Nat := far one
  ran (fun _ => v) b (fun h => by simp [hb] at h) (fun h => by simp [hb] at h) 1
def second (xs : List Nat) : List Nat := shared (fun y => y * 7 + 1) xs
unsafe def secondCast (n : Nat) : Array Nat := recast (fun y => y * 11 + 1) n
unsafe def main : IO Unit := IO.println s!"{given} {named} {usual ()} {usualTwice false rfl} {second [1, 2]} {secondCast 2}"
#eval main
"#;

/// Each of `n` functions calls the one before, and all are copied for what `byDefault` gives the last.
fn a_chain(n: usize) -> String {
    let mut text = String::from(
        r#"
set_option compiler.maxRecSpecialize 1000
inductive T (n : Nat) where
  | a | b | c
def Val (b : Bool) : Type := match b with | true => Nat | false => T 42
@[noinline] def same (x : T 42) : T 42 := x
@[specialize, noinline] def f0 {α : Type} (f : T 42 → α) (x : T 42) : α := f x
"#,
    );
    for i in 1..=n {
        let before = i - 1;
        text += &format!(
            "@[specialize, noinline] def f{i} {{α : Type}} (f : T 42 → α) (x : T 42) : α := f{before} (fun y => f (same y)) x\n"
        );
    }
    text + &format!(
        r#"
@[noinline] def byDefault (b : Bool) (hb : b = false) (g : Nat → Val b) : Val b :=
  let third : T 42 := T.c
  let v : Val b := hb ▸ third
  f{n} (fun x => match x with | T.a => g 1 | T.b => g 2 | _ => v) T.c
"#
    )
}

fn run(lean: &Path, dir: &Path, args: &[&str]) -> String {
    let out = Command::new(lean)
        .args(args)
        .current_dir(dir)
        .env("LEAN_PATH", ".")
        .output()
        .unwrap();
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    assert!(out.status.success(), "{args:?}: {out:?}");
    text(&out.stdout) + &text(&out.stderr)
}

#[test]
fn a_call_takes_another_modules_copy_only_if_it_is_right() {
    let (Some(slean), Some(stock)) = (
        slean_test_env::slean_toolchain(),
        slean_test_env::stock_lean(),
    ) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-copies-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Makes.lean"), MAKES).unwrap();
    std::fs::write(dir.join("Calls.lean"), CALLS).unwrap();
    let ours = slean.join("bin/lean");
    for makes in [&ours, &stock.join("bin/lean")] {
        run(makes, &dir, &["-o", "Makes.olean", "Makes.lean"]);
        let says = run(&ours, &dir, &["-c", "Calls.c", "Calls.lean"]);
        assert_eq!(
            says,
            "46 42 1180591620717411303425 1180591620717411303425 [8, 15] #[23]\n"
        );
        let c = std::fs::read_to_string(dir.join("Calls.c")).unwrap();
        for taken in ["l_shared___at___00first", "l_recast___at___00firstCast"] {
            assert!(c.contains(taken), "{taken} was made again");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A copy of its own can take more rounds than the file has, or more heartbeats. Lean's compiler makes none there, so that's no error: the
/// call stays one of the function itself.
#[test]
fn a_call_without_room_for_its_own_copy_is_no_error() {
    let (Some(slean), Some(stock)) = (
        slean_test_env::slean_toolchain(),
        slean_test_env::stock_lean(),
    ) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-chain-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let ours = slean.join("bin/lean");
    let n = 70;
    let chain = a_chain(n);
    let calls = format!(
        r#"
@[noinline] def byName (b : Bool) (hb : b = true) (g : Nat → Val b) : Val b :=
  let n : Nat := 42
  let v : Val b := hb ▸ n
  f{n} (fun x => match x with | T.a => g 1 | T.b => g 2 | T.c => v) T.c
def named : Nat := byName true rfl (fun n => n)
def main : IO Unit := IO.println s!"{{named}}"
#eval main
"#
    );
    let set = |rounds: usize, heartbeats: usize| {
        format!(
            "set_option compiler.maxRecSpecialize {rounds}\nset_option maxHeartbeats {heartbeats}\n"
        )
    };
    let (few_rounds, few_heartbeats, enough) = (set(64, 0), set(1000, 400), set(1000, 0));
    std::fs::write(dir.join("Chain.lean"), &chain).unwrap();
    let says = |text: String, copies: bool| {
        std::fs::write(dir.join("Calls.lean"), &text).unwrap();
        let says = run(&ours, &dir, &["-c", "Calls.c", "Calls.lean"]);
        assert_eq!(says, "42\n", "{text}");
        let c = std::fs::read_to_string(dir.join("Calls.c")).unwrap();
        assert_eq!(c.contains("byName_spec__"), copies, "{text}");
    };
    for makes in [&ours, &stock.join("bin/lean")] {
        run(makes, &dir, &["-o", "Chain.olean", "Chain.lean"]);
        for (sets, copies) in [
            (&few_rounds, false),
            (&few_heartbeats, false),
            (&enough, true),
        ] {
            says(format!("import Chain\n{sets}{calls}"), copies);
        }
    }
    // the same with a copy that this module has made
    says(format!("{chain}{few_rounds}{calls}"), false);
    let _ = std::fs::remove_dir_all(&dir);
}

/// Code that's put off is compiled when something needs it, within the run for that, and takes of the same heartbeats. So with more of them
/// nothing's refused that was taken with fewer.
#[test]
fn a_run_within_another_leaves_it_room() {
    let Some(slean) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-within-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let ours = slean.join("bin/lean");
    let n = 70;
    let chain = a_chain(n).replace("def Val", "@[expose] def Val");
    std::fs::write(
        dir.join("Chain.lean"),
        format!("module\npublic section\n{chain}\nend\n"),
    )
    .unwrap();
    run(&ours, &dir, &["-o", "Chain.olean", "Chain.lean"]);
    let says = |heartbeats: usize| {
        let file = format!("Calls{heartbeats}.lean");
        let text = format!(
            r#"module
public import Chain
import all Chain
set_option compiler.maxRecSpecialize 1000
@[noinline] def byName (b : Bool) (hb : b = true) (g : Nat → Val b) : Val b :=
  let n : Nat := 42
  let v : Val b := hb ▸ n
  f{n} (fun x => match x with | T.a => g 1 | T.b => g 2 | T.c => v) T.c
def named : Nat := byName true rfl (fun n => n)
set_option maxHeartbeats {heartbeats} in
#eval (List.range 3).map fun n => (List.range n).foldl (fun a b => a * b + named) n
"#
        );
        std::fs::write(dir.join(&file), text).unwrap();
        let out = Command::new(&ours)
            .args(["-Dcompiler.postponeCompile=true", &file])
            .current_dir(&dir)
            .env("LEAN_PATH", ".")
            .output()
            .unwrap();
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let limits: Vec<usize> = (40..3000).step_by(15).collect();
    let told: Vec<String> = std::thread::scope(|s| {
        let part = |limits: &[usize]| limits.iter().map(|n| says(*n)).collect::<Vec<_>>();
        let parts: Vec<_> = limits
            .chunks(limits.len().div_ceil(8))
            .map(|limits| s.spawn(move || part(limits)))
            .collect();
        parts.into_iter().flat_map(|p| p.join().unwrap()).collect()
    });
    let is_right = |told: &String| told == "[0, 42, 84]\n";
    assert!(!is_right(&told[0]), "40 heartbeats are enough");
    let first = told.iter().position(is_right).expect("it's never right");
    for (limit, told) in limits.iter().zip(&told).skip(first) {
        assert!(
            is_right(told),
            "{} are enough, {limit} aren't: {told}",
            limits[first]
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A parser of arguments that calls itself for other types each time: a function's, for `seq`. Verso's `parseArgs` is one, as small as it can
/// be here.
const PARSER: &str = r#"module
public import Lean.Elab.Term
public section
open Lean Elab
structure Left where
  args : Array Syntax
  info : Array (Syntax × Name)
inductive Args (m : Type → Type) : Type → Type 1 where
  | fail : Args m α
  | pure (x : α) : Args m α
  | one (name : Name) (read : Syntax → m α) : Args m α
  | flag (name : Name) (default : m Bool) : Args m Bool
  | seq (f : Args m (α → β)) (x : Unit → Args m α) : Args m β
  | many (p : Args m α) : Args m (List α)
  | orElse (p : Args m α) (q : Unit → Args m α) : Args m α
instance : Inhabited (Args m α) := ⟨.fail⟩
variable {m : Type → Type} [Monad m] [MonadError m] [MonadLiftT CoreM m]
partial def parse {α : Type} : Args m α → ExceptT (Array Syntax × Exception) (StateT Left m) α
  | .fail => do throwThe (Array Syntax × Exception) ((← get).args, .error (← liftM (m := m) getRef) "failed")
  | .pure x => return x
  | .one name read => do
    let args := (← get).args
    if h : args.size > 0 then
      let v : Except (Array Syntax × Exception) α ← liftM (m := m) <|
        try Except.ok <$> withRef args[0] (read args[0])
        catch
          | .error ref msg => return .error (args, .error ref m!"in {name}: {msg}")
          | e => return .error (args, e)
      match v with
      | .ok v =>
        modify fun s => { s with args := args.extract 1 args.size, info := s.info.push (args[0], name) }
        return v
      | .error e => throwThe (Array Syntax × Exception) e
    else throwThe (Array Syntax × Exception) (args, .error (← liftM (m := m) getRef) m!"{name} isn't there")
  | .flag name default => do
    let args := (← get).args
    if h : args.size > 0 then
      let v : Except (Array Syntax × Exception) Bool ← liftM (m := m) <|
        try Except.ok <$> withRef args[0] (do return (← liftM (m := CoreM) (resolveGlobalConst args[0])).length > 0)
        catch e => return .error (args, e)
      match v with
      | .ok v =>
        modify fun s => { s with args := args.extract 1 args.size, info := s.info.push (args[0], name) }
        return v
      | .error e => throwThe (Array Syntax × Exception) e
    else liftM (m := m) default
  | .seq f x => do
    let f ← parse f
    let x ← parse (x ())
    return f x
  | .many p => do
    if (← get).args.isEmpty then return []
    let x ← parse p
    let xs ← parse (.many p)
    return x :: xs
  | .orElse p q => do
    let s ← get
    try parse p
    catch e =>
      set { s with args := e.1 }
      parse (q ())
def run (p : Args m α) (args : Array Syntax) : m α := do
  let (r, s) ← (parse p).run.run ⟨args, #[]⟩
  match r with
  | .ok v => if s.args.isEmpty then return v else withRef s.args[0]! (throwError "too many")
  | .error e => throw e.2
@[noinline] def number (stx : Syntax) : TermElabM Nat := do
  let some n := stx.isNatLit? | throwError "no number"
  return n
@[noinline] def made (xs : Array Syntax) : TermElabM Nat :=
  run (.seq (.seq (.pure fun a b => a * 10 + b) fun _ => .one `a number) fun _ => .one `b number) xs
end
"#;

/// spec 023 FR130: whether another module's copy is right for a call is found out by going through that copy and those that it calls, one
/// that's called for other types once for each. A function that calls itself for a larger type each time has no end of those. (Before, this file and
/// 15 of verso's modules didn't end in half an hour. Now it takes 0.4 s, and official Lean as long.)
#[test]
fn a_copy_that_calls_itself_for_larger_types_is_given_up_soon() {
    let (Some(slean), Some(stock)) = (
        slean_test_env::slean_toolchain(),
        slean_test_env::stock_lean(),
    ) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-larger-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Makes.lean"), PARSER).unwrap();
    let calls = r#"import Makes
open Lean Elab
@[noinline] def used (xs : Array Syntax) : TermElabM (List Nat) := run (.many (.orElse (.one `x number) fun _ => .pure 7)) xs
#eval show TermElabM Unit from do
  let xs := #[Syntax.mkNumLit "3", Syntax.mkNumLit "4"]
  logInfo m!"{← used xs} {← made xs}"
"#;
    std::fs::write(dir.join("Calls.lean"), calls).unwrap();
    let ours = slean.join("bin/lean");
    for makes in [&ours, &stock.join("bin/lean")] {
        run(makes, &dir, &["-o", "Makes.olean", "Makes.lean"]);
        let mut lean = Command::new(&ours)
            .arg("Calls.lean")
            .current_dir(&dir)
            .env("LEAN_PATH", ".")
            .stdout(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        let start = std::time::Instant::now();
        let ended = loop {
            match lean.try_wait().unwrap() {
                Some(ended) => break Some(ended),
                None if start.elapsed().as_secs() >= 60 => break None,
                None => std::thread::sleep(std::time::Duration::from_millis(20)),
            }
        };
        if ended.is_none() {
            lean.kill().unwrap();
        }
        let out = lean.wait_with_output().unwrap();
        assert!(
            ended.is_some_and(|e| e.success()),
            "it takes more than a minute: {out:?}"
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), "[3, 4] 34\n");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
