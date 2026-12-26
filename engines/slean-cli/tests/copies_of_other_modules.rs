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
