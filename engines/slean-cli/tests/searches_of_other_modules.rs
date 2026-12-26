//! spec 023 FR131: a module's file says what its functions can give, by their code. Of one by `partial_fixpoint` that's nothing to go by,
//! whichever compiler made the file, and also where the file says only that the function calls itself.

use std::path::Path;
use std::process::Command;

const SEARCHES: &str = r#"
def search (p : Nat → Bool) (n : Nat) : Option Nat := if p n then some n else search p (n + 1)
partial_fixpoint
@[specialize] def first (p : Nat → Bool) (n : Nat) : Option Nat := if p n then some n else first p (n + 1)
partial_fixpoint
mutual
def even (p : Nat → Bool) (n : Nat) : Option Nat := if p n then some n else odd p (n + 1)
partial_fixpoint
def odd (p : Nat → Bool) (n : Nat) : Option Nat := even p (n + 1)
partial_fixpoint
end
@[specialize, semireducible] def shown (p : Nat → Bool) (n : Nat) : Option Nat := if p n then some n else shown p (n + 1)
partial_fixpoint
@[specialize] private def own (p : Nat → Bool) (n : Nat) : Option Nat := if p n then some n else own p (n + 1)
partial_fixpoint
@[inline] def ofOwn (p : Nat → Bool) (n : Nat) : Bool := (own p n).isSome
/-- It says that it was asked. -/
@[noinline, never_extract] def counted (k n : Nat) : Bool := dbgTrace s!"{n}" fun _ => decide (n = k)
"#;

/// Two that call each other and end, which only the first one's name tells of. `group` gives a `lazy`, by its code.
const ENDS: &str = r#"module
public section
inductive T where
  | lazy (n : Nat) (as : Array T) | node (n : Nat)
mutual
@[specialize] private def merge (f : Nat → Nat) (n : Nat) : T := if n = 0 then .node 0 else .lazy (f n) #[group f (n - 1)]
termination_by (n, 0)
@[specialize] private def group (f : Nat → Nat) (n : Nat) : T :=
  if n = 5 then .lazy n #[] else .lazy n (if n = 0 then #[] else #[merge f (n - 1)])
termination_by (n, 1)
end
@[inline] def make (f : Nat → Nat) (n : Nat) : T := group f n
end
"#;

const ASKS_ENDS: &str = r#"module
public import Ends
public section
def ask (n : Nat) : Nat := match make (· + 1) n with | .lazy k _ => k | .node k => k + 7
end
"#;

/// Whether each finds something.
const ASKS: &str = r#"
def answers : IO Unit := do
  IO.println s!"search {(search (counted 5) 4).isSome}"
  IO.println s!"first {(first (counted 3) 2).isSome}"
  IO.println s!"even {(even (counted 2) 0).isSome}"
  IO.println s!"shown {(shown (counted 7) 6).isSome}"
  IO.println s!"own {ofOwn (counted 9) 8}"
"#;

const RIGHT: &str =
    "4\n5\nsearch true\n2\n3\nfirst true\n0\n2\neven true\n6\n7\nshown true\n8\n9\nown true\n";

/// What `lean` says.
fn run(lean: &Path, dir: &Path, args: &[&str]) -> String {
    let out = Command::new(lean)
        .args(args)
        .current_dir(dir)
        .env("LEAN_PATH", ".")
        .output()
        .unwrap();
    assert!(out.status.success(), "{args:?}: {out:?}");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn nothing_is_concluded_of_another_modules_search() {
    let (Some(slean), Some(stock)) = (
        slean_test_env::slean_toolchain(),
        slean_test_env::stock_lean(),
    ) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-searches-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let write = |file: &str, text: String| std::fs::write(dir.join(file), text).unwrap();
    write("Runs.lean", "import Asks\n#eval answers\n".to_string());
    let ours = slean.join("bin/lean");
    // (a `module` keeps its definitions to itself)
    let shown = ["", "import Searches\n"];
    let hidden = [
        "module\npublic section\n",
        "module\npublic import Searches\npublic section\n",
    ];
    for [begins, imports] in [shown, hidden] {
        write("Searches.lean", format!("{begins}{SEARCHES}"));
        write("Asks.lean", format!("{imports}{ASKS}"));
        for makes in [&ours, &stock.join("bin/lean")] {
            run(makes, &dir, &["-o", "Searches.olean", "Searches.lean"]);
            run(&ours, &dir, &["-o", "Asks.olean", "Asks.lean"]);
            let says = run(&ours, &dir, &["Runs.lean"]);
            assert_eq!(says, RIGHT, "by {}, {begins:?}", makes.display());
        }
    }
    // Of one that ends, what its code gives counts: the C code is stock Lean's.
    write("Ends.lean", ENDS.to_string());
    write("AsksEnds.lean", ASKS_ENDS.to_string());
    for makes in [&ours, &stock.join("bin/lean")] {
        run(makes, &dir, &["-o", "Ends.olean", "Ends.lean"]);
        let code = |lean: &Path, to: &str| {
            run(lean, &dir, &["-c", to, "AsksEnds.lean"]);
            std::fs::read_to_string(dir.join(to)).unwrap()
        };
        let (ours, theirs) = (
            code(&ours, "ours.c"),
            code(&stock.join("bin/lean"), "theirs.c"),
        );
        assert_eq!(ours, theirs, "of a module by {}", makes.display());
    }
    let _ = std::fs::remove_dir_all(&dir);
}
