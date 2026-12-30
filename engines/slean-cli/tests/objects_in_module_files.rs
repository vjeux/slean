//! What a module's own pack holds of an extension's entries (spec 017 FR51): a thunk and a finished task with their values, as stock Lean's
//! `.olean` files do, and nothing that a program changes in place. On slean's toolchain.

use std::path::PathBuf;
use std::process::Command;

/// An extension whose entries are any objects.
const ANY: &str = "import Lean
open Lean
initialize any : PersistentEnvExtension NonScalar NonScalar (Array NonScalar) ← registerPersistentEnvExtension {
  mkInitial := pure #[]
  addImportedFn := fun _ => pure #[]
  addEntryFn := .push
  exportEntriesFn := id
}
unsafe def put {α : Type} (a : α) : CoreM Unit := modifyEnv (any.addEntry · (unsafeCast a))
unsafe def entry (α : Type) [Inhabited α] : CoreM α :=
  return unsafeCast (((any.toEnvExtension.getState (← getEnv)).importedEntries.back!)[0]!)
";

/// What makes the entry `a`, its type, what a program that imports it gets with `x` for it, and what that says.
const DATA: [(&str, &str, &str, &str); 3] = [
    (
        "Thunk.mk fun _ => 2 ^ 70",
        "Thunk Nat",
        "x.get",
        "1180591620717411303424",
    ),
    ("Thunk.pure [1, 2]", "Thunk (List Nat)", "x.get", "[1, 2]"),
    (
        "Task.spawn fun _ => \"done\"",
        "Task String",
        "x.get",
        "done",
    ),
];

/// What makes an entry that's no data, and what the pack's writer calls it.
const NO_DATA: [(&str, &str); 3] = [
    ("← IO.mkRef #[(1 : Nat)]", "a mutable reference (`IO.Ref`)"),
    (
        "[some (← IO.mkRef (0 : Nat))]",
        "a mutable reference (`IO.Ref`)",
    ),
    (
        "← (do let p ← IO.Promise.new (α := Nat); p.resolve 1; return p : BaseIO (IO.Promise Nat))",
        "a promise (`IO.Promise`)",
    ),
];

/// What makes an entry that holds itself: a cell, and a task that got its value from one.
const HOLDS_ITSELF: [&str; 2] = [
    "← (do let r ← IO.mkRef (default : NonScalar); r.set (unsafeCast r); return r : BaseIO (IO.Ref NonScalar))",
    "← (do
      let r ← IO.mkRef (default : NonScalar)
      let p ← IO.Promise.new (α := Unit)
      let t ← BaseIO.mapTask (t := p.result!) fun _ => r.get
      r.set (unsafeCast t)
      p.resolve ()
      let _ := t.get
      return t : BaseIO (Task NonScalar))",
];

struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// spec 017 FR51: a file that imports a thunk or a task gets its value, and `lean` says that it can't write a module with a cell or a promise in
/// it, instead of a pack that ends every program that looks at that. (Until Dec 27, 2026 a cell went into the pack, and `IO.Ref.modify` of the
/// importing file wrote into memory that's read only.)
#[test]
fn a_module_s_pack_holds_values_and_no_cells() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir =
        Dir(std::env::temp_dir().join(format!("slean-objects-in-files-{}", std::process::id())));
    let _ = std::fs::remove_dir_all(&dir.0);
    std::fs::create_dir_all(&dir.0).unwrap();
    let lean = |file: &str, text: &str, args: &[&str]| {
        std::fs::write(dir.0.join(file), text).unwrap();
        let mut lean: Command = slean_test_env::slean_tool(&toolchain, "lean");
        lean.current_dir(&dir.0).env("LEAN_PATH", ".").args(args);
        let out = lean.arg(file).output().unwrap();
        let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
        (out.status.code(), said.into_owned())
    };
    assert_eq!(
        lean("Any.lean", ANY, &["-o", "Any.slean"]),
        (Some(0), String::new())
    );
    let entry = |made: &str| {
        format!(
            "import Any\nset_option linter.all false\nrun_cmd Lean.Elab.Command.liftCoreM do unsafe put ({made})\n"
        )
    };
    for (i, (made, of, get, says)) in DATA.into_iter().enumerate() {
        let (file, pack) = (format!("Data{i}.lean"), format!("Data{i}.slean"));
        assert_eq!(
            lean(&file, &entry(made), &["-o", &pack]),
            (Some(0), String::new()),
            "{made}"
        );
        let reads = format!(
            "import Data{i}\nrun_cmd Lean.Elab.Command.liftCoreM do let x ← unsafe entry ({of}); IO.println s!\"{{{get}}}\"\n"
        );
        for _ in 0..2 {
            assert_eq!(
                lean("Reads.lean", &reads, &[]),
                (Some(0), format!("{says}\n")),
                "{made}"
            );
        }
    }
    for (made, what) in NO_DATA {
        let (code, said) = lean("Bad.lean", &entry(made), &["-o", "Bad.slean"]);
        let why = format!("Bad.slean: cannot be stored in a pack: {what}. One possible cause");
        assert!(
            code == Some(1) && said.contains(&why),
            "{made}: {code:?} {said}"
        );
        assert!(!dir.0.join("Bad.slean").exists(), "{made}");
    }
    // (stock Lean's stack overflows; until Dec 29, 2026 slean went on until the memory was full)
    for (made, file) in HOLDS_ITSELF
        .map(|made| ["Bad.olean", "Bad.slean"].map(|f| (made, f)))
        .as_flattened()
    {
        let (code, said) = lean("Bad.lean", &entry(made), &["-o", file]);
        let why = "failed to write 'Bad.olean': an object that holds itself cannot be compacted.";
        assert!(
            code == Some(1) && said.contains(why),
            "{made}: {code:?} {said}"
        );
        assert!(!dir.0.join(file).exists(), "{made}");
    }
    // (as stock Lean says it)
    let (code, said) = lean(
        "Bad.lean",
        &entry("fun (x : Nat) => x + 1"),
        &["-o", "Bad.olean"],
    );
    assert_eq!(code, Some(1), "{said}");
    assert!(
        said.starts_with("failed to write 'Bad.olean': Closures cannot be compacted (unless"),
        "{said}"
    );
}
