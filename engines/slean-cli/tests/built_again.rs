//! spec 017 FR20: modules that were built again, by hand, since the one that imports them was. `lake build` would build that
//! one again. What each import has to say is worked out by hand. And modules whose names have many parts.

use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// A module's name and its text.
type Module = (&'static str, &'static str);

/// Compiles `text` as the module `name` of `dir`, which it's written into, or without one only runs it; whether it's right, and
/// what `lean` printed.
fn lean(
    (toolchain, kind): (&Path, &str),
    dir: &Path,
    name: Option<&str>,
    text: &str,
) -> (bool, String) {
    let source = format!("{}.lean", name.unwrap_or("Last"));
    std::fs::write(dir.join(&source), text).unwrap();
    let to = name.map(|name| format!("{name}.{kind}"));
    let out = Command::new(toolchain.join("bin/lean"))
        .args(to.iter().flat_map(|to| ["-o", to]))
        .arg(&source)
        .current_dir(dir)
        .env("LEAN_PATH", dir)
        .output()
        .unwrap();
    let said = [out.stdout, out.stderr].concat();
    (out.status.success(), String::from_utf8(said).unwrap())
}

/// Builds the modules `first`, then `again`, in their order, and runs `last`, in a directory of its own.
fn after(toolchain: &Path, first: &[Module], again: &[Module], last: &str) -> (bool, String) {
    after_as("olean", toolchain, first, again, last)
}

/// [`after`], the modules built as files of this `kind`.
fn after_as(
    kind: &str,
    toolchain: &Path,
    first: &[Module],
    again: &[Module],
    last: &str,
) -> (bool, String) {
    static NTH: AtomicUsize = AtomicUsize::new(0);
    let nth = NTH.fetch_add(1, Relaxed);
    let name = format!("slean-built-again-{}-{nth}", std::process::id());
    let dir = std::env::temp_dir().join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in first.iter().chain(again) {
        let built = lean((toolchain, kind), &dir, Some(name), text);
        assert!(built.0, "{name}: {}", built.1);
    }
    let said = lean((toolchain, kind), &dir, None, last);
    let _ = std::fs::remove_dir_all(&dir);
    said
}

/// A file without `module`, and one with it that shows no definition's value.
const PLAIN: Module = ("A", "def x : Nat := 1\ntheorem a : x = 1 := rfl\n");
const SHOWN: Module = ("A", "module\npublic section\ndef x : Nat := 1\n");
const OTHER: Module = ("B", "module\npublic section\ndef y : Nat := 2\n");
const BOTH: Module = ("C", "module\npublic import A\npublic import B\n");

/// Two modules that `C` imports, one of which was built again since and has got the other's name: an import of `C` alone
/// compares them, as the import of both does.
#[test]
fn modules_that_were_built_again_are_compared_again() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let refused = |first: &[Module], again: &[Module], last: &str, why: &str| {
        let (right, said) = after(&toolchain, first, again, last);
        assert!(!right && said.contains(why), "{again:?}: {said}");
    };
    let both: Module = ("C", "import A\nimport B\n");
    let clash = "import B failed, environment already contains 'x' from A";
    refused(
        &[PLAIN, ("B", "def y : Nat := 2\n"), both],
        &[("B", "def x : Nat := 2\ntheorem b : x = 2 := rfl\n")],
        "import C\n#check x\n",
        clash,
    );
    // The importer's own.
    refused(
        &[
            ("A", "def y : Nat := 1\n"),
            ("C", "import A\ndef x : Nat := 1\n"),
        ],
        &[("A", "def x : Nat := 2\n")],
        "import C\n#check x\n",
        "import C failed, environment already contains 'x' from A",
    );
    // (each shows an axiom `x : Nat`)
    refused(
        &[SHOWN, OTHER, BOTH],
        &[("B", "module\npublic section\ndef x : Nat := 2\n")],
        "module\nimport C\n#check x\n",
        clash,
    );
    // Both show `x : id Nat`, which is no proposition: the kernel has to say so.
    refused(
        &[
            ("A", "module\npublic section\ndef x : id Nat := (1 : Nat)\n"),
            OTHER,
            BOTH,
        ],
        &[("B", "module\npublic section\ndef x : id Nat := (2 : Nat)\n")],
        "module\nimport C\n#check x\n",
        clash,
    );
}

/// What was built again and is no other declaration of the same name is imported as before: the same text, another name, and a
/// theorem that says the same.
#[test]
fn modules_that_agree_are_imported() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let taken = |first: &[Module], again: &[Module], last: &str, says: &str| {
        let (right, said) = after(&toolchain, first, again, last);
        assert!(right && said.contains(says), "{again:?}: {said}");
    };
    let last = "module\nimport C\n#check x\n";
    taken(&[SHOWN, OTHER, BOTH], &[OTHER], last, "x : Nat");
    let more = (
        "B",
        "module\npublic section\ndef z : Nat := 3\ndef y : Nat := 2\n",
    );
    taken(&[SHOWN, OTHER, BOTH], &[more], last, "x : Nat");
    // Two axioms, for who sees no proof, whose type the kernel alone finds to be a proposition.
    let theorem = |module: &'static str, says: &str, proof: &str| -> Module {
        let text = format!("module\npublic section\ntheorem t : {says} := {proof}\n");
        (module, text.leak())
    };
    for (says, of_a, of_b, shown) in [
        ("id True", "trivial", "True.intro", "t : id True"),
        (
            "∀ (p : Nat → Prop) (_ : ∀ n, p n) (n : Nat), p n",
            "fun _ h n => h n",
            "fun _ h => h",
            "t (p : Nat → Prop) : (∀ (n : Nat), p n) → ∀ (n : Nat), p n",
        ),
    ] {
        let first = [theorem("A", says, of_a), OTHER, BOTH];
        let again = [theorem("B", says, of_b)];
        taken(&first, &again, "module\nimport C\n#check t\n", shown);
    }
}

/// spec 036 FR5, Lean v4.37.0: a module's constants are found in a tree that is as deep as its longest name has parts. A name of
/// 20,000 parts is imported on a stack of any size, from an `.olean` file and from a pack, whose modules are built on helpers'
/// small stacks (stock Lean v4.37.0 imports it from its file); and two modules that both have it are refused.
#[test]
fn a_name_of_many_parts_is_imported() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let text = "import Lean\nopen Lean\nrun_cmd do\n  let name := (List.range 20000).foldl (fun n _ => .str n \"a\") `Deep\n  \
                Elab.Command.liftCoreM <| addDecl <| .axiomDecl { name, levelParams := [], type := .const ``Nat [], isUnsafe := false }\n";
    let deep: [Module; 2] = [("A", text), ("B", text)];
    for kind in ["olean", "slean"] {
        let last = |text| after_as(kind, &toolchain, &deep, &[], text);
        let one = "import Lean\nimport A\nrun_cmd do\n  let n := (← Lean.getEnv).constants.map₁.foldl (fun (n : Nat) c _ => max n c.getNumParts) 0\n  \
                   Lean.logInfo (toString n)\n";
        let (right, said) = last(one);
        assert!(right && said.contains("20001"), "{kind}: {said}");
        let (right, said) = last("import A\nimport B\n");
        let clash = "import B failed, environment already contains 'Deep.a.a";
        assert!(!right && said.contains(clash), "{kind}: {}", said.len());
    }
}
