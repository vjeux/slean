//! spec 011 FR19: an import image keeps what the imported modules' initializers changed, and a hit
//! restores it instead of running them, to the same effect: the positive controls of the import
//! wiring (olean/db, Dec 15), run through the gated toolchain's `lean` when it is built.

use std::path::{Path, PathBuf};
use std::process::Command;

fn toolchain_lean() -> Option<PathBuf> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/slean-toolchain/bin/lean");
    p.is_file().then_some(p)
}

/// A module whose initializers register an option, make an `IO.Ref` and a trace class; with
/// `ext`, also an environment extension and a builtin attribute (whose registries hold the
/// builtin ones made at startup).
fn module_source(name: &str, ext: bool) -> String {
    let header = if ext {
        "import Lean\nimport Std.Sync.Mutex\n"
    } else {
        "import Lean\n"
    };
    let mut s = format!(
        "{header}open Lean\n\nregister_option {name}.flag : Bool := {{ defValue := true, descr := \"a control option\" }}\ninitialize {name}Ref : IO.Ref Nat ← IO.mkRef 41\ninitialize registerTraceClass `{name}.trace\n"
    );
    if ext {
        s.push_str(&format!(
            "initialize {name}Ext : SimplePersistentEnvExtension Name NameSet ←\n  registerSimplePersistentEnvExtension {{ addEntryFn := fun s n => s.insert n, addImportedFn := fun _ => {{}} }}\ninitialize registerBuiltinAttribute {{ name := `{name}Attr, descr := \"control\", add := fun _ _ _ => pure () }}\n"
        ));
        // An `[init]` value holding an external object (a mutex): left out of the state and run
        // again on a hit.
        s.push_str(&format!(
            "initialize {name}Mutex : Std.Mutex Nat ← Std.Mutex.new 7\n"
        ));
        // A pure scoped extension: its registration port marks it in slean-env's registries (its
        // state may be a thunk), which the state puts back on a hit (their participants).
        s.push_str(&format!(
            "initialize {name}Scoped : SimpleScopedEnvExtension Name NameSet ←\n  registerSimpleScopedEnvExtension {{ addEntry := fun s n => s.insert n, initial := {{}} }}\n"
        ));
    }
    s
}

/// A file importing `name` that prints what its initializers made.
fn use_source(name: &str, ext: bool) -> String {
    let mut s = format!(
        "import {name}\nopen Lean\n#eval show IO Unit from do\n  IO.println s!\"option {{(← getOptionDecls).contains `{name}.flag}}\"\n  {name}Ref.modify (· + 1)\n  IO.println s!\"ref {{← {name}Ref.get}}\"\n  IO.println s!\"options {{(← getOptionDecls).size}} attributes {{(← attributeMapRef.get).size}} exts {{(← persistentEnvExtensionsRef.get).size}}\"\nset_option {name}.flag false in\n#eval IO.println \"set_option ok\"\nset_option trace.{name}.trace true in\n#eval IO.println \"trace option ok\"\n"
    );
    if ext {
        s.push_str(&format!(
            "#eval show IO Unit from do IO.println s!\"attr {{(← attributeMapRef.get).contains `{name}Attr}}\"\n"
        ));
        s.push_str(&format!(
            "#eval show IO Unit from do IO.println s!\"mutex {{← {name}Mutex.atomically (return (← get))}}\"\n"
        ));
        s.push_str(&format!(
            "#eval show CoreM Unit from do\n  modifyEnv ({name}Scoped.addEntry · `a)\n  modifyEnv ({name}Ext.addEntry · `b)\n  IO.println s!\"scoped {{({name}Scoped.getState (← getEnv)).toList}} persistent {{({name}Ext.getState (← getEnv)).toList}}\"\n"
        ));
    }
    s
}

fn run(lean: &Path, dir: &Path, args: &[&str], log: Option<&Path>) -> (bool, String) {
    run_with(lean, dir, args, log, "image-sync,image-init-restore")
}

/// [`run`] with `SLEAN_DEBUG` set to `debug`.
fn run_with(
    lean: &Path,
    dir: &Path,
    args: &[&str],
    log: Option<&Path>,
    debug: &str,
) -> (bool, String) {
    let lib = lean.parent().unwrap().join("../lib/lean");
    let path = std::env::join_paths([lib, dir.to_path_buf()]).unwrap();
    let mut cmd = Command::new(lean);
    cmd.args(args)
        .current_dir(dir)
        .env("LEAN_PATH", path)
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .env("SLEAN_IMAGES", "always")
        .env("SLEAN_DEBUG", debug)
        .env_remove("SLEAN_LOG");
    if let Some(l) = log {
        cmd.env("SLEAN_LOG", format!("image-stats={}", l.display()));
    }
    let out = cmd.output().unwrap();
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr),
    )
}

/// spec 011 FR19: for a module whose initializers register an option, an `IO.Ref` and a trace
/// class (and, the second, an environment extension and a builtin attribute too, whose
/// registries hold the startup's builtin entries), a file importing it prints the same on its
/// first run (the initializers run, their effects recorded), its second (saved) and its third
/// (an image hit): the third restores the initializers' state rather than run them.
#[test]
fn an_image_hit_restores_what_the_initializers_made() {
    let Some(lean) = toolchain_lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    for (name, ext) in [("CtlB", false), ("CtlA", true)] {
        let dir =
            std::env::temp_dir().join(format!("slean-image-init-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        // The image directory exists first: with `SLEAN_IMAGES=always` nothing else makes it.
        std::fs::create_dir_all(dir.join("cache").join("slean").join("images")).unwrap();
        std::fs::write(dir.join(format!("{name}.lean")), module_source(name, ext)).unwrap();
        std::fs::write(dir.join("Use.lean"), use_source(name, ext)).unwrap();
        let olean = format!("{name}.olean");
        let (ok, out) = run(&lean, &dir, &[&format!("{name}.lean"), "-o", &olean], None);
        assert!(ok, "{name}.lean: {out}");
        let mut outs = Vec::new();
        for i in 0..3 {
            let log = dir.join(format!("stats-{i}.txt"));
            let (ok, out) = run(&lean, &dir, &["Use.lean"], Some(&log));
            assert!(ok, "{name}, run {i}: {out}");
            outs.push((out, std::fs::read_to_string(&log).unwrap_or_default()));
        }
        let expected = "option true\nref 42\n";
        for (i, (out, _)) in outs.iter().enumerate() {
            assert!(out.starts_with(expected), "{name}, run {i}: {out}");
            assert_eq!(
                out, &outs[0].0,
                "{name}: run {i} printed otherwise than run 0"
            );
        }
        // CtlA's extension and attribute registries hold the startup's builtin entries, external
        // objects among them, which its image keeps as references to the hit's own (runtime's
        // baseline references).
        let hit = &outs[2].1;
        assert!(
            hit.contains("initializers' state restored"),
            "{name}: the hit did not restore the initializers' state: {hit}"
        );
        // CtlA's mutex is left out of the state, its declaration run again on the hit (whose output
        // the runs' comparison checks).
        assert!(
            !ext || hit.contains("rerun: 1"),
            "{name}: the hit did not run the mutex's initializer again: {hit}"
        );
        // without the opt-in (SLEAN_DEBUG=image-init-restore), a hit runs the initializers (until
        // the restore matches images-off on MathlibTest)
        let log = dir.join("stats-default.txt");
        let (ok, out) = run_with(&lean, &dir, &["Use.lean"], Some(&log), "image-sync");
        assert!(ok, "{name}, default: {out}");
        assert_eq!(out, outs[0].0, "{name}: the default hit printed otherwise");
        let stats = std::fs::read_to_string(&log).unwrap_or_default();
        assert!(
            stats.contains("initializers run: the restore is opt-in"),
            "{name}: the default hit restored: {stats}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
