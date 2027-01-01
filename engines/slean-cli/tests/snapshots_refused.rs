//! spec 043 FR8: a snapshot that `lean --incr-load` can't read ends the run, in stock Lean's words where that has any, and
//! never quietly from nothing. Beside stock Lean, each with snapshots of its own, over a module's `.olean` files.

use std::path::{Path, PathBuf};
use std::process::Command;

/// A directory of the test's own, gone when it drops.
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `lean` in a directory that has the module `Dep`, a file `A.lean` that imports it, and the snapshot `F` of that file.
struct Lean {
    lean: PathBuf,
    dir: PathBuf,
}

const DEP: &str = "def value := 1\n";
const FILE: &str = "import Dep\ntheorem t : value = 1 := rfl\n#eval value\n";

impl Lean {
    fn new(toolchain: &Path, dir: PathBuf) -> Lean {
        std::fs::create_dir_all(&dir).unwrap();
        let this = Lean {
            lean: toolchain.join("bin/lean"),
            dir,
        };
        this.build(DEP);
        std::fs::write(this.dir.join("A.lean"), FILE).unwrap();
        this.save("F");
        this
    }

    fn at(&self, file: &str) -> PathBuf {
        self.dir.join(file)
    }

    /// The module `Dep` of the text `text`.
    fn build(&self, text: &str) {
        std::fs::write(self.at("Dep.lean"), text).unwrap();
        let end = self.run(&["-o", "Dep.olean", "Dep.lean"]);
        assert_eq!(end, (Some(0), String::new(), String::new()));
    }

    fn save(&self, snapshot: &str) {
        let end = self.run(&[&format!("--incr-save={snapshot}"), "A.lean"]);
        assert_eq!(end, says_one());
    }

    /// The exit code, `None` for a signal, and what it writes to the standard output and to the standard error.
    fn run(&self, args: &[&str]) -> (Option<i32>, String, String) {
        self.end_of(Command::new(&self.lean).args(args))
    }

    /// Saves the snapshot `F` of `file` where no file may have more than 64 KiB; `how` is what the shell does first.
    #[cfg(unix)]
    fn save_small(&self, file: &str, how: &str) -> (Option<i32>, String, String) {
        let script = format!("{how} ulimit -f 128; exec \"$0\" --incr-save=F {file}");
        self.end_of(Command::new("sh").arg("-c").arg(script).arg(&self.lean))
    }

    fn end_of(&self, command: &mut Command) -> (Option<i32>, String, String) {
        let out = command
            .current_dir(&self.dir)
            .env("LEAN_PATH", ".")
            .env("XDG_CACHE_HOME", self.dir.join("cache"))
            .env("SLEAN_LOG", "incr")
            .output()
            .unwrap();
        let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
        // (what `SLEAN_LOG` has it say, but for the reason to start from nothing)
        let told = |l: &&str| !l.starts_with("slean incr: ") || l.contains("no cut-off");
        let err = text(out.stderr);
        let err = err.split_inclusive('\n').filter(told).collect();
        (out.status.code(), text(out.stdout), err)
    }

    fn load(&self, snapshot: &str) -> (Option<i32>, String, String) {
        self.run(&[&format!("--incr-load={snapshot}"), "A.lean"])
    }

    /// A copy of the snapshot `F`, each file of it as `change` makes it (`None`: it isn't there).
    fn copy(&self, to: &str, change: impl Fn(&str, Vec<u8>) -> Option<Vec<u8>>) {
        for file in ["", ".deps"] {
            let bytes = std::fs::read(self.at(&format!("F{file}"))).unwrap();
            if let Some(bytes) = change(file, bytes) {
                std::fs::write(self.at(&format!("{to}{file}")), bytes).unwrap();
            }
        }
    }
}

/// The end of a run on `A.lean` that nothing is wrong with.
fn says_one() -> (Option<i32>, String, String) {
    (Some(0), "1\n".into(), String::new())
}

#[test]
fn a_snapshot_that_cannot_be_read_ends_the_run() {
    let (Some(slean), Some(stock)) = (
        slean_test_env::slean_toolchain(),
        slean_test_env::stock_lean(),
    ) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-snapshots-refused-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let dir = Dir(dir);
    let slean = Lean::new(&slean, dir.0.join("slean"));
    let stock = Lean::new(&stock, dir.0.join("stock"));
    let both = [&slean, &stock];
    let deps_of_f = std::fs::read(slean.at("F.deps")).unwrap();

    // What stock Lean ends with an error: slean's is the same, word for word.
    type Change = fn(&str, Vec<u8>) -> Option<Vec<u8>>;
    let deps = |text: &'static str| {
        move |file: &str, bytes| Some(if file == ".deps" { text.into() } else { bytes })
    };
    let changes: [(&str, Change); 5] = [
        ("nothing", |_, _| None),
        ("no-deps", |file, bytes| file.is_empty().then_some(bytes)),
        ("no-region", |file, bytes| {
            (file == ".deps").then_some(bytes)
        }),
        ("a-text", |file, bytes| {
            Some(if file.is_empty() {
                b"a text".to_vec()
            } else {
                bytes
            })
        }),
        ("another-lean-s", |file, mut bytes| {
            // (the commit that wrote it)
            if file.is_empty() {
                bytes[40] ^= 1;
            }
            Some(bytes)
        }),
    ];
    let mut asked = Vec::new();
    for (name, change) in changes {
        for lean in both {
            lean.copy(name, change);
        }
        asked.push(name);
    }
    for (name, text) in [("cut-deps", "["), ("no-list", "3")] {
        for lean in both {
            lean.copy(name, deps(text));
        }
        asked.push(name);
    }
    for name in asked {
        let [ours, stocks] = both.map(|lean| lean.load(name));
        assert_eq!(ours, stocks, "{name}");
        assert_eq!(stocks.0, Some(1), "{name}: {stocks:?}");
    }
    let gone = both.map(|lean| {
        std::fs::rename(lean.at("Dep.olean"), lean.at("away")).unwrap();
        let end = lean.load("F");
        std::fs::rename(lean.at("away"), lean.at("Dep.olean")).unwrap();
        end
    });
    assert_eq!(gone[0], gone[1], "the imported module's file");
    assert_eq!(gone[1].0, Some(1));

    // Where stock Lean goes on, slean does: the module's file written again as it was, a copy of the snapshot, and the
    // program's file with one more name (which moves its time: every snapshot was refused then).
    for lean in both {
        assert_eq!(lean.load("F"), says_one());
        let bytes = std::fs::read(lean.at("Dep.olean")).unwrap();
        std::fs::write(lean.at("again"), bytes).unwrap();
        std::fs::rename(lean.at("again"), lean.at("Dep.olean")).unwrap();
        assert_eq!(lean.load("F"), says_one(), "the same bytes");
        lean.copy("whole", |_, bytes| Some(bytes));
        assert_eq!(lean.load("whole"), says_one(), "a copy");
    }
    // (beside the toolchain, not in it: another check may be looking at that moment whether a file of it is new)
    let beside = slean.lean.ancestors().nth(3).expect("<toolchain>/bin/lean");
    let link = beside.join(format!("lean-{}", std::process::id()));
    let program = slean.lean.with_extension(std::env::consts::EXE_EXTENSION);
    std::fs::hard_link(program, &link).unwrap();
    let end = slean.load("F");
    std::fs::remove_file(&link).unwrap();
    assert_eq!(end, says_one(), "a hard link");

    // Where stock Lean crashes, as the region's modules aren't there, the region's seal says which they are: a save that was
    // killed before its region was in place has left its own list there.
    for (name, text) in [("no-module", "[3]"), ("none", "[]")] {
        slean.copy(name, deps(text));
        assert_eq!(slean.load(name), says_one(), "{name}");
    }

    // A save that the system stops, as it writes the region: killed, or told that there's no room for it, as on a full disk.
    // The snapshot that was there before is there still; and so it is once a run that has it mapped has saved over it. (Windows has no limit for a file's size.)
    std::fs::write(slean.at("B.lean"), "#eval 1\n").unwrap();
    #[cfg(unix)]
    for (how, code) in [("", None), ("trap '' XFSZ;", Some(1))] {
        let (is, _, err) = slean.save_small("B.lean", how);
        assert_eq!(is, code, "{err}");
        assert_eq!(
            err.contains("failed to write 'F': "),
            code.is_some(),
            "{err}"
        );
        assert_ne!(std::fs::read(slean.at("F.deps")).unwrap(), deps_of_f);
        assert_eq!(slean.load("F"), says_one(), "{how}");
    }
    // (two at once, too: the one that comes last stays)
    let load_and_save = ["--incr-load=F", "--incr-save=F", "A.lean"];
    std::thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| assert_eq!(slean.run(&load_and_save), says_one()));
        }
    });
    assert_eq!(std::fs::read(slean.at("F.deps")).unwrap(), deps_of_f);
    assert_eq!(slean.load("F"), says_one());

    // Where stock Lean crashes or goes on with what isn't there any more, slean says what is wrong: each time an error.
    let refused = |snapshot: &str, why: &str| {
        let (code, out, err) = slean.load(snapshot);
        assert_eq!((code, &*out), (Some(1), ""), "{snapshot}: {err}");
        assert!(
            err.starts_with(&format!("failed to read '{snapshot}': ")) && err.contains(why),
            "{snapshot}: {err}"
        );
        assert_eq!(err.lines().count(), 1, "{err}");
    };
    let of_no_save = "official Lean or another version of slean saved it";
    slean.copy("cut", |file, mut bytes| {
        let half = bytes.len() / 2;
        bytes.truncate(if file.is_empty() { half } else { usize::MAX });
        Some(bytes)
    });
    refused("cut", of_no_save);
    slean.copy("changed", |file, mut bytes| {
        let half = bytes.len() / 2;
        bytes[half] ^= u8::from(file.is_empty());
        Some(bytes)
    });
    refused("changed", "changed since");
    // (bytes behind its seal, one or as many as another's end has; and the end of `F` behind half of its region)
    let end_of_f = {
        let bytes = std::fs::read(slean.at("F")).unwrap();
        let said = u64::from_le_bytes(bytes[bytes.len() - 16..][..8].try_into().unwrap());
        bytes[bytes.len() - 16 - said as usize..].to_vec()
    };
    let behind = |n: usize| {
        let end_of_f = &end_of_f;
        move |file: &str, mut bytes: Vec<u8>| {
            bytes.extend(end_of_f[..n].iter().filter(|_| file.is_empty()));
            Some(bytes)
        }
    };
    slean.copy("longer", behind(1));
    refused("longer", of_no_save);
    slean.copy("other-end", behind(end_of_f.len() - 1));
    refused("other-end", of_no_save);
    slean.copy("sealed-twice", behind(end_of_f.len()));
    refused("sealed-twice", "changed since");
    slean.copy("shorter", |file, mut bytes| {
        if file.is_empty() {
            bytes.truncate(bytes.len() / 2);
            bytes.extend(&end_of_f);
        }
        Some(bytes)
    });
    // (its header says where its data ends)
    refused("shorter", "data section out of bounds");
    // (as slean up to 1.12.0 saved it: the region alone, what says that it's this user's in a file of its own)
    slean.copy("older", |file, mut bytes| {
        if file.is_empty() {
            let end = bytes.len() - 16;
            let said = u64::from_le_bytes(bytes[end..end + 8].try_into().unwrap());
            bytes.truncate(end - said as usize);
        }
        Some(bytes)
    });
    refused("older", of_no_save);
    // (stock Lean's own, over the same module)
    for file in ["F", "F.deps"] {
        let to = slean.at(&file.replace('F', "stock"));
        std::fs::copy(stock.at(file), to).unwrap();
    }
    refused("stock", of_no_save);
    slean.build("def first := 0\ndef value := 2\n");
    let dep = Path::new(".").join("Dep.olean");
    let changed = format!("'{}' changed since it was saved", dep.display());
    refused("F", &changed);
    // (its own `F.deps` or none)
    std::fs::write(slean.at("F.deps"), "[]").unwrap();
    refused("F", &changed);
}
