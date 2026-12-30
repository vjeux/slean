//! Step 138 (spec 017 FR77): the system's C compiler or linker is killed while it writes its file, which has a part of it by
//! then, and `lake` with it or not. The edit is taken back, and the next build makes the file again: the program runs what its
//! sources say. (By the trace of the build before it was up to date otherwise. Stock Lake goes by that trace, too, but its own
//! compiler puts its file into place when it's done.)

use super::{run_in, write};
use std::path::Path;

/// A package: what's killed in it, its configuration, the file that the edits change and what's before and after the number
/// in it, which the program prints; and a file that stays.
struct Package {
    what: &'static str,
    config: (&'static str, &'static str),
    edited: (&'static str, &'static str, &'static str),
    stays: Option<(&'static str, &'static str)>,
}

const PACKAGES: [Package; 2] = [
    Package {
        what: "the linker",
        config: (
            "lakefile.toml",
            "name = \"e\"\ndefaultTargets = [\"e\"]\n\n[[lean_exe]]\nname = \"e\"\nroot = \"Main\"\n",
        ),
        edited: (
            "Main.lean",
            "def main : IO Unit := IO.println s!\"{(",
            " : Nat)}\"\n",
        ),
        stays: None,
    },
    Package {
        what: "the C compiler, or the linker of a library or of the program",
        config: (
            "lakefile.lean",
            "import Lake\nopen Lake DSL System\n\npackage e\n\ntarget c.o pkg : FilePath := do\n  \
             let src ← inputTextFile <| pkg.dir / \"c.c\"\n  \
             buildO (pkg.buildDir / \"c.o\") src #[] #[\"-fPIC\"] \"cc\" getLeanTrace\n\n\
             target shared pkg : FilePath := do\n  \
             buildLeanSharedLibOfStatic (← buildStaticLib (pkg.buildDir / \"libshared.a\") #[← c.o.fetch])\n\n\
             @[default_target] lean_exe e where\n  root := `Main\n  moreLinkObjs := #[shared]\n",
        ),
        edited: (
            "c.c",
            "#include <stdint.h>\nuint32_t c_value(void *unit) { return ",
            "; }\n",
        ),
        stays: Some((
            "Main.lean",
            "@[extern \"c_value\"] opaque value : Unit → UInt32\ndef main : IO Unit := IO.println s!\"{value ()}\"\n",
        )),
    },
];

/// The host's C compilers, by the names that slean looks for ([`slean_ir::leanc::host_cc`]): a `clang` on the path goes before `cc`.
pub(super) const COMPILERS: [&str; 2] = ["clang", "cc"];

/// `name`, one of [`COMPILERS`], which writes a part of its file and is killed on the run that `last` says, of those counted in
/// `runs`; `lake`, its parent, before it where `both` says so.
fn compiler(name: &str, runs: &Path, last: usize, both: bool) -> String {
    let lake_first = if both { "kill -9 $PPID; " } else { "" };
    format!(
        "#!/bin/sh\nfor a in \"$@\"; do [ \"$before\" = -o ] && out=$a; before=$a; done\n\
         case $out in *.o|*.so|*.dylib|*/bin/*) printf . >> {runs:?}; [ \"$(wc -c < {runs:?})\" -ne {last} ] || \
         {{ printf part > \"$out\"; {lake_first}kill -9 $$; }} ;; esac\n\
         PATH=$REST exec {name} \"$@\"\n"
    )
}

/// What is wrong with the builds by `lake`, whose toolchain `sysroot` names.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    let rest = std::env::var("PATH").unwrap_or_default();
    // (only those that the host has: one more would be another choice of slean's)
    let has = |name: &&str| std::env::split_paths(&rest).any(|d| d.join(name).is_file());
    let here: Vec<&str> = COMPILERS.into_iter().filter(has).collect();
    let ways = PACKAGES.iter().flat_map(|p| [(p, true), (p, false)]);
    for (i, (package, both)) in ways.enumerate() {
        // Its runs, each killed in a workspace of its own, until none is left.
        for last in 1.. {
            let ws = scratch.join(format!("{i}-{last}"));
            write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            for (file, text) in [package.config].into_iter().chain(package.stays) {
                write(&ws.join(file), text)?;
            }
            let bin = ws.join("cc");
            std::fs::create_dir_all(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
            for name in &here {
                let script = compiler(name, &ws.join("runs"), last, both);
                slean_test_env::script(&bin.join(name), &script);
            }
            let with = format!("{}:{rest}", bin.display());
            let build = |n: u32, path: &str| {
                let (file, before, after) = package.edited;
                write(&ws.join(file), &format!("{before}{n}{after}"))?;
                let env = [("PATH", path), ("REST", &rest), ("SLEAN_CDN", "0"), sysroot];
                run_in(&ws, lake, &["build"], &env)
            };
            let program = ws.join(".lake").join("build").join("bin").join("e");
            let run = || run_in(&ws, &program, &[], &[]).map_or_else(|e| e, |ran| ran.out);
            let mut codes = [build(1, &rest)?, build(2, &with)?, build(1, &rest)?].map(|o| o.code);
            let mut ran = vec![run()];
            // (and it's linked again of the same objects)
            let _ = std::fs::remove_file(&program);
            codes[2] |= build(1, &rest)?.code;
            ran.push(run());
            // (`lake` links again without `lld` where the one that ran for it was killed: that build may end well)
            let runs = std::fs::read(ws.join("runs")).unwrap_or_default().len();
            let killed = runs >= last;
            if last == 1 && !killed {
                // (this step asked nothing then: another program linked)
                let what = package.what;
                wrong.push(format!(
                    "{what}: nothing was killed, none of {here:?} ran for it"
                ));
            }
            if [codes[0], codes[2]] != [0, 0] || ran != ["1\n"; 2] {
                let with = if both { " with `lake`" } else { "" };
                wrong.push(format!(
                    "{}, run {last} killed{with}: the builds exit with {codes:?}, the program prints {ran:?}",
                    package.what
                ));
            }
            if !killed {
                break;
            }
        }
    }
    Ok(wrong)
}
