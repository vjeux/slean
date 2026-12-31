//! Step 157 (spec 031 FR141): a program that `lake build` asks something, and that gives no answer: it's killed as it's asked, as on a machine
//! whose memory is used up, isn't there, or takes its time. Nothing is made by a guess. The build ends with an error, or asks again, and the
//! next one makes what a build from nothing does.

use super::{Outcome, run_in, write};
use std::path::{Path, PathBuf};

/// A program made of the C of a module, of a module that calls C code, and of an object that calls `new`: `lake` asks the C compiler which
/// one it is, whether the C code's name is free, and on Linux with which C++ library, which unwinder and which linker it links, and whose its own
/// linker is. (On a Mac there's one of each: slean asks for none of them.)
const FILES: [(&str, &str); 5] = [
    (
        "lakefile.toml",
        "name = \"w\"\ndefaultTargets = [\"w\"]\n\n[[lean_lib]]\nname = \"Calls\"\n\n[[lean_exe]]\nname = \"w\"\nroot = \"Main\"\nmoreLinkArgs = [\"<ws>/new.o\"]\n",
    ),
    (
        "Main.lean",
        "import Calls\n\
         @[extern c inline \"#1 + 1\"] def next (n : UInt32) : UInt32 := n + 1\n\
         def main : IO Unit := IO.println s!\"{next 6} {made 5}\"\n",
    ),
    (
        "Calls.lean",
        "@[extern \"makes\"] opaque makes (n : UInt32) : UInt32\n\
         @[noinline] def made (n : UInt32) : UInt32 := makes n\n",
    ),
    (
        "new.c",
        "void *_Znwm(unsigned long);\nunsigned makes(unsigned n) { return _Znwm(n) != 0 ? n : 0; }\n",
    ),
    ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
];

/// `name`, a program that `how` befalls when it's run with an argument that has `asked` in it, the first time, and which is the system's
/// otherwise. What it's run with goes to the file `runs`. (A compiler says that it's a clang, whatever the system's is, so that an object made
/// with what others are told is one of a guess; and that it has an `lld`. Where it hasn't, its own linker makes the program in the end.)
fn program(bin: &Path, name: &str, (asked, how): (&str, &str)) -> Result<(), String> {
    let at = |file: &str| bin.join(file).display().to_string();
    let says = match name {
        "cc" => {
            "[ \"$1\" = --version ] && echo 'clang version 99.0.0' && exit\n\
             [ \"$*\" = '-fuse-ld=lld -Wl,--version' ] && echo 'LLD 99.0.0' && exit\n"
        }
        _ => "",
    };
    std::fs::create_dir_all(bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    let text = format!(
        "#!/bin/sh\necho \"$*\" >> {runs:?}\n\
         case \" $* \" in *\" {asked} \"*) mkdir {once:?} 2>/dev/null && {{ {how}; }} ;; esac\n\
         {says}PATH=$REST exec {name} \"$@\"\n",
        runs = at("runs"),
        once = at("once"),
    );
    slean_test_env::script(&bin.join(name), &text);
    Ok(())
}

const KILLED: &str = "kill -9 $$";
const SLOW: &str = "sleep 3";
/// (the program isn't there as the first build runs)
const NOT_THERE: &str = "it isn't there";

/// The builds by one compiler or git: a directory whose `bin` has the program.
struct Workspace<'a> {
    dir: PathBuf,
    lake: &'a Path,
    sysroot: (&'a str, &'a str),
    rest: &'a str,
}

impl Workspace<'_> {
    fn bin(&self) -> PathBuf {
        self.dir.join("bin")
    }

    fn build(&self, more: &[(&str, &str)]) -> Result<Outcome, String> {
        let path = format!("{}:{}", self.bin().display(), self.rest);
        let own = [("PATH", path.as_str()), ("REST", self.rest), self.sysroot];
        run_in(
            &self.dir.join("w"),
            self.lake,
            &["build"],
            &[&own, more].concat(),
        )
    }

    /// What the program was run with, line by line.
    fn runs(&self) -> Vec<String> {
        let runs = std::fs::read_to_string(self.bin().join("runs")).unwrap_or_default();
        runs.lines().map(str::to_string).collect()
    }
}

/// The builds with a C compiler that `how` befalls as it's `asked`: one that ends with an error which says `says`, if it's to, and one that
/// ends well.
fn with_a_compiler(
    ws: &Workspace<'_>,
    (asked, how): (&str, &str),
    says: Option<&str>,
) -> Result<Vec<String>, String> {
    let w = ws.dir.join("w");
    for (file, text) in FILES {
        write(
            &w.join(file),
            &text.replace("<ws>", &w.display().to_string()),
        )?;
    }
    let object = run_in(&w, Path::new("cc"), &["-c", "-fPIC", "new.c"], &[])?;
    if object.code != 0 {
        return Err(object.err);
    }
    if how != NOT_THERE {
        program(&ws.bin(), "cc", (asked, how))?;
    }
    let cc = ws.bin().join("cc").display().to_string();
    let exe = w.join(".lake/build/bin/w");
    let mut wrong = Vec::new();
    if let Some(says) = says {
        let first = ws.build(&[("CC", &cc)])?;
        let text = format!("{}{}", first.out, first.err);
        let is_error = text
            .lines()
            .any(|l| l.starts_with("error:") && l.contains(says));
        if first.code == 0 || !is_error || exe.exists() {
            wrong.push(format!("ends with {}, and says\n{text}", first.code));
        }
    }
    if how == NOT_THERE {
        program(&ws.bin(), "cc", (asked, ":"))?;
    }
    let next = ws.build(&[("CC", &cc)])?;
    let ran = run_in(&w, &exe, &[], &[]).map_or_else(|e| e, |ran| ran.out);
    if next.code != 0 || ran != "7 5\n" {
        wrong.push(format!(
            "then builds a program that prints {ran:?}: {}{}",
            next.out, next.err
        ));
    }
    // (which gcc alone is told: a clang is told of each function by its name)
    let of_a_guess = |l: &&String| l.split(' ').any(|told| told == "-fno-builtin");
    wrong.extend(
        ws.runs()
            .iter()
            .find(of_a_guess)
            .map(|l| format!("is told {l}")),
    );
    if !ws.bin().join("once").exists() {
        wrong.push(format!("is never asked `{asked}`"));
    }
    Ok(wrong)
}

/// Links by the toolchain's own `leanc`, whose C compiler `how` befalls as it's `asked`, or which has none: an error that says so and no
/// program; and the next one makes it.
fn by_leanc(
    ws: &Workspace<'_>,
    (asked, how): (&str, &str),
    says: &str,
) -> Result<Vec<String>, String> {
    let dir = ws.dir.join("w");
    write(&dir.join("main.c"), "int main(void) { return 7; }\n")?;
    let object = run_in(&dir, Path::new("cc"), &["-c", "main.c"], &[])?;
    if object.code != 0 {
        return Err(object.err);
    }
    if how != NOT_THERE {
        program(&ws.bin(), "cc", (asked, how))?;
    }
    let cc = ws.bin().join("cc").display().to_string();
    let link = || {
        let own = [("CC", cc.as_str()), ("REST", ws.rest), ws.sysroot];
        run_in(
            &dir,
            &ws.lake.with_file_name("leanc"),
            &["main.o", "-o", "main"],
            &own,
        )
    };
    let mut wrong = Vec::new();
    let first = link()?;
    if first.code == 0 || !first.err.contains(says) || dir.join("main").exists() {
        wrong.push(format!(
            "`leanc` ends with {}, and says\n{}",
            first.code, first.err
        ));
    }
    if how == NOT_THERE {
        program(&ws.bin(), "cc", (asked, ":"))?;
    }
    let next = link()?;
    let ran = run_in(&dir, &dir.join("main"), &[], &[]).map_or(-1, |ran| ran.code);
    if next.code != 0 || ran != 7 {
        wrong.push(format!(
            "then `leanc` makes a program that ends with {ran}: {}",
            next.err
        ));
    }
    Ok(wrong)
}

/// What the first build and the next one say of a package that's a git repository, by a git that `how` befalls as it's `asked`.
fn with_a_git(ws: &Workspace<'_>, asked: (&str, &str)) -> Result<[(i32, Vec<String>); 2], String> {
    let up = ws.dir.join("up");
    let git = |dir: &Path, args: &[&str]| {
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let own = [
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@t",
            "-c",
            "commit.gpgsign=false",
        ];
        let done = run_in(dir, Path::new("git"), &[&own, args].concat(), &[])?;
        match done.code {
            0 => Ok(done.out.trim().to_string()),
            _ => Err(format!("git {args:?}: {}", done.err)),
        }
    };
    write(
        &up.join("lakefile.toml"),
        "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    write(&up.join(".gitignore"), "/.lake\n")?;
    write(&up.join("Dep.lean"), "def dep := 1\n")?;
    for args in [
        &["init", "-q", "-b", "main"][..],
        &["add", "."],
        &["commit", "-qm", "one"],
    ] {
        git(&up, args)?;
    }
    let w = ws.dir.join("w");
    let url = format!("file://{}", crate::util::in_lean(&up));
    let lakefile = format!(
        "name = \"w\"\ndefaultTargets = [\"W\"]\n[[require]]\nname = \"dep\"\ngit = \"{url}\"\nrev = \"main\"\n[[lean_lib]]\nname = \"W\"\n"
    );
    write(&w.join("lakefile.toml"), &lakefile)?;
    write(&w.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(&w.join("W.lean"), "import Dep\n#eval dep\n")?;
    let mut said = Vec::new();
    for asks in [None, Some(asked)] {
        if let Some(asked) = asks {
            program(&ws.bin(), "git", asked)?;
        }
        said.push(super::comparable(&ws.build(&[])?, &w));
    }
    said.try_into().map_err(|_| "two builds".to_string())
}

/// What is wrong with the builds by `lake`, whose toolchain `sysroot` names.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let rest = std::env::var("PATH").unwrap_or_default();
    let mut wrong = Vec::new();
    let workspace = |name: &str| Workspace {
        dir: scratch.join(name),
        lake,
        sysroot,
        rest: &rest,
    };
    let killed = Some("137");
    let compilers = [
        (
            "not-there",
            "--version",
            NOT_THERE,
            Some("exited with code 255"),
        ),
        ("which", "--version", KILLED, killed),
        ("which-slowly", "--version", SLOW, None),
        ("name", "-fsyntax-only", KILLED, killed),
        ("name-slowly", "-fsyntax-only", SLOW, None),
    ];
    let about_the_link = [
        ("library", "-nostdlib", KILLED, killed),
        ("library-slowly", "-nostdlib", SLOW, None),
        // (the link that's made without this answer says itself whether an unwinder lacks)
        ("unwinder", "-###", KILLED, None),
        ("unwinder-slowly", "-###", SLOW, None),
        ("lld", "-Wl,--version", KILLED, killed),
        ("lld-slowly", "-Wl,--version", SLOW, None),
        ("linker", "-print-prog-name=ld", KILLED, killed),
        ("linker-slowly", "-print-prog-name=ld", SLOW, None),
    ];
    let is_asked = cfg!(target_os = "linux");
    let about_the_link = about_the_link.into_iter().filter(|_| is_asked);
    for (name, asked, how, says) in compilers.into_iter().chain(about_the_link) {
        let found = with_a_compiler(&workspace(name), (asked, how), says)?;
        let what = format!("a C compiler that's asked `{asked}`: {how}");
        wrong.extend(found.iter().map(|w| format!("{what}: {w}")));
    }
    // (asked for a program that has a part of slean's library within it)
    let unwinder = (
        "leanc-unwinder",
        "-print-file-name=libgcc_eh.a",
        KILLED,
        "137",
    );
    let unwinder = super::has_parts(sysroot.1).then_some(unwinder);
    let linkers = [
        ("leanc-lld", "-Wl,--version", KILLED, "137"),
        ("leanc-linker", "-print-prog-name=ld", KILLED, "137"),
    ];
    let linkers = linkers.into_iter().filter(|_| is_asked);
    let none = ("leanc", "", NOT_THERE, "no C compiler `");
    for (name, asked, how, says) in unwinder.into_iter().chain(linkers).chain([none]) {
        let found = by_leanc(&workspace(name), (asked, how), says)?;
        wrong.extend(found.iter().map(|w| format!("{name}: {how}: {w}")));
    }
    for (i, asked) in ["remote", "rev-parse", "diff"].into_iter().enumerate() {
        for how in [KILLED, SLOW] {
            let ws = workspace(&format!("git-{i}-{}", how.len()));
            let [first, next] = with_a_git(&ws, (asked, how))?;
            let replayed: Vec<String> = first
                .1
                .iter()
                .map(|l| l.replace("Built", "Replayed"))
                .collect();
            let is_new = |l: &&String| !replayed.contains(l) && !l.contains("Replayed");
            let new: Vec<&String> = next.1.iter().filter(is_new).collect();
            if (first.0, next.0) != (0, 0) || !new.is_empty() || !ws.bin().join("once").exists() {
                wrong.push(format!(
                    "a git that's asked `{asked}`: {how}: {first:#?}, then {next:#?}"
                ));
            }
        }
    }
    Ok(wrong)
}
