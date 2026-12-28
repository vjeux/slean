//! spec 035 FR45: the library that unwinds the stack. Stock Lean's link lines have LLVM's (`-lunwind`); slean's static runtime calls one
//! too, for all that a release unwinds nothing. gcc names its own for every link, and so does a clang that's built to do so. But one whose
//! runtime library is LLVM's, as the clang of official Lean's releases is, names none for C.
//!
//! spec 035 FR51: a program that needs no library but C's gets the archive with it where the compiler has one, so that it starts on a
//! machine without gcc's shared one, as stock Lean's does. (With another shared library in the process there's to be one unwinder.)

use super::{Command, Link, Loaded, Made, STATIC_MARK, Symbols, link_inputs};
use crate::code::FxMap;
use slean_base::sync::Mutex;
use std::path::Path;

/// gcc's, shared and static, and LLVM's.
const UNWINDERS: [&str; 3] = ["gcc_s", "gcc_eh", "unwind"];

/// Whether a word of a linker's command names one of [`UNWINDERS`]: `-lgcc_s`, `-l:libunwind.a`, a file's path.
fn is_one(word: &str) -> bool {
    let library = word.strip_prefix("-l");
    let file = match library {
        Some(library) => library.trim_start_matches(':'),
        None if word.starts_with('-') => return false,
        None => word.rsplit('/').next().unwrap_or(word),
    };
    let of_a_file = |u: &str| {
        let rest = file.strip_prefix("lib").and_then(|f| f.strip_prefix(u));
        rest.is_some_and(|rest| rest.starts_with('.'))
    };
    UNWINDERS.iter().any(|u| library == Some(u) || of_a_file(u))
}

/// How a link can name one: as gcc does, the shared one where something calls it; that one on a host without gcc; the archive, for
/// `-static`, with the C library, which calls it; and LLVM's.
const WAYS: [&[&str]; 4] = [
    &["-Wl,--as-needed", "-lgcc_s", "-Wl,--no-as-needed"],
    &["-Wl,--as-needed", "-l:libgcc_s.so.1", "-Wl,--no-as-needed"],
    &WITHIN,
    &["-lunwind"],
];

/// What the files of a link say of unwinders.
#[derive(Default)]
pub(super) struct Own {
    /// Whether the package's own code calls one.
    calls: bool,
    /// An archive of the package's that has one.
    archive: Option<String>,
    /// Whether the files of the link need no shared library but C's.
    alone: bool,
    /// Whether slean's code is linked into a program, which calls one: its static runtime, or a part of its library.
    of_sleans: bool,
    /// Whether that program gets one within it.
    within: bool,
}

/// What goes into a program that needs no library but C's.
const WITHIN: [&str; 4] = ["-Wl,--start-group", "-lgcc_eh", "-lc", "-Wl,--end-group"];

impl Own {
    pub fn of(link: &Link, loaded: &[Loaded], all: &Symbols) -> Own {
        let calls = |s: &String| s.starts_with("_Unwind_") && !all.defined.contains(s);
        let has_one = |file: &Loaded| match file {
            Loaded::Archive(members) => {
                members.iter().any(|m| m.defined.contains("_Unwind_Resume"))
            }
            _ => false,
        };
        let mut files = link.inputs.iter().zip(loaded);
        let archive = files.find(|(_, file)| has_one(file));
        Own {
            calls: all.undefined.iter().any(calls),
            of_sleans: false,
            within: false,
            alone: !loaded
                .iter()
                .any(|f| matches!(f, Loaded::Shared(..) | Loaded::Other))
                && link.elsewhere.iter().all(|l| super::is_of_c(&l.name)),
            archive: archive.map(|(input, _)| input.path.display().to_string()),
        }
    }

    /// The link by `cc` makes a program that has slean's code. With no shared library but C's it gets an unwinder within it, where `cc` has
    /// one in an archive: gcc's. `owed`: whether a library besides the package's own is in the link. An error where `cc` can't be asked.
    pub fn with_sleans(&mut self, cc: &str, owed: bool) -> Result<(), String> {
        self.of_sleans = true;
        let may = cfg!(target_os = "linux") && self.alone && !owed && self.archive.is_none();
        self.within = may && super::found(cc, &[], "libgcc_eh.a")?.is_some();
        Ok(())
    }
}

/// What the link `args` by the C compiler `cc` says at its end so that what it links finds an unwinder: nothing where `cc` or `args` name
/// one, where `args` say that they name every library, and where nothing calls one: neither slean's static runtime nor a part of its
/// library is in the link, nor does its `own` code. Where an archive of its own has one, that one once more, whoever links it: a linker that searches it where it
/// stands alone would take some of these functions from it and others, for the runtime, from gcc's library, and they don't work
/// together. An error where `cc` finds none on this host: what's to be said when the link fails.
pub(super) fn missing(cc: &str, args: &[String], own: &Own) -> Result<Vec<String>, String> {
    let of_sleans = own.of_sleans || args.iter().any(|a| a == STATIC_MARK);
    if !cfg!(target_os = "linux") || !(own.calls || of_sleans) {
        return Ok(Vec::new());
    }
    if let Some(archive) = &own.archive {
        return Ok(vec![archive.clone()]);
    }
    let says_it = |a: &String| a == "-nostdlib" || a == "-nodefaultlibs" || is_one(a);
    // (`-Wl,-lunwind`, too)
    let named = link_inputs(args, Path::new(""), false).libraries;
    if args.iter().any(says_it) || named.iter().any(|l| is_one(&format!("-l{l}"))) {
        return Ok(Vec::new());
    }
    if own.within {
        return Ok(WITHIN.map(String::from).to_vec());
    }
    /// By the compiler and the options of the link, one after the other.
    static FOUND: Mutex<Option<FxMap<Vec<String>, Option<&'static [&'static str]>>>> =
        Mutex::new(None);
    let mut key = vec![cc.to_string()];
    key.extend(Command::read(args).of_any_link());
    let all = || FOUND.lock().unwrap_or_else(|e| e.into_inner());
    let found = all().get_or_insert_default().get(&key).copied();
    let way = match found {
        Some(way) => way,
        // (asked without the lock: `slean_base::thread::with_room`)
        None => {
            let way = way(cc, &key[1..])?;
            all().get_or_insert_default().insert(key, way);
            way
        }
    };
    let way = way.map(|way| way.iter().map(|a| a.to_string()).collect());
    way.ok_or_else(|| {
        format!(
            "`{cc}` names no library that unwinds the stack, which slean's runtime calls, and finds none on this host. gcc's comes with \
             the package `gcc`, or `libgcc-N-dev` on Debian and Ubuntu; LLVM's is `libunwind-dev` or `llvm-libunwind`."
        )
    })
}

/// The first way in which `cc` links a program that calls an unwinder, with the options `options`: none of [`WAYS`] where it names one
/// itself, or where it links no program at all, whatever it calls. An error where it can't be asked.
fn way(cc: &str, options: &[String]) -> Result<Option<&'static [&'static str]>, String> {
    let made = Made::new()?;
    let write = |name: &str, text: &str| {
        let file = made.0.join(name);
        std::fs::write(&file, text).map_err(|e| format!("{}: {e}", file.display()))?;
        Ok::<_, String>(file)
    };
    let run = |object: &Path, more: &[&str]| {
        let mut asked = std::process::Command::new(cc);
        asked.args(options).arg("-o").arg(made.0.join("program"));
        slean_base::asked::answer(asked.arg(object).args(more))
    };
    // (what it says that it would run costs a tenth of a link, and reads no object)
    let says = run(&write("empty.o", "")?, &["-###"])?;
    let says = String::from_utf8_lossy(&says.stderr);
    if says.split_whitespace().any(|w| is_one(w.trim_matches('"'))) {
        return Ok(Some(&[]));
    }
    let compiled = |name: &str, text: &str| {
        let source = write(name, text)?;
        let object = source.with_extension("o");
        let compiles = |options: &[String]| {
            let mut asked = std::process::Command::new(cc);
            asked.args(options).arg("-c").arg(&source);
            let ran = slean_base::asked::answer(asked.arg("-o").arg(&object))?;
            Ok::<_, String>(ran.status.success())
        };
        // (clang refuses C++'s own options for C)
        let _ = compiles(options)? || compiles(&[])?;
        Ok::<_, String>(object)
    };
    let calls = compiled(
        "calls.c",
        "void _Unwind_Resume(void *);\nint main(void) { _Unwind_Resume(0); return 0; }\n",
    )?;
    let plain = compiled("plain.c", "int main(void) { return 0; }\n")?;
    let links = |object: &Path, way: &[&str]| Ok::<_, String>(run(object, way)?.status.success());
    let no_shared_one = options.iter().any(|o| o == "-static-libgcc");
    let ways = std::iter::once(&[][..]).chain(WAYS.into_iter().skip(match no_shared_one {
        true => 2,
        false => 0,
    }));
    for way in ways {
        if links(&calls, way)? {
            return Ok(Some(way));
        }
    }
    Ok((!links(&plain, &[])?).then_some(&[][..]))
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    /// spec 035 FR45: a link by a compiler that names no unwinder gets the one that this finds, where slean's static runtime is in it or
    /// its own code calls one, and says why there's none where the host has none; one by a compiler that names its own, or that names one
    /// itself, stays as it is.
    #[test]
    fn a_link_gets_an_unwinder_where_nobody_names_one() {
        let made = Made::new().unwrap();
        let compiler = |name: &str, first: &str| {
            let at = made.0.join(name);
            let text = format!("#!/bin/sh\n{first}\nexec cc \"$@\" -nodefaultlibs -lc -lgcc\n");
            slean_test_env::script(&at, &text);
            at.display().to_string()
        };
        let bare = compiler("bare", "");
        // (as clang does with an option of C++'s and a source in C)
        let as_clang = compiler("as-clang", "case \"$*\" in *std=c++*.c*) exit 1;; esac");
        let finds_none = "case \" $* \" in *gcc_s*|*gcc_eh*|*-lunwind*) exit 1;; esac";
        let none = compiler("none", finds_none);
        // (what this one says is that it links nothing, not that it lacks an unwinder)
        let links_nothing = compiler("links-nothing", "exit 1");
        // (and what these two say nobody knows)
        let not_there = made.0.join("not-there").display().to_string();
        let killed = compiler("killed", "kill -9 $$");
        let strings = |args: &[&str]| args.iter().map(|a| a.to_string()).collect::<Vec<_>>();
        let asked = |cc: &str, args: &[&str], calls: bool| {
            let archive = None;
            let own = Own {
                calls,
                archive,
                ..Own::default()
            };
            missing(cc, &strings(args), &own)
        };
        let way = |i: usize| Ok(strings(WAYS[i]));
        let nothing: Result<Vec<String>, String> = Ok(Vec::new());
        assert_eq!(asked("cc", &[STATIC_MARK], false), nothing);
        for (args, calls_one) in [(&[STATIC_MARK][..], false), (&[], true)] {
            assert_eq!(asked(&bare, args, calls_one), way(0), "{args:?}");
        }
        assert_eq!(
            asked(&as_clang, &["-std=c++17", STATIC_MARK], false),
            way(0)
        );
        assert_eq!(asked(&bare, &["-lleanshared"], false), nothing);
        for says_it in [
            "-lgcc_s",
            "-lunwind",
            "-Wl,-lgcc_eh",
            "-l:libunwind.so.1",
            "/usr/lib/libunwind.a",
            "-nodefaultlibs",
        ] {
            assert_eq!(asked(&bare, &[STATIC_MARK, says_it], false), nothing);
        }
        let archive = asked(&bare, &["-static-libgcc", STATIC_MARK], false);
        assert_eq!(archive, way(2));
        assert_eq!(asked(&links_nothing, &[STATIC_MARK], false), nothing);
        for cc in [&not_there, &killed] {
            let says = asked(cc, &[STATIC_MARK], false).unwrap_err();
            assert!(says.contains(&format!("'{cc}'")), "{says}");
        }
        let says = asked(&none, &[STATIC_MARK], false).unwrap_err();
        assert!(
            says.contains("names no library that unwinds the stack"),
            "{says}"
        );
        // (a host may have no C library for `-static`)
        let source = made.0.join("b.c");
        std::fs::write(&source, "int main(void) { return 0; }\n").unwrap();
        let mut link = std::process::Command::new("cc");
        let link = link
            .arg("-static")
            .arg(&source)
            .arg("-o")
            .arg(made.0.join("b"));
        if link.output().unwrap().status.success() {
            let is_static = asked(&bare, &["-static", STATIC_MARK], false);
            assert_eq!(is_static, way(2));
        }
    }

    /// spec 035 FR45: where an archive of the package's has an unwinder, what the link calls of one is all from there: the archive is
    /// named once more behind the runtime, by a compiler that names gcc's, too. One that stands there and is called by nobody is left.
    #[test]
    fn a_programs_own_unwinder_is_its_only_one() {
        let made = Made::new().unwrap();
        let file = |name: &str| made.0.join(name).display().to_string();
        let run = |program: &str, args: &[&str]| {
            let mut ran = std::process::Command::new(program);
            let ran = ran.args(args).current_dir(&made.0).output().unwrap();
            assert!(ran.status.success(), "{program} {args:?}: {ran:?}");
        };
        let resume = "void _Unwind_Resume(void *);\n";
        for (name, text) in [
            ("one", "void _Unwind_Resume(void *e) { for (;;); }\n"),
            (
                "two",
                "int _Unwind_Backtrace(void *f, void *a) { return 7; }\n",
            ),
            (
                "calls",
                &format!("{resume}void calls(void *e) {{ _Unwind_Resume(e); }}\n"),
            ),
        ] {
            std::fs::write(file(&format!("{name}.c")), text).unwrap();
            run("cc", &["-c", &format!("{name}.c")]);
        }
        run("ar", &["rcs", "libown.a", "one.o", "two.o"]);
        let asked = |args: &[&str]| {
            let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
            let link = link_inputs(&args, Path::new(""), false);
            let loaded = link.load();
            let own = Own::of(&link, &loaded, &super::super::symbols(&link, &loaded));
            missing("cc", &args, &own)
        };
        let (own, calls) = (file("libown.a"), file("calls.o"));
        assert_eq!(asked(&[&own, STATIC_MARK]), Ok(vec![own.clone()]));
        assert_eq!(asked(&[&calls, &own]), Ok(Vec::new()));
        assert_eq!(asked(&[&own, "-lleanshared"]), Ok(Vec::new()));
        assert_eq!(asked(&[&calls, STATIC_MARK]), Ok(Vec::new()));
    }

    /// Which words of a linker's command name an unwinder.
    #[test]
    fn a_word_names_an_unwinder() {
        let yes = "-lgcc_s -lgcc_eh -lunwind -l:libunwind.a -l:libgcc_s.so.1 /usr/lib/libunwind.so.1.0 /lib64/libgcc_s.so";
        assert!(yes.split(' ').all(is_one));
        let no = "-lgcc -lunwinder -lc gcc_s libgcc.a /usr/lib/gcc/x86_64/14/libgcc.a -funwind-tables=2 --eh-frame-hdr -L/lib/libunwind.d";
        assert!(!no.split(' ').any(is_one));
    }
}
