//! spec 035 FR44: what stock Lean's linker and its link line give C and C++ code of a package's, and a host's may not. Stock's lines
//! have LLVM's C++ library, and its `lld` goes back to an archive for what a later file calls.

use super::{Link, Loaded, Made, Symbols};
use crate::code::{FxMap, FxSet};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// What a link says besides, and what's to be seen to when it's done.
#[derive(Default)]
pub(super) struct Owed {
    /// What it says before Lean's own flags.
    pub more: Vec<String>,
    /// The shared library that it makes.
    library: Option<PathBuf>,
    /// The names that its archives define, and none of its shared libraries.
    offered: BTreeSet<String>,
    /// The compiler that links it, and the directories that it's told to look for libraries in.
    cc: String,
    dirs: Vec<PathBuf>,
    /// Why C++ code of its may not find its library.
    no_library: Option<String>,
}

/// Whose C++ library has a name.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Whose {
    /// LLVM's (libc++ and libc++abi), which stock Lean's lines have.
    Llvms,
    /// GNU's (libstdc++), which a package names itself, with stock Lean too.
    Gnus,
    /// Every one: `new` and `delete`, exceptions, what a class is known by.
    Anyones,
}

/// Whose C++ library has the function or the variable `name` (as compilers for Linux and macOS write it), if one has.
fn whose(name: &str) -> Option<Whose> {
    use Whose::*;
    const THE_C_LIBRARYS: [&str; 4] = [
        "__cxa_at_quick_exit",
        "__cxa_atexit",
        "__cxa_finalize",
        "__cxa_thread_atexit_impl",
    ];
    /// The classes and functions of `std` that both libraries have under one name. LLVM's has all others in `std::__1`, but the next.
    const IN_BOTH: [&str; 30] = [
        "bad_alloc",
        "bad_array_new_length",
        "bad_cast",
        "bad_exception",
        "bad_typeid",
        "domain_error",
        "exception",
        "invalid_argument",
        "length_error",
        "logic_error",
        "nested_exception",
        "out_of_range",
        "overflow_error",
        "range_error",
        "runtime_error",
        "type_info",
        "underflow_error",
        "__throw_bad_alloc",
        "current_exception",
        "get_new_handler",
        "get_terminate",
        "get_unexpected",
        "nothrow",
        "set_new_handler",
        "set_terminate",
        "set_unexpected",
        "terminate",
        "uncaught_exception",
        "uncaught_exceptions",
        "unexpected",
    ];
    const IN_LLVMS: [&str; 9] = [
        "__1",
        "__bad_variant_access_with_msg",
        "__terminate",
        "__unexpected",
        "bad_any_cast",
        "bad_optional_access",
        "bad_variant_access",
        "exception_ptr",
        "rethrow_exception",
    ];
    if THE_C_LIBRARYS.contains(&name) {
        return None;
    }
    let begins = |name: &str, with: &[&str]| with.iter().any(|w| name.starts_with(w));
    if begins(name, &["__cxa_", "__dynamic_cast", "__gxx_personality"]) {
        return Some(Anyones);
    }
    let name = name.strip_prefix("_Z")?;
    if begins(name, &["na", "nw", "da", "dl"]) {
        return Some(Anyones);
    }
    // (a class's tables, a type's information and its name, a variable's guard)
    let of_a_type = name.strip_prefix("TI").or(name.strip_prefix("TS"));
    let tables = ["TV", "TT", "TC", "GV"]
        .iter()
        .find_map(|t| name.strip_prefix(t));
    let is_member = of_a_type.or(tables).is_none();
    let of = of_a_type.or(tables).unwrap_or(name);
    // (`N`, and how a member function takes its object)
    let of = of.strip_prefix('N').unwrap_or(of);
    let of = of.trim_start_matches(['r', 'V', 'K', 'R', 'O']);
    if let Some(in_std) = of.strip_prefix("St") {
        let digits = in_std.len()
            - in_std
                .trim_start_matches(|c: char| c.is_ascii_digit())
                .len();
        let (length, rest) = in_std.split_at(digits);
        let length = length.parse().unwrap_or(0);
        let (first, member) = rest.split_at_checked(length).unwrap_or(("", rest));
        let is_class = is_member && name.starts_with('N');
        return Some(match first {
            // (one of them, by what it's given)
            _ if name.contains("15__exception_ptr") || name.contains("7__cxx11") => Gnus,
            _ if name.contains("St3__1") || IN_LLVMS.contains(&first) => Llvms,
            _ if !IN_BOTH.contains(&first) => Gnus,
            _ if !is_class || begins(member, &["D", "4what"]) => Anyones,
            "logic_error" | "runtime_error"
                if ["EPKc", "ERKS_"].iter().any(|e| member.ends_with(e)) =>
            {
                Anyones
            }
            // (what's inline in the other's headers)
            _ if ["C1Ev", "C2Ev"].contains(&member) || first == "nested_exception" => Llvms,
            _ => Gnus,
        });
    }
    if of.starts_with("10__cxxabiv1") {
        return Some(Anyones);
    }
    // (`std`'s strings and streams have short names, which LLVM's, in a namespace of its own, can't use)
    if begins(of, &["9__gnu_cxx", "Sa", "Sb", "Sd", "Si", "So", "Ss"]) {
        return Some(Gnus);
    }
    // (what's left is of a number's type or a pointer's, where the package has no class of that name)
    let a_package_s = |t: &str| t.starts_with(|c: char| c.is_ascii_digit() || c == 'N');
    of_a_type.filter(|t| !a_package_s(t)).map(|_| Anyones)
}

/// Whether the file `path` of a shared library's link can be owed something: a module's object calls no C++ and isn't in an archive,
/// and another shared library has what it needs. A library is mostly made of those alone.
pub(super) fn may_be_owed(path: &Path) -> bool {
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    !([".c.o", std::env::consts::DLL_SUFFIX]
        .iter()
        .any(|e| name.ends_with(e))
        || [".c.o.", ".so."].iter().any(|e| name.contains(e)))
}

/// The names that nothing defines in the end where the linker searches an archive where it stands and never again, as GNU `ld` does,
/// or its group until that gives nothing more. `as_needed`: where it leaves out a shared library that nothing before it calls, as it's told
/// to by the compilers of Ubuntu; else that one is in the program, and what it needs is.
fn searched_once<'a>(link: &'a Link, loaded: &'a [Loaded], as_needed: bool) -> FxSet<&'a str> {
    let mut lacks: FxSet<&str> = link.forced.iter().map(String::as_str).collect();
    let mut has: FxSet<&str> = FxSet::default();
    let mut add = |unit: &'a super::Unit, lacks: &mut FxSet<&'a str>| {
        for d in &unit.defined {
            has.insert(d);
            lacks.remove(d.as_str());
        }
        let needs = unit.undefined.iter().map(String::as_str);
        lacks.extend(needs.filter(|s| !has.contains(s)));
    };
    // which member of an archive a name is looked for in
    let member = |file: &'a Loaded| {
        let mut first: FxMap<&str, usize> = FxMap::default();
        if let Loaded::Archive(members) = file {
            for (m, member) in members.iter().enumerate() {
                for d in &member.defined {
                    first.entry(d).or_insert(m);
                }
            }
        }
        first
    };
    let mut at = 0;
    while at < loaded.len() {
        // (the files that are searched together: a group's, or one)
        let group = link.inputs[at].group;
        let more = (at + 1..loaded.len())
            .take_while(|j| group.is_some() && link.inputs[*j].group == group);
        let end = at + 1 + more.count();
        let members: Vec<_> = loaded[at..end].iter().map(member).collect();
        let mut taken: FxSet<(usize, usize)> = FxSet::default();
        for (input, file) in link.inputs[at..end].iter().zip(&loaded[at..end]) {
            match file {
                Loaded::Object(unit) => add(unit, &mut lacks),
                Loaded::Shared(unit, _)
                    if !as_needed || lacks.iter().any(|s| unit.defined.contains(*s)) =>
                {
                    add(unit, &mut lacks);
                }
                Loaded::Archive(all) if input.whole => all.iter().for_each(|m| add(m, &mut lacks)),
                _ => {}
            }
        }
        loop {
            let before = taken.len();
            for (j, file) in loaded[at..end].iter().enumerate() {
                let Loaded::Archive(all) = file else { continue };
                if link.inputs[at + j].whole {
                    continue;
                }
                loop {
                    let wanted = lacks.iter().filter_map(|s| members[j].get(s).copied());
                    let wanted: BTreeSet<usize> =
                        wanted.filter(|m| !taken.contains(&(j, *m))).collect();
                    if wanted.is_empty() {
                        break;
                    }
                    for m in wanted {
                        // (one before it may have defined what this one was wanted for)
                        if all[m].defined.iter().any(|d| lacks.contains(d.as_str())) {
                            taken.insert((j, m));
                            add(&all[m], &mut lacks);
                        }
                    }
                }
            }
            if taken.len() == before {
                break;
            }
        }
        at = end;
    }
    lacks
}

/// The libraries of a link once more, in their order, for a linker that doesn't go back to one ([`searched_once`]): its archives and shared
/// libraries, where a file after one of them calls it; and those that nobody has read, the system's and the linker's scripts, where a file
/// stands after them.
fn named_again(link: &Link, loaded: &[Loaded], all: &Symbols) -> Vec<String> {
    let is_library = |f: &Loaded| matches!(f, Loaded::Archive(_) | Loaded::Shared(..));
    // (which of the two linkers the compiler has, nobody knows here)
    let lacks_one = |as_needed: bool| {
        let lacks = searched_once(link, loaded, as_needed);
        lacks.iter().any(|s| all.defined.contains(*s))
    };
    let is_late = loaded.iter().any(is_library) && (lacks_one(false) || lacks_one(true));
    // (by its file's name: a shared library without a name of its own is known by how it was given. An object file isn't given twice.)
    let by_name = |file: &str| {
        let is_one = file.ends_with(".a") || file.ends_with(".so") || file.contains(".so.");
        is_one.then(|| format!("-l:{file}"))
    };
    let end = link.inputs.len();
    let of_the_system = |l: &super::Elsewhere| match &l.files[..] {
        _ if (link.elsewhere.iter()).any(|m| m.before == end && m.files == l.files) => None,
        [file] => by_name(file),
        _ => Some(format!("-l{}", l.name)),
    };
    let mut again: Vec<String> = Vec::new();
    for (at, (input, file)) in link.inputs.iter().zip(loaded).enumerate() {
        let before = link.elsewhere.iter().filter(|l| l.before == at);
        again.extend(before.filter_map(of_the_system));
        let name = input.path.file_name().unwrap_or_default().to_string_lossy();
        again.extend(match file {
            Loaded::Archive(_) if is_late && !input.whole => Some(input.path.display().to_string()),
            Loaded::Shared(..) if is_late && input.named => Some(input.path.display().to_string()),
            Loaded::Shared(..) if is_late => by_name(&name),
            Loaded::Other if !input.named && at + 1 < end => by_name(&name),
            _ => None,
        });
    }
    let mut seen = BTreeSet::new();
    again.retain(|name| seen.insert(name.clone()));
    again
}

impl Owed {
    /// What the command `args` of the C compiler `cc` is owed, whose files are `link`'s, `loaded`, with the symbols `all` as stock
    /// Lean's linker has them. `library`: the shared library that it makes, if it makes one.
    pub fn of(
        cc: &str,
        args: &[String],
        (link, loaded, all): (&Link, &[Loaded], &Symbols),
        library: Option<PathBuf>,
    ) -> Result<Owed, String> {
        let on_linux = std::env::consts::OS == "linux";
        let mut owed = Owed::default();
        // (the other systems' linkers go back to a library, as stock's does)
        if on_linux {
            let again = named_again(link, loaded, all);
            // (a shared library that nothing calls isn't added by it)
            let (begin, end) = match &again[..] {
                [] => (None, None),
                [_] => (
                    Some("-Wl,--push-state,--as-needed"),
                    Some("-Wl,--pop-state"),
                ),
                _ => (
                    Some("-Wl,--push-state,--as-needed,--start-group"),
                    Some("-Wl,--end-group,--pop-state"),
                ),
            };
            owed.more.extend(begin.map(str::to_string));
            owed.more.extend(again);
            owed.more.extend(end.map(str::to_string));
        }
        owed.cxx(cc, args, &link.libraries, all)?;
        if on_linux && library.is_some() {
            let (mut offered, mut shared) = (BTreeSet::new(), BTreeSet::new());
            for file in loaded {
                match file {
                    Loaded::Archive(members) => {
                        offered.extend(members.iter().flat_map(|m| m.defined.iter().cloned()));
                    }
                    Loaded::Shared(unit, _) => shared.extend(unit.defined.iter().cloned()),
                    _ => {}
                }
            }
            owed.offered = &offered - &shared;
        }
        // (the other systems' linkers say what's missing, or can't)
        owed.library = library.filter(|_| on_linux);
        owed.cc = cc.to_string();
        owed.dirs = super::lib_dirs(args);
        Ok(owed)
    }

    /// The C++ library that the code of the link `args` needs, where nothing in it says one: the one that stock Lean's line has.
    /// `named`: the libraries that its `-l` name.
    fn cxx(
        &mut self,
        cc: &str,
        args: &[String],
        named: &[String],
        all: &Symbols,
    ) -> Result<(), String> {
        // (what a shared library needs, it says itself)
        let lacks = |of: Whose| {
            let mut all = all.undefined.difference(&all.defined);
            all.find(|s| whose(s) == Some(of))
        };
        let of_llvms = lacks(Whose::Llvms);
        let names = |library: &str| {
            let file = format!("{library}.");
            let mut named = named.iter().map(|l| l.trim_start_matches(":lib"));
            named.any(|l| l == library || l.starts_with(&file))
        };
        // (a driver for C++ names one itself)
        let driver = Path::new(cc).file_name().unwrap_or_default();
        let for_cxx = driver.to_string_lossy().contains("++");
        let llvms_driver = !cfg!(target_os = "linux") || args.iter().any(|a| a == "-stdlib=libc++");
        let needed = match (of_llvms, lacks(Whose::Anyones)) {
            (Some(s), _) if !names("c++") && !(for_cxx && llvms_driver) => s,
            (None, Some(s))
                if lacks(Whose::Gnus).is_none()
                    && !for_cxx
                    && !["c++", "c++abi", "stdc++", "supc++"]
                        .iter()
                        .any(|l| names(l)) =>
            {
                s
            }
            _ => return Ok(()),
        };
        // (stock Lean's own, `LEAN_CXX_STDLIB` of its releases. Nothing of it is anybody else's: the program can be on slean's
        // `libleanshared`, whose C++ code has the system's library.)
        const STATIC: &[&str] = &[
            "-Wl,-Bstatic",
            "-lc++",
            "-lc++abi",
            "-Wl,-Bdynamic",
            "-Wl,--exclude-libs,libc++.a:libc++abi.a",
        ];
        const SHARED: &[&str] = &["-lc++", "-lc++abi"];
        const WITHOUT_ITS_HEADERS: &[&str] = &["-l:libc++.so.1", "-l:libc++abi.so.1"];
        const GNUS: &[&str] = &["-lstdc++"];
        let found = match std::env::consts::OS {
            "macos" => Some(&["-lc++"][..]),
            "windows" => Some(SHARED),
            _ => {
                let made = Made::new()?;
                let library = made.0.join("a.so");
                let ways = [STATIC, SHARED, WITHOUT_ITS_HEADERS, GNUS];
                let ways = &ways[..ways.len() - usize::from(of_llvms.is_some())];
                let mut found = None;
                for way in ways {
                    if links(cc, args, needed, way, &library)? {
                        found = Some(*way);
                        break;
                    }
                }
                found
            }
        };
        match found {
            Some(it) => {
                // (a program with `-static` finds the archives by itself, and has nothing else)
                let is_static = args.iter().any(|a| a == "-static" || a == "-static-pie");
                let it = it
                    .iter()
                    .filter(|a| !(is_static && a.starts_with("-Wl,-B")));
                self.more.extend(it.map(|a| a.to_string()));
            }
            None if of_llvms.is_some() => {
                use slean_base::install::{Tool, how};
                let how = how(&[Tool::Libcxx]);
                self.no_library = Some(format!(
                    "C++ code of this link was compiled with LLVM's C++ library (`-stdlib=libc++`): it calls `{needed}`, and `{cc}` \
                     finds no such library here. Stock Lean's toolchain brings one, slean's uses the system's. Install it: {how}."
                ));
            }
            None => {}
        }
        Ok(())
    }

    /// `args` with what they're owed: where Lean's own flags begin, whose libraries have functions of the same names as a package's
    /// can have (CaDiCaL's), and which GNU `ld` would take from there.
    pub fn put_into(&self, args: &mut Vec<String>, lean_lib: &Path) {
        let is_leans = |dir: &str| Path::new(dir) == lean_lib;
        let begin = |i: &usize| match args[*i].strip_prefix("-L") {
            Some("") => args.get(i + 1).is_some_and(|dir| is_leans(dir)),
            Some(dir) => is_leans(dir),
            None => false,
        };
        let at = (0..args.len()).rev().find(begin).unwrap_or(args.len());
        args.splice(at..at, self.more.iter().cloned());
    }

    /// What's to be said besides when the link doesn't end well.
    pub fn when_it_fails(&self) -> Option<&str> {
        self.no_library.as_deref()
    }

    /// The command ended well. But linkers make a shared library that lacks a function without a word: it ends the process at the
    /// first call, or calls another function of that name. Such a one goes.
    pub fn made(&self) -> Result<(), String> {
        let wrong = self.wrong().unwrap_or_else(Some);
        match (wrong, &self.library) {
            (Some(why), Some(library)) => {
                let _ = std::fs::remove_file(library);
                Err(why)
            }
            _ => Ok(()),
        }
    }

    /// What's wrong with the shared library that was made. An error where that can't be found out.
    fn wrong(&self) -> Result<Option<String>, String> {
        let Some(path) = self.library.as_ref() else {
            return Ok(None);
        };
        let Loaded::Shared(unit, _) = super::load(path) else {
            return Ok(None);
        };
        let is_llvms = |s: &str| whose(s) == Some(Whose::Llvms);
        let lacks = |s: &&str| self.offered.contains(*s) || is_llvms(s);
        let mut lacking: BTreeSet<&str> = (unit.undefined.iter().map(String::as_str))
            .filter(lacks)
            .collect();
        if lacking.is_empty() {
            return Ok(None);
        }
        // (a library of the system's, which the link names before the archive, can have it. Lean's own can too, but there it's
        // another function than the archive's.)
        let not_leans = |l: &&String| !l.starts_with("libleanshared");
        for needed in super::loads(path).0.iter().filter(not_leans) {
            let found = found(&self.cc, &self.dirs, needed)?;
            let Some(Loaded::Shared(unit, _)) = found.map(|file| super::load(&file)) else {
                return Ok(None);
            };
            lacking.retain(|s| !unit.defined.contains(*s));
        }
        let said = |lacking: &[&str]| {
            let some = lacking
                .iter()
                .take(5)
                .copied()
                .collect::<Vec<_>>()
                .join(", ");
            format!("{} function(s): {some}", lacking.len())
        };
        let (llvms, archives): (Vec<&str>, Vec<&str>) =
            lacking.into_iter().partition(|s| is_llvms(s));
        let file = path.display();
        if !archives.is_empty() {
            let said = said(&archives);
            return Ok(Some(format!(
                "{file}: the linker left out what an archive of this link has, {said}"
            )));
        }
        let of_the_library = || {
            let said = said(&llvms);
            format!(
                "{file}: LLVM's C++ library on this host lacks what the C++ code of this link calls. It was compiled with another \
                 version of it. It lacks {said}"
            )
        };
        let says = || self.no_library.clone().unwrap_or_else(of_the_library);
        Ok((!llvms.is_empty()).then(says))
    }
}

/// The file `name` of a library, in one of the directories `dirs` or where `cc` finds it. An error where the compiler can't be asked.
pub fn found(cc: &str, dirs: &[PathBuf], name: &str) -> Result<Option<PathBuf>, String> {
    let named = dirs.iter().map(|d| d.join(name)).find(|p| p.is_file());
    if named.is_some() {
        return Ok(named);
    }
    let mut asked = std::process::Command::new(cc);
    let says = slean_base::asked::answer(asked.arg(format!("-print-file-name={name}")))?;
    let file = PathBuf::from(String::from_utf8_lossy(&says.stdout).trim());
    Ok(file.is_absolute().then_some(file))
}

/// Whether `cc` links a library that needs the function `name` with `way`, and with what `args` say of the linker and of where
/// libraries are. An error where it can't be asked.
fn links(cc: &str, args: &[String], name: &str, way: &[&str], out: &Path) -> Result<bool, String> {
    let mut asked = std::process::Command::new(cc);
    asked.args(["-shared", "-fPIC", "-nostdlib", "-o"]).arg(out);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if ["-L", "-B", "--sysroot"].contains(&a.as_str()) {
            asked.arg(a).args(it.next());
        } else if ["-L", "-B", "-fuse-ld", "--ld-path", "--sysroot"]
            .iter()
            .any(|o| a.starts_with(o))
        {
            asked.arg(a);
        }
    }
    // (an empty source: gold ends in the middle without an object of the link's own. And what's kept for each thread, which an
    // archive that wasn't made for a shared library has in another way.)
    asked.args(["-x", "c", "/dev/null", "-x", "none"]);
    asked
        .args([&format!("-Wl,-u,{name}"), "-Wl,-u,__cxa_get_globals"])
        .args(way);
    Ok(slean_base::asked::answer(&mut asked)?.status.success())
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::super::{link_inputs, symbols};
    use super::*;

    /// Files made of C by the system's compiler, in a directory of their own.
    struct Files(Made);

    impl Files {
        fn new() -> Files {
            Files(Made::new().unwrap())
        }

        fn at(&self, name: &str) -> String {
            self.0.0.join(name).display().to_string()
        }

        fn run(&self, program: &str, args: &[&str]) {
            let ran = std::process::Command::new(program)
                .args(args)
                .current_dir(&self.0.0)
                .output();
            let ran = ran.unwrap();
            assert!(
                ran.status.success(),
                "{program} {args:?}: {}",
                String::from_utf8_lossy(&ran.stderr)
            );
        }

        fn object(&self, name: &str, c: &str) -> String {
            let source = self.at("source.c");
            std::fs::write(&source, c).unwrap();
            let object = self.at(name);
            self.run("cc", &["-fPIC", "-c", &source, "-o", &object]);
            object
        }

        fn archive(&self, name: &str, c: &str) -> String {
            let object = self.object(&format!("{name}.o"), c);
            let archive = self.at(name);
            self.run("ar", &["rcs", &archive, &object]);
            archive
        }
    }

    fn owed(args: &[&str], library: Option<PathBuf>) -> Owed {
        let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
        let link = link_inputs(&args, Path::new("/t/lib/lean"), library.is_none());
        let loaded = link.load();
        let all = symbols(&link, &loaded);
        Owed::of("cc", &args, (&link, &loaded, &all), library).unwrap()
    }

    /// spec 035 FR44: a link's archives are named again only where one of them is named before what calls it, and before Lean's own
    /// flags, whose libraries can have a function of that name too.
    #[test]
    fn an_archive_named_too_early_is_named_again() {
        let files = Files::new();
        let calls = files.archive("libcalls.a", "int f(void); int main(void) { return f(); }");
        let has = files.archive("libhas.a", "int f(void) { return 7; }");
        let group = [
            "-Wl,--push-state,--as-needed,--start-group",
            "-Wl,--end-group,--pop-state",
        ];
        let again = [group[0], &has, &calls, group[1]];
        assert_eq!(owed(&[&has, &calls], None).more, again);
        assert!(owed(&[&calls, &has], None).more.is_empty());
        let grouped = ["-Wl,--start-group", &has, &calls, "-Wl,--end-group"];
        assert!(owed(&grouped, None).more.is_empty());
        let mut args = ["-o", "p", &has, &calls, "-L", "/t/lib/lean", "-lleanshared"]
            .map(String::from)
            .to_vec();
        owed(&[&has, &calls], None).put_into(&mut args, Path::new("/t/lib/lean"));
        assert_eq!(args[4..8], again);
        assert_eq!(args[8..], ["-L", "/t/lib/lean", "-lleanshared"]);
    }

    /// spec 035 FR44: a shared library that's named before what calls it is named again, too, for a compiler whose linker leaves such a one
    /// out, as Ubuntu's does; and one of the system's, which nobody reads, where a file stands after it. A program links with these by such
    /// a compiler as by one that doesn't, and one that nothing calls isn't added.
    #[test]
    fn a_shared_library_named_too_early_is_named_again() {
        let files = Files::new();
        let calls = files.archive(
            "libcalls.a",
            "int f(void); double cos(double); int main(int n, char **a) { return f() - 7 + (cos(n) > 2); }",
        );
        for (name, c) in [
            ("has", "int f(void) { return 7; }"),
            ("idle", "int g(void) { return 7; }"),
        ] {
            let object = files.object(&format!("{name}.o"), c);
            files.run("cc", &["-shared", "-o", &format!("lib{name}.so"), &object]);
        }
        let dir = format!("-L{}", files.0.0.display());
        let one = ["-Wl,--push-state,--as-needed", "-Wl,--pop-state"];
        assert_eq!(owed(&["-lm", &calls], None).more, [one[0], "-lm", one[1]]);
        assert_eq!(
            owed(&["-l:libm.so.6", &calls], None).more,
            [one[0], "-l:libm.so.6", one[1]]
        );
        for right in [
            &[&*dir, &calls, "-lhas"][..],
            &[&*calls, "-lm"],
            &["-lm", &calls, "-lm"],
            // (it would be in the program twice)
            &["-l:one.o", &calls],
        ] {
            assert!(owed(right, None).more.is_empty(), "{right:?}");
        }
        let early = [&*dir, "-lidle", "-lm", "-lhas", &calls];
        let more = owed(&early, None).more;
        let more: Vec<&str> = more.iter().map(String::as_str).collect();
        assert_eq!(
            more[1..more.len() - 1],
            ["-l:libidle.so", "-lm", "-l:libhas.so", &calls]
        );
        for as_needed in ["-Wl,--as-needed", "-Wl,--no-as-needed"] {
            files.run("cc", &[&[as_needed, "-o", "p"][..], &early, &more].concat());
            let (needed, _) = super::super::loads(&files.0.0.join("p"));
            let has = |name: &str| needed.iter().any(|n| n.starts_with(name));
            let all = [has("libhas"), has("libm."), has("libidle")];
            let idle = as_needed.contains("no-");
            assert_eq!(all, [true, true, idle], "{as_needed}: {needed:?}");
        }
        // An archive that a shared library behind it needs, which nothing calls: one compiler's linker keeps that library, and the other doesn't.
        let has = files.archive("libbelow.a", "int below(void) { return 1; }");
        let object = files.object(
            "over.o",
            "int below(void); int over(void) { return below(); }",
        );
        files.run("cc", &["-shared", "-o", "libover.so", &object]);
        let main = files.object("main.o", "int main(void) { return 0; }");
        let args = [&*main, &has, &dir, "-lover"];
        let more = owed(&args, None).more;
        assert_eq!(
            more[1..more.len() - 1],
            [has.clone(), "-l:libover.so".to_string()]
        );
        for as_needed in ["-Wl,--as-needed", "-Wl,--no-as-needed"] {
            let more: Vec<&str> = more.iter().map(String::as_str).collect();
            files.run("cc", &[&[as_needed, "-o", "r"][..], &args, &more].concat());
        }
        // (as they were, a compiler like Ubuntu's leaves them out)
        let args = [&["-Wl,--as-needed", "-o", "q"][..], &early].concat();
        let ran = std::process::Command::new("cc")
            .args(args)
            .current_dir(&files.0.0)
            .output()
            .unwrap();
        assert!(!ran.status.success());
    }

    /// spec 035 FR44: a shared library that lacks a function which an archive of its link has is an error, but not where a library
    /// that it loads has the function.
    #[test]
    fn a_library_without_a_function_of_its_archives_is_wrong() {
        let files = Files::new();
        let calls = files.object("calls.o", "int f(void); int g(void) { return f(); }");
        let has = files.archive("libhas.a", "int f(void) { return 7; }");
        let library = files.at("l.so");
        let made = || owed(&[&calls, &has], Some(PathBuf::from(&library)));
        files.run("cc", &["-shared", "-o", &library, &calls, &has]);
        assert_eq!(made().made(), Ok(()));
        files.run("cc", &["-shared", "-o", &library, &calls]);
        let says = made().made().unwrap_err();
        assert!(!Path::new(&library).exists());
        assert!(
            says.ends_with(
                "the linker left out what an archive of this link has, 1 function(s): f"
            ),
            "{says}"
        );
        let maths = files.archive("libmaths.a", "double cos(double x) { return x; }");
        let calls = files.object(
            "cosine.o",
            "double cos(double); double h(double x) { return cos(x); }",
        );
        files.run(
            "cc",
            &["-shared", "-fno-builtin", "-o", &library, &calls, "-lm"],
        );
        let mut maths = owed(&[&calls, "-lm", &maths], Some(PathBuf::from(&library)));
        assert_eq!(maths.wrong(), Ok(None));
        // (a compiler that doesn't get to say where such a library is: nobody knows whether this one is right)
        let killed = files.at("killed");
        std::fs::write(&killed, "#!/bin/sh\nkill -9 $$\n").unwrap();
        files.run("chmod", &["755", &killed]);
        maths.cc = killed;
        let says = maths.made().unwrap_err();
        assert!(
            says.contains("was ended by a signal (exit code 137)"),
            "{says}"
        );
        assert!(!Path::new(&library).exists());
    }

    /// spec 035 FR44: a program and a library get the C++ library that their code calls, unless the package names one, and unless
    /// it's GNU's own. (The libraries here are made for it, so that it's the same on every host.)
    #[test]
    fn a_link_gets_the_cxx_library_that_its_code_calls() {
        let files = Files::new();
        files.archive(
            "libc++.a",
            "void _ZNSt3__15mutex4lockEv(void) {} void *_Znwm(unsigned long n) { return 0; }",
        );
        files.archive("libc++abi.a", "void *__cxa_get_globals(void) { return 0; }");
        let calls = |name: &str, functions: &[&str]| {
            let all: Vec<String> = functions
                .iter()
                .map(|f| format!("extern void {f}(void); {f}();"))
                .collect();
            files.object(
                name,
                &format!("int main(void) {{ {} return 0; }}", all.join(" ")),
            )
        };
        let llvms = calls("llvms.o", &["_ZNSt3__15mutex4lockEv", "_Znwm"]);
        let any = calls("any.o", &["_Znwm"]);
        let gnus = calls(
            "gnus.o",
            &["_Znwm", "_ZNSt7__cxx1112basic_stringIcE4sizeEv"],
        );
        let none = calls("none.o", &["__cxa_atexit"]);
        let dir = format!("-L{}", files.0.0.display());
        let library = || Some(PathBuf::from("l.so"));
        for code in [&llvms, &any] {
            for library in [None, library()] {
                let owed = owed(&[code, &dir], library);
                assert_eq!(
                    owed.more[..4],
                    ["-Wl,-Bstatic", "-lc++", "-lc++abi", "-Wl,-Bdynamic"]
                );
                assert_eq!(owed.when_it_fails(), None);
            }
            assert!(owed(&[code, &dir, "-lc++"], None).more.is_empty());
        }
        assert!(owed(&[&any, &dir, "-lstdc++"], None).more.is_empty());
        assert!(owed(&[&gnus, &dir], None).more.is_empty());
        assert!(owed(&[&none, &dir], None).more.is_empty());
    }

    /// spec 035 FR44: which names of a C++ compiler's say that a link needs a C++ library, and whose. (A package's own function can
    /// have a class of the library's in its name.)
    #[test]
    fn a_name_says_whose_library_it_is_of() {
        let all = |of: Option<Whose>, names: &str| {
            for name in names.split_whitespace() {
                assert_eq!(whose(name), of, "{name}");
            }
        };
        all(
            Some(Whose::Llvms),
            "_ZNSt3__15mutex4lockEv _ZNKSt3__16locale4nameEv _ZTVNSt3__18ios_baseE _ZGVNSt3__15ctypeIcE2idE _ZNSt13exception_ptrD1Ev \
             _ZNKSt19bad_optional_access4whatEv _ZSt17rethrow_exceptionSt13exception_ptr _ZNSt9bad_allocC1Ev \
             _ZNSt13runtime_errorC1ERKNSt3__112basic_stringIcNS0_11char_traitsIcEENS0_9allocatorIcEEEE",
        );
        all(
            Some(Whose::Gnus),
            "_ZNSt7__cxx1112basic_stringIcE4sizeEv _ZN9__gnu_cxx27__verbose_terminate_handlerEv _ZSt20__throw_length_errorPKc \
             _ZSt4cout _ZNSo5writeEPKcl _ZNKSs4sizeEv _ZNSt6thread4joinEv _ZTVSt9basic_iosIcSt11char_traitsIcEE \
             _ZNSt15__exception_ptr13exception_ptrD1Ev _ZSt17rethrow_exceptionNSt15__exception_ptr13exception_ptrE \
             _ZNSt12out_of_rangeC1EPKc _ZNKSt9type_infoeqERKS_ \
             _ZNSt13runtime_errorC1ERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE",
        );
        all(
            Some(Whose::Anyones),
            "_Znwm _ZnwmSt11align_val_t _ZdlPvm _ZTIj _ZTIPKc _ZTIDn _ZTISt9exception _ZTVN10__cxxabiv117__class_type_infoE \
             _ZNSt9exceptionD2Ev _ZNKSt9exception4whatEv _ZSt9terminatev _ZSt7nothrow __cxa_guard_acquire __gxx_personality_v0 \
             _ZNSt13runtime_errorC1EPKc _ZNSt12out_of_rangeD1Ev _ZTVSt12out_of_range",
        );
        all(
            None,
            "_ZTI5Shape _ZTIN3geo5ShapeE _ZN7CaDiCaL4dateEv __cxa_atexit malloc St3__1 _Z3sumRKNSt3__16vectorIiNS_9allocatorIiEEEE \
             _ZN3geo4nameERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE",
        );
    }
}
