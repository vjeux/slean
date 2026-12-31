//! A command of a C compiler's driver, as gcc's and clang's read it: which of its arguments are files, which of those are
//! compiled and in what language, and whether it links a program.

use std::ops::Range;
use std::path::{Path, PathBuf};

/// The options whose value is the argument after them, where it isn't in the same one, as gcc 14 and clang 23 say of each that
/// they have for C: any other argument after it is a file to them. No such value is one that's compiled or linked, but for
/// `-force_load`'s.
const TAKE_NEXT: &str = "\
    --analyzer-output --assert --config --define-macro --dumpbase --dumpbase-ext --dumpdir --entry --for-assembler \
    --for-linker --force-link --imacros --include --include-directory --include-directory-after --include-prefix \
    --include-with-prefix --include-with-prefix-after --include-with-prefix-before --language --library-directory \
    --output --param --prefix --serialize-diagnostics --specs --sysroot --undefine-macro --vfsoverlay -A -B -D -F \
    -G -I -L -MF -MJ -MQ -MT -T -Tbss -Tdata -Ttext -U -V -Xanalyzer -Xassembler -Xclang -Xclangas \
    -Xcuda-fatbinary -Xcuda-ptxas -Xlinker -Xoffload-compiler -Xoffload-linker -Xopenmp-target -Xpreprocessor \
    -alias_list -allowable_client -arch -aux-info -b -bundle_loader -ccc-gcc-name -ccc-install-dir -client_name \
    -compatibility_version -current_version -cxx-isystem -darwin-target-variant -darwin-target-variant-triple \
    -dependency-dot -dependency-file -dsym-dir -dumpbase -dumpbase-ext -dumpdir -dylib_file -e \
    -exported_symbols_list -fdebug-compilation-dir -filelist -fmodules-user-build-path -force_load -framework \
    -ftrapv-handler -gen-cdb-fragment-path -iapinotes-modules -idirafter -iframework -iframeworkwithsysroot \
    -image_base -imacros -imultilib -include -include-pch -init -install_name -iprefix -iquote -isysroot -isystem \
    -isystem-after -ivfsoverlay -iwithprefix -iwithprefixbefore -iwithsysroot -l -lazy_framework -lazy_library \
    -mllvm -mmlir -module-dependency-dir -mthread-model -multiply_defined -multiply_defined_unused -o \
    -pagezero_size -read_only_relocs -reexport_framework -reexport_library -resource-dir -rpath -seg1addr \
    -seg_addr_table -seg_addr_table_filename -segs_read_only_addr -segs_read_write_addr -serialize-diagnostics \
    -specs -stdlib++-isystem -sub_library -sub_umbrella -target -u -umbrella -undefined -unexported_symbols_list \
    -vfsoverlay -weak_framework -weak_library -weak_reference_mismatches -working-directory -wrapper -x -z";

/// The options with which no program is linked: the command ends before, or links something else.
const NO_PROGRAM: &[&str] = &[
    "-###",
    "--analyze",
    "--assemble",
    "--compile",
    "--dependencies",
    "--precompile",
    "--preprocess",
    "--shared",
    "--user-dependencies",
    "-E",
    "-M",
    "-MM",
    "-S",
    "-bundle",
    "-c",
    "-dynamiclib",
    "-emit-ast",
    "-fsyntax-only",
    "-r",
    "-shared",
];

/// The options that ask the compiler something: it answers and links nothing, whatever else the command says. (Each was asked of gcc 14 and clang 23, with an object to link: one that either of them links in spite of it, as clang does
/// with `-dumpfullversion`, isn't here. And `-v` alone asks nothing: stock Lean's `leanc` links `leanexport` then.)
const ASKS: &[&str] = &[
    "--help",
    "--help-hidden",
    "--version",
    "-dumpmachine",
    "-dumpspecs",
    "-dumpversion",
    "-help",
];

/// The same of those that begin with `-print-` or `--print-`: how each goes on.
const ASKS_TO_PRINT: &[&str] = &[
    "effective-triple",
    "libgcc-file-name",
    "multi-directory",
    "multi-lib",
    "multi-os-directory",
    "multiarch",
    "resource-dir",
    "runtime-dir",
    "search-dirs",
    "supported-cpus",
    "sysroot",
    "target-triple",
    "targets",
];

/// Whether the option asks the compiler something ([`ASKS`]).
fn asks(option: &str) -> bool {
    let to_print = option
        .strip_prefix("-print-")
        .or_else(|| option.strip_prefix("--print-"));
    match to_print {
        Some(what) => {
            let names_it = |of: &str| what.starts_with(of);
            ASKS_TO_PRINT.contains(&what) || names_it("file-name=") || names_it("prog-name=")
        }
        None => ASKS.contains(&option) || option.starts_with("--help="),
    }
}

/// How the options begin with which a compiler writes or reads more than an object, under names that it makes of the whole
/// command's (the files a source includes, the temporary files, what a debugger or a profiler reads), says what it runs, or
/// writes an object that only the linker of its kind can read.
const WRITE_MORE: &[&str] = &[
    "--coverage",
    "--save-",
    "--verbose",
    "--write-",
    "-M",
    "-coverage",
    "-fbranch-probabilities",
    "-fcallgraph-info",
    "-fdiagnostics-add-output",
    "-fdiagnostics-format",
    "-fdiagnostics-set-output",
    "-fdump-",
    "-flto",
    "-foptimization-record",
    "-fprofile-",
    "-fsave-optimization-record",
    "-fstack-usage",
    "-ftest-coverage",
    "-ftime-trace",
    "-gen-cdb-fragment-path",
    "-grecord-command-line",
    "-gsplit-dwarf",
    "-save-",
    "-v",
];

/// How the options begin that say how one file is made, and nothing of another one or of its name, unless [`WRITE_MORE`] has them. (A `-W`
/// with a comma gives something to another program.)
const OF_ONE_FILE: &[&str] = &[
    "--shared",
    "--sysroot",
    "--target",
    "-D",
    "-I",
    "-L",
    "-O",
    "-U",
    "-W",
    "-ansi",
    "-arch",
    "-c",
    "-dynamiclib",
    "-fPIC",
    "-fPIE",
    "-falign-",
    "-fcf-protection",
    "-fcolor-diagnostics",
    "-fcommon",
    "-fdata-sections",
    "-fdiagnostics-color",
    "-fexceptions",
    "-ffast-math",
    "-ffp-",
    "-ffunction-sections",
    "-finline",
    "-fms-extensions",
    "-fno-",
    "-fomit-frame-pointer",
    "-fopenmp",
    "-fpermissive",
    "-fpic",
    "-fpie",
    "-framework",
    "-frtti",
    "-fsanitize=",
    "-fsigned-char",
    "-fstack-clash-protection",
    "-fstack-protector",
    "-fstrict-",
    "-ftrapv",
    "-funroll-",
    "-funsigned-char",
    "-funwind-tables",
    "-fuse-ld",
    "-fvisibility",
    "-fwrapv",
    "-g",
    "-idirafter",
    "-imacros",
    "-include",
    "-iquote",
    "-isysroot",
    "-isystem",
    "-l",
    "-m32",
    "-m64",
    "-mabi",
    "-maes",
    "-march",
    "-mavx",
    "-mbmi",
    "-mcpu",
    "-mfma",
    "-mfpu",
    "-mmacos-version-min",
    "-mmacosx-version-min",
    "-mno-",
    "-mpclmul",
    "-mpopcnt",
    "-msse",
    "-mtune",
    "-no",
    "-pedantic",
    "-pie",
    "-pipe",
    "-pthread",
    "-rdynamic",
    "-shared",
    "-static",
    "-std",
    "-w",
    "-z",
];

/// And the linker's own.
const OF_ONE_LINK: &[&str] = &[
    "--allow-",
    "--as-needed",
    "--build-id",
    "--disable-new-dtags",
    "--enable-new-dtags",
    "--end-group",
    "--exclude-libs",
    "--export-dynamic",
    "--gc-sections",
    "--hash-style",
    "--icf",
    "--no-",
    "--pop-state",
    "--push-state",
    "--rpath",
    "--soname",
    "--stack",
    "--start-group",
    "--strip-",
    "--undefined",
    "--whole-archive",
    "-(",
    "-)",
    "-B",
    "-L",
    "-O",
    "-dead_strip",
    "-force_load",
    "-headerpad",
    "-install_name",
    "-l",
    "-no_fixup_chains",
    "-rpath",
    "-soname",
    "-strip-",
    "-u",
    "-z",
];

/// How a library's name begins, or a directory's to look in, that a Mac's loader finds by itself: no list of arguments, as any other word with an `@`.
const PLACES: &[&str] = &["@executable_path", "@loader_path", "@rpath"];

/// Those of [`OF_ONE_FILE`] and [`OF_ONE_LINK`] by which something may be in a program that no file of its refers to.
const KEEP: &[&str] = &[
    "--export-dynamic",
    "--no-gc-sections",
    "--undefined",
    "-force_load",
    "-rdynamic",
    "-u",
];

/// How the options begin that are the linker's alone: clang says of each that it didn't use it, where it links nothing.
const LINK: &[&str] = &[
    "--shared",
    "-L",
    "-Wl,",
    "-Xlinker",
    "-dynamiclib",
    "-fuse-ld",
    "-l",
    "-rdynamic",
    "-shared",
];

/// How the options begin that say which linker links, or where the driver finds one, and the linker's own that give it a script.
const NAME_A_LINKER: &[&str] = &[
    "--ld-path",
    "--prefix",
    "--specs",
    "-B",
    "-T",
    "-fuse-ld",
    "-specs",
];
const GIVE_A_SCRIPT: &[&str] = &[
    "--default-script",
    "--script",
    "-T",
    "-dT",
    "-default-script",
    "-script",
];

/// The endings of the names that say that a file is compiled; one of any other name is the linker's.
const SOURCES: &[&str] = &[
    "C", "CPP", "M", "S", "bc", "c", "c++", "cc", "cp", "cpp", "cxx", "i", "ii", "ll", "m", "mi",
    "mii", "mm", "s", "sx",
];

/// `args`, with those of its response files (`@file`) in the place of each, and of the ones that these name. One that isn't
/// there is an argument as any other.
pub fn expanded(args: &[String]) -> Vec<String> {
    let mut all = Vec::new();
    let mut left: Vec<String> = args.iter().rev().cloned().collect();
    // (a file can name itself, which gcc gives up on after as many)
    let mut files = 2000;
    while let Some(a) = left.pop() {
        let file = a.strip_prefix('@').filter(|_| files > 0);
        match file.and_then(|f| std::fs::read_to_string(f).ok()) {
            Some(text) => {
                files -= 1;
                left.extend(slean_base::response::split(&text).into_iter().rev());
            }
            None => all.push(a),
        }
    }
    all
}

/// What an argument is to the driver, with the value that it takes.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Part<'a> {
    /// `-x`: the files after it are in this language, whatever their names say, but after `none`.
    Language(&'a str),
    /// `-o`: what's written.
    Output(&'a str),
    /// A file, `-` for standard input.
    File(&'a str),
    /// Any other option.
    Option(&'a str),
}

/// A file that a command compiles.
#[derive(Clone, Debug, PartialEq)]
pub struct Source {
    /// Its place among the arguments.
    pub at: usize,
    /// The language that `-x` says it's in, if one does.
    pub language: Option<String>,
}

/// A command's arguments, read.
pub struct Command<'a> {
    args: &'a [String],
    /// Each part, with the arguments that it is.
    parts: Vec<(Range<usize>, Part<'a>)>,
}

impl<'a> Command<'a> {
    pub fn read(args: &'a [String]) -> Command<'a> {
        let mut parts = Vec::new();
        let mut at = 0;
        while let Some(a) = args.get(at) {
            let after = args.len().min(at + 1 + values_after(a));
            let next = args[at + 1..after].first().map(String::as_str);
            let value = |short: &str, long: &str| match a.strip_prefix(short) {
                Some("") => next,
                None if a == long => next,
                None => a.strip_prefix(long)?.strip_prefix('='),
                value => value,
            };
            let part = if !a.starts_with('-') || a == "-" {
                Part::File(a)
            } else if let Some(language) = value("-x", "--language") {
                Part::Language(language)
            } else if let Some(file) = value("-o", "--output") {
                Part::Output(file)
            } else {
                Part::Option(a)
            };
            parts.push((at..after, part));
            at = after;
        }
        Command { args, parts }
    }

    /// Whether it links a program.
    pub fn links_a_program(&self) -> bool {
        !self.has(|o| NO_PROGRAM.contains(&o) || asks(o))
    }

    /// Whether it links a shared library.
    pub fn links_a_library(&self) -> bool {
        const LIBRARY: [&str; 3] = ["--shared", "-dynamiclib", "-shared"];
        let links_none = |o: &str| NO_PROGRAM.contains(&o) && !LIBRARY.contains(&o) || asks(o);
        self.has(|o| LIBRARY.contains(&o)) && !self.has(links_none)
    }

    /// Whether one of its sources is C++.
    pub fn has_cxx(&self) -> bool {
        const CXX: [&str; 9] = ["C", "CPP", "c++", "cc", "cp", "cpp", "cxx", "ii", "mm"];
        self.sources().iter().any(|s| match &s.language {
            Some(language) => language.contains("c++"),
            None => {
                let ending = Path::new(&self.args[s.at]).extension();
                ending.is_some_and(|e| CXX.iter().any(|c| e == *c))
            }
        })
    }

    /// Whether an option says which linker links the program, or gives that one a script.
    pub fn names_a_linker(&self) -> bool {
        let begins = |o: &str, with: &[&str]| with.iter().any(|w| o.starts_with(w));
        self.parts.iter().any(|(at, part)| match part {
            Part::Option("-Xlinker") => begins(&self.args[at.end - 1], GIVE_A_SCRIPT),
            Part::Option(o) => match o.strip_prefix("-Wl,") {
                Some(of_the_linker) => of_the_linker.split(',').any(|o| begins(o, GIVE_A_SCRIPT)),
                None => begins(o, NAME_A_LINKER),
            },
            _ => false,
        })
    }

    /// Whether the compiler makes more of a source than an object that everybody can read.
    pub fn writes_more(&self) -> bool {
        self.has(writes_more) || self.has_a_debuggers_file()
    }

    /// Whether the compiler has the debugger's file made beside what it links, of the objects that it made itself: a Mac's does.
    fn has_a_debuggers_file(&self) -> bool {
        let links = self.links_a_program() || self.links_a_library();
        cfg!(target_vendor = "apple")
            && links
            && self.has(|o| o.starts_with("-g"))
            && !self.sources().is_empty()
    }

    /// Whether it makes its file and nothing else, reads no other by that file's name, and tells nobody of it, so that it may have
    /// another name meanwhile. An option that nobody has looked at says that it doesn't.
    pub fn is_of_one_file(&self) -> bool {
        let names_it = |(_, part): &(_, Part)| matches!(part, Part::Output(_));
        self.has_only_known(&[]) && !self.has_a_debuggers_file() && !self.parts.iter().any(names_it)
    }

    /// Whether the linker throws out what nothing in the program refers to, and nothing else has a say in what stays. An option that nobody
    /// has looked at has one.
    pub fn throws_out_the_unused(&self) -> bool {
        let of_the_linker = self.args.iter().filter_map(|a| a.strip_prefix("-Wl,"));
        let mut options = of_the_linker.flat_map(|a| a.split(','));
        options.any(|o| o == "--gc-sections") && self.has_only_known(KEEP)
    }

    /// Whether each of its options is one that [`OF_ONE_FILE`] or [`OF_ONE_LINK`] has, and none begins as one of `but` does.
    fn has_only_known(&self, but: &[&str]) -> bool {
        let begins = |o: &str, with: &[&str]| with.iter().any(|w| o.starts_with(w));
        // (what doesn't begin with a dash is a file, or the value of the one before)
        let of_a_link = |o: &str| match o.starts_with('-') {
            true => (o == "-s" || begins(o, OF_ONE_LINK)) && !begins(o, but),
            false => !o.starts_with('@') || PLACES.iter().any(|p| o.starts_with(p)),
        };
        let of_a_file = |o: &str| begins(o, OF_ONE_FILE) && !writes_more(o) && !begins(o, but);
        self.parts.iter().all(|(at, part)| match part {
            Part::Option("-Xlinker") => at.len() == 2 && of_a_link(&self.args[at.end - 1]),
            Part::Option(o) => match (o.strip_prefix("-Wl,"), o.starts_with("-W")) {
                (Some(of_the_linker), _) => of_the_linker.split(',').all(of_a_link),
                (None, true) => !o.contains(','),
                (None, false) => *o == "-s" || of_a_file(o),
            },
            Part::Output(_) | Part::Language(_) | Part::File(_) => true,
        })
    }

    /// Whether a file named after its arguments is read as a source, in the language that the last `-x` says, whatever its name.
    pub fn ends_in_a_language(&self) -> bool {
        let languages = self.parts.iter().filter_map(|(_, part)| match part {
            Part::Language(l) => Some(*l),
            _ => None,
        });
        languages.last().is_some_and(|l| l != "none")
    }

    fn has(&self, is: impl Fn(&str) -> bool) -> bool {
        let is = |(_, part): &(_, Part)| matches!(part, Part::Option(o) if is(o));
        self.parts.iter().any(is)
    }

    /// The program that it writes.
    pub fn writes(&self) -> PathBuf {
        let mut named = self.parts.iter().rev().filter_map(|(_, part)| match part {
            Part::Output(file) => Some(*file),
            _ => None,
        });
        let unnamed = if cfg!(windows) { "a.exe" } else { "a.out" };
        PathBuf::from(named.next().unwrap_or(unnamed))
    }

    /// The files that it compiles, in its order.
    pub fn sources(&self) -> Vec<Source> {
        let mut language = None;
        let mut sources = Vec::new();
        for (at, part) in &self.parts {
            match part {
                Part::Language(l) => language = Some(*l).filter(|l| *l != "none"),
                Part::File(file) => {
                    let ending = Path::new(file).extension().and_then(|e| e.to_str());
                    if language.is_some() || ending.is_some_and(|e| SOURCES.contains(&e)) {
                        sources.push(Source {
                            at: at.start,
                            language: language.map(String::from),
                        });
                    }
                }
                _ => {}
            }
        }
        sources
    }

    /// The options that `is` holds of, each with its value.
    fn options(&self, is: impl Fn(&str) -> bool) -> Vec<String> {
        let options = self.parts.iter().filter_map(|(at, part)| match part {
            Part::Option(o) if is(o) => Some(&self.args[at.clone()]),
            _ => None,
        });
        options.collect::<Vec<_>>().concat()
    }

    /// Its options but for the libraries and what's the linker's own: what any program is linked with as this command links.
    pub fn of_any_link(&self) -> Vec<String> {
        const NOT: &[&str] = &["--shared", "-Wl,", "-Xlinker", "-l", "-rdynamic", "-shared"];
        self.options(|o| !writes_more(o) && !NOT.iter().any(|l| o.starts_with(l)))
    }

    /// spec 035 FR41: what tells the compiler of its sources where the toolchain's `lean/lean.h` is, in `include`. Stock Lean's line names
    /// the toolchain as the system's root (`--sysroot`), whose `include` its compiler searches, last. Nothing where the command compiles
    /// none, or names that directory or `root`, the toolchain's, itself; nor where it leaves the system's out (`-nostdinc`): there they go
    /// without it, too.
    pub fn includes(&self, root: &Path) -> Vec<String> {
        const NONE: [&str; 3] = ["--no-standard-includes", "-nostdinc", "-nostdlibinc"];
        let include = root.join("include").display().to_string();
        let root = root.display().to_string();
        let names = |a: &String| {
            let value = |o: &str| a.strip_prefix(o).unwrap_or(a);
            value("-I") == include || value("--sysroot=") == root
        };
        let has_it = self.has(|o| NONE.contains(&o)) || self.args.iter().any(names);
        match self.sources().is_empty() || has_it {
            true => Vec::new(),
            false => vec!["-idirafter".to_string(), include],
        }
    }

    /// The arguments that compile `source` to `object`, with `more` ([`Command::includes`]), and nothing else ([`Command::writes_more`]).
    pub fn compiles(&self, source: &Source, object: &Path, more: &[String]) -> Vec<String> {
        let mut args = self.options(|o| !writes_more(o) && !LINK.iter().any(|l| o.starts_with(l)));
        args.extend_from_slice(more);
        if let Some(language) = &source.language {
            args.extend(["-x".to_string(), language.clone()]);
        }
        args.extend(["-c".to_string(), self.args[source.at].clone()]);
        args.extend(["-o".to_string(), object.display().to_string()]);
        args
    }

    /// The command with `objects` in the places of its `sources`.
    pub fn of_objects(&self, sources: &[Source], objects: &[PathBuf]) -> Vec<String> {
        let mut args = Vec::new();
        for (at, part) in &self.parts {
            match sources.iter().position(|s| s.at == at.start) {
                Some(i) => args.push(objects[i].display().to_string()),
                None if matches!(part, Part::Language(_)) => {}
                None => args.extend_from_slice(&self.args[at.clone()]),
            }
        }
        args
    }
}

fn writes_more(option: &str) -> bool {
    WRITE_MORE.iter().any(|o| option.starts_with(o))
}

/// How many of the arguments after the option `option` are its value.
pub fn values_after(option: &str) -> usize {
    match option {
        "-sectalign" | "-sectcreate" | "-sectorder" | "-segcreate" | "-segprot" => 3,
        "-sectobjectsymbols" | "-segaddr" => 2,
        _ if option.starts_with("-Xarch_") => 1,
        _ => usize::from(TAKE_NEXT.split(' ').any(|o| o == option)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn strs(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    /// spec 035 FR41: the files that a command compiles are those whose names say so, or `-x` does until another one; an
    /// option's value is none of them, whatever its name.
    #[test]
    fn a_command_compiles_what_its_name_or_an_option_says() {
        let sources = |args: &[&str]| {
            let args = strs(args);
            let named = |s: Source| (args[s.at].clone(), s.language);
            let sources = Command::read(&args).sources();
            sources.into_iter().map(named).collect::<Vec<_>>()
        };
        let by_name = |v: &[&str]| -> Vec<(String, Option<String>)> {
            v.iter().map(|s| (s.to_string(), None)).collect()
        };
        assert_eq!(
            sources(&[
                "a.c", "b.o", "-O2", "d/b.S", "x.cpp", "y.ld", "libz.a", "n.C"
            ]),
            by_name(&["a.c", "d/b.S", "x.cpp", "n.C"])
        );
        assert_eq!(
            sources(&[
                "-include", "p.c", "-D", "q.c", "-o", "o.c", "-Xclang", "r.c", "-lt.c", "s.c"
            ]),
            by_name(&["s.c"])
        );
        // (a Mac's, some with two or three values)
        assert_eq!(
            sources(&[
                "-x",
                "c",
                "-undefined",
                "lookup",
                "-sectcreate",
                "seg",
                "sect",
                "plist",
                "-segaddr",
                "seg",
                "0"
            ]),
            []
        );
        let c = |name: &str| (name.to_string(), Some("c".to_string()));
        assert_eq!(
            sources(&[
                "-x",
                "c",
                "text",
                "b.o",
                "-xnone",
                "b.o",
                "a.c",
                "-xc",
                "-",
                "--language",
                "none",
                "b.o",
                "--language=c",
                "text"
            ]),
            [
                c("text"),
                c("b.o"),
                ("a.c".to_string(), None),
                c("-"),
                c("text")
            ]
        );
    }

    /// spec 035 FR41: which commands link a program, and what it's called.
    #[test]
    fn a_command_links_a_program_unless_an_option_says_otherwise() {
        let links = |args: &[&str]| Command::read(&strs(args)).links_a_program();
        for no in [
            "-c",
            "-S",
            "-E",
            "-M",
            "-MM",
            "-fsyntax-only",
            "-shared",
            "-r",
            "-###",
        ] {
            assert!(!links(&["a.c", no, "-o", "a"]), "{no}");
        }
        assert!(links(&["a.c"]) && links(&["a.c", "-MMD", "-Xlinker", "-r", "-o", "-c"]));
        // (what only asks the compiler something; and what sounds like it, and links all the same)
        for no in [
            "--version",
            "--help",
            "--help=warnings",
            "-dumpmachine",
            "-print-search-dirs",
            "--print-file-name=libc.so",
            "-print-prog-name=ld",
        ] {
            assert!(!links(&[no]) && !links(&["a.o", "-v", no]), "{no}");
            let library = strs(&["a.o", "-shared", no]);
            assert!(!Command::read(&library).links_a_library(), "{no}");
        }
        for yes in ["-v", "-dumpfullversion", "-print-ivar-layout", "-Wl,-v"] {
            assert!(links(&[yes]), "{yes}");
        }
        assert!(links(&["-o", "--version", "-Xlinker", "--help", "a.o"]));
        let library = |args: &[&str]| Command::read(&strs(args)).links_a_library();
        assert!(library(&["a.o", "-shared"]) && library(&["-shared", "a.c", "-o", "-c"]));
        assert!(!library(&["a.o"]) && !library(&["-shared", "-c", "a.c"]));
        let output = |args: &[&str]| Command::read(&strs(args)).writes();
        assert_eq!(output(&["-o", "a", "x.c", "-od/b"]), Path::new("d/b"));
        assert_eq!(output(&["--output", "a", "x.c"]), Path::new("a"));
        assert_eq!(output(&["--output=a", "x.c"]), Path::new("a"));
        let unnamed = if cfg!(windows) { "a.exe" } else { "a.out" };
        assert_eq!(output(&["x.c", "-L", "-o"]), Path::new(unnamed));
    }

    /// spec 035 FR43: what says which linker links a program, and what doesn't.
    #[test]
    fn a_command_names_a_linker_or_gives_it_a_script() {
        let names = |args: &[&str]| Command::read(&strs(args)).names_a_linker();
        for yes in [
            &["a.o", "-fuse-ld=gold"][..],
            &["--ld-path=/x/ld", "a.o"],
            &["-B", "/usr/libexec/mold", "a.o"],
            &["-B/usr/libexec/mold", "a.o"],
            &["-specs=nosys.specs", "a.o"],
            &["-T", "script.ld", "a.o"],
            &["a.o", "-Wl,--gc-sections,-T,script.ld"],
            &["a.o", "-Wl,--script=script.ld"],
            &["a.o", "-Xlinker", "-T", "-Xlinker", "script.ld"],
        ] {
            assert!(names(yes), "{yes:?}");
        }
        assert!(!names(&[
            "a.o",
            "-o",
            "-T",
            "-Wl,-Bstatic",
            "-lm",
            "-Wl,-Bsymbolic,--version-script=v",
            "-Xlinker",
            "-Bdynamic",
            "-Xlinker"
        ]));
    }

    /// spec 035 FR41: a source is compiled with every option of its command but the linker's and those that write files
    /// besides, and the command then has the object in its place.
    #[test]
    fn a_source_is_compiled_with_the_commands_options() {
        let args = strs(&[
            "-O2",
            "-x",
            "c",
            "t",
            "-x",
            "none",
            "-MF",
            "d",
            "-MMD",
            "a.o",
            "-I",
            "i",
            "-o",
            "p",
            "-lm",
            "-L",
            "l",
            "-Wl,-z,now",
            "-Xlinker",
            "-s",
        ]);
        let read = Command::read(&args);
        let sources = read.sources();
        let object = PathBuf::from("0.o");
        assert!(read.writes_more());
        assert_eq!(
            read.compiles(&sources[0], &object, &[]),
            strs(&["-O2", "-I", "i", "-x", "c", "-c", "t", "-o", "0.o"])
        );
        assert_eq!(
            read.of_objects(&sources, &[object]),
            strs(&[
                "-O2",
                "0.o",
                "-MF",
                "d",
                "-MMD",
                "a.o",
                "-I",
                "i",
                "-o",
                "p",
                "-lm",
                "-L",
                "l",
                "-Wl,-z,now",
                "-Xlinker",
                "-s"
            ])
        );
    }

    /// spec 017 FR77: a command that writes or reads another file by its output's name, or writes that name elsewhere, is known by its
    /// options; so is one with an option that nobody has looked at.
    #[test]
    fn a_command_may_go_by_its_outputs_name() {
        let one = |args: &[&str]| Command::read(&strs(args)).is_of_one_file();
        assert!(one(&[
            "-c",
            "a.c",
            "-O3",
            "-DNDEBUG",
            "-I",
            "-MMD",
            "-fPIC",
            "-gdwarf-4"
        ]));
        assert!(one(&[
            "-x",
            "c",
            "-",
            "-Wall",
            "-Wno-unused",
            "-march=native",
            "-s"
        ]));
        assert!(one(&[
            "-shared",
            "-L",
            "l",
            "-lm",
            "-Wl,-rpath,$ORIGIN,-z,now"
        ]));
        // (a Mac's, and Windows')
        assert!(one(&[
            "-dynamiclib",
            "-arch",
            "arm64",
            "-framework",
            "CoreFoundation",
            "-mmacosx-version-min=11.0",
            "-Wl,-undefined,dynamic_lookup",
            "-Wl,-no_fixup_chains,-dead_strip,-force_load,a.a",
            "-Xlinker",
            "-install_name",
            "-Xlinker",
            "@rpath/a.dylib",
            "-Wl,--stack,104857600"
        ]));
        assert!(one(&[
            "-Wl,--start-group",
            "a.a",
            "-Xlinker",
            "-soname",
            "-Xlinker",
            "a.so"
        ]));
        for option in [
            "-MMD",
            "-MF",
            "--coverage",
            "-ftest-coverage",
            "-fprofile-use",
            "-fbranch-probabilities",
            "-gsplit-dwarf",
            "-gen-cdb-fragment-path",
            "-grecord-command-line",
            "-save-temps=obj",
            "-dumpdir",
            "-Wp,-MD,d/x.d",
            "-Wa,-adhlns=x",
            "-Wl,-z,now,-Map=x.map",
            "-Wl,--out-implib,a.dll.a",
            "-Wl,--pdb=",
            "-Wl,--dependency-file=d",
            "-Wl,@others",
            "-Xclang",
            "-Xlinker",
            "-fplugin=x.so",
            "-mllvm",
            "-specs=x",
            "-o",
            "-T",
        ] {
            assert!(!one(&["-O2", "a.c", option]), "{option}");
        }
        assert!(!one(&["-shared", "-Xlinker", "-Map=x", "a.o"]));
        // (what's for the debugger is in the object. A Mac's driver has a file made of the objects that it compiled itself for a link.)
        assert!(one(&["-shared", "-g", "a.o"]) && one(&["-g", "a.o"]));
        let is_alone = !cfg!(target_vendor = "apple");
        assert_eq!(one(&["-shared", "-g", "a.c"]), is_alone);
        assert_eq!(one(&["-g", "a.c", "b.o"]), is_alone);
    }

    /// spec 035 FR41: a response file's arguments stand in its place, those of one that it names too; one that isn't there
    /// is an argument, and one that names itself ends.
    #[test]
    fn response_files_are_read_wherever_they_stand() {
        let d = std::env::temp_dir().join(format!("slean-driver-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let file = |name: &str, args: &[&str]| {
            std::fs::write(d.join(name), slean_base::response::text(args)).unwrap();
            format!("@{}", d.join(name).display())
        };
        let inner = file("inner", &["b c.c", "-O2"]);
        let outer = file("outer", &["-I", &inner, "e"]);
        assert_eq!(
            expanded(&strs(&["a", &outer, "@not there", "z"])),
            strs(&["a", "-I", "b c.c", "-O2", "e", "@not there", "z"])
        );
        let itself = format!("@{}", d.join("itself").display());
        file("itself", &["x", &itself]);
        assert_eq!(expanded(std::slice::from_ref(&itself)).len(), 2001);
        std::fs::remove_dir_all(&d).unwrap();
    }
}
