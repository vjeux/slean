//! spec 035 FR51: a library in parts (`slean_ir::parts`), of C and C++ files made for it: a program gets what it reaches and no more, and
//! it runs as with the library's object files.
#![cfg(all(
    any(target_os = "linux", target_os = "macos"),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

use slean_ir::parts::{make, take};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "parts/any_library.rs"]
mod any_library;

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        let dir = std::env::temp_dir().join(format!("slean-parts-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Dir(dir)
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    /// The object file of `text`, as Rust's compiler makes them: position-independent, a section for each function and each variable.
    fn object(&self, name: &str, text: &str) -> PathBuf {
        self.object_at("-O1", name, text)
    }

    /// The same, optimized so far.
    fn object_at(&self, level: &str, name: &str, text: &str) -> PathBuf {
        let (source, object) = (self.file(name), self.file(name).with_extension("o"));
        std::fs::write(&source, text).unwrap();
        let options = [
            "-c",
            level,
            "-fPIC",
            "-ffunction-sections",
            "-fdata-sections",
        ];
        // (Apple's compiler takes C++ as it was in 1998 unless it's told)
        let (compiler, language) = match name.ends_with("cpp") {
            true => ("c++", "-std=gnu++17"),
            false => ("cc", "-std=gnu17"),
        };
        run(Command::new(compiler)
            .args(options)
            .arg(language)
            .arg(&source)
            .arg("-o")
            .arg(&object));
        object
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run(cmd: &mut Command) -> String {
    let out = cmd.output().unwrap_or_else(|e| panic!("{cmd:?}: {e}"));
    let said = String::from_utf8_lossy(&[&*out.stdout, &out.stderr].concat()).into_owned();
    assert!(out.status.success(), "{cmd:?}: {}:\n{said}", out.status);
    said
}

/// The libraries that this host's compiler links programs with, and the names that such ones have: macOS has no files of its own.
#[cfg(target_os = "macos")]
fn outside() -> (Vec<PathBuf>, Vec<(String, bool)>) {
    let sdk = run(Command::new("xcrun").arg("--show-sdk-path"));
    let lists = std::fs::read_dir(Path::new(sdk.trim()).join("usr/lib")).unwrap();
    let mut named = Vec::new();
    for list in lists.map(|list| list.unwrap().path()) {
        let library = list.file_name().unwrap().to_string_lossy();
        let is_cs = library.starts_with("libSystem.");
        if !is_cs && !library.starts_with("libc++") || !library.ends_with(".tbd") {
            continue;
        }
        // (each is a list of names, and C's have a line before them)
        let text = std::fs::read_to_string(&list).unwrap();
        let words = text.split(|c: char| !c.is_ascii_alphanumeric() && !"_$.".contains(c));
        let names = words.filter_map(|word| word.strip_prefix('_'));
        named.extend(names.map(|name| (name.to_string(), is_cs)));
    }
    (Vec::new(), named)
}

#[cfg(target_os = "linux")]
fn outside() -> (Vec<PathBuf>, Vec<(String, bool)>) {
    let names = [
        "libc.so.6",
        "libm.so.6",
        "libstdc++.so.6",
        "libgcc_s.so.1",
        if cfg!(target_arch = "aarch64") {
            "ld-linux-aarch64.so.1"
        } else {
            "ld-linux-x86-64.so.2"
        },
    ];
    let found = names.map(|name| run(Command::new("cc").arg(format!("-print-file-name={name}"))));
    let found = found.iter().map(|f| PathBuf::from(f.trim()));
    (found.collect(), Vec::new())
}

/// The library of `files`, which gives `given`, in `dir`.
fn library(dir: &Dir, files: &[PathBuf], given: &[&str]) -> Result<take::Library, String> {
    let given: Vec<String> = given.iter().map(|g| g.to_string()).collect();
    let (outside, named) = outside();
    let library = make::Library {
        files,
        given: &given,
        instead: &[("set_up", "set_up_a_program")],
        nothing: (&["initialize_nothing".to_string()], "nothing"),
        outside: &outside,
        named: &named,
        level: 1,
    };
    make::make(&library, &dir.file(slean_ir::parts::FILE))?;
    Ok(take::Library::of(&dir.0)?.expect("just made"))
}

/// The object file of what `wanted` reach in `library`.
fn taken(dir: &Dir, library: &take::Library, wanted: &[&str]) -> PathBuf {
    let object = dir.file("taken.o");
    let wanted: BTreeSet<String> = wanted.iter().map(|w| w.to_string()).collect();
    library.parts().take(&wanted, &object).unwrap();
    object
}

/// The names of the functions in the object file `object`.
fn functions(object: &Path) -> BTreeSet<String> {
    use object::read::{Object as _, ObjectSymbol as _};
    let data = std::fs::read(object).unwrap();
    let file = object::File::parse(&*data).unwrap();
    let of = file
        .symbols()
        .filter(|s| s.kind() == object::SymbolKind::Text && s.is_definition());
    of.map(|s| bare(s.name().unwrap()).to_string()).collect()
}

/// A name as C has it: on macOS there's a line before it.
fn bare(name: &str) -> &str {
    let its = name.strip_prefix('_');
    its.filter(|_| cfg!(target_os = "macos")).unwrap_or(name)
}

const FIRST: &str = r#"
#include <stdio.h>
extern int counted(int);
extern int by_its_address(int);
extern __thread int of_the_thread;
static __thread int here = 5;
static int zeros[1000];
static const char *const words[] = { "one", "two", "three" };
/* reached through a table alone */
static int (*const table[])(int) = { by_its_address, counted };
__attribute__((noinline)) static int hidden(int n) { zeros[n] += n; return zeros[n] + here++; }
int unused(int n) { return hidden(n) * 1000; }
int start(int n) {
    of_the_thread += n;
    printf("%s %d %d %d %d\n", words[n], hidden(n), table[0](n), table[1](n), of_the_thread);
    return n;
}
void set_up(void);
void initialize_nothing(void);
void begins(void) { set_up(); initialize_nothing(); }
"#;

const SECOND: &str = r#"
__thread int of_the_thread = 100;
__thread char of_the_thread_too[64];
int calls;
int counted(int n) { return ++calls * 10 + n; }
int by_its_address(int n) { of_the_thread_too[n] = 7; return of_the_thread_too[n] + n; }
int nobody_calls_it(int n) { return counted(n); }
void nothing(void) {}
#include <stdio.h>
void set_up(void) { puts("the library's own"); }
void set_up_a_program(void) { puts("a program's"); }
"#;

/// spec 035 FR51: what a name reaches is there, by a call, an address, a table or a thread's own variable, and what nothing reaches isn't.
/// The program says what one says that has all of the object files; and the initializer that does nothing and the set-up are found.
#[test]
fn a_program_gets_what_it_reaches_and_no_more() {
    let dir = Dir::new("reaches");
    let files = [dir.object("first.c", FIRST), dir.object("second.c", SECOND)];
    let library = library(
        &dir,
        &files,
        &["start", "unused", "begins", "nobody_calls_it"],
    )
    .unwrap();
    let main = dir.object(
        "main.c",
        "int start(int); void begins(void);\nint main(void) { begins(); start(1); return start(2) - 2; }\n",
    );
    let object = taken(&dir, &library, &["start", "begins"]);
    let has = functions(&object);
    for name in [
        "start",
        "begins",
        "hidden",
        "counted",
        "by_its_address",
        "nothing",
        "set_up_a_program",
    ] {
        assert!(has.contains(name), "{name}: {has:?}");
    }
    for name in ["unused", "nobody_calls_it", "set_up"] {
        assert!(!has.contains(name), "{name}: {has:?}");
    }
    let program = dir.file("program");
    let link = |files: &[&Path]| {
        run(Command::new("cc").args(files).arg("-o").arg(&program));
        run(&mut Command::new(&program))
    };
    let said = link(&[&main, &object]);
    assert_eq!(said, "a program's\ntwo 6 8 11 101\nthree 8 9 22 103\n");
    let nothing = dir.object("nothing.c", "void initialize_nothing(void) {}\n");
    let whole = link(&[&main, &files[0], &files[1], &nothing]);
    assert_eq!(said, whole.replace("the library's own", "a program's"));
    // a name of the library's that the program didn't ask for is none that it has: it can have one of its own by it
    let own = "int counted(int n) { return 1000; }\nint calls = 5;\n";
    let own = dir.object("own.c", own);
    assert_eq!(link(&[&main, &object, &own]), said);
}

/// What's not in the library: a weak name that nobody has is none in the program, and a function of the C library's is the one that the program has
/// by its name, called or by its address.
#[test]
fn names_that_the_library_does_not_have() {
    let dir = Dir::new("outside");
    let text = r#"
#include <stdio.h>
extern int nobody(void) __attribute__((weak));
extern int nobodys_value __attribute__((weak));
int asks(void) { return (nobody ? 1 : 0) + (&nobodys_value ? 2 : 0); }
int (*held(void))(const char *) { return puts; }
FILE *where(void) { return stdout; }
void nothing(void) {}
void set_up_a_program(void) {}
"#;
    let given = ["asks", "held", "where"];
    let library = library(&dir, &[dir.object("asks.c", text)], &given).unwrap();
    let object = taken(&dir, &library, &given);
    let main = r#"
#include <stdio.h>
int asks(void); int (*held(void))(const char *); FILE *where(void);
int main(void) { fprintf(where(), "%d %d %d\n", asks(), held() == puts, where() == stdout); return held()("said") < 0; }
"#;
    let main = dir.object("main.c", main);
    let program = dir.file("program");
    // (Apple's linker has to be told which names may be nobody's)
    let nobodys: &[&str] = match cfg!(target_os = "macos") {
        true => &["-Wl,-U,_nobody", "-Wl,-U,_nobodys_value"],
        false => &[],
    };
    run(Command::new("cc")
        .args([&main, &object, Path::new("-o"), &program])
        .args(nobodys));
    assert_eq!(run(&mut Command::new(&program)), "0 1 1\nsaid\n");
}

/// A panic or an exception passes the functions of a program's part, whose records of the unwinder's are cut out of their file's, and is
/// caught there; what's put into every program runs before `main`.
#[test]
fn an_exception_passes_and_what_runs_first_does() {
    const THROWS: &str = r#"
#include <cstdio>
#include <string>
struct Said { std::string what; ~Said() { std::printf("gone: %s\n", what.c_str()); } };
extern "C" int deep(int n) { Said s{"deep " + std::to_string(n)}; if (n == 0) throw 42; return deep(n - 1) + 1; }
extern "C" int not_there(int n) { Said s{"no"}; if (n) throw "x"; return 0; }
extern "C" int catches(int n) { try { return deep(n); } catch (int thrown) { return thrown; } }
template <class T> T shared(T n) { Said s{"shared"}; if (n > 1) throw n; return n; }
extern "C" int both(int n) { try { return shared(n); } catch (int thrown) { return -thrown; } }
struct First { First() { std::puts("before main"); } } first;
"#;
    // (the same template in another file: one of the two stands for both)
    const AGAIN: &str = r#"
#include <cstdio>
#include <string>
struct Said { std::string what; ~Said() { std::printf("gone: %s\n", what.c_str()); } };
template <class T> T shared(T n) { Said s{"shared"}; if (n > 1) throw n; return n; }
extern "C" int again(int n) { try { return shared(n) + 1; } catch (int thrown) { return thrown + 1; } }
"#;
    let dir = Dir::new("throws");
    let nothing = dir.object(
        "nothing.c",
        "void nothing(void) {}\nvoid set_up_a_program(void) {}\n",
    );
    let files = [
        dir.object("throws.cpp", THROWS),
        dir.object("again.cpp", AGAIN),
        nothing,
    ];
    let library = library(&dir, &files, &["catches", "both", "again", "not_there"]).unwrap();
    let object = taken(&dir, &library, &["catches", "both", "again"]);
    assert!(!functions(&object).contains("not_there"));
    let main = "#include <stdio.h>\nint catches(int); int both(int); int again(int);\nint main(void) { \
                printf(\"%d %d %d\\n\", catches(2), both(3), again(4)); return 0; }\n";
    let main = dir.object("main.c", main);
    // (each with whether every host has it. On macOS Apple's, as slean's own links ask for it, too, without what nobody refers to; and the one that it had before.)
    let linkers = match cfg!(target_os = "macos") {
        true => &[
            ("", true),
            ("-Wl,-dead_strip", true),
            ("-Wl,-ld_classic", false),
        ][..],
        false => &[("-fuse-ld=bfd", true), ("-fuse-ld=lld", false)],
    };
    for (i, (linker, has_to)) in linkers.iter().enumerate() {
        let program = dir.file(&format!("program-{i}"));
        let mut link = Command::new("c++");
        link.args(Some(linker).filter(|its| !its.is_empty()));
        link.args([&main, &object]).arg("-o").arg(&program);
        if !has_to && !link.output().unwrap().status.success() {
            continue;
        }
        run(&mut link);
        let said = run(&mut Command::new(&program));
        let gone = "gone: deep 0\ngone: deep 1\ngone: deep 2\ngone: shared\ngone: shared\n";
        // (C doesn't say in which order a call's arguments are computed)
        let mut lines: Vec<&str> = said.lines().collect();
        assert_eq!(
            (lines.remove(0), lines.pop()),
            ("before main", Some("42 -3 5")),
            "{said}"
        );
        let mut expected: Vec<&str> = gone.lines().collect();
        (lines.sort_unstable(), expected.sort_unstable());
        assert_eq!(lines, expected);
    }
}

/// What each library here has, and what its files count in.
const NOTHING: &str = "void nothing(void) {}\nvoid set_up_a_program(void) {}\nint done;\n";

/// What a program says that's linked with `files` and calls each of `wanted` with 5.
fn calls(dir: &Dir, files: &[PathBuf], wanted: &[&str]) -> String {
    let each = |of: &dyn Fn(&str) -> String| wanted.iter().map(|w| of(w)).collect::<String>();
    let declares = each(&|w| format!("int {w}(int);\n"));
    let calls = each(&|w| format!("printf(\"%d\\n\", {w}(5)); "));
    let main = format!("#include <stdio.h>\n{declares}int main(void) {{ {calls}return 0; }}\n");
    let (main, program) = (dir.object("main.c", &main), dir.file("program"));
    run(Command::new("c++")
        .arg(&main)
        .args(files)
        .arg("-o")
        .arg(&program));
    run(&mut Command::new(&program))
}

/// What a program says that calls each of `wanted`, functions of the library of `files`, each a name and a text of C's or C++'s. It's judged by the linker: the program that it makes of these files'
/// archive has to say the same.
fn says(name: &str, files: &[(&str, &str)], wanted: &[&str]) -> String {
    let dir = Dir::new(name);
    let mut objects = vec![dir.object("nothing.c", NOTHING)];
    objects.extend(files.iter().map(|(name, text)| dir.object(name, text)));
    let archive = dir.file("all.a");
    run(Command::new("ar").arg("rcs").arg(&archive).args(&objects));
    let object = taken(&dir, &library(&dir, &objects, wanted).unwrap(), wanted);
    let [by_the_linker, by_parts] = [archive, object].map(|with| calls(&dir, &[with], wanted));
    assert_eq!(by_parts, by_the_linker, "{name}: {wanted:?}");
    by_parts
}

/// A panic passes functions of Rust's own library that have something to do then: each finds the routine that deals with it. (Red first on ARM Macs: how the library says there which one it is was read
/// as another place, and Apple's linker refused the program. A larger one it took.)
#[test]
fn a_panic_passes_functions_of_rusts_own_library() {
    // The first panic passes a function of `Once`'s, which notes it. So the second call panics, too, and the third one is told.
    const LIBRARY: &str = r#"
use std::panic::catch_unwind;
use std::sync::Once;
#[unsafe(no_mangle)]
pub extern "C" fn asks(n: i32) -> i32 {
    static ONCE: Once = Once::new();
    std::panic::set_hook(Box::new(|_| {}));
    let first = catch_unwind(|| ONCE.call_once(|| panic!("{n}"))).unwrap_err();
    let second = catch_unwind(|| ONCE.call_once(|| {}));
    let mut is_told = false;
    ONCE.call_once_force(|state| is_told = state.is_poisoned());
    let said: i32 = first.downcast_ref::<String>().unwrap().parse().unwrap();
    said * 100 + i32::from(second.is_err()) * 10 + i32::from(is_told)
}
"#;
    let dir = Dir::new("rusts");
    let (source, archive) = (dir.file("library.rs"), dir.file("liblibrary.a"));
    std::fs::write(&source, LIBRARY).unwrap();
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    run(Command::new(rustc)
        .args(["--edition=2024", "--crate-type=staticlib", "-Copt-level=1"])
        .arg(&source)
        .arg("-o")
        .arg(&archive));
    let files = [archive.clone(), dir.object("nothing.c", NOTHING)];
    let object = taken(&dir, &library(&dir, &files, &["asks"]).unwrap(), &["asks"]);
    for with in [archive, object] {
        assert_eq!(calls(&dir, &[with], &["asks"]), "511\n");
    }
}

/// What a file does before `main` is done where a linker would take the file, not for a constant or an inline function that others have as well. (Red first: each program with Lean's code had CaDiCaL's
/// own tester within it and made its data as it began, for a constant of one byte.) And what makes a variable is there where the variable is, if they're in one group: the file that asks for it may have
/// had the same group, which is gone.
#[test]
fn what_runs_first_goes_with_its_own_file() {
    const FILE: &str = r#"
#include <cstdio>
template <int N> struct Kept { static int is; };
template <int N> int Kept<N>::is = N;
template <int N> __attribute__((noinline)) int inner(int n) { return n * Kept<N>::is; }
template <int N> __attribute__((noinline)) int chosen(int n) {
  switch (n) { case 0: return std::puts("a"); case 1: return std::puts("bb"); case 2: return std::puts("ccc") * 3; case 3: return n * 77 + N;
    case 4: return std::puts("e") - 5; case 5: return inner<N>(n); case 6: return std::puts("gg") ^ 9; default: return -N; }
}
struct First { First() { std::puts("NAME's own"); } } first;
extern "C" int NAME(int n) { return chosen<3>(n); }
"#;
    const MADE: &str = r#"
__asm__(".pushsection .bss.made,\"awG\",%nobits,made,comdat\n.weak made\n.type made,%object\nmade: .zero 4\n.size made,4\n.popsection\n"
        ".pushsection .init_array,\"awG\",%init_array,made,comdat\n.balign 8\n.quad NAME_makes_it\n.popsection\n");
extern int made;
void NAME_makes_it(void) { made += 42; }
int NAME(int n) { return made + n; }
"#;
    let of = |text: &str| ["one", "two"].map(|name| text.replace("NAME", name));
    let ([one, two], [three, four]) = (of(FILE), of(MADE));
    let files = [("one.cpp", &*one), ("two.cpp", &*two)];
    assert_eq!(says("first", &files, &["two"]), "two's own\n15\n");
    assert_eq!(says("first", &files, &["one"]), "one's own\n15\n");
    // (macOS' object files have no groups)
    if cfg!(target_os = "macos") {
        return;
    }
    // (once: the second file's group is gone)
    let files = [("one.c", &*three), ("two.c", &*four)];
    assert_eq!(says("first", &files, &["two"]), "47\n");
    assert_eq!(says("first", &files, &["one", "two"]), "47\n47\n");
}

/// What another file asks for by its name alone is a reason to take a file, also where others may have the same: a template that's declared there and made here, the first one's if
/// several have made it. So is what a function's record for a panic names, and what it says itself who deals with that.
#[test]
fn what_is_asked_for_by_its_name_brings_what_runs_first() {
    const MAKES: &str = r#"
extern "C" int done;
template <int N> __attribute__((noinline)) int times(int n) { return n * N; }
template int times<3>(int);
struct First { First() { done += BY; } } first;
"#;
    const ASKS: &str = r#"
extern "C" int done;
template <int N> int times(int n);
extern template int times<3>(int);
extern "C" int asks(int n) { return times<3>(n) + done; }
"#;
    let [makes, makes_too] = ["100", "1000"].map(|by| MAKES.replace("BY", by));
    let asks = ("asks.cpp", ASKS);
    let files = [("makes.cpp", &*makes), asks];
    assert_eq!(says("asked", &files, &["asks"]), "115\n");
    let files = [("makes.cpp", &*makes_too), ("makes_too.cpp", &*makes), asks];
    assert_eq!(says("asked", &files, &["asks"]), "1015\n");

    const CATCHES: &str = r#"
extern "C" int done;
struct Thrown { virtual ~Thrown(); };
void may_throw(int n);
extern "C" int catches(int n) { int is = done; try { may_throw(n); } catch (const Thrown &) { return -1; } catch (int thrown) { return thrown + is; } return 0; }
"#;
    const THROWN: &str = r#"
extern "C" int done;
struct Thrown { virtual ~Thrown(); };
Thrown::~Thrown() {}
struct First { First() { done = 200; } } first;
"#;
    let files = [
        ("thrown.cpp", THROWN),
        ("throws.cpp", "void may_throw(int n) { throw n; }\n"),
        ("catches.cpp", CATCHES),
    ];
    assert_eq!(says("asked", &files, &["catches"]), "205\n");
    const DEALS: &str = r#"
extern "C" int done;
extern "C" void deals() {}
struct First { First() { done = 300; } } first;
"#;
    let says_who = format!(
        "extern int done;\nint says_who(int n) {{ __asm__ volatile(\"{DEALT_WITH}\"); return done + n; }}\n"
    );
    let files = [("deals.cpp", DEALS), ("says.c", &says_who)];
    assert_eq!(says("asked", &files, &["says_who"]), "305\n");
}

/// What a function's record says who deals with a panic there: `deals`.
const DEALT_WITH: &str = match cfg!(target_os = "macos") {
    true => ".cfi_personality 0x9b,_deals",
    false => ".cfi_personality 0x1b,deals",
};

/// Where one file's inline function stands for another's, it's asked what the other one's own copy asks for, which can be more: what the first file has, too, or has alone. And where each file has a
/// variable of its own, as of a header's, the one that's used is made.
#[test]
fn what_a_file_s_own_copy_asks_for_brings_what_runs_first() {
    const FIRST: &str = r#"
extern "C" int done;
struct First { First() { done += 100; } } first;
"#;
    const USES: &str = "__attribute__((noinline)) inline int uses(int n) { return other<3>(n); }\n";
    // (GCC has a function that one alone calls in that one's group)
    const BY_A_HEADERS_OWN: &str =
        "__attribute__((noinline)) static int helps(int n) { return other<3>(n); }
__attribute__((noinline)) inline int uses(int n) { return helps(n); }
__attribute__((used)) static int nobody_calls_it(int n) { return helps(n) + 1; }\n";
    const DECLARES: &str = "extern \"C\" int done;\ntemplate <int N> int other(int n);\nextern template int other<3>(int);\n";
    // (what the first one has: as a template's function that others may have as well, or as one that's its own)
    let has = [
        "template <int N> __attribute__((noinline)) int other(int n) { return n * N; }\n",
        "template <int N> int other(int n);\ntemplate <> int other<3>(int n) { return n * 3; }\n",
    ];
    for (has, uses) in has
        .iter()
        .flat_map(|has| [USES, BY_A_HEADERS_OWN].map(|uses| (has, uses)))
    {
        let one = format!("{has}{uses}{FIRST}int one(int n) {{ return uses(n); }}\n");
        let two =
            format!("{DECLARES}{uses}extern \"C\" int two(int n) {{ return uses(n) + done; }}\n");
        let files = [("one.cpp", &*one), ("two.cpp", &two)];
        assert_eq!(says("copies", &files, &["two"]), "115\n", "{one}");
    }
    // (a compiler has made another thing of it in the second file, which asks for nothing: but it's the first one's that's used)
    const MADE_FIRST: &str = r#"
extern "C" int done;
struct First { First() { done = 100; } } first;
__attribute__((noinline)) int other(int n) { return n * 3 + done; }
__attribute__((noinline)) inline int uses(int n) { return other(n); }
int one(int n) { return uses(n); }
"#;
    const KNOWN: &str = r#"
__attribute__((noinline)) inline int uses(int n) { return n * 3 + 100; }
extern "C" int two(int n) { return uses(n); }
"#;
    let files = [("one.cpp", MADE_FIRST), ("two.cpp", KNOWN)];
    assert_eq!(says("copies", &files, &["two"]), "115\n");

    const OF_A_HEADER: &str = r#"
struct Made { int is; Made() { is = 7; } };
static Made made;
__attribute__((noinline)) inline int uses(int n) { return n + made.is; }
extern "C" int NAME(int n) { return uses(n); }
"#;
    let [one, two] = ["one", "two"].map(|name| OF_A_HEADER.replace("NAME", name));
    let files = [("one.cpp", &*one), ("two.cpp", &*two)];
    assert_eq!(says("copies", &files, &["two"]), "12\n");

    // (the first file's compiler has put one function into the other, and the second's hasn't: there nobody asks for the third one by its name but that function, which the second file alone has)
    let one = format!(
        "{}__attribute__((noinline)) inline int uses(int n) {{ return other<3>(n); }}\n{FIRST}int one(int n) {{ return uses(n); }}\n",
        has[0]
    );
    let two = format!(
        "{DECLARES}__attribute__((noinline)) inline int within(int n) {{ return other<3>(n); }}\n__attribute__((noinline)) inline int uses(int n) {{ return within(n); }}\nextern \"C\" int two(int n) {{ return uses(n) + done; }}\n"
    );
    let files = [("one.cpp", &*one), ("two.cpp", &*two)];
    assert_eq!(says("copies", &files, &["two"]), "115\n");

    // (what it asks for to catch it: a type that's declared there, and made in the first one)
    const HEAD: &str = r#"
extern "C" int done;
template <int N> struct Thrown { int is; Thrown(int n); virtual ~Thrown(); };
void may_throw(int n);
"#;
    const CATCHES: &str = "__attribute__((noinline)) inline int uses(int n) { try { may_throw(n); } catch (const Thrown<3> &) { return -1; } catch (int thrown) { return thrown; } return 0; }\n";
    const MAKES: &str = "template <int N> Thrown<N>::Thrown(int n) : is(n) {}\ntemplate <int N> Thrown<N>::~Thrown() {}\ntemplate struct Thrown<3>;\n";
    let one = format!("{HEAD}{MAKES}{CATCHES}{FIRST}int one(int n) {{ return uses(n); }}\n");
    let two = format!(
        "{HEAD}extern template struct Thrown<3>;\n{CATCHES}extern \"C\" int two(int n) {{ return uses(n) + done; }}\n"
    );
    let files = [
        ("one.cpp", &*one),
        ("throws.cpp", "void may_throw(int n) { throw n; }\n"),
        ("two.cpp", &*two),
    ];
    assert_eq!(says("copies", &files, &["two"]), "105\n");

    // (and who deals with what's thrown there, which its record says)
    let says_who = format!(
        "__attribute__((noinline)) inline int uses(int n) {{ __asm__ volatile(\"{DEALT_WITH}\"); return n; }}\n"
    );
    let one = format!(
        "extern \"C\" __attribute__((used)) inline void deals() {{}}\n{says_who}{FIRST}int one(int n) {{ return uses(n); }}\n"
    );
    let two = format!(
        "extern \"C\" int done;\n{says_who}extern \"C\" int two(int n) {{ return uses(n) + done; }}\n"
    );
    let files = [("one.cpp", &*one), ("two.cpp", &*two)];
    assert_eq!(says("copies", &files, &["two"]), "105\n");

    // (C++17's inline variables are made by each file that has them, the first one that runs)
    const INLINE: &str = r#"
extern "C" int done;
int makes();
inline int of_all = makes();
__attribute__((noinline)) inline int uses(int n) { return n + of_all; }
extern "C" int NAME(int n) { return uses(n) + done; }
"#;
    let [one, two] = ["one", "two"].map(|name| INLINE.replace("NAME", name));
    let makes = format!("{FIRST}int makes() {{ return 1000; }}\n");
    let files = [
        ("one.cpp", &*one),
        ("makes.cpp", &*makes),
        ("two.cpp", &*two),
    ];
    assert_eq!(says("copies", &files, &["two"]), "1105\n");
    assert_eq!(says("copies", &files, &["one", "two"]), "1105\n1105\n");

    // (the library has one file's function in the place of another's, a weak one or an inline one of C++'s: it's made as that one is)
    const WEAK: &str = "__attribute__((weak))";
    const INLINE_ONE: &str = "__attribute__((noinline)) inline";
    for (goes_before, gives_way) in [("", WEAK), ("", INLINE_ONE), (WEAK, INLINE_ONE)] {
        // (macOS' object files have one word for these two: there the one is taken for a copy of the other)
        let is_first = !goes_before.is_empty();
        if is_first && cfg!(target_os = "macos") {
            continue;
        }
        let dir = Dir::new("weak");
        let other =
            format!("{FIRST}extern \"C\" {goes_before} int other(int n) {{ return n * 3; }}\n");
        let asks = format!(
            "extern \"C\" {{\nextern int done;\n{gives_way} int other(int n) {{ return n; }}\nint asks(int n) {{ return other(n) + done; }}\n}}\n"
        );
        let mut files = [
            dir.object("nothing.c", NOTHING),
            dir.object("asks.cpp", &asks),
            dir.object("other.cpp", &other),
        ];
        // (of two that give way it's the first one's)
        if is_first {
            files.swap(1, 2);
        }
        let object = taken(&dir, &library(&dir, &files, &["asks"]).unwrap(), &["asks"]);
        for with in [&files[..], &[object]] {
            assert_eq!(calls(&dir, with, &["asks"]), "115\n", "{other}{asks}");
        }
    }
}

/// A file that is cut or has another byte somewhere is an error, and never another program.
#[test]
fn a_damaged_file_is_an_error() {
    let dir = Dir::new("damaged");
    let text =
        "int f(int n) { return n + 1; }\nvoid nothing(void) {}\nvoid set_up_a_program(void) {}\n";
    let files = [dir.object("one.c", text)];
    let library = library(&dir, &files, &["f"]).unwrap();
    let whole = std::fs::read(taken(&dir, &library, &["f"])).unwrap();
    let file = dir.file(slean_ir::parts::FILE);
    let right = std::fs::read(&file).unwrap();
    let made_of = |bytes: &[u8]| {
        // (a new file: the one before is mapped)
        std::fs::remove_file(&file).unwrap();
        std::fs::write(&file, bytes).unwrap();
        let library = take::Library::of(&dir.0)?.expect("a file");
        let object = dir.file("again.o");
        library.parts().take(&["f".to_string()].into(), &object)?;
        Ok::<_, String>(std::fs::read(object).unwrap())
    };
    assert_eq!(made_of(&right).unwrap(), whole);
    for at in 0..right.len() {
        let mut wrong = right.clone();
        wrong[at] ^= 0x10;
        // (one bit of zstd's says nothing)
        let made = made_of(&wrong);
        assert!(made.is_err() || made.as_ref() == Ok(&whole), "byte {at}");
        assert!(made_of(&right[..at]).is_err(), "cut at {at}");
    }
}

/// spec 035 FR51: a library with a name that nobody has isn't made, so no link of a program finds that out.
#[test]
fn a_name_that_nobody_has_stops_the_library() {
    let dir = Dir::new("lacks");
    let text = "int nowhere(int);\nint f(int n) { return nowhere(n); }\nvoid nothing(void) {}\nvoid set_up_a_program(void) {}\n";
    let files = [dir.object("lacks.c", text)];
    let why = library(&dir, &files, &["f"]).err().expect("an error");
    assert!(why.ends_with("nobody has `nowhere`"), "{why}");
    let why = library(&dir, &files, &["g"]).err().expect("an error");
    assert!(
        why.contains("nobody has `nowhere`") || why.contains("no `g`"),
        "{why}"
    );
}

/// The library calls its set-up by its name, which a program has another function under. With `--lto` a compiler puts it into its caller instead,
/// and nothing would be exchanged: then the library isn't made. (Red first: a release's programs had slean's whole set-up, 102 MB with one function
/// of Lean's where a build without `--lto` gives them 38.)
#[test]
fn a_set_up_that_nobody_calls_by_its_name() {
    let dir = Dir::new("set-up");
    let made = |calls: &str| {
        let text = format!(
            "static int done;\n__attribute__((noinline)) void set_up(void) {{ done = 1; }}\nvoid set_up_a_program(void) {{ done = 2; }}\n\
             int f(int n) {{ {calls}; return n + done; }}\nvoid nothing(void) {{}}\n"
        );
        let object = dir.object("one.c", &text);
        library(&dir, &[object], &["f"]).map(drop)
    };
    assert_eq!(made("set_up()"), Ok(()));
    let why = made("done = 1").unwrap_err();
    assert!(why.contains("nobody calls `set_up` by its name"), "{why}");
}

/// A build with a profile leaves a section for the linker whose relocations have no addends, and no program has it: 1.25.0's trained build stopped
/// there. Where a function's have none, the library isn't made. (macOS' never say it: what's added is in the bytes.)
#[cfg(target_os = "linux")]
#[test]
fn relocations_without_addends() {
    let dir = Dir::new("rel");
    let text = r#"
__asm__(".section .llvm.call-graph-profile,\"e\",@progbits\n.quad f\n.text\n");
int called(int n) { return n * 3; }
int f(int n) { return called(n) + 1; }
void nothing(void) {}
void set_up_a_program(void) {}
"#;
    let made = |of: &str| {
        let object = dir.object("one.c", text);
        let mut bytes = std::fs::read(&object).unwrap();
        without_addends(&mut bytes, of);
        std::fs::write(&object, bytes).unwrap();
        library(&dir, &[object], &["f"]).map(drop)
    };
    assert_eq!(made(".llvm.call-graph-profile"), Ok(()));
    let why = made(".text.f").unwrap_err();
    assert!(why.ends_with("its relocations have no addends"), "{why}");
}

/// Has the relocations of the section `of` in the object file `bytes` be of the kind without addends.
#[cfg(target_os = "linux")]
fn without_addends(bytes: &mut [u8], of: &str) {
    let number = |bytes: &[u8], at: usize, len: usize| {
        let its = bytes[at..at + len].iter().rev();
        its.fold(0usize, |n, b| n << 8 | usize::from(*b))
    };
    let (table, count) = (number(bytes, 0x28, 8), number(bytes, 0x3c, 2));
    let header = |i: usize| table + 64 * i;
    let names = number(bytes, header(number(bytes, 0x3e, 2)) + 24, 8);
    let name = |i: usize| {
        let its = &bytes[names + number(bytes, header(i), 4)..];
        its.split(|b| *b == 0).next().unwrap()
    };
    let (sht_rela, sht_rel) = (4, 9);
    let is_its = |i: &usize| {
        let info = number(bytes, header(*i) + 44, 4);
        number(bytes, header(*i) + 4, 4) == sht_rela && name(info) == of.as_bytes()
    };
    let at = header((0..count).find(is_its).expect("relocations"));
    bytes[at + 4] = sht_rel;
}

/// A part without a byte, the last of its section and the first of its megabyte: the space before it is in the file, too. (Compilers for macOS put a byte there.)
#[cfg(target_os = "linux")]
#[test]
fn a_part_without_a_byte() {
    let dir = Dir::new("empty");
    let text = r#"
__asm__(".section .rodata.a,\"a\",@progbits\n.globl a\na: .ascii \"ABC\\0\"\n.zero 1500000\n.byte 7\n"
        ".section .rodata.z,\"a\",@progbits\n.balign 64\n.globl z\nz:\n"
        ".section .data.rel.ro.y,\"aw\",@progbits\n.balign 8\n.globl y\ny: .quad a\n.text\n");
extern const char a[], z[];
extern const char *const y;
const char *f(int n) { return n ? z : y; }
void nothing(void) {}
void set_up_a_program(void) {}
"#;
    let files = [dir.object("one.c", text)];
    let library = library(&dir, &files, &["f"]).unwrap();
    let object = taken(&dir, &library, &["f"]);
    let main =
        "#include <stdio.h>\nconst char *f(int);\nint main(void) { puts(f(0)); return 0; }\n";
    let main = dir.object("main.c", main);
    let program = dir.file("program");
    run(Command::new("cc")
        .args([&main, &object])
        .arg("-o")
        .arg(&program));
    assert_eq!(run(&mut Command::new(&program)), "ABC\n");
}

/// spec 010 FR67: a math function is the C library's, though Rust's archives have one by that name, too (weak and hidden).
#[test]
fn a_function_of_the_c_librarys_that_an_archive_has_too() {
    let dir = Dir::new("math");
    let first = "double cbrt(double);\ndouble f(double x) { return cbrt(x); }\nvoid nothing(void) {}\nvoid set_up_a_program(void) {}\n";
    let second =
        "__attribute__((weak, visibility(\"hidden\"))) double cbrt(double x) { return 1000.0; }\n";
    let files = [dir.object("one.c", first), dir.object("two.c", second)];
    let library = library(&dir, &files, &["f"]).unwrap();
    let object = taken(&dir, &library, &["f"]);
    let main = "#include <stdio.h>\ndouble f(double);\nint main(void) { printf(\"%g\\n\", f(8.0)); return 0; }\n";
    let main = dir.object("main.c", main);
    let program = dir.file("program");
    let link = |files: &[&Path]| {
        run(Command::new("cc")
            .args(files)
            .arg("-lm")
            .arg("-o")
            .arg(&program));
        run(&mut Command::new(&program))
    };
    assert_eq!(link(&[&main, &object]), "2\n");
}

/// A toolchain's `lib/lean` with all that a program's link asks of it: the library `library.c`, linked and in parts, and archives with next to
/// nothing.
#[cfg(target_os = "linux")]
fn toolchain(dir: &Dir, text: &str, given: &[&str]) -> PathBuf {
    let lib = dir.file("lib/lean");
    std::fs::create_dir_all(&lib).unwrap();
    let object = dir.object("library.c", text);
    let made = library(dir, &[object.clone()], given);
    drop(made.unwrap());
    std::fs::rename(
        dir.file(slean_ir::parts::FILE),
        lib.join(slean_ir::parts::FILE),
    )
    .unwrap();
    let shared = lib.join("libleanshared.so");
    run(Command::new("cc")
        .arg("-shared")
        .arg(&object)
        .arg("-o")
        .arg(shared));
    for name in ["Init", "Std", "slean_rt_static"] {
        let object = dir.object(&format!("{name}.c"), &format!("int of_{name};\n"));
        let archive = lib.join(format!("lib{name}.a"));
        run(Command::new("ar").arg("rcs").arg(archive).arg(object));
    }
    lib
}

/// spec 035 FR51: what a link of a program says so that the program has what it uses of slean's library within it. A weak reference counts:
/// a module calls the initializer of one that only its `meta import all` names so (spec 023 FR120), and nobody would miss it as it's linked.
/// (What the link says here is Linux' way.)
#[cfg(target_os = "linux")]
#[test]
fn a_program_has_what_it_asks_for_weakly() {
    let dir = Dir::new("weakly");
    let text = "#include <stdio.h>\nstatic int value;\nint l_Lean_value(void) { return value; }\nvoid initialize_Lean_Late(void) { value = 7; }\n\
                void initialize_Lean_Unused(void) { value = 9; }\nvoid nothing(void) {}\nvoid set_up_a_program(void) {}\n";
    let given = [
        "l_Lean_value",
        "initialize_Lean_Late",
        "initialize_Lean_Unused",
    ];
    let lib = toolchain(&dir, text, &given);
    let main = "#include <stdio.h>\nint l_Lean_value(void);\nextern void initialize_Lean_Late(void) __attribute__((weak));\n\
                extern void initialize_Nobodys(void) __attribute__((weak));\nint main(void) {\n  if (initialize_Lean_Late) initialize_Lean_Late();\n  \
                if (initialize_Nobodys) initialize_Nobodys();\n  printf(\"%d\\n\", l_Lean_value());\n  return 0;\n}\n";
    let main = dir.object("main.c", main);
    let program = dir.file("program");
    let flags = [
        "-lStd",
        "-Wl,--start-group",
        "-lInit",
        "-lslean_rt_static",
        "-Wl,--end-group",
    ];
    let mut args: Vec<String> = [&main, Path::new("-o"), &program, Path::new("-L"), &lib]
        .map(|a| a.display().to_string())
        .to_vec();
    args.extend(flags.map(String::from));
    let link = |args: &[String]| {
        let planned = slean_ir::exe_link::planned("cc", args, &mut |_, _| Ok::<(), String>(()));
        let Ok(planned) = planned else {
            panic!("no plan")
        };
        run(Command::new("cc").args(&planned.args));
        run(Command::new(&program).env("LD_LIBRARY_PATH", &lib))
    };
    assert_eq!(link(&args), "7\n");
    let has = functions(&program);
    assert!(
        has.contains("initialize_Lean_Late") && !has.contains("initialize_Lean_Unused"),
        "{has:?}"
    );
    // one that gives its names to others is on the library
    args.push("-rdynamic".into());
    assert_eq!(link(&args), "7\n");
    assert!(!functions(&program).contains("l_Lean_value"));
}
