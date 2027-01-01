//! spec 035 FR51: a library in parts (`slean_ir::parts`), of C and C++ files made for it: a program gets what it reaches and no more, and
//! it runs as with the library's object files.
#![cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

use slean_ir::parts::{make, take};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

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
        let (source, object) = (self.file(name), self.file(name).with_extension("o"));
        std::fs::write(&source, text).unwrap();
        let options = [
            "-c",
            "-O1",
            "-fPIC",
            "-ffunction-sections",
            "-fdata-sections",
        ];
        let compiler = if name.ends_with("cpp") { "c++" } else { "cc" };
        run(Command::new(compiler)
            .args(options)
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

/// The libraries that this host's compiler links programs with.
fn outside() -> Vec<PathBuf> {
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
    found.iter().map(|f| PathBuf::from(f.trim())).collect()
}

/// The library of `files`, which gives `given`, in `dir`.
fn library(dir: &Dir, files: &[PathBuf], given: &[&str]) -> Result<take::Library, String> {
    let given: Vec<String> = given.iter().map(|g| g.to_string()).collect();
    let library = make::Library {
        files,
        given: &given,
        instead: &[("set_up", "set_up_a_program")],
        nothing: (&["initialize_nothing".to_string()], "nothing"),
        outside: &outside(),
        named: &[],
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
    of.map(|s| s.name().unwrap().to_string()).collect()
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
    run(Command::new("cc").args([&main, &object, Path::new("-o"), &program]));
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
    for linker in ["bfd", "lld"] {
        let program = dir.file(linker);
        let mut link = Command::new("c++");
        link.arg(format!("-fuse-ld={linker}"))
            .args([&main, &object]);
        link.arg("-o").arg(&program);
        // (a host may have one of the two alone)
        if linker == "lld" && !link.output().unwrap().status.success() {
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

/// What a file does before `main` is done in a program that has something which this file alone has, not for a constant or a function that others have as well. (Red first:
/// each program with Lean's code had CaDiCaL's own tester within it and made its data as it began, for a constant of one byte.) And what makes a variable is there where the
/// variable is, if they're in one group: the file that asks for it may have had the same group, which is gone.
#[test]
fn what_runs_first_goes_with_its_own_file() {
    const FILE: &str = r#"
#include <cstdio>
template <int N> __attribute__((noinline)) int times(int n) { std::puts("times"); return n * N; }
struct First { First() { std::puts("NAME's own"); } } first;
extern "C" int NAME(int n) { return times<3>(n); }
"#;
    const MADE: &str = r#"
__asm__(".pushsection .bss.made,\"awG\",%nobits,made,comdat\n.weak made\n.type made,%object\nmade: .zero 4\n.size made,4\n.popsection\n"
        ".pushsection .init_array,\"awG\",%init_array,made,comdat\n.balign 8\n.quad NAME_makes_it\n.popsection\n");
extern int made;
void NAME_makes_it(void) { made += 42; }
int NAME(int n) { return made + n; }
"#;
    let dir = Dir::new("first");
    let nothing = "void nothing(void) {}\nvoid set_up_a_program(void) {}\n";
    let mut files = vec![dir.object("nothing.c", nothing)];
    for (text, name) in [
        (FILE, "one"),
        (FILE, "two"),
        (MADE, "three"),
        (MADE, "four"),
    ] {
        let end = if text == FILE { "cpp" } else { "c" };
        files.push(dir.object(&format!("{name}.{end}"), &text.replace("NAME", name)));
    }
    let library = library(&dir, &files, &["one", "two", "three", "four"]).unwrap();
    let says = |wanted: &[&str]| {
        let object = taken(&dir, &library, wanted);
        let calls = wanted
            .iter()
            .map(|w| format!("printf(\"%d\\n\", {w}(5)); "));
        let main = format!(
            "#include <stdio.h>\n{}int main(void) {{ {}return 0; }}\n",
            wanted
                .iter()
                .map(|w| format!("int {w}(int);\n"))
                .collect::<String>(),
            calls.collect::<String>()
        );
        let (main, program) = (dir.object("main.c", &main), dir.file("program"));
        run(Command::new("c++")
            .args([&main, &object])
            .arg("-o")
            .arg(&program));
        run(&mut Command::new(&program))
    };
    assert_eq!(says(&["two"]), "two's own\ntimes\n15\n");
    assert_eq!(says(&["one"]), "one's own\ntimes\n15\n");
    // (once: the second file's group is gone)
    assert_eq!(says(&["four"]), "47\n");
    assert_eq!(says(&["three", "four"]), "47\n47\n");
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
            "static int done;\nvoid set_up(void) {{ done = 1; }}\nvoid set_up_a_program(void) {{ done = 2; }}\n\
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
/// there. Where a function's have none, the library isn't made.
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

/// A part without a byte, the last of its section and the first of its megabyte: the space before it is in the file, too.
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
