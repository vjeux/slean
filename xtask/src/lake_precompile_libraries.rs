//! `cargo xtask lake-precompile-check`'s step "libraries": the ways in which a library's functions come to Lean code, each
//! with slean's `lean` and with stock Lean's, which finds a function wherever the process has it (spec 003 FR25).

use crate::lake_precompile_check::command_in;
use crate::util::par_map;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// A toolchain and a directory to try it in.
struct At {
    toolchain: PathBuf,
    dir: PathBuf,
}

type Said = Result<String, String>;

/// A case: what it is, what stock Lean's answer has in it, and what `lean` says.
type Case = (&'static str, &'static str, fn(&At) -> Said);

/// A module with a C function and one of its own.
const FOO: &str = "@[extern \"foo_c\"] opaque fooC (n : UInt32) : UInt32
@[noinline] def twice (n : Nat) : Nat := n + n
";

/// What a file asks of it.
const USES: &str = "#eval fooC 3\n#eval twice 4\n";

/// `fooC` as the compiler would have it, written in C.
const IN_C: &str = "#include <lean/lean.h>
LEAN_EXPORT lean_object* l_fooC___boxed(lean_object* n) { return lean_box_uint32(lean_unbox_uint32(n) * 11); }
";

/// What a file asks of [`At::with_state`]'s module.
const STATE: &str = "#eval do Foo.bump; Foo.bump; IO.println s!\"{← Foo.r.get} {← Foo.get}\"\n";

impl At {
    fn write(&self, file: &str, text: &str) -> Result<(), String> {
        let at = self.dir.join(file);
        std::fs::create_dir_all(at.parent().unwrap_or(&self.dir))
            .and_then(|()| std::fs::write(&at, text))
            .map_err(|e| format!("{}: {e}", at.display()))
    }

    fn command(&self, program: &str) -> Command {
        let mut c = command_in(
            &self.dir,
            &self.toolchain.join("bin").join(program),
            &[],
            &[],
        );
        c.env("LEAN_PATH", ".");
        c
    }

    /// What `c` says, its exit code first.
    fn said(&self, c: &mut Command) -> Said {
        let o = c.output().map_err(|e| format!("{c:?}: {e}"))?;
        let text = [o.stdout, o.stderr].concat();
        let (code, text) = (o.status.code(), String::from_utf8_lossy(&text));
        Ok(format!("exit {}: {text}", code.unwrap_or(-1)))
    }

    fn succeeds(&self, c: &mut Command) -> Result<(), String> {
        let said = self.said(c)?;
        let ok = said.starts_with("exit 0:");
        ok.then_some(()).ok_or_else(|| format!("{c:?}: {said}"))
    }

    /// The module `name`, compiled to its `.olean` and its C.
    fn module(&self, name: &str, text: &str) -> Result<(), String> {
        let [lean, olean, c] = ["lean", "olean", "c"].map(|e| format!("{name}.{e}"));
        self.write(&lean, text)?;
        self.succeeds(self.command("lean").args([&lean, "-o", &olean, "-c", &c]))
    }

    /// The shared library `out` of these sources, libraries and linker's options.
    fn library(&self, out: &str, of: &[&str]) -> Result<(), String> {
        self.write(&format!("{out}.d"), "")?;
        let options = ["-shared", "-fPIC", "-DLEAN_EXPORTING", "-o", out];
        self.succeeds(self.command("leanc").args(options).args(of))
    }

    /// The module `name`, whose names are `Foo`'s, with a cell that its initializer makes, and its library.
    fn with_state(&self, name: &str) -> Result<(), String> {
        let text = "namespace Foo
initialize r : IO.Ref Nat ← do IO.println \"init\"; IO.mkRef 5
@[noinline] def bump : IO Unit := r.modify (· + 1)
@[noinline] def get : IO Nat := r.get
end Foo
";
        self.module(name, text)?;
        let library = name.replace('_', "__");
        self.library(&format!("lib{library}.so"), &[&format!("{name}.c")])
    }

    /// `Foo`, and a library with its C function alone.
    fn with_c(&self, library: &str) -> Result<(), String> {
        self.module("Foo", FOO)?;
        self.write("h.c", IN_C)?;
        self.library(library, &["h.c"])
    }

    /// What `lean` says of a file with this text.
    fn lean(&self, options: &[&str], text: &str) -> Said {
        self.write("T.lean", text)?;
        self.said(self.command("lean").args(options).arg("T.lean"))
    }

    /// The same, the library `library` there from the start.
    fn preloaded(&self, library: &str, text: &str) -> Said {
        self.write("T.lean", text)?;
        let own = self.toolchain.join("lib/lean");
        let vars = [
            ("LD_PRELOAD", OsStr::new(library)),
            ("LD_LIBRARY_PATH", own.as_os_str()),
        ];
        self.said(self.command("lean").envs(vars).arg("T.lean"))
    }

    /// What `lean` says of the module `name` of [`At::with_state`]'s, loaded as a plugin.
    fn plugin(&self, name: &str) -> Said {
        self.with_state(name)?;
        let plugin = format!("--plugin=./lib{}.so", name.replace('_', "__"));
        self.lean(&[&plugin], &format!("import {name}\n{STATE}"))
    }

    /// A library `libtop.so`, which needs the one of `dep.c`.
    fn that_needs_dep(&self) -> Result<(), String> {
        self.write("top.c", "int nobody_calls_this(void) { return 1; }\n")?;
        self.library("libdep.so", &["dep.c"])?;
        let needs = [
            "top.c",
            "-Wl,--no-as-needed",
            "libdep.so",
            "-Wl,-rpath,$ORIGIN",
        ];
        self.library("libtop.so", &needs)
    }

    /// A library with a module `Top`, which needs the one with `Foo`.
    fn that_needs_another(&self, option: &str) -> Said {
        self.with_state("Foo")?;
        self.module(
            "Top",
            "import Foo\n@[noinline] def top : IO Nat := do Foo.bump; Foo.r.get\n",
        )?;
        self.library("libTop.so", &["Top.c", "libFoo.so", "-Wl,-rpath,$ORIGIN"])?;
        let option = format!("{option}=./libTop.so");
        self.lean(&[&option], &format!("import Top\n{STATE}#eval top\n"))
    }
}

const CASES: &[Case] = &[
    ("a library", "33\n8\n", |at| {
        at.with_c("libh.so")?;
        at.lean(&["--load-dynlib=./libh.so"], &format!("import Foo\n{USES}"))
    }),
    ("its directory renamed", "33\n8\n", |at| {
        at.with_c("lib/libh.so")?;
        let text = format!("import Foo\n#eval IO.FS.rename \"lib\" \"lib2\"\n{USES}");
        at.lean(&["--load-dynlib=./lib/libh.so"], &text)
    }),
    ("a line break in its path", "33\n8\n", |at| {
        at.with_c("a\nb/libh.so")?;
        at.lean(
            &["--load-dynlib=./a\nb/libh.so"],
            &format!("import Foo\n{USES}"),
        )
    }),
    ("called as a deleted one", "33\n8\n", |at| {
        at.with_c("libh.so (deleted)")?;
        at.lean(
            &["--load-dynlib=./libh.so (deleted)"],
            &format!("import Foo\n{USES}"),
        )
    }),
    ("deleted", "33\n8\n", |at| {
        at.with_c("libh.so")?;
        let text = format!("import Foo\n#eval IO.FS.removeFile \"libh.so\"\n{USES}");
        at.lean(&["--load-dynlib=./libh.so"], &text)
    }),
    ("loaded by C code", "33\n8\n", |at| {
        at.with_c("libh.so")?;
        at.write(
            "o.c",
            "#include <lean/lean.h>
extern void* dlopen(const char*, int);
LEAN_EXPORT lean_object* l_opens___boxed(lean_object* n) { return lean_box_uint32(dlopen(\"./libh.so\", 0x102) != 0); }
",
        )?;
        at.library("libo.so", &["o.c"])?;
        at.module(
            "Bar",
            "@[extern \"opens_c\"] opaque opens (n : UInt32) : UInt32\n",
        )?;
        let text = format!("import Foo\nimport Bar\n#eval opens 1\n{USES}");
        at.lean(&["--load-dynlib=./libo.so"], &text)
    }),
    ("there from the start", "33\n8\n", |at| {
        at.with_c("libh.so")?;
        at.preloaded("./libh.so", &format!("import Foo\n{USES}"))
    }),
    ("a module there from the start", "init\n7 7\n", |at| {
        at.with_state("Foo")?;
        at.preloaded("./libFoo.so", &format!("import Foo\n{STATE}"))
    }),
    ("a module that a plugin needs", "init\n7 7\n8\n", |at| {
        at.that_needs_another("--plugin")
    }),
    ("a module that a library needs", "init\n7 7\n8\n", |at| {
        at.that_needs_another("--load-dynlib")
    }),
    ("a C function that it needs", "42\n", |at| {
        at.write(
            "dep.c",
            "#include <lean/lean.h>
LEAN_EXPORT lean_object* in_dep(lean_object* x) { return lean_box(42); }
LEAN_EXPORT lean_object* l_f(lean_object* x) { return in_dep(x); }
",
        )?;
        at.that_needs_dep()?;
        // (a function of the C library's is no declaration's)
        let text = "@[extern \"in_dep\"] def f (n : Nat) : Nat := n + 1
@[extern \"getenv\"] opaque g (n : Nat) : Nat
#eval f 1
#eval g 1
";
        at.lean(&["--load-dynlib=./libtop.so"], text)
    }),
    // (spec 015 FR18: slean's own program lacks both; one is looked up at the first call, the other's address is wanted at once)
    (
        "Lean's functions that it calls",
        "[(1, 0), (0, 0), (1, 1)]\n",
        |at| {
            at.write(
            "dep.c",
            "#include <lean/lean.h>
extern uint8_t l_Std_Http_Internal_Char_isAlphaByte(uint8_t c);
LEAN_EXPORT lean_object* l_letter(lean_object* x) { return lean_box(l_Std_Http_Internal_Char_isAlphaByte(lean_unbox(x))); }
extern lean_object* l_instDecidableEqChar___boxed(lean_object* a, lean_object* b);
lean_object* (*same)(lean_object*, lean_object*) = l_instDecidableEqChar___boxed;
LEAN_EXPORT lean_object* l_likeA(lean_object* x) { return same(x, lean_box('a')); }
",
        )?;
            at.that_needs_dep()?;
            let text = "import Std.Http.Internal.Char
@[extern \"in_letter\"] def letter (n : Nat) : Nat := n
@[extern \"in_likeA\"] def likeA (n : Nat) : Nat := n
#eval [65, 49, 97].map fun n => (letter n, likeA n)
";
            at.lean(&["--load-dynlib=./libtop.so"], text)
        },
    ),
    // (names that slean's program has for its other tools)
    ("a module LeanExport", "init\n7 7\n", |at| {
        at.plugin("LeanExport")
    }),
    ("a module LakeMain", "init\n7 7\n", |at| {
        at.plugin("LakeMain")
    }),
    ("a module Lake_Utils", "init\n7 7\n", |at| {
        at.plugin("Lake_Utils")
    }),
    ("one let go, then another", "6 true\n39\n", |at| {
        at.with_c("a.so")?;
        at.write("h.c", &IN_C.replace("11", "13"))?;
        at.library("b.so", &["h.c"])?;
        let text = "import Lean
import Foo
open Lean
#eval do
  let l ← Dynlib.load \"./a.so\"
  IO.println s!\"{twice 3} {(l.get? \"l_fooC___boxed\").isSome}\"
#eval loadDynlib \"./b.so\"
#eval fooC 3
";
        at.lean(&[], text)
    }),
    ("the cache's name not text", "21\n8\n", |at| {
        use std::os::unix::ffi::OsStrExt;
        // (a module's own code: what it calls of Lean's library comes out of the cache)
        at.module("Foo", FOO)?;
        at.write(
            "c.c",
            "#include <lean/lean.h>\nLEAN_EXPORT uint32_t foo_c(uint32_t n) { return n * 7; }\n",
        )?;
        at.library("libfoo.so", &["Foo.c", "c.c"])?;
        at.write("T.lean", &format!("import Foo\n{USES}"))?;
        let cache = at.dir.join(OsStr::from_bytes(b"caf\xe9"));
        std::fs::create_dir_all(&cache).map_err(|e| e.to_string())?;
        let mut lean = at.command("lean");
        lean.env("XDG_CACHE_HOME", cache);
        at.said(lean.args(["--load-dynlib=./libfoo.so", "T.lean"]))
    }),
    ("an error while a task reads", "'nope'", while_a_task_reads),
];

/// What `lean --run` says when the program ends with an error of the interpreter's and one of its tasks still waits for the
/// input: slean wrote out every open stream of the C library's first, the input among them.
fn while_a_task_reads(at: &At) -> Said {
    at.write(
        "T.lean",
        "@[extern \"no_such_c_function\"] opaque nope : Nat → Nat
def main : IO Unit := do
  let stdin ← IO.getStdin
  let _reads ← IO.asTask stdin.getLine .dedicated
  IO.sleep 300
  IO.println \"before\"
  IO.println s!\"{nope 3}\"
",
    )?;
    let e = |e: std::io::Error| format!("{}: {e}", at.dir.display());
    let said = at.dir.join("said");
    let file = std::fs::File::create(&said).map_err(e)?;
    let mut lean = at.command("lean");
    lean.args(["--run", "T.lean"]);
    lean.stdin(Stdio::piped());
    lean.stdout(file.try_clone().map_err(e)?).stderr(file);
    let mut lean = lean.spawn().map_err(e)?;
    let until = Instant::now() + Duration::from_secs(30);
    let text = loop {
        let text = std::fs::read_to_string(&said).map_err(e)?;
        if text.contains("'nope'") && text.ends_with('\n') || Instant::now() > until {
            break text;
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    // (the task still reads: whether the process ends by itself is not asked)
    let _ = lean.kill();
    lean.wait().map_err(e)?;
    Ok(text)
}

/// Runs the cases with both toolchains; what is wrong.
pub fn check(slean: &Path, stock: &Path, scratch: &Path) -> Vec<String> {
    let said = |(i, case): &(usize, &Case), side: &str, toolchain: &Path| {
        let dir = scratch.join(format!("{i}-{side}"));
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let toolchain = toolchain.to_path_buf();
        (case.2)(&At { toolchain, dir })
    };
    let cases: Vec<(usize, &Case)> = CASES.iter().enumerate().collect();
    let all = par_map(&cases, 8, |case| {
        [("slean", slean), ("lean", stock)].map(|(side, at)| said(case, side, at))
    });
    let mut wrong = Vec::new();
    for (&(what, has, _), [mine, lean]) in CASES.iter().zip(all) {
        // (both sides failing alike says nothing)
        let sound = lean.as_ref().is_ok_and(|said| said.contains(has));
        let shown = match (sound, mine == lean) {
            (true, true) => "as Lean's",
            (true, false) => "WRONG",
            (false, _) => "Lean's says something else than it should",
        };
        println!(" 0. {what:<30} {shown}");
        if shown != "as Lean's" {
            wrong.push(format!("a library, {what}: {mine:?}\nLean's: {lean:?}"));
        }
    }
    wrong
}
