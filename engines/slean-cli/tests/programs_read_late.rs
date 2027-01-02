//! spec 017 FR83: a program that a user compiles with `supportInterpreter`, and that imports modules itself. What an import leaves to be made when it's read is there for it, whatever its C code does and whoever starts it; and
//! where that could be in the way nothing is left. On slean's toolchain, by its own `lake`, beside the same program by official Lean.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A directory of the test's own, gone when it drops.
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Imports `Init`, and has the program's C code do what it does before that and after it, and read each type; then it reads every type and every value itself. What it says follows from all that was read.
const MAIN: &str = r#"import Lean
open Lean

@[extern "its_step"] opaque step (which : UInt32) (terms : @& Array Expr) : IO UInt64

def all (env : Environment) : UInt64 × Nat :=
  let of (e : Expr) := e.getUsedConstants.foldl (fun h n => mixHash h n.hash) e.hash
  let value (c : ConstantInfo) := (c.value?.map of).getD 3
  env.constants.fold (fun (sum, n) name c => (sum + mixHash name.hash (mixHash (of c.type) (value c)), n + 1)) (0, 0)

def main : IO Unit := do
  let _ ← step 0 #[]
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {}
  let _ ← step 1 #[]
  let types := env.constants.fold (fun types _ c => types.push c.type) #[]
  IO.println s!"C reads {← step 2 types}"
  let (sum, n) := all env
  IO.println s!"Lean reads {sum} of {n} constants"
"#;

/// The program's C code: what it does is in `HOW`. Nothing that it asks others for by name can be in the way of a read, but with `HANDLES` (its own handler), `NUMBER` (the same, by the system call's number), `LOADS` (it loads a library that has one), `LINKED`
/// (it's linked with that), `LIMITS` (it limits the process's addresses) and `SMALL` (it starts a thread with a stack that it chooses). `LIBRARY` is that library.
const C: &str = r#"#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <lean/lean.h>
#ifdef _WIN32
typedef struct { unsigned long code, flags; void *next, *at; unsigned long n; unsigned long long its[15]; } Record;
typedef struct { Record *record; void *context; } Pointers;
__declspec(dllimport) void *CreateThread(void *, unsigned long long stack, unsigned long (*f)(void *), void *with, unsigned long how, unsigned long *);
__declspec(dllimport) unsigned long WaitForSingleObject(void *, unsigned long);
__declspec(dllimport) int TerminateProcess(void *process, unsigned code);
__declspec(dllimport) void *GetCurrentProcess(void);
char *getenv(const char *);
int strcmp(const char *, const char *);
#define ends(code) TerminateProcess(GetCurrentProcess(), code)
#else
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
#define ends(code) _exit(code)
#endif

static int is(const char *how) { const char *its = getenv("HOW"); return its && !strcmp(its, how); }

#if defined(HANDLES) || defined(LIBRARY) || defined(NUMBER)
// (whatever is read where nobody can ends the process: 77 where the program itself has done that)
#ifdef _WIN32
__declspec(dllimport) void *AddVectoredExceptionHandler(unsigned long first, long (*f)(Pointers *));
static long mine(Pointers *p) { if (p->record->code == 0xC0000005) ends(p->record->its[1] == 16 ? 77 : 78); return 0; }
static void take(void) { AddVectoredExceptionHandler(1, mine); }
#else
#include <signal.h>
static void mine(int n, siginfo_t *i, void *c) { ends(i->si_addr == (void *)16 ? 77 : 78); }
#ifdef NUMBER
#include <sys/syscall.h>
// (what the kernel has of a handler: it, its flags, what it goes back by, and a mask)
static void take(void) {
  struct { void *to; unsigned long flags; void *back; unsigned long mask; } its = {mine, SA_SIGINFO | SA_ONSTACK, 0, 0};
#ifdef __x86_64__
  its.flags |= 0x04000000;
#endif
  if (syscall(SYS_rt_sigaction, SIGSEGV, &its, 0, sizeof its.mask)) ends(95);
}
#else
static void take(void) {
  struct sigaction a; memset(&a, 0, sizeof a);
  a.sa_sigaction = mine; a.sa_flags = SA_SIGINFO | SA_ONSTACK;
  sigaction(SIGSEGV, &a, 0); sigaction(SIGBUS, &a, 0);
}
#endif
#endif
#endif

#ifdef LIBRARY
__attribute__((constructor)) static void first(void) { take(); }
LEAN_EXPORT uint64_t of_the_library(void) { return 0; }
#else
#ifdef HANDLES
__attribute__((constructor)) static void first(void) { if (is("first") || is("crashes")) take(); }
#endif
#ifdef LINKED
extern uint64_t of_the_library(void);
#endif
#ifdef LOADS
#ifdef _WIN32
__declspec(dllimport) void *LoadLibraryA(const char *);
static void *loads(void) { return LoadLibraryA("./libhandles.dll"); }
#else
#include <dlfcn.h>
static void *loads(void) { return dlopen("./libhandles.so", RTLD_NOW); }
#endif
#endif

static lean_object *terms;
static uint64_t found;

// What C finds in the terms by itself: the hash of each, and of which kinds its parts are.
static void reads(void) {
  uint64_t sum = 0;
  for (size_t i = 0; terms && i < lean_array_size(terms); i++) {
    lean_object *term = lean_array_cptr(terms)[i];
    unsigned n = lean_ctor_num_objs(term);
    uint64_t its = (uint32_t)lean_ctor_get_uint64(term, n * sizeof(void *));
    for (unsigned k = 0; k < n; k++) {
      lean_object *part = lean_ctor_get(term, k);
      its = its * 31 + (lean_is_scalar(part) ? 1 : 2 + lean_ptr_tag(part));
    }
    sum += its;
  }
  found = sum;
}

// On a thread of its own: with `SMALL` one that has as little stack as can be.
#ifdef _WIN32
#ifdef SMALL
static unsigned long there(void *x) { reads(); return 0; }
static void on_a_thread(void) { WaitForSingleObject(CreateThread(0, 1 << 16, there, 0, 0x10000, 0), 0xFFFFFFFF); }
#endif
#else
static void *there(void *x) { reads(); return x; }
static void on_a_thread(void) {
  pthread_t t; pthread_attr_t with;
  pthread_attr_init(&with);
#ifdef SMALL
  // (a system may want whole pages, and takes what a library's threads have for themselves from the stack)
  size_t least = 20 << 10;
  while (pthread_attr_setstacksize(&with, least) || pthread_create(&t, &with, there, 0)) if ((least += 4096) > 1 << 17) ends(92);
#else
  if (pthread_create(&t, &with, there, 0)) ends(92);
#endif
  pthread_join(t, 0);
}

// In a process that comes out of this one, which reads the same after it.
static void in_another_process(void) {
  int pipes[2], how;
  if (pipe(pipes)) ends(93);
  pid_t its = fork();
  if (!its) { reads(); ends(write(pipes[1], &found, sizeof found) != sizeof found); }
  if (waitpid(its, &how, 0) != its || how || read(pipes[0], &found, sizeof found) != sizeof found) ends(94);
}
#endif

static void after_the_import(void) {
#ifdef NUMBER
  take();
#endif
#ifdef LIMITS
  // (more than what a program with two threads has by then)
  struct rlimit most = {64ul << 30, 64ul << 30}; setrlimit(RLIMIT_AS, &most);
  most.rlim_cur = most.rlim_max = 1 << 12; setrlimit(RLIMIT_FSIZE, &most);
#endif
#ifdef HANDLES
  if (is("later")) take();
  if (is("crashes")) *(volatile int *)16;
#endif
#ifdef LOADS
  if (!loads()) ends(91);
#endif
#ifndef _WIN32
  if (is("closes")) for (int i = 3; i < 1 << 12; i++) close(i);
#endif
}

LEAN_EXPORT lean_obj_res its_step(uint32_t which, b_lean_obj_arg all) {
  terms = all;
#ifdef LINKED
  if (which == 0) found = of_the_library();
#endif
  if (which == 1) after_the_import();
  if (which == 2) {
#ifdef SMALL
    on_a_thread();
#else
#ifndef _WIN32
    if (is("thread")) on_a_thread();
    else if (is("forks")) in_another_process();
    else
#endif
    reads();
#endif
  }
  return lean_io_result_mk_ok(lean_box_uint64(found));
}
#endif
"#;

/// Starts a program as its first argument says: with the signal for such a read ignored or blocked, or watched as a debugger does it.
#[cfg(unix)]
const STARTS: &str = r#"#include <signal.h>
#include <string.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/ptrace.h>
#include <sys/wait.h>
// (it ends with 97 if such a signal comes to it)
static int watches(char **args) {
  int how; pid_t its = fork();
  if (!its) { ptrace(PTRACE_TRACEME, 0, 0, 0); execv(args[0], args); _exit(95); }
  while (waitpid(its, &how, 0) == its) {
    if (WIFEXITED(how)) return WEXITSTATUS(how);
    if (WIFSIGNALED(how)) return 96;
    int n = WSTOPSIG(how);
    if (n == SIGSEGV) { kill(its, SIGKILL); return 97; }
    ptrace(PTRACE_CONT, its, 0, n == SIGTRAP ? 0 : n);
  }
  return 98;
}
#else
static int watches(char **args) { return 99; }
#endif
int main(int n, char **args) {
  int which[] = {SIGSEGV, SIGBUS};
  for (int i = 0; i < 2; i++) {
    sigset_t one; sigemptyset(&one); sigaddset(&one, which[i]);
    if (!strcmp(args[1], "ignored")) signal(which[i], SIG_IGN);
    if (!strcmp(args[1], "blocked")) sigprocmask(SIG_BLOCK, &one, 0);
  }
  if (!strcmp(args[1], "watched")) return watches(args + 2);
  execv(args[2], args + 2);
  return 95;
}
"#;

/// Compiles the C code in `dir` as `args` say, beside the header of `toolchain`. (Windows has no C compiler of its own. Lean's has none of the system's headers, which this code doesn't need there.)
fn cc(toolchain: &Path, dir: &Path, args: &[&str]) {
    let mut cc = match cfg!(windows) {
        true => Command::new(toolchain.join("bin/leanc.exe")),
        false => Command::new("cc"),
    };
    cc.args(["-O1", "-w", "-I"]).arg(toolchain.join("include"));
    #[cfg(unix)]
    cc.args(["-fPIC", "-pthread"]);
    well(cc.args(args).current_dir(dir).output().unwrap());
}

/// The programs `names` in the new directory `dir`, each with its C code compiled with the definitions that it says, and linked with more.
fn lay(toolchain: &Path, dir: &Path, names: &[(&str, &[&str], &[&str])]) {
    std::fs::create_dir_all(dir).unwrap();
    std::fs::write(dir.join("own.c"), C).unwrap();
    let mut lakefile = "name = \"late\"\n".to_string();
    for (name, with, linked) in names {
        // (Lake has no two programs of one module)
        let (root, object) = (name.to_uppercase(), format!("{name}.o"));
        cc(
            toolchain,
            dir,
            &[&["-c", "own.c", "-o", &object], *with].concat(),
        );
        let args = [&[&*object], *linked].concat();
        lakefile += &format!(
            "\n[[lean_exe]]\nname = {name:?}\nroot = {root:?}\nsupportInterpreter = true\nmoreLinkArgs = {args:?}\n"
        );
        std::fs::write(dir.join(format!("{root}.lean")), MAIN).unwrap();
    }
    std::fs::write(dir.join("lakefile.toml"), lakefile).unwrap();
}

/// What a command says that has to end well.
fn well(out: Output) -> String {
    let [said, more] = [&out.stdout, &out.stderr].map(|its| String::from_utf8_lossy(its));
    assert!(
        out.status.success(),
        "{:?}: {said}{more}",
        out.status.code()
    );
    said.replace("\r\n", "\n")
}

/// The program `name` of the directory `dir`, by its path.
fn built(dir: &Path, name: &str) -> PathBuf {
    let name = format!("{name}{}", std::env::consts::EXE_SUFFIX);
    dir.join(".lake/build/bin").join(name)
}

/// How a program starts.
#[derive(Clone, Copy, Debug)]
enum By {
    Itself,
    /// By [`STARTS`], so.
    #[cfg(unix)]
    Another(&'static str),
    /// By the system's loader, as whoever has a C library of his own starts one: then the kernel knows the loader as the process's program.
    #[cfg(target_os = "linux")]
    TheLoader,
}

const LATE: &str = "made when they're read";
const NOW: &str = "made at the import: nobody may answer for a read";

/// Each program says what official Lean's says, whatever its C code does: a thread of C's reads first, or a process that comes out of this one, or it closes every file of the process. So it does where its C code, or a library,
/// may have a handler of its own for such reads, where it chooses a thread's stack, which may have no room for slean's, where it limits the process's addresses, and where whoever starts the program is in the way: there nothing
/// is left for later, and the handler gets what the program itself does wrong, and nothing else.
#[test]
fn a_program_finds_every_term_whatever_its_c_code_does() {
    let (Some(slean), Some(official)) = (
        slean_test_env::slean_toolchain(),
        slean_test_env::stock_lean(),
    ) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-programs-late-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let dir = Dir(dir);
    let (ours, theirs) = (dir.0.join("slean"), dir.0.join("official"));
    let library = if cfg!(windows) {
        "./libhandles.dll"
    } else {
        "./libhandles.so"
    };
    let handles: (_, &[_], &[_]) = ("handles", &["-DHANDLES"], &[]);
    let loads: &[_] = if cfg!(windows) { &[] } else { &["-ldl"] };
    let linked = [library];
    let mut programs: Vec<(&str, &[&str], &[&str])> = vec![
        ("plain", &[], &[]),
        handles,
        ("loads", &["-DLOADS"], loads),
        ("linked", &["-DLINKED"], &linked),
        ("small", &["-DSMALL"], &[]),
    ];
    if cfg!(target_os = "linux") {
        programs.extend([
            ("number", &["-DNUMBER"][..], &[][..]),
            ("limits", &["-DLIMITS"], &[]),
        ]);
    }
    lay(&slean, &ours, &programs);
    lay(&official, &theirs, &[("plain", &[], &[]), handles]);
    cc(
        &slean,
        &ours,
        &[
            "-shared",
            "-DLEAN_EXPORTING",
            "-DLIBRARY",
            "own.c",
            "-o",
            library,
        ],
    );
    #[cfg(unix)]
    {
        std::fs::write(ours.join("starts.c"), STARTS).unwrap();
        cc(&slean, &ours, &["starts.c", "-o", "starts"]);
    }
    let mut lake = slean_test_env::slean_tool(&slean, "lake");
    lake.arg("build")
        .args(programs.iter().map(|(name, ..)| name));
    well(
        lake.current_dir(&ours)
            .env("SLEAN_CDN", "0")
            .output()
            .unwrap(),
    );
    let lake = official.join(format!("bin/lake{}", std::env::consts::EXE_SUFFIX));
    let mut lake = slean_test_env::tools::users_command(lake);
    lake.args(["build", "plain", "handles"]);
    well(lake.current_dir(&theirs).output().unwrap());

    // (as its user starts it, `HOW` and by whom)
    let run = |toolchain: &Path, dir: &Path, name: &str, how: &str, by: By| {
        let program = built(dir, name);
        let mut command = match by {
            By::Itself => slean_test_env::tools::users_program(toolchain, &program),
            #[cfg(unix)]
            By::Another(how) => {
                let mut c = slean_test_env::tools::users_program(toolchain, &dir.join("starts"));
                c.arg(how).arg(&program);
                c
            }
            #[cfg(target_os = "linux")]
            By::TheLoader => {
                let loader = match cfg!(target_arch = "x86_64") {
                    true => "/lib64/ld-linux-x86-64.so.2",
                    false => "/lib/ld-linux-aarch64.so.1",
                };
                let mut c = slean_test_env::tools::users_program(toolchain, Path::new(loader));
                c.arg(&program);
                c
            }
        };
        command.current_dir(dir).env("HOW", how);
        command.env("LEAN_SYSROOT", toolchain);
        command.env("SLEAN_LOG", "env-loader").output().unwrap()
    };
    let right = well(run(&official, &theirs, "plain", "", By::Itself));
    assert!(
        right.contains("C reads ") && right.contains(" constants\n"),
        "{right}"
    );
    let crashes = |toolchain: &Path, dir: &Path| {
        run(toolchain, dir, "handles", "crashes", By::Itself)
            .status
            .code()
    };
    assert_eq!(
        [crashes(&official, &theirs), crashes(&slean, &ours)],
        [Some(77); 2],
        "its own handler hears of its own mistake"
    );

    let itself = [
        ("plain", "", LATE),
        ("handles", "first", NOW),
        ("handles", "later", NOW),
        ("loads", "", NOW),
        ("linked", "", NOW),
        ("small", "", NOW),
    ];
    let mut all: Vec<(&str, &str, By, &str)> = Vec::new();
    all.extend(itself.map(|(name, how, when)| (name, how, By::Itself, when)));
    #[cfg(unix)]
    all.extend([
        ("plain", "thread", By::Itself, LATE),
        ("plain", "forks", By::Itself, LATE),
        ("plain", "closes", By::Itself, LATE),
        ("plain", "", By::Another("as it is"), LATE),
        ("plain", "", By::Another("ignored"), NOW),
        ("plain", "", By::Another("blocked"), NOW),
    ]);
    #[cfg(target_os = "linux")]
    all.extend([
        ("number", "", By::Itself, NOW),
        ("limits", "", By::Itself, NOW),
        ("plain", "", By::TheLoader, LATE),
        ("handles", "later", By::TheLoader, NOW),
        ("plain", "", By::Another("watched"), NOW),
    ]);
    let mut wrong = Vec::new();
    for (name, how, by, when) in all {
        let out = run(&slean, &ours, name, how, by);
        let [said, log] = [&out.stdout, &out.stderr].map(|its| String::from_utf8_lossy(its));
        // (of Lean's own library, and of no other)
        let of: Vec<&str> = log
            .lines()
            .filter(|l| l.contains("types and values of "))
            .collect();
        let is_right = out.status.code() == Some(0)
            && said.replace("\r\n", "\n") == right
            && of.len() == 1
            && of[0].contains(when);
        if !is_right {
            let code = out.status.code();
            wrong.push(format!(
                "{name} {how}, started {by:?}, which should be {when}: {code:?}\n{said}{log}"
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} wrong: {}\nofficial Lean: {right}",
        wrong.len(),
        wrong.join("\n")
    );
}
