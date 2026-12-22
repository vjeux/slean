//! spec 043 FR20, spec 017 FR72: the interpreter, just-in-time code and object files tell of the reads of
//! the fields someone watches, of objects of the shapes they watch. Its own process: what is watched is
//! the process's.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use slean_ir::abi::{self, Obj};
use slean_ir::code::{Code, FnId, intern, name_of};
use slean_ir::exe_link::{mark, tells};
use slean_ir::field_reads::{header, objects_tell, slean_ir_field_read, watch};
use slean_ir::fileenv::ModuleInfo;
use slean_ir::interp::{Env, run_boxed, with_interpreter};
use slean_ir::jit::{Jit, JitEnv};
use slean_ir::name::Name;
use slean_ir::types::{
    Alt, Arg, CtorInfo, Decl, DeclInfo, Expr, FnBody, Instr, IrType, Param, Terminal,
};

struct Decls(HashMap<Name, Arc<Decl>>);

impl Env for Decls {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        self.0
            .get(&name_of(f))
            .map(|d| Arc::new(slean_ir::code::compile(d).unwrap()))
    }
    fn symbol_stem(&self, f: &Name) -> String {
        f.mangle("l_")
    }
    fn export_name(&self, _: &Name) -> Option<String> {
        None
    }
    fn has_init_attr(&self, _: &Name) -> bool {
        false
    }
    fn regular_init_fn_name(&self, _: &Name) -> Option<Name> {
        None
    }
    fn sorry_dep(&self, _: &Name) -> Option<Name> {
        None
    }
    fn main_returns_uint32(&self) -> bool {
        false
    }
    fn identity(&self) -> (usize, usize) {
        (abi::lean_box(0) as usize, abi::lean_box(0) as usize)
    }
    fn closure_ctx(&self) -> (Obj, Obj) {
        (abi::lean_box(0), abi::lean_box(0))
    }
}

impl JitEnv for Decls {
    fn body(&self, f: &Name) -> Option<Arc<Decl>> {
        self.0.get(f).cloned()
    }
}

fn field(i: u32) -> Name {
    Name::from_dotted(&format!("Test.field{i}"))
}

/// The number of [`decls`]' function that reads field 3 under a `case`.
const MATCHED: u32 = 100;

/// `Test.field<i> (x_1 : @& obj) : tobj := proj[i] x_1`, for fields that hold scalars; and
/// `Test.field100`, `proj[3] x_1` in each alternative of a `case` on `x_1`, whose constructors have 8
/// fields and a byte.
fn decls() -> Arc<Decls> {
    let read = |i, x| FnBody {
        instrs: vec![Instr::Vdecl(x, IrType::TObject, Expr::Proj(i, 1))],
        term: Terminal::Ret(Arg::Var(x)),
    };
    let alt = |cidx| {
        let i = CtorInfo {
            name: Name::from_dotted(&format!("Test.T.c{cidx}")),
            cidx,
            size: 8,
            usize: 0,
            ssize: 1,
        };
        Alt::Ctor(i, read(3, 2 + cidx))
    };
    let matched = FnBody {
        instrs: vec![],
        term: Terminal::Case {
            tid: Name::from_dotted("Test.T"),
            x: 1,
            x_ty: IrType::Object,
            alts: vec![alt(0), alt(1)],
        },
    };
    let bodies = (0..8).map(|i| (i, read(i, 2)));
    Arc::new(Decls(
        bodies
            .chain([(MATCHED, matched)])
            .map(|(i, body)| {
                let d = Decl::Fdecl {
                    name: field(i),
                    params: vec![Param {
                        x: 1,
                        borrow: true,
                        ty: IrType::Object,
                    }],
                    ty: IrType::TObject,
                    body,
                    info: DeclInfo {
                        sorry_dep: None,
                        max_jp: 0,
                        max_var: 3,
                    },
                };
                (field(i), Arc::new(d))
            })
            .collect(),
    ))
}

static TOLD: Mutex<Vec<(usize, u32)>> = Mutex::new(Vec::new());

fn told() -> Vec<(usize, u32)> {
    std::mem::take(&mut TOLD.lock().unwrap())
}

fn tell(o: Obj, i: u32) {
    TOLD.lock().unwrap().push((o as usize, i));
}

/// A constructor object with fields 100, 101, … and `scalars` bytes of others.
fn object(tag: u32, fields: u32, scalars: u32) -> Obj {
    // SAFETY: a fresh object, each of its fields set.
    unsafe {
        let o = abi::lean_alloc_ctor(tag, fields, scalars);
        for i in 0..fields as usize {
            abi::lean_ctor_set(o, i, abi::lean_box(100 + i));
        }
        o
    }
}

/// The object file of a module of [`decls`]' functions, whose imports include `Lean.Environment` or not.
fn object_file(env: &Arc<Decls>, dir: &Path, environments: bool) -> PathBuf {
    let mut decls: Vec<Name> = env.0.keys().cloned().collect();
    decls.sort();
    let info = ModuleInfo {
        name: Name::from_dotted("Test"),
        package: None,
        is_module: false,
        imports: vec![],
        decls,
        inits: vec![],
        meta: Default::default(),
        uses_lean: false,
        environments,
    };
    let out = dir.join(format!("environments-{environments}.o"));
    let order = slean_ir::jit::aot::Order::Files;
    slean_ir::jit::aot::compile_executable_module(env.clone(), Arc::new(info), &out, order)
        .expect("compiled");
    out
}

/// The shared library `name` in `dir`, linked with `args` as slean's Lake links one, and those arguments.
fn library(dir: &Path, name: &str, args: &[&str]) -> (PathBuf, Vec<String>) {
    let lib = dir.join(name);
    let mut args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
    let mark = mark(&args);
    assert_eq!(mark.is_some(), tells(&args), "{name}");
    let given = args.clone();
    args.extend(mark.map(|m| m.display().to_string()));
    let status = std::process::Command::new("cc")
        .args(["-shared", "-o"])
        .arg(&lib)
        .args(args)
        .status();
    assert!(status.expect("cc runs").success(), "{name}");
    (lib, given)
}

/// Opens `lib`, and gives whether it says that its code tells, and its function that reads field `i`.
fn opened(lib: &Path, i: u32) -> (bool, extern "C" fn(Obj) -> Obj) {
    unsafe extern "C" {
        fn dlopen(name: *const std::ffi::c_char, flags: i32) -> *mut std::ffi::c_void;
        fn dlsym(h: *mut std::ffi::c_void, name: *const std::ffi::c_char) -> *mut std::ffi::c_void;
    }
    let c = |s: String| std::ffi::CString::new(s).unwrap();
    // SAFETY: a library of this test's, `RTLD_NOW | RTLD_LOCAL`, never closed; the symbol is that of a
    // function that takes a borrowed object and returns a scalar.
    unsafe {
        let h = dlopen(c(lib.display().to_string()).as_ptr(), 2);
        assert!(!h.is_null(), "{}", lib.display());
        let f = dlsym(h, c(field(i).mangle("l_")).as_ptr());
        assert!(!f.is_null(), "field {i} in {}", lib.display());
        (abi::tells(h, lib), std::mem::transmute(f))
    }
}

/// spec 017 FR72: an object file tells of the reads it was asked to tell of, where its module's code may
/// hold an environment; a library says so when it has no other code, and none of a library it needs.
fn object_files_tell(env: &Arc<Decls>, eight: Obj, seven: Obj) {
    std::hint::black_box(slean_ir_field_read as *const ());
    let dir = std::env::temp_dir().join(format!("slean-ir-tells-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let at = |p: &Path| p.display().to_string();
    let telling = object_file(env, &dir, true);
    let quiet = object_file(env, &dir, false);
    for (object, name, told_of) in [(&telling, "a.so", true), (&quiet, "b.so", false)] {
        let (lib, args) = library(&dir, name, &[&at(object), "-lm"]);
        assert!(
            tells(&args),
            "nothing in {name} reads such a field without telling"
        );
        for i in [0, 1, 3, 6] {
            let (says, f) = opened(&lib, i);
            assert!(says, "{name}");
            for o in [eight, seven] {
                assert_eq!(abi::lean_unbox(f(o)), 100 + i as usize);
                let tells = told_of && (i == 3 || i == 0 && o == eight);
                let expected = if tells { vec![(o as usize, i)] } else { vec![] };
                assert_eq!(told(), expected, "field {i} in {name}");
            }
        }
    }
    // With C code of its own, or a library that has some, it doesn't.
    let c = dir.join("c.c");
    std::fs::write(&c, "int c_code(void) { return 1; }\n").unwrap();
    let c_object = dir.join("c.o");
    let cc = std::process::Command::new("cc")
        .args(["-c", "-fPIC", "-o"])
        .args([&c_object, &c])
        .status();
    assert!(cc.expect("cc runs").success());
    let (_, args) = library(&dir, "libc_code.so", &[&at(&c_object)]);
    assert!(!tells(&args));
    let here = format!("-L{}", at(&dir));
    let run_path = format!("-Wl,-rpath,{}", at(&dir));
    for (name, more) in [
        ("mixed.so", vec![at(&c_object)]),
        (
            "needs.so",
            vec![
                "-Wl,--no-as-needed".into(),
                here.clone(),
                "-lc_code".into(),
                run_path.clone(),
            ],
        ),
        ("unknown.so", vec![format!("-Wl,{}", at(&c_object))]),
    ] {
        let telling = at(&telling);
        let args: Vec<&str> = [telling.as_str()]
            .into_iter()
            .chain(more.iter().map(String::as_str))
            .collect();
        let (lib, args) = library(&dir, name, &args);
        assert!(!tells(&args), "{name}");
        assert!(!opened(&lib, 3).0, "{name}");
    }
    // One that needs another that does says so itself, or not at all.
    std::fs::rename(dir.join("a.so"), dir.join("libtelling.so")).unwrap();
    let on: [&str; 4] = [&here, "-Wl,--no-as-needed", "-ltelling", &run_path];
    let (lib, args) = library(
        &dir,
        "both.so",
        &[&[at(&quiet).as_str()][..], &on[..]].concat(),
    );
    assert!(tells(&args) && opened(&lib, 3).0);
    let c_too = at(&c_object);
    let (lib, _) = library(
        &dir,
        "c-over-telling.so",
        &[&[at(&quiet).as_str(), &c_too][..], &on[..]].concat(),
    );
    assert!(!opened(&lib, 3).0);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn reads_of_a_watched_field_are_told() {
    abi::load_toolchain(&abi::toolchain_dir().expect("Lean v4.36.0 toolchain"))
        .expect("load libleanshared");
    // SAFETY: the runtime is loaded; initialized once.
    unsafe { abi::lean_initialize_runtime_module() };
    let env = decls();
    let mut jit = Jit::new(env.clone(), env.clone()).expect("a JIT");
    let mut compile = |i: u32| -> extern "C" fn(Obj) -> Obj {
        let f = field(i);
        let _ = intern(&f);
        let compiled = jit
            .compile_unregistered(std::slice::from_ref(&f))
            .expect("compiled");
        let addr = compiled.iter().find(|(n, _)| *n == f).expect("its code").1;
        // SAFETY: the function takes a borrowed object and returns a scalar; the JIT outlives it.
        unsafe { std::mem::transmute(addr) }
    };
    let (eight, seven) = (object(0, 8, 1), object(0, 7, 2));
    // Others that differ from the first in the tag alone, in the number of fields, in the size.
    let others = [object(1, 8, 1), object(0, 9, 1), object(0, 8, 0)];

    // Compiled before anyone watched, and run after.
    let before = compile(5);
    let (h8, h7) = (header(8, 1), header(7, 2));
    assert!(
        watch(&[(0, h8), (3, h8), (3, h7)], tell),
        "no code reads fields 0 and 3"
    );
    assert_eq!(abi::lean_unbox(before(eight)), 105);
    assert_eq!(told(), []);

    // Just-in-time code and the interpreter alike.
    let compiled = [0, 1, 3, 6, MATCHED].map(|i| (i, compile(i)));
    let runs: [&dyn Fn(u32, Obj) -> Obj; 2] = [
        &|i, o| {
            let (_, f) = compiled.iter().find(|(j, _)| *j == i).expect("compiled");
            f(o)
        },
        &|i, o| {
            with_interpreter(env.clone(), None, |interp| {
                run_boxed(interp, intern(&field(i)), &mut [o]).expect("it runs")
            })
        },
    ];
    for run in runs {
        for i in [0, 1, 3, 6] {
            for o in [eight, seven].into_iter().chain(others) {
                assert_eq!(abi::lean_unbox(run(i, o)), 100 + i as usize);
                let tells = i == 3 && (o == eight || o == seven) || i == 0 && o == eight;
                let expected = if tells { vec![(o as usize, i)] } else { vec![] };
                assert_eq!(told(), expected, "field {i}");
            }
        }
        // Where the code knows the constructor: told of the watched one's, and not of the other's, which
        // differs in its tag.
        for (o, expected) in [(eight, vec![(eight as usize, 3)]), (others[0], vec![])] {
            assert_eq!(abi::lean_unbox(run(MATCHED, o)), 103);
            assert_eq!(told(), expected, "under a case");
        }
    }

    objects_tell(&[(0, h8), (3, h8), (3, h7)]);
    object_files_tell(&env, eight, seven);

    // Watched again: nothing new.
    assert!(watch(&[(0, h8), (3, h7)], tell));
    // A field that code compiled before reads untold, of this shape or at all: whoever watches it now is
    // told so.
    assert!(!watch(&[(0, h7)], tell));
    assert!(!watch(&[(5, h8)], tell));
}
