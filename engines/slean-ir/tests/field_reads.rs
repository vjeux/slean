//! spec 043 FR20: the interpreter and just-in-time code tell of the reads of the fields someone
//! watches, of objects of the shape they watch. Its own process: what is watched is the process's.

use std::collections::HashMap;
use std::sync::{Arc, Mutex};

use slean_ir::abi::{self, Obj};
use slean_ir::code::{Code, FnId, intern, name_of};
use slean_ir::field_reads::watch;
use slean_ir::interp::{Env, run_boxed, with_interpreter};
use slean_ir::jit::{Jit, JitEnv};
use slean_ir::name::Name;
use slean_ir::types::{Arg, Decl, DeclInfo, Expr, FnBody, Instr, IrType, Param, Terminal};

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

/// `Test.field<i> (x_1 : @& obj) : tobj := proj[i] x_1`, for fields that hold scalars.
fn decls() -> Arc<Decls> {
    Arc::new(Decls(
        (0..8)
            .map(|i| {
                let d = Decl::Fdecl {
                    name: field(i),
                    params: vec![Param {
                        x: 1,
                        borrow: true,
                        ty: IrType::Object,
                    }],
                    ty: IrType::TObject,
                    body: FnBody {
                        instrs: vec![Instr::Vdecl(2, IrType::TObject, Expr::Proj(i, 1))],
                        term: Terminal::Ret(Arg::Var(2)),
                    },
                    info: DeclInfo {
                        sorry_dep: None,
                        max_jp: 0,
                        max_var: 2,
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

/// A constructor object with fields 100, 101, ….
fn object(tag: u32, fields: u32) -> Obj {
    // SAFETY: a fresh object, each of its fields set.
    unsafe {
        let o = abi::lean_alloc_ctor(tag, fields, 1);
        for i in 0..fields as usize {
            abi::lean_ctor_set(o, i, abi::lean_box(100 + i));
        }
        o
    }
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
    let (watched, same_fields, same_tag) = (object(0, 8), object(1, 8), object(0, 7));

    // Compiled before anyone watched, and run after.
    let before = compile(5);
    assert!(watch(8, 1 << 3 | 1, tell), "no code reads fields 0 and 3");
    assert_eq!(abi::lean_unbox(before(watched)), 105);
    assert_eq!(told(), []);

    // Just-in-time code and the interpreter alike.
    let compiled = [0, 1, 3, 6].map(|i| (i, compile(i)));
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
            for o in [watched, same_fields, same_tag] {
                assert_eq!(abi::lean_unbox(run(i, o)), 100 + i as usize);
                let tells = o == watched && (i == 0 || i == 3);
                let expected = if tells { vec![(o as usize, i)] } else { vec![] };
                assert_eq!(told(), expected, "field {i}");
            }
        }
    }

    // A field that code compiled before reads untold: whoever watches it now is told so.
    assert!(!watch(8, 1 << 5, tell));
}
