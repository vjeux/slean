//! spec 043 FR20, spec 017 FR72: the interpreter and just-in-time code tell of the reads of the fields
//! someone watches, of objects of the shapes they watch. Its own process: what is watched is the
//! process's.

use slean_base::toolchain::Toolchain;
use std::collections::HashMap;
use std::sync::{Arc, Mutex};

use slean_ir::abi::{self, Obj};
use slean_ir::code::{Code, FnId, intern, name_of};
use slean_ir::field_reads::{header, watch};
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
            .get(name_of(f))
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

/// The same with the alternatives the other way round: they share one block (spec 046 FR12).
const MATCHED_BACK: u32 = 101;

/// `Test.field<i> (x_1 : @& obj) : tobj := proj[i] x_1`, for fields that hold scalars; and
/// `Test.field100`, `proj[3] x_1` in each alternative of a `case` on `x_1`, whose constructors have 8
/// fields and a byte; `Test.field101`, the same with the alternatives the other way round.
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
    let matched = |alts| FnBody {
        instrs: vec![],
        term: Terminal::Case {
            tid: Name::from_dotted("Test.T").into(),
            x: 1,
            x_ty: IrType::Object,
            alts,
        },
    };
    let bodies = (0..8).map(|i| (i, read(i, 2)));
    let matched = [
        (MATCHED, matched(vec![alt(0), alt(1)])),
        (MATCHED_BACK, matched(vec![alt(1), alt(0)])),
    ];
    Arc::new(Decls(
        bodies
            .chain(matched)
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
        for i in 0..fields {
            abi::lean_ctor_set(o, i, abi::lean_box(100 + i as usize));
        }
        o
    }
}

#[test]
fn reads_of_a_watched_field_are_told() {
    abi::load_toolchain(&Toolchain::at(
        slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
    ))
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
    let (eight, seven, second) = (object(0, 8, 1), object(0, 7, 2), object(1, 6, 0));
    // Others that differ from the first in the tag alone, in the number of fields, in the size.
    let others = [object(1, 8, 1), object(0, 9, 1), object(0, 8, 0)];

    // Compiled before anyone watched, and run after.
    let before = compile(5);
    let (h8, h7) = (header(0, 8, 1), header(0, 7, 2));
    // (of the second constructor of a type)
    let h6 = header(1, 6, 0);
    assert!(
        watch(&[(0, h8), (3, h8), (3, h7), (3, h6)], tell),
        "no code reads fields 0 and 3"
    );
    assert_eq!(abi::lean_unbox(before(eight)), 105);
    assert_eq!(told(), []);

    // Just-in-time code and the interpreter alike.
    let compiled = [0, 1, 3, 6, MATCHED, MATCHED_BACK].map(|i| (i, compile(i)));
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
        // differs in its tag. Two alternatives that share a block know no header there, whichever comes first.
        for f in [MATCHED, MATCHED_BACK] {
            for (o, expected) in [(eight, vec![(eight as usize, 3)]), (others[0], vec![])] {
                assert_eq!(abi::lean_unbox(run(f, o)), 103);
                assert_eq!(told(), expected, "under a case ({f})");
            }
        }
    }

    // One that's watched of a type's second constructor, and not where the first has the same fields.
    let first = object(0, 6, 0);
    for run in runs {
        for (o, expected) in [(second, vec![(second as usize, 3)]), (first, vec![])] {
            assert_eq!(abi::lean_unbox(run(3, o)), 103);
            assert_eq!(told(), expected, "by its constructor");
        }
    }

    // Watched again: nothing new.
    assert!(watch(&[(0, h8), (3, h7)], tell));
    // A field that code compiled before reads untold, of this shape or at all: whoever watches it now is
    // told so.
    assert!(!watch(&[(0, h7)], tell));
    assert!(!watch(&[(5, h8)], tell));
}
