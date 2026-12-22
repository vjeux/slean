//! spec 047: natural numbers the code itself bounds, compiled just in time without the tests a
//! number of unknown size needs.

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Once};

use slean_ir::abi::{self, Obj};
use slean_ir::code::{Code, FnId, intern, name_of};
use slean_ir::interp::Env;
use slean_ir::jit::{Jit, JitEnv};
use slean_ir::name::Name;
use slean_ir::types::{
    Arg, Decl, DeclInfo, Expr, ExternEntry, FnBody, Instr, IrType, LitObj, LitVal, Nat, Param,
    Terminal,
};

/// IR declarations.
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
    fn stock_links(&self, _: &Name) -> bool {
        true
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

thread_local! {
    /// How many times the runtime's big-number addition ran on this thread (tests run on
    /// threads of their own, and compiled code on its caller's).
    static BIG_ADDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// And its comparison of two natural numbers for equality.
    static BIG_EQS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn big_adds() -> usize {
    BIG_ADDS.with(std::cell::Cell::get)
}
/// The runtime's own `lean_nat_big_add`.
static REAL_BIG_ADD: AtomicUsize = AtomicUsize::new(0);

extern "C" fn counting_big_add(a: Obj, b: Obj) -> Obj {
    BIG_ADDS.with(|n| n.set(n.get() + 1));
    // SAFETY: the runtime's function of this signature (`lean.h`).
    let real: extern "C" fn(Obj, Obj) -> Obj =
        unsafe { std::mem::transmute(REAL_BIG_ADD.load(Ordering::SeqCst)) };
    real(a, b)
}

/// The runtime's own `lean_nat_big_eq`.
static REAL_BIG_EQ: AtomicUsize = AtomicUsize::new(0);

extern "C" fn counting_big_eq(a: Obj, b: Obj) -> bool {
    BIG_EQS.with(|n| n.set(n.get() + 1));
    // SAFETY: the runtime's function of this signature (`lean.h`).
    let real: extern "C" fn(Obj, Obj) -> bool =
        unsafe { std::mem::transmute(REAL_BIG_EQ.load(Ordering::SeqCst)) };
    real(a, b)
}

/// The runtime, with its big-number addition and equality counted.
fn setup() {
    static INIT: Once = Once::new();
    INIT.call_once(|| {
        abi::load_toolchain(&abi::toolchain_dir().expect("Lean v4.36.0 toolchain"))
            .expect("load libleanshared");
        // SAFETY: the runtime is loaded; initialized once.
        unsafe { abi::lean_initialize_runtime_module() };
        let real = abi::lookup_symbol("lean_nat_big_add");
        assert!(!real.is_null(), "the runtime's lean_nat_big_add");
        REAL_BIG_ADD.store(real as usize, Ordering::SeqCst);
        abi::register_symbol("lean_nat_big_add", counting_big_add as *const () as usize);
        let real = abi::lookup_symbol("lean_nat_big_eq");
        assert!(!real.is_null(), "the runtime's lean_nat_big_eq");
        REAL_BIG_EQ.store(real as usize, Ordering::SeqCst);
        abi::register_symbol("lean_nat_big_eq", counting_big_eq as *const () as usize);
    });
}

fn info(max_var: u32) -> DeclInfo {
    DeclInfo {
        sorry_dep: None,
        max_jp: 0,
        max_var,
    }
}

fn param(x: u32) -> Param {
    Param {
        x,
        borrow: true,
        ty: IrType::TObject,
    }
}

/// `Nat.<op>`, an extern of `lean.h`'s inline `lean_nat_<op>`.
fn nat_extern(op: &str) -> (Name, Arc<Decl>) {
    let n = Name::from_dotted(&format!("Nat.{op}"));
    let d = Decl::Extern {
        name: n.clone(),
        params: vec![param(1), param(2)],
        ty: IrType::TObject,
        ext: vec![ExternEntry::Standard(
            Name::from_dotted("all"),
            format!("lean_nat_{op}"),
        )],
    };
    (n, Arc::new(d))
}

/// `name (x_1 x_2 : tobj) : tobj := <body>`.
fn function(name: &str, instrs: Vec<Instr>, ret: u32) -> (Name, Arc<Decl>) {
    let n = Name::from_dotted(name);
    let d = Decl::Fdecl {
        name: n.clone(),
        params: vec![param(1), param(2)],
        ty: IrType::TObject,
        body: FnBody {
            instrs,
            term: Terminal::Ret(Arg::Var(ret)),
        },
        info: info(ret),
    };
    (n, Arc::new(d))
}

fn op(x: u32, f: &str, a: u32, b: u32) -> Instr {
    Instr::Vdecl(
        x,
        IrType::TObject,
        Expr::Fap(Name::from_dotted(f), vec![Arg::Var(a), Arg::Var(b)]),
    )
}

fn lit(x: u32, n: u64) -> Instr {
    Instr::Vdecl(
        x,
        IrType::Tagged,
        Expr::Lit(LitVal::Num(Nat::Small(n)), LitObj::default()),
    )
}

/// The declarations of the tests: `Test.add x y := x + y`, `Test.addMod x y := x % 256 + y % 256`,
/// `Test.divMod x y := (x % 1000) / (y % 256)`, `Test.mod x _ := (x % 65536) % 256`, `Test.mul3 x _ :=
/// x * 3`, and the externs they call.
fn decls() -> HashMap<Name, Arc<Decl>> {
    HashMap::from([
        nat_extern("add"),
        nat_extern("div"),
        nat_extern("mod"),
        nat_extern("mul"),
        function("Test.add", vec![op(3, "Nat.add", 1, 2)], 3),
        function(
            "Test.addMod",
            vec![
                lit(3, 256),
                op(4, "Nat.mod", 1, 3),
                op(5, "Nat.mod", 2, 3),
                op(6, "Nat.add", 4, 5),
            ],
            6,
        ),
        function(
            "Test.divMod",
            vec![
                lit(3, 1000),
                lit(4, 256),
                op(5, "Nat.mod", 1, 3),
                op(6, "Nat.mod", 2, 4),
                op(7, "Nat.div", 5, 6),
            ],
            7,
        ),
        function(
            "Test.mod",
            vec![
                lit(3, 65536),
                op(4, "Nat.mod", 1, 3),
                lit(5, 256),
                op(6, "Nat.mod", 4, 5),
            ],
            6,
        ),
        function("Test.mul3", vec![lit(3, 3), op(4, "Nat.mul", 1, 3)], 4),
    ])
}

/// `f`'s native code, compiled in `env`; the JIT keeps it alive.
fn compile(env: &Arc<Decls>, f: &str) -> (Jit, extern "C" fn(Obj, Obj) -> Obj) {
    let (jit, addr) = compile_at(env, f);
    // SAFETY: the function takes two borrowed objects and returns an object.
    (jit, unsafe { std::mem::transmute::<usize, _>(addr) })
}

/// [`compile`], and the code's address.
fn compile_at(env: &Arc<Decls>, f: &str) -> (Jit, usize) {
    let f = Name::from_dotted(f);
    let _ = intern(&f);
    let mut jit = Jit::new(env.clone(), env.clone()).expect("a JIT");
    let compiled = jit
        .compile_unregistered(std::slice::from_ref(&f))
        .expect("compiled");
    let addr = compiled
        .iter()
        .find(|(n, _)| *n == f)
        .map(|&(_, a)| a)
        .expect("its address");
    (jit, addr)
}

/// A big number: 2^70.
fn big() -> Obj {
    // SAFETY: the runtime is loaded; a NUL-terminated decimal.
    unsafe { abi::lean_cstr_to_nat(c"1180591620717411303424".as_ptr()) }
}

/// The decimal digits of a natural number object.
fn decimal(n: Obj) -> String {
    slean_ir::decode::Decoder::new()
        .nat(slean_ir::decode::LiveObj(n))
        .expect("a natural number")
        .to_decimal()
}

/// spec 047 FR3: `x % 256 + y % 256` adds tagged values with neither the tag test nor the overflow
/// test, so no big-number addition runs whatever `x` and `y` are; `x + y` alone tests its operands
/// and takes the runtime's addition for a big one.
#[test]
fn numbers_the_code_bounds_add_without_tests() {
    setup();
    let env = Arc::new(Decls(decls()));
    let (_jit, add) = compile(&env, "Test.addMod");
    let before = big_adds();
    for (x, y) in [(200usize, 55usize), (255, 255), (256, 1), (70000, 3)] {
        assert_eq!(
            abi::lean_unbox(add(abi::lean_box(x), abi::lean_box(y))),
            x % 256 + y % 256
        );
    }
    assert_eq!(abi::lean_unbox(add(big(), abi::lean_box(1))), 1);
    assert_eq!(big_adds(), before, "no big addition ran");

    let (_jit, add) = compile(&env, "Test.add");
    assert_eq!(
        abi::lean_unbox(add(abi::lean_box(200), abi::lean_box(55))),
        255
    );
    let sum = add(big(), abi::lean_box(1));
    assert_eq!(decimal(sum), "1180591620717411303425", "the runtime's sum");
    assert_eq!(big_adds(), before + 1, "the big addition ran");
}

/// spec 047 FR5: a divisor the code bounds, no literal, keeps its zero test: `x / (y % 256)` is 0
/// where `y % 256` is.
#[test]
fn a_divisor_that_is_no_literal_keeps_its_zero_test() {
    setup();
    let env = Arc::new(Decls(decls()));
    let (_jit, div) = compile(&env, "Test.divMod");
    let at = |x: usize, y: usize| abi::lean_unbox(div(abi::lean_box(x), abi::lean_box(y)));
    assert_eq!((at(999, 7), at(999, 0), at(999, 256)), (142, 0, 0));
}

/// spec 047 FR13, FR14: `x * 3` (by a literal, tested against `MAX_SMALL / 3`) and `x + y` (its
/// carry branched on) are exact at the bound of the small numbers: `MAX_SMALL / 3` times 3 is a
/// scalar and one more times 3 the big number; a big number times 3 the big product;
/// `MAX_SMALL + 1` the big number `2^63`.
#[test]
fn multiplication_by_a_literal_and_addition_are_exact_at_the_bound() {
    setup();
    let env = Arc::new(Decls(decls()));
    let max: u128 = (1 << 63) - 1;
    let lim = (max / 3) as usize;
    let (_jit, mul3) = compile(&env, "Test.mul3");
    let r = mul3(abi::lean_box(lim), abi::lean_box(0));
    assert!(abi::lean_is_scalar(r), "small up to the bound");
    assert_eq!(abi::lean_unbox(r), lim * 3);
    let r = mul3(abi::lean_box(lim + 1), abi::lean_box(0));
    assert!(!abi::lean_is_scalar(r), "big past it");
    assert_eq!(decimal(r), ((lim as u128 + 1) * 3).to_string());
    assert_eq!(
        decimal(mul3(big(), abi::lean_box(0))),
        "3541774862152233910272"
    );
    let (_jit2, add) = compile(&env, "Test.add");
    assert_eq!(abi::lean_unbox(add(abi::lean_box(2), abi::lean_box(3))), 5);
    let r = add(abi::lean_box(max as usize), abi::lean_box(1));
    assert_eq!(decimal(r), (max + 1).to_string());
}

/// spec 047 FR3: `(x % 65536) % 256` is a mask, with neither the tag test nor the zero test, and gives
/// Lean's remainders, a big number's too.
#[test]
fn literal_divisors_drop_the_zero_test() {
    setup();
    let env = Arc::new(Decls(decls()));
    let (_jit, m) = compile(&env, "Test.mod");
    for x in [0usize, 1, 255, 256, 1000, 65535, 65536, 65537] {
        assert_eq!(
            abi::lean_unbox(m(abi::lean_box(x), abi::lean_box(0))),
            x % 256,
            "{x} % 256"
        );
    }
    assert_eq!(abi::lean_unbox(m(big(), abi::lean_box(0))), 0);
}

/// spec 047 FR7: a loop whose accumulator its self tail calls keep below 1000003 runs in its copy
/// compiled with that range once the accumulator is in it, and gives the same results whatever it
/// starts from: in range at once, or out of range (a big number, then the plain copy until its
/// first self tail call brings it in).
#[test]
fn a_loop_runs_its_in_range_copy_with_the_same_results() {
    setup();
    // loop (acc i n) := if i < n then loop ((acc * 7 + i % 1000) % 1000003) (i + 1) n else acc
    let f = Name::from_dotted("Test.loop");
    let n3 = |x: u32| Param {
        x,
        borrow: false,
        ty: IrType::TObject,
    };
    let step = FnBody {
        instrs: vec![
            lit(10, 7),
            op(11, "Nat.mul", 1, 10),
            lit(12, 1000),
            op(13, "Nat.mod", 2, 12),
            op(14, "Nat.add", 11, 13),
            lit(15, 1000003),
            op(16, "Nat.mod", 14, 15),
            lit(17, 1),
            op(18, "Nat.add", 2, 17),
            Instr::Vdecl(
                20,
                IrType::TObject,
                Expr::Fap(f.clone(), vec![Arg::Var(16), Arg::Var(18), Arg::Var(3)]),
            ),
        ],
        term: Terminal::Ret(Arg::Var(20)),
    };
    let body = FnBody {
        instrs: vec![Instr::Vdecl(
            4,
            IrType::UInt8,
            Expr::Fap(
                Name::from_dotted("Nat.decLt"),
                vec![Arg::Var(2), Arg::Var(3)],
            ),
        )],
        term: Terminal::Case {
            tid: Name::from_dotted("Bool"),
            x: 4,
            x_ty: IrType::UInt8,
            alts: vec![
                slean_ir::types::Alt::Ctor(
                    slean_ir::types::CtorInfo {
                        name: Name::from_dotted("Bool.false"),
                        cidx: 0,
                        size: 0,
                        usize: 0,
                        ssize: 0,
                    },
                    FnBody {
                        instrs: vec![],
                        term: Terminal::Ret(Arg::Var(1)),
                    },
                ),
                slean_ir::types::Alt::Default(step),
            ],
        },
    };
    let mut decls = decls();
    let lt = Name::from_dotted("Nat.decLt");
    decls.extend([
        nat_extern("mul"),
        // A comparison returns a `UInt8`.
        (
            lt.clone(),
            Arc::new(Decl::Extern {
                name: lt,
                params: vec![param(1), param(2)],
                ty: IrType::UInt8,
                ext: vec![ExternEntry::Standard(
                    Name::from_dotted("all"),
                    "lean_nat_dec_lt".into(),
                )],
            }),
        ),
        (
            f.clone(),
            Arc::new(Decl::Fdecl {
                name: f.clone(),
                params: vec![n3(1), n3(2), n3(3)],
                ty: IrType::TObject,
                body,
                info: info(20),
            }),
        ),
    ]);
    let env = Arc::new(Decls(decls));
    let _ = intern(&f);
    let mut jit = Jit::new(env.clone(), env.clone()).expect("a JIT");
    let compiled = jit
        .compile_unregistered(std::slice::from_ref(&f))
        .expect("compiled");
    let addr = compiled
        .iter()
        .find(|(m, _)| *m == f)
        .expect("its address")
        .1;
    // SAFETY: three owned objects in, one out.
    let run: extern "C" fn(Obj, Obj, Obj) -> Obj = unsafe { std::mem::transmute(addr) };
    let reference = |mut acc: u128, n: u128| {
        for i in 0..n {
            acc = (acc * 7 + i % 1000) % 1000003;
        }
        acc
    };
    for (start, n) in [(5usize, 10_000usize), (1_000_002, 3), (0, 0)] {
        let r = run(abi::lean_box(start), abi::lean_box(0), abi::lean_box(n));
        assert_eq!(
            abi::lean_unbox(r) as u128,
            reference(start as u128, n as u128),
            "from {start}, {n} steps"
        );
    }
    // A big accumulator: the plain copy's first step brings it in range.
    let r = run(big(), abi::lean_box(0), abi::lean_box(100));
    let start = 1180591620717411303424u128;
    assert_eq!(abi::lean_unbox(r) as u128, reference(start, 100));
    drop(jit);
}

/// spec 047 FR3: an array read at an index known small (`UInt32.toNat x`) leaves out the index's
/// tag test, its bounds test kept: in bounds it reads the element, out of bounds it gives the
/// default as `Array.get!` does.
#[test]
fn array_reads_at_known_small_indices_keep_their_bounds_test() {
    setup();
    let to_nat = Name::from_dotted("UInt32.toNat");
    let get = Name::from_dotted("Array.get!Internal");
    let f = Name::from_dotted("Test.get");
    let p = |x: u32, ty: IrType, borrow: bool| Param { x, borrow, ty };
    let decls = HashMap::from([
        (
            to_nat.clone(),
            Arc::new(Decl::Extern {
                name: to_nat.clone(),
                params: vec![p(1, IrType::UInt32, false)],
                ty: IrType::TObject,
                ext: vec![ExternEntry::Standard(
                    Name::from_dotted("all"),
                    "lean_uint32_to_nat".into(),
                )],
            }),
        ),
        (
            get.clone(),
            Arc::new(Decl::Extern {
                name: get.clone(),
                params: vec![
                    p(1, IrType::Erased, false),
                    p(2, IrType::TObject, false),
                    p(3, IrType::Object, true),
                    p(4, IrType::TObject, true),
                ],
                ty: IrType::TObject,
                ext: vec![ExternEntry::Standard(
                    Name::from_dotted("all"),
                    "lean_array_get".into(),
                )],
            }),
        ),
        (
            f.clone(),
            Arc::new(Decl::Fdecl {
                name: f.clone(),
                params: vec![p(1, IrType::Object, true), p(2, IrType::UInt32, false)],
                ty: IrType::TObject,
                body: FnBody {
                    instrs: vec![
                        Instr::Vdecl(
                            3,
                            IrType::TObject,
                            Expr::Fap(to_nat.clone(), vec![Arg::Var(2)]),
                        ),
                        lit(4, 99),
                        Instr::Vdecl(
                            5,
                            IrType::TObject,
                            Expr::Fap(
                                get.clone(),
                                vec![Arg::Erased, Arg::Var(4), Arg::Var(1), Arg::Var(3)],
                            ),
                        ),
                    ],
                    term: Terminal::Ret(Arg::Var(5)),
                },
                info: info(5),
            }),
        ),
    ]);
    let env = Arc::new(Decls(decls));
    let _ = intern(&f);
    let mut jit = Jit::new(env.clone(), env.clone()).expect("a JIT");
    let compiled = jit
        .compile_unregistered(std::slice::from_ref(&f))
        .expect("compiled");
    let addr = compiled
        .iter()
        .find(|(m, _)| *m == f)
        .expect("its address")
        .1;
    // SAFETY: a borrowed array and a `UInt32` in, an object out.
    let run: extern "C" fn(Obj, u32) -> Obj = unsafe { std::mem::transmute(addr) };
    // SAFETY: the runtime is loaded; an array of three small numbers.
    let arr = unsafe {
        let a = abi::lean_alloc_array(3, 3);
        for (k, v) in [10usize, 20, 30].into_iter().enumerate() {
            *abi::lean_array_cptr(a).add(k) = abi::lean_box(v);
        }
        a
    };
    assert_eq!(abi::lean_unbox(run(arr, 0)), 10);
    assert_eq!(abi::lean_unbox(run(arr, 2)), 30);
    // Out of bounds: `Array.get!`'s panic (a message), then the default.
    assert_eq!(abi::lean_unbox(run(arr, 3)), 99);
    drop(jit);
}

/// spec 047 FR11: a `for i in [0:n]` loop, whose range (start, stop, step) every iteration passes
/// on and reads first, runs its guarded copy when stop and step are small and gives the same
/// sums as without: from a small range, and from a big stop (the plain copy throughout).
#[test]
fn a_for_loop_over_a_range_gives_the_same_sums_inside_and_outside_its_guard() {
    setup();
    // loop (r acc i) := let stop := r.1; let step := r.2;
    //   if i < stop then loop r (acc + i) (i + step) else acc
    let f = Name::from_dotted("Test.forIn");
    let proj = |x: u32, i: u32| Instr::Vdecl(x, IrType::TObject, Expr::Proj(i, 1));
    let step = FnBody {
        instrs: vec![
            op(10, "Nat.add", 2, 3),
            op(11, "Nat.add", 3, 5),
            Instr::Vdecl(
                12,
                IrType::TObject,
                Expr::Fap(f.clone(), vec![Arg::Var(1), Arg::Var(10), Arg::Var(11)]),
            ),
        ],
        term: Terminal::Ret(Arg::Var(12)),
    };
    let body = FnBody {
        instrs: vec![
            proj(4, 1),
            proj(5, 2),
            Instr::Vdecl(
                6,
                IrType::UInt8,
                Expr::Fap(
                    Name::from_dotted("Nat.decLt"),
                    vec![Arg::Var(3), Arg::Var(4)],
                ),
            ),
        ],
        term: Terminal::Case {
            tid: Name::from_dotted("Bool"),
            x: 6,
            x_ty: IrType::UInt8,
            alts: vec![
                slean_ir::types::Alt::Ctor(
                    slean_ir::types::CtorInfo {
                        name: Name::from_dotted("Bool.false"),
                        cidx: 0,
                        size: 0,
                        usize: 0,
                        ssize: 0,
                    },
                    FnBody {
                        instrs: vec![],
                        term: Terminal::Ret(Arg::Var(2)),
                    },
                ),
                slean_ir::types::Alt::Default(step),
            ],
        },
    };
    let mut decls = decls();
    let lt = Name::from_dotted("Nat.decLt");
    decls.extend([
        (
            lt.clone(),
            Arc::new(Decl::Extern {
                name: lt,
                params: vec![param(1), param(2)],
                ty: IrType::UInt8,
                ext: vec![ExternEntry::Standard(
                    Name::from_dotted("all"),
                    "lean_nat_dec_lt".into(),
                )],
            }),
        ),
        (
            f.clone(),
            Arc::new(Decl::Fdecl {
                name: f.clone(),
                params: vec![
                    Param {
                        x: 1,
                        borrow: true,
                        ty: IrType::Object,
                    },
                    Param {
                        x: 2,
                        borrow: false,
                        ty: IrType::TObject,
                    },
                    Param {
                        x: 3,
                        borrow: false,
                        ty: IrType::TObject,
                    },
                ],
                ty: IrType::TObject,
                body,
                info: info(12),
            }),
        ),
    ]);
    let env = Arc::new(Decls(decls));
    let _ = intern(&f);
    let mut jit = Jit::new(env.clone(), env.clone()).expect("a JIT");
    let compiled = jit
        .compile_unregistered(std::slice::from_ref(&f))
        .expect("compiled");
    let addr = compiled
        .iter()
        .find(|(m, _)| *m == f)
        .expect("its address")
        .1;
    // SAFETY: a borrowed range and two owned numbers in, a number out.
    let run: extern "C" fn(Obj, Obj, Obj) -> Obj = unsafe { std::mem::transmute(addr) };
    // SAFETY: the runtime is loaded; a constructor of three object fields.
    let range = |start: Obj, stop: Obj, step: Obj| unsafe {
        let r = abi::lean_alloc_ctor(0, 3, 0);
        abi::lean_ctor_set(r, 0, start);
        abi::lean_ctor_set(r, 1, stop);
        abi::lean_ctor_set(r, 2, step);
        r
    };
    let small = range(abi::lean_box(0), abi::lean_box(1000), abi::lean_box(3));
    let s = run(small, abi::lean_box(0), abi::lean_box(0));
    assert_eq!(
        abi::lean_unbox(s) as u128,
        (0..1000).step_by(3).map(|i| i as u128).sum::<u128>()
    );
    // A big stop (2^70): the guard fails, the plain copy runs the last three steps.
    let b = big();
    let start = decimal(b).parse::<u128>().unwrap() - 3;
    // SAFETY: the runtime is loaded; a NUL-terminated decimal.
    let i0 = unsafe { abi::lean_cstr_to_nat(c"1180591620717411303421".as_ptr()) };
    let wide = range(abi::lean_box(0), b, abi::lean_box(1));
    let s = run(wide, abi::lean_box(0), i0);
    assert_eq!(decimal(s), (3 * start + 3).to_string());
    drop(jit);
}

/// spec 046 FR16: a `case` right after the comparison it is on branches on it, for `Nat`s and `Int`s
/// small and big, of either sign, and at the bounds of the small ones: where an alternative uses the
/// outcome, itself or in a join point, it reads the one it stands for, also where both have the same
/// code. An equality asks the runtime only where the first number is big.
#[test]
fn a_case_on_a_comparison_branches_on_it_and_knows_its_outcome() {
    setup();
    let nats = [
        "0",
        "1",
        "2147483648",
        "4611686018427387904",
        "9223372036854775806",
        "9223372036854775807",
        "9223372036854775808",
        "9223372036854775809",
        "18446744073709551615",
        "18446744073709551616",
        "18446744073709551617",
        "1180591620717411303424",
    ];
    let ints = [
        "0",
        "1",
        "-1",
        "2147483647",
        "2147483648",
        "-2147483648",
        "-2147483649",
        "4294967295",
        "4294967296",
        "4294967297",
        "-4294967295",
        "-4294967297",
        "9223372036854775807",
        "9223372036854775808",
        "-9223372036854775808",
        "18446744073709551617",
        "-18446744073709551617",
    ];
    type Holds = fn(&i128, &i128) -> bool;
    let comparisons: [(&str, &str, Holds); 6] = [
        ("Nat.decEq", "lean_nat_dec_eq", i128::eq),
        ("Nat.decLt", "lean_nat_dec_lt", i128::lt),
        ("Nat.decLe", "lean_nat_dec_le", i128::le),
        ("Int.decEq", "lean_int_dec_eq", i128::eq),
        ("Int.decLt", "lean_int_dec_lt", i128::lt),
        ("Int.decLe", "lean_int_dec_le", i128::le),
    ];
    // What an alternative does: returns the outcome `x_3`, or jumps to a join point that does.
    let returns = || FnBody {
        instrs: vec![],
        term: Terminal::Ret(Arg::Var(3)),
    };
    let jumps = || FnBody {
        instrs: vec![Instr::Jdecl(1, vec![], returns())],
        term: Terminal::Jmp(1, vec![]),
    };
    let on = |holds: bool, body: FnBody| {
        let info = slean_ir::types::CtorInfo {
            name: Name::from_dotted(if holds { "Bool.true" } else { "Bool.false" }),
            cidx: u32::from(holds),
            size: 0,
            usize: 0,
            ssize: 0,
        };
        slean_ir::types::Alt::Ctor(info, body)
    };
    let default = slean_ir::types::Alt::Default;
    let cases = || {
        [
            vec![on(false, returns()), on(true, returns())],
            vec![on(true, returns()), on(false, jumps())],
            vec![on(true, jumps()), default(jumps())],
            vec![on(false, jumps()), default(returns())],
        ]
    };
    let cstr_to_int = abi::lookup_symbol("lean_cstr_to_int");
    assert!(!cstr_to_int.is_null(), "the runtime's lean_cstr_to_int");
    // SAFETY: the runtime's function of this signature (`lean.h`).
    let cstr_to_int: extern "C" fn(*const std::ffi::c_char) -> Obj =
        unsafe { std::mem::transmute(cstr_to_int) };
    for (name, symbol, holds) in comparisons {
        let of_nats = name.starts_with("Nat");
        let numbers: &[&str] = if of_nats { &nats } else { &ints };
        let made: Vec<(i128, Obj, Obj)> = numbers
            .iter()
            .map(|n| {
                let c = std::ffi::CString::new(*n).unwrap();
                let object = || match of_nats {
                    // SAFETY: the runtime is loaded; a NUL-terminated decimal.
                    true => unsafe { abi::lean_cstr_to_nat(c.as_ptr()) },
                    false => cstr_to_int(c.as_ptr()),
                };
                (n.parse().unwrap(), object(), object())
            })
            .collect();
        for (k, alts) in cases().into_iter().enumerate() {
            let (cmp, f) = (Name::from_dotted(name), Name::from_dotted("Test.compare"));
            let external = Decl::Extern {
                name: cmp.clone(),
                params: vec![param(1), param(2)],
                ty: IrType::UInt8,
                ext: vec![ExternEntry::Standard(
                    Name::from_dotted("all"),
                    symbol.into(),
                )],
            };
            let function = Decl::Fdecl {
                name: f.clone(),
                params: vec![param(1), param(2)],
                ty: IrType::UInt8,
                body: FnBody {
                    instrs: vec![Instr::Vdecl(
                        3,
                        IrType::UInt8,
                        Expr::Fap(cmp.clone(), vec![Arg::Var(1), Arg::Var(2)]),
                    )],
                    term: Terminal::Case {
                        tid: Name::from_dotted("Bool"),
                        x: 3,
                        x_ty: IrType::UInt8,
                        alts,
                    },
                },
                info: DeclInfo {
                    max_jp: 1,
                    ..info(3)
                },
            };
            let env = Arc::new(Decls(HashMap::from([
                (cmp, Arc::new(external)),
                (f, Arc::new(function)),
            ])));
            let (_jit, addr) = compile_at(&env, "Test.compare");
            // SAFETY: the function takes two borrowed objects and returns a `Bool`.
            let compare: extern "C" fn(Obj, Obj) -> u8 = unsafe { std::mem::transmute(addr) };
            for (m, a, _) in &made {
                for (n, _, b) in &made {
                    let before = BIG_EQS.with(std::cell::Cell::get);
                    assert_eq!(
                        compare(*a, *b),
                        u8::from(holds(m, n)),
                        "{name} {m} {n}, case {k}"
                    );
                    let asked = BIG_EQS.with(std::cell::Cell::get) - before;
                    let asks = symbol == "lean_nat_dec_eq" && !abi::lean_is_scalar(*a);
                    assert_eq!(asked, usize::from(asks), "{name} {m} {n}: the runtime");
                }
            }
        }
    }
}
