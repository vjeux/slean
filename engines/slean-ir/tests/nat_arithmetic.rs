//! spec 047: arithmetic on natural numbers, compiled just in time: small ones, big ones, with literals and in loops.

use slean_base::toolchain::Toolchain;
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Once};

use slean_ir::abi::{self, Obj};
use slean_ir::code::{Code, FnId, intern, name_of};
use slean_ir::interp::Env;
use slean_ir::jit::{Jit, JitEnv};
use slean_ir::name::Name;
use slean_ir::types::{
    Alt, Arg, CtorInfo, Decl, DeclInfo, Expr, ExternEntry, FnBody, Instr, IrType, LitObj, LitVal,
    Nat, Param, Terminal,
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

/// The runtime, with its big-number addition counted.
fn setup() {
    static INIT: Once = Once::new();
    INIT.call_once(|| {
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("load libleanshared");
        // SAFETY: the runtime is loaded; initialized once.
        unsafe { abi::lean_initialize_runtime_module() };
        let real = abi::lookup_symbol("lean_nat_big_add");
        assert!(!real.is_null(), "the runtime's lean_nat_big_add");
        REAL_BIG_ADD.store(real as usize, Ordering::SeqCst);
        abi::register_symbol("lean_nat_big_add", counting_big_add as *const () as usize);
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
    // SAFETY: the function takes two borrowed objects and returns an object.
    let f = unsafe { std::mem::transmute::<usize, extern "C" fn(Obj, Obj) -> Obj>(addr) };
    (jit, f)
}

/// The natural number `n`.
fn nat(n: u128) -> Obj {
    let digits = std::ffi::CString::new(n.to_string()).unwrap();
    // SAFETY: the runtime is loaded; a NUL-terminated decimal.
    unsafe { abi::lean_cstr_to_nat(digits.as_ptr()) }
}

/// A big number: 2^70.
fn big() -> Obj {
    nat(1 << 70)
}

/// The decimal digits of a natural number object.
fn decimal(n: Obj) -> String {
    slean_ir::decode::Decoder::new()
        .nat(slean_ir::decode::LiveObj(n))
        .expect("a natural number")
        .to_decimal()
}

/// spec 047 FR14: two small numbers add in the code itself, `x % 256 + y % 256` whatever `x` and `y` are; `x + y`
/// takes the runtime's addition for a big one.
#[test]
fn small_numbers_add_without_the_runtime() {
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

/// spec 047 FR1: a number whose type says `tagged` may be a big one, as the result of a user's extern marked
/// `@[tagged_return]` is: it is added, compared and divided as one.
#[test]
fn a_number_typed_tagged_may_be_a_big_one() {
    setup();
    let tagged = |mut d: Decl| {
        if let Decl::Extern { ty, .. } = &mut d {
            *ty = IrType::Tagged;
        }
        let Decl::Extern { name, .. } = &mut d else {
            unreachable!("an extern")
        };
        *name = Name::from_dotted("Test.plus");
        (name.clone(), Arc::new(d))
    };
    let (_, add) = nat_extern("add");
    let plus = |x| {
        let Instr::Vdecl(x, _, e) = op(x, "Test.plus", 1, 2) else {
            unreachable!("a variable")
        };
        Instr::Vdecl(x, IrType::Tagged, e)
    };
    let mut all = decls();
    all.extend([
        tagged((*add).clone()),
        nat_extern("sub"),
        function("Test.twice", vec![plus(3), op(4, "Nat.add", 3, 3)], 4),
        function(
            "Test.less",
            vec![plus(3), lit(4, 1), op(5, "Nat.sub", 3, 4)],
            5,
        ),
        function(
            "Test.half",
            vec![plus(3), lit(4, 2), op(5, "Nat.div", 3, 4)],
            5,
        ),
    ]);
    let env = Arc::new(Decls(all));
    for (f, expected) in [
        ("Test.twice", "2361183241434822606850"),
        ("Test.less", "1180591620717411303424"),
        ("Test.half", "590295810358705651712"),
    ] {
        let (_jit, f_code) = compile(&env, f);
        assert_eq!(decimal(f_code(big(), abi::lean_box(1))), expected, "{f}");
    }
}

/// spec 047 FR5: a divisor that is no literal keeps its zero test: `x / (y % 256)` is 0 where `y % 256` is.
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

/// spec 015 FR100, spec 047 FR3: compiled code compares two numbers as `lean.h` does, small ones in registers and big ones by
/// `lean_nat_big_*`, at the edges of the small numbers and past them: `Nat.decLe`, `Nat.decLt` and `Nat.decEq` of each
/// ordered pair. (With `Nat.decLe` of two small numbers compiled as `<`, no other test noticed.)
#[test]
fn comparisons_of_numbers_are_lean_h_s() {
    setup();
    let max: u128 = (1 << 63) - 1;
    let edges = [0, 1, 2, max - 1, max, max + 1, 1 << 64, 1 << 70];
    let number = |n: u128| -> Obj {
        if n <= max {
            abi::lean_box(n as usize)
        } else {
            let digits = std::ffi::CString::new(n.to_string()).unwrap();
            // SAFETY: the runtime is loaded; a NUL-terminated decimal.
            unsafe { abi::lean_cstr_to_nat(digits.as_ptr()) }
        }
    };
    let ops: [(&str, fn(u128, u128) -> bool); 3] = [
        ("dec_le", |a, b| a <= b),
        ("dec_lt", |a, b| a < b),
        ("dec_eq", |a, b| a == b),
    ];
    for (op, holds) in ops {
        let lean = op
            .replace("dec_", "dec")
            .replace("le", "Le")
            .replace("lt", "Lt")
            .replace("eq", "Eq");
        let f = Name::from_dotted(&format!("Nat.{lean}"));
        let c = Decl::Extern {
            name: f.clone(),
            params: vec![param(1), param(2)],
            ty: IrType::UInt8,
            ext: vec![ExternEntry::Standard(
                Name::from_dotted("all"),
                format!("lean_nat_{op}"),
            )],
        };
        let test = format!("Test.{op}");
        let body = FnBody {
            instrs: vec![
                Instr::Vdecl(
                    3,
                    IrType::UInt8,
                    Expr::Fap(f.clone(), vec![Arg::Var(1), Arg::Var(2)]),
                ),
                Instr::Vdecl(4, IrType::Object, Expr::Box(IrType::UInt8, 3)),
            ],
            term: Terminal::Ret(Arg::Var(4)),
        };
        let d = Decl::Fdecl {
            name: Name::from_dotted(&test),
            params: vec![param(1), param(2)],
            ty: IrType::Object,
            body,
            info: info(4),
        };
        let env = Arc::new(Decls(HashMap::from([
            (f, Arc::new(c)),
            (Name::from_dotted(&test), Arc::new(d)),
        ])));
        let (_jit, compare) = compile(&env, &test);
        for &a in &edges {
            for &b in &edges {
                let r = compare(number(a), number(b));
                assert_eq!(abi::lean_unbox(r) == 1, holds(a, b), "Nat.{lean} {a} {b}");
            }
        }
    }
}

/// spec 015 FR46, FR100: where code knows two numbers to be small, it compares their boxed forms, and gets what Lean gets. In
/// `f x y := if x + 1 < y then (compare x + 1 with x + 1) else 10`, the alternative runs in a version that knows `x + 1` small
/// where it is, and in a general one where it's past the small numbers. 30 says that `x + 1` is at most, not below, and equal
/// to itself. (With `Nat.decLe` of two numbers known small compiled as `<`, no other test noticed.)
#[test]
fn numbers_known_small_compare_as_lean_does() {
    setup();
    let ctor = |cidx: u32| CtorInfo {
        name: Name::from_dotted(if cidx == 0 { "Bool.false" } else { "Bool.true" }),
        cidx,
        size: 0,
        usize: 0,
        ssize: 0,
    };
    let case = |c: u32, no: FnBody, yes: FnBody| Terminal::Case {
        tid: Name::from_dotted("Bool").into(),
        x: c,
        x_ty: IrType::UInt8,
        alts: vec![Alt::Ctor(ctor(0), no), Alt::Ctor(ctor(1), yes)],
    };
    let says = |x: u32, n: u64| FnBody {
        instrs: vec![lit(x, n)],
        term: Terminal::Ret(Arg::Var(x)),
    };
    let compares = |x: u32, op: &str, a: u32, b: u32| {
        let f = Name::from_dotted(&format!("Nat.{op}"));
        Instr::Vdecl(
            x,
            IrType::UInt8,
            Expr::Fap(f, vec![Arg::Var(a), Arg::Var(b)]),
        )
    };
    let equal = FnBody {
        instrs: vec![compares(9, "decEq", 6, 4)],
        term: case(9, says(20, 21), says(21, 30)),
    };
    let not_below = FnBody {
        instrs: vec![compares(8, "decLt", 6, 4)],
        term: case(8, equal, says(22, 22)),
    };
    let at_most = FnBody {
        instrs: vec![op(6, "Nat.add", 1, 3), compares(7, "decLe", 6, 4)],
        term: case(7, says(23, 20), not_below),
    };
    let f = Name::from_dotted("Test.compares");
    let d = Decl::Fdecl {
        name: f.clone(),
        params: vec![param(1), param(2)],
        ty: IrType::TObject,
        body: FnBody {
            instrs: vec![
                lit(3, 1),
                op(4, "Nat.add", 1, 3),
                compares(5, "decLt", 4, 2),
            ],
            term: case(5, says(24, 10), at_most),
        },
        info: info(24),
    };
    let comparison = |op: &str, symbol: &str| {
        let n = Name::from_dotted(&format!("Nat.{op}"));
        let d = Decl::Extern {
            name: n.clone(),
            params: vec![param(1), param(2)],
            ty: IrType::UInt8,
            ext: vec![ExternEntry::Standard(
                Name::from_dotted("all"),
                symbol.to_string(),
            )],
        };
        (n, Arc::new(d))
    };
    let env = Arc::new(Decls(HashMap::from([
        nat_extern("add"),
        comparison("decLe", "lean_nat_dec_le"),
        comparison("decLt", "lean_nat_dec_lt"),
        comparison("decEq", "lean_nat_dec_eq"),
        (f, Arc::new(d)),
    ])));
    let (_jit, run) = compile(&env, "Test.compares");
    let max = (1usize << 63) - 1;
    let small = [
        (5, 7),
        (5, 6),
        (5, 100),
        (0, 2),
        (max - 2, max),
        (max - 1, max),
    ];
    for (x, y) in small {
        let r = run(abi::lean_box(x), abi::lean_box(y));
        assert_eq!(
            abi::lean_unbox(r),
            if x + 1 < y { 30 } else { 10 },
            "{x} {y}"
        );
    }
    // `x + 1` is the largest small number, and the smallest big one
    for x in [max - 1, max] {
        assert_eq!(abi::lean_unbox(run(abi::lean_box(x), big())), 30, "{x}");
    }
}

/// spec 047 FR3: a literal divisor has no zero test (a power of two is a shift, or a mask), and gives Lean's quotients
/// and remainders of any number: small ones at each edge, the largest small one, the first big one, bigger ones.
#[test]
fn a_literal_divides_any_number() {
    setup();
    let divisors = [
        1u64,
        2,
        3,
        7,
        256,
        1_000_003,
        1 << 31,
        (1 << 61) + 1,
        1 << 61,
    ];
    let mut all = decls();
    for (i, d) in divisors.into_iter().enumerate() {
        for f in ["div", "mod"] {
            let body = vec![lit(3, d), op(4, &format!("Nat.{f}"), 1, 3)];
            all.extend([function(&format!("Test.{f}{i}"), body, 4)]);
        }
    }
    let env = Arc::new(Decls(all));
    for (i, d) in divisors.into_iter().enumerate() {
        let d = u128::from(d);
        let (_jit, div) = compile(&env, &format!("Test.div{i}"));
        let (_jit2, rem) = compile(&env, &format!("Test.mod{i}"));
        let small = (1u128 << 63) - 1;
        let edges = [
            small - 1,
            small,
            small + 1,
            1 << 64,
            1 << 70,
            (1 << 70) + 12345,
        ];
        for x in [0, 1, d - 1, d, d + 1, 3 * d - 1, 3 * d]
            .into_iter()
            .chain(edges)
        {
            let of = |f: extern "C" fn(Obj, Obj) -> Obj| decimal(f(nat(x), abi::lean_box(0)));
            assert_eq!(
                (of(div), of(rem)),
                ((x / d).to_string(), (x % d).to_string()),
                "{x} by {d}"
            );
        }
    }
}

/// spec 047 FR1: a loop whose accumulator stays below 1000003 gives the same results whatever it starts from, a small
/// number or a big one.
#[test]
fn a_loop_over_small_numbers_takes_a_big_one() {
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
            tid: Name::from_dotted("Bool").into(),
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
    // A big accumulator, small after the first step.
    let r = run(big(), abi::lean_box(0), abi::lean_box(100));
    let start = 1180591620717411303424u128;
    assert_eq!(abi::lean_unbox(r) as u128, reference(start, 100));
    drop(jit);
}

/// spec 047 FR16: an array read at an index that the code boxed (`UInt32.toNat x`) keeps its bounds test: in bounds
/// it reads the element, out of bounds it gives the default as `Array.get!` does.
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

/// spec 047 FR1: a `for i in [0:n]` loop, whose range (start, stop, step) every iteration passes on and reads first,
/// gives Lean's sums over small numbers and over ones past a machine word.
#[test]
fn a_for_loop_over_a_range_gives_leans_sums() {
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
            tid: Name::from_dotted("Bool").into(),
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
    // A big stop (2^70), three steps from it.
    let b = big();
    let start = decimal(b).parse::<u128>().unwrap() - 3;
    // SAFETY: the runtime is loaded; a NUL-terminated decimal.
    let i0 = unsafe { abi::lean_cstr_to_nat(c"1180591620717411303421".as_ptr()) };
    let wide = range(abi::lean_box(0), b, abi::lean_box(1));
    let s = run(wide, abi::lean_box(0), i0);
    assert_eq!(decimal(s), (3 * start + 3).to_string());
    drop(jit);
}
