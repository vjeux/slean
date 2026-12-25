//! spec 048 FR4: what the proof of the ownership checks says each instruction does
//! (`proofs/ownership/Own/State.lean`, the rules of `Eval` and `Run`), against what the machine code
//! slean makes of it does: each is compiled just in time and run on objects whose counts are known.
//! The checks read slean's IR twice, in Lean and in Rust; an instruction both read wrongly the same
//! way would show here.

use slean_base::toolchain::Toolchain;
use std::collections::HashMap;
use std::sync::{Arc, Once};

use slean_ir::abi::{self, Obj, lean_box};
use slean_ir::code::{Code, FnId, intern, name_of};
use slean_ir::interp::Env;
use slean_ir::jit::{Jit, JitEnv};
use slean_ir::name::Name;
use slean_ir::types::{
    Alt, Arg, CtorInfo, Decl, DeclInfo, Expr, ExternEntry, FnBody, Instr, IrType, Left, LitObj,
    LitVal, Nat, Param, Terminal,
};

struct Decls(HashMap<Name, Arc<Decl>>);

impl Env for Decls {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        let d = self.0.get(name_of(f))?;
        Some(Arc::new(slean_ir::code::compile(d).unwrap()))
    }
    fn stock_links(&self, _: &Name) -> bool {
        true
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
        (lean_box(0) as usize, lean_box(0) as usize)
    }
    fn closure_ctx(&self) -> (Obj, Obj) {
        (lean_box(0), lean_box(0))
    }
}

impl JitEnv for Decls {
    fn body(&self, f: &Name) -> Option<Arc<Decl>> {
        self.0.get(f).cloned()
    }
}

fn setup() {
    static INIT: Once = Once::new();
    INIT.call_once(|| {
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("load libleanshared");
        // SAFETY: the runtime is loaded; initialized once.
        unsafe { abi::lean_initialize_runtime_module() };
    });
}

use IrType::{TObject, UInt8, UInt32, UInt64, USize};

fn name(s: &str) -> Name {
    Name::from_dotted(s)
}

fn v(x: u32) -> Arg {
    Arg::Var(x)
}

fn vars(xs: &[u32]) -> Vec<Arg> {
    xs.iter().map(|&x| v(x)).collect()
}

fn info(cidx: u32, size: u32, usize: u32, ssize: u32) -> CtorInfo {
    CtorInfo {
        name: name("T.k"),
        cidx,
        size,
        usize,
        ssize,
    }
}

fn set(x: u32, t: IrType, e: Expr) -> Instr {
    Instr::Vdecl(x, t, e)
}

fn inc(x: u32, n: u32) -> Instr {
    Instr::Inc {
        x,
        n,
        check: true,
        persistent: true,
    }
}

fn dec(x: u32) -> Instr {
    Instr::Dec {
        x,
        n: 1,
        check: true,
        persistent: true,
    }
}

fn ret(instrs: Vec<Instr>, a: Arg) -> FnBody {
    FnBody {
        instrs,
        term: Terminal::Ret(a),
    }
}

fn decl(f: &str, borrow: [bool; 2], body: FnBody) -> (Name, Arc<Decl>) {
    let param = |x: u32| Param {
        x,
        borrow: borrow[x as usize - 1],
        ty: TObject,
    };
    let d = Decl::Fdecl {
        name: name(f),
        params: vec![param(1), param(2)],
        ty: TObject,
        body,
        info: DeclInfo {
            sorry_dep: None,
            max_jp: 9,
            max_var: 99,
        },
    };
    (name(f), Arc::new(d))
}

/// `lean.h`'s inline reads of an element: `Array.getInternalBorrowed α a i h`, and `Array.get!InternalBorrowed α d a i`,
/// which gives `d` for one that is not there.
fn element_reads() -> [(Name, Arc<Decl>); 2] {
    let read = |f: &str, types: [IrType; 4], c: &str| {
        let params = types.into_iter().zip(1..);
        let d = Decl::Extern {
            name: name(f),
            params: params
                .map(|(ty, x)| Param {
                    x,
                    borrow: true,
                    ty,
                })
                .collect(),
            ty: TObject,
            ext: vec![ExternEntry::Standard(name("c"), c.into())],
        };
        (name(f), Arc::new(d))
    };
    let (none, array) = (IrType::Erased, IrType::Object);
    [
        read(
            "Array.getInternalBorrowed",
            [none.clone(), array.clone(), TObject, none.clone()],
            "lean_array_fget_borrowed",
        ),
        read(
            "Array.get!InternalBorrowed",
            [none, TObject, array, TObject],
            "lean_array_get_borrowed",
        ),
    ]
}

/// Runs `body`, a function of two objects (`borrow`: lent, or given), on `args`; beside it are
/// `T.eats x y := dec x; dec y; ret 7`, `T.looks (@& x) (@& y) := ret 7`, `T.keeps x y := (x, y)`, and the constant
/// `T.k := (◾, ◾)`.
fn run(borrow: [bool; 2], body: FnBody, args: [Obj; 2]) -> Obj {
    compile(borrow, body)(args[0], args[1])
}

fn compile(borrow: [bool; 2], body: FnBody) -> extern "C" fn(Obj, Obj) -> Obj {
    setup();
    let seven = || {
        set(
            3,
            IrType::Tagged,
            Expr::Lit(LitVal::Num(Nat::Small(7)), LitObj::default()),
        )
    };
    let [read, read_or] = element_reads();
    let pair = Expr::Ctor(info(0, 2, 0, 0), vec![Arg::Erased; 2]);
    let constant = Decl::Fdecl {
        name: name("T.k"),
        params: Vec::new(),
        ty: TObject,
        body: ret(vec![set(1, TObject, pair)], v(1)),
        info: DeclInfo {
            max_var: 1,
            ..DeclInfo::default()
        },
    };
    let env = Arc::new(Decls(HashMap::from([
        read,
        read_or,
        (name("T.k"), Arc::new(constant)),
        decl(
            "T.eats",
            [false; 2],
            ret(vec![dec(1), dec(2), seven()], v(3)),
        ),
        decl("T.looks", [true; 2], ret(vec![seven()], v(3))),
        decl(
            "T.keeps",
            [false; 2],
            ret(
                vec![set(3, TObject, Expr::Ctor(info(0, 2, 0, 0), vars(&[1, 2])))],
                v(3),
            ),
        ),
        decl("T.f", borrow, body),
    ])));
    // (`T.keeps` too, so that a closure of it is one of its machine code, not of the interpreter)
    let f = name("T.f");
    let both = [f.clone(), name("T.keeps")];
    for f in &both {
        intern(f);
    }
    let mut jit = Jit::new(env.clone(), env).expect("a JIT");
    let compiled = jit.compile_unregistered(&both).expect("compiled");
    let addr = compiled
        .iter()
        .find(|(n, _)| *n == f)
        .expect("its address")
        .1;
    // (its code stays: closures made here point into it)
    std::mem::forget(jit);
    // SAFETY: a function of two objects that returns one.
    unsafe { std::mem::transmute::<usize, extern "C" fn(Obj, Obj) -> Obj>(addr) }
}

/// The object's count.
fn rc(o: Obj) -> i32 {
    // SAFETY: a live object of the test's.
    unsafe { (*o).m_rc }
}

/// A constructor object with these fields (their references given to it) and `count` references.
fn cell(tag: u32, fields: &[Obj], numbers: u32, count: i32) -> Obj {
    setup();
    // SAFETY: a new object, its fields written before anything reads it.
    unsafe {
        let o = abi::lean_alloc_ctor(tag, fields.len() as u32, numbers);
        for (i, &x) in (0..).zip(fields) {
            abi::lean_ctor_set(o, i, x);
        }
        for i in 0..numbers as usize {
            *(o as *mut u8).add(8 + 8 * fields.len() + i) = 7 * (i as u8 + 1);
        }
        (*o).m_rc = count;
        o
    }
}

/// An object without fields of objects, held `count` times.
fn leaf(count: i32) -> Obj {
    cell(5, &[], 8, count)
}

fn field(o: Obj, i: u32) -> Obj {
    // SAFETY: a field of a live object of the test's.
    unsafe { abi::lean_ctor_get(o, i) }
}

fn tag_and_size(o: Obj) -> (u8, u8) {
    // SAFETY: a live object's header.
    unsafe { ((*o).m_tag, (*o).m_other) }
}

fn number(o: Obj, at: usize) -> u64 {
    // SAFETY: eight bytes of a live object of the test's.
    unsafe { ((o as *const u8).add(8 + at) as *const u64).read_unaligned() }
}

/// `Eval.ctor`, `Eval.imm`: a new object of count 1 holds its arguments, their counts as they were (a
/// reference to each is given to it); a constructor without fields is its number.
#[test]
fn a_constructor_takes_its_arguments_references() {
    let (a, b) = (leaf(3), leaf(1));
    let e = Expr::Ctor(info(2, 2, 0, 0), vars(&[1, 2]));
    let y = run([false; 2], ret(vec![set(3, TObject, e)], v(3)), [a, b]);
    assert_eq!((rc(y), tag_and_size(y)), (1, (2, 2)));
    assert_eq!((field(y, 0), field(y, 1), rc(a), rc(b)), (a, b, 3, 1));
    let e = Expr::Ctor(info(4, 0, 0, 0), vec![]);
    let y = run([true; 2], ret(vec![set(3, TObject, e)], v(3)), [a, b]);
    assert_eq!(y, lean_box(4));
}

/// `Eval.reuse`, `Eval.reuseNew`: the new object is in the cell of the old one, whose fields are not
/// released and whose numbers stay; its tag and number of objects are the new ones, its count 1. With a
/// tagged scalar, it is in a new cell.
#[test]
fn a_reuse_writes_the_cell_and_releases_nothing() {
    let (a, b, c) = (leaf(1), leaf(2), leaf(4));
    let x = cell(1, &[a, b], 8, 1);
    let kept = number(x, 16);
    let e = Expr::Reuse(1, info(3, 2, 0, 8), Left::default(), vars(&[2, 2]));
    let y = run(
        [false; 2],
        ret(vec![set(3, TObject, e.clone())], v(3)),
        [x, c],
    );
    assert_eq!((y, rc(y), tag_and_size(y)), (x, 1, (3, 2)));
    assert_eq!((field(y, 0), field(y, 1)), (c, c));
    assert_eq!((rc(a), rc(b), rc(c)), (1, 2, 4), "no field was released");
    assert_eq!(number(y, 16), kept);
    let y = run(
        [false; 2],
        ret(vec![set(3, TObject, e)], v(3)),
        [lean_box(0), c],
    );
    assert!(!abi::lean_is_scalar(y));
    assert_eq!(
        (rc(y), tag_and_size(y), field(y, 0), rc(c)),
        (1, (3, 2), c, 4)
    );
}

/// `Own.Left`: what a reuse leaves in the cell as it is, isn't written: its tag and number of objects, and the fields that it names.
/// The rest is. (Where it isn't the same, as here, the proofs' rule is `Eval.reuseOther`, which goes bad, and the check refuses the
/// function.) With a tagged scalar, all is written into a new cell.
#[test]
fn a_reuse_writes_nothing_that_it_leaves() {
    let (a, b, c) = (leaf(1), leaf(2), leaf(4));
    let left = |cell, tag, fields: &[u32]| Left {
        cell,
        tag,
        fields: fields.to_vec(),
    };
    for (left, want) in [
        (left(false, false, &[]), ((3, 2), c, c)),
        (left(true, false, &[]), ((3, 2), c, c)),
        (left(true, true, &[]), ((1, 2), c, c)),
        (left(true, false, &[0]), ((3, 2), a, c)),
        (left(true, true, &[0, 1]), ((1, 2), a, b)),
        (left(false, true, &[1]), ((1, 2), c, b)),
    ] {
        let x = cell(1, &[a, b], 8, 1);
        let e = Expr::Reuse(1, info(3, 2, 0, 8), left.clone(), vars(&[2, 2]));
        let written = || ret(vec![set(3, TObject, e.clone())], v(3));
        let y = run([false; 2], written(), [x, c]);
        assert_eq!((y, rc(y)), (x, 1), "{left:?}");
        assert_eq!(
            (tag_and_size(y), field(y, 0), field(y, 1)),
            want,
            "{left:?}"
        );
        if !left.cell {
            let y = run([false; 2], written(), [lean_box(0), c]);
            let made = (rc(y), tag_and_size(y), field(y, 0), field(y, 1));
            assert_eq!(made, (1, (3, 2), c, c), "{left:?}");
        }
    }
}

/// `Eval.proj`, `Eval.elem`, `Eval.elemElse`: a field read, or an array's element, is the object's still: no count
/// changes (the one reference more is the `inc`'s). What stands for an element that is not there is counted once
/// more, for nobody, unless it is persistent.
#[test]
fn a_field_read_is_not_counted() {
    let (a, b) = (leaf(1), leaf(2));
    let x = cell(1, &[a, b], 0, 1);
    let body = vec![set(3, TObject, Expr::Proj(1, 1)), inc(3, 1)];
    let y = run([true; 2], ret(body, v(3)), [x, lean_box(0)]);
    assert_eq!((y, rc(a), rc(b), rc(x)), (b, 1, 3, 1));
    // SAFETY: a new array with room for two.
    let xs = unsafe {
        let xs = abi::lean_alloc_array(2, 2);
        abi::lean_array_cptr(xs).write(a);
        abi::lean_array_cptr(xs).add(1).write(b);
        xs
    };
    let read = Expr::Fap(
        name("Array.getInternalBorrowed"),
        vec![Arg::Erased, v(1), v(2), Arg::Erased],
    );
    let body = vec![set(3, TObject, read), inc(3, 1)];
    let y = run([true; 2], ret(body, v(3)), [xs, lean_box(0)]);
    assert_eq!((y, rc(a), rc(b), rc(xs)), (a, 2, 3, 1));
    let read = |i: u64, d: Obj| {
        let read = vec![Arg::Erased, v(2), v(1), v(4)];
        let at = Expr::Lit(LitVal::Num(Nat::Small(i)), LitObj::default());
        let body = vec![
            set(4, IrType::Tagged, at),
            set(
                3,
                TObject,
                Expr::Fap(name("Array.get!InternalBorrowed"), read),
            ),
        ];
        run([true; 2], ret(body, v(3)), [xs, d])
    };
    let (d, forever) = (leaf(1), leaf(1));
    assert_eq!((read(1, d), rc(b), rc(d)), (b, 3, 1));
    assert_eq!((read(2, d), rc(b), rc(d)), (d, 3, 2));
    // SAFETY: an object of this test's own.
    unsafe { abi::lean_mark_persistent(forever) };
    assert_eq!((read(2, forever), rc(forever), rc(xs)), (forever, 0, 1));
}

/// `Eval.scalar`, `Run.sset`, `Eval.boxed`, `Eval.small`: a number is read where it was last written, and
/// only there; a boxed one is itself again; a small one needs no cell.
#[test]
fn numbers_are_read_where_they_were_written() {
    // one object field, one `USize`, a `UInt64` and a `UInt8`: at 8, 16 and 24 from the first field
    let x = cell(1, &[lean_box(0)], 17, 1);
    let was = (number(x, 8), number(x, 16));
    let body = vec![
        set(3, UInt32, Expr::Unbox(2)),
        set(
            4,
            UInt8,
            Expr::Lit(LitVal::Num(Nat::Small(200)), LitObj::default()),
        ),
        Instr::SSet(1, 2, 8, 4, UInt8),
        set(5, UInt8, Expr::SProj(2, 8, 1)),
        set(6, UInt64, Expr::SProj(2, 0, 1)),
        set(7, USize, Expr::UProj(1, 1)),
        Instr::USet(1, 1, 7),
        set(8, TObject, Expr::Box(UInt64, 6)),
        set(9, TObject, Expr::Box(USize, 7)),
        set(10, TObject, Expr::Box(UInt8, 5)),
        set(11, TObject, Expr::Box(UInt32, 3)),
        set(
            12,
            TObject,
            Expr::Ctor(info(0, 5, 0, 0), vars(&[1, 8, 9, 10, 11])),
        ),
    ];
    let y = run([false, true], ret(body, v(12)), [x, lean_box(77)]);
    assert_eq!((field(y, 0), rc(x)), (x, 1));
    assert_eq!(
        (number(x, 8), number(x, 16)),
        was,
        "nothing else was written"
    );
    let boxed = [field(y, 1), field(y, 2)];
    assert_eq!(boxed.map(rc), [1, 1], "each in a cell of its own");
    assert_eq!((number(boxed[0], 0), number(boxed[1], 0)), (was.1, was.0));
    assert_eq!((field(y, 3), field(y, 4)), (lean_box(200), lean_box(77)));
}

/// `Run.fn`, `Run.call`: what a function takes is its own (`T.eats` releases it), what it borrows stays its
/// caller's, and its result comes with a reference.
#[test]
fn a_call_takes_what_it_owns_and_leaves_what_it_borrows() {
    let (a, b) = (leaf(4), leaf(3));
    let call = |f: &str| {
        ret(
            vec![
                set(3, TObject, Expr::Fap(name(f), vars(&[1, 2]))),
                inc(1, 1),
            ],
            v(3),
        )
    };
    let y = run([true; 2], call("T.looks"), [a, b]);
    assert_eq!((y, rc(a), rc(b)), (lean_box(7), 5, 3));
    let y = run([false; 2], call("T.eats"), [a, b]);
    assert_eq!((y, rc(a), rc(b)), (lean_box(7), 5, 2));
    let y = run([false; 2], call("T.keeps"), [a, b]);
    assert_eq!(
        (rc(y), field(y, 0), field(y, 1), rc(a), rc(b)),
        (1, a, b, 6, 2)
    );
}

/// `Eval.pap`, `Run.apply`: a closure of count 1 holds its arguments' references; applying it uses up one of
/// its own, and gives its arguments, counted again when it is shared, and the new ones to its function.
#[test]
fn a_closure_holds_its_arguments_and_an_application_uses_it_up() {
    let (a, b) = (leaf(2), leaf(5));
    let pap = set(3, IrType::Object, Expr::Pap(name("T.keeps"), vars(&[1])));
    let f = run([false, true], ret(vec![pap], v(3)), [a, b]);
    assert_eq!((rc(f), rc(a)), (1, 2));
    // SAFETY: the closure's last argument (those before it, just in time, are the interpreter's); one
    // more reference to the closure is the test's.
    unsafe {
        let n = u32::from((*(f as *mut abi::lean_closure_object)).m_num_fixed);
        assert_eq!(abi::lean_closure_get(f, n - 1), a);
        abi::lean_inc_n(f, 1);
    }
    let ap = || ret(vec![set(3, TObject, Expr::Ap(1, vars(&[2])))], v(3));
    let y = run([false; 2], ap(), [f, b]);
    assert_eq!((rc(y), field(y, 0), field(y, 1)), (1, a, b));
    assert_eq!(
        (rc(f), rc(a), rc(b)),
        (1, 3, 5),
        "the closure keeps its argument"
    );
    let y = run([false; 2], ap(), [f, b]);
    assert_eq!(
        (field(y, 0), rc(a), rc(b)),
        (a, 3, 5),
        "the last use gives it away"
    );
}

/// `Eval.const`: just in time, a constant is one object of the interpreter's, counted like any other, and by any
/// thread. (In an object file it is persistent.)
#[test]
fn a_constant_just_in_time_is_a_counted_object() {
    let read = set(3, TObject, Expr::Fap(name("T.k"), vec![]));
    let f = compile([true; 2], ret(vec![read, inc(3, 1)], v(3)));
    let y = f(lean_box(0), lean_box(0));
    let held = rc(y);
    assert!(held < 0, "{held}");
    assert_eq!((f(lean_box(0), lean_box(0)), rc(y)), (y, held - 1));
}

/// `Eval.papOnce`: a closure that holds nothing is made once, and nobody counts it.
#[test]
fn a_closure_of_nothing_is_an_uncounted_object() {
    let f = compile(
        [true; 2],
        ret(
            vec![set(3, IrType::Object, Expr::Pap(name("T.keeps"), vec![]))],
            v(3),
        ),
    );
    let y = f(lean_box(0), lean_box(0));
    assert_eq!((rc(y), f(lean_box(0), lean_box(0))), (0, y));
}

/// `Eval.num`, `Eval.leafOnce`: a number up to 2^63 is itself; a bigger one and a string are objects made
/// once, which nobody counts and `isShared` calls shared: the same one each time.
#[test]
fn a_literal_is_a_number_or_an_uncounted_object() {
    let lit = |l: LitVal| ret(vec![set(3, TObject, Expr::Lit(l, LitObj::default()))], v(3));
    let nothing = [lean_box(0); 2];
    let largest = LitVal::Num(Nat::Small((1 << 63) - 1));
    assert_eq!(
        run([true; 2], lit(largest), nothing),
        lean_box((1 << 63) - 1)
    );
    for l in [
        LitVal::Num(Nat::Small(1 << 63)),
        LitVal::Str("a string".into()),
    ] {
        let f = compile([true; 2], lit(l));
        let y = f(nothing[0], nothing[1]);
        assert!(!abi::lean_is_scalar(y));
        assert_eq!((rc(y), f(nothing[0], nothing[1])), (0, y));
    }
}

/// `Eval.isShared`: 0 for an object with one reference, 1 for one with more and for a persistent one;
/// `case` on it takes the alternative of that number, or the default (`Run.caseCtor`, `caseDefault`).
#[test]
fn is_shared_is_whether_there_is_another_reference() {
    let body = |alts: Vec<Alt>| FnBody {
        instrs: vec![set(3, UInt8, Expr::IsShared(1))],
        term: Terminal::Case {
            tid: name("Bool").into(),
            x: 3,
            x_ty: UInt8,
            alts,
        },
    };
    // (each number a variable of its own: spec 015 FR97)
    let gives = |n: u32| {
        let number = LitVal::Num(Nat::Small(u64::from(n)));
        let number = Expr::Lit(number, LitObj::default());
        ret(vec![set(n, IrType::Tagged, number)], v(n))
    };
    let both = || {
        vec![
            Alt::Ctor(info(0, 0, 0, 0), gives(10)),
            Alt::Ctor(info(1, 0, 0, 0), gives(11)),
        ]
    };
    let default = || {
        vec![
            Alt::Ctor(info(1, 0, 0, 0), gives(11)),
            Alt::Default(gives(12)),
        ]
    };
    for (count, first, second) in [(1, 10, 12), (2, 11, 11), (0, 11, 11)] {
        let x = leaf(count);
        assert_eq!(
            run([true; 2], body(both()), [x, lean_box(0)]),
            lean_box(first)
        );
        assert_eq!(
            run([true; 2], body(default()), [x, lean_box(0)]),
            lean_box(second)
        );
        assert_eq!(rc(x), count);
    }
}

/// `Run.caseCtor`: on an object or a tagged scalar, the alternative of its tag; nothing is counted.
#[test]
fn a_case_goes_by_the_tag() {
    // (each number a variable of its own: spec 015 FR97)
    let gives = |n: u32| {
        let number = LitVal::Num(Nat::Small(u64::from(n)));
        let number = Expr::Lit(number, LitObj::default());
        ret(vec![set(n, IrType::Tagged, number)], v(n))
    };
    let body = || FnBody {
        instrs: vec![],
        term: Terminal::Case {
            tid: name("T").into(),
            x: 1,
            x_ty: TObject,
            alts: vec![
                Alt::Ctor(info(0, 0, 0, 0), gives(10)),
                Alt::Ctor(info(1, 1, 0, 0), gives(11)),
                Alt::Ctor(info(2, 1, 0, 0), gives(12)),
            ],
        },
    };
    let (one, two) = (cell(1, &[lean_box(0)], 0, 1), cell(2, &[lean_box(0)], 0, 3));
    for (x, want) in [(lean_box(0), 10), (one, 11), (two, 12)] {
        assert_eq!(run([true; 2], body(), [x, lean_box(0)]), lean_box(want));
    }
    assert_eq!((rc(one), rc(two)), (1, 3));
}

/// `Run.set`, `Run.setTag`: a field written takes the new value's reference and does not release the old
/// one's; a tag written changes nothing else.
#[test]
fn a_field_written_is_not_released() {
    let (a, b, c) = (leaf(3), leaf(1), leaf(6));
    let x = cell(1, &[a, b], 0, 1);
    let body = vec![Instr::Set(1, 0, v(2)), Instr::SetTag(1, 4)];
    let y = run([false; 2], ret(body, v(1)), [x, c]);
    assert_eq!((y, tag_and_size(y), rc(y)), (x, (4, 2), 1));
    assert_eq!(
        (field(y, 0), field(y, 1), rc(a), rc(b), rc(c)),
        (c, b, 3, 1, 6)
    );
}

/// `Run.inc`, `Run.incImm`, `Run.incPers`, `Run.dec`: `n` references more; one less, and with the last one the
/// object is gone and its fields have one less each; a tagged scalar and a persistent object are not
/// counted.
#[test]
fn counting_is_by_one_reference_and_the_last_frees() {
    let counts = |i: Vec<Instr>, x: Obj| run([false; 2], ret(i, v(2)), [x, lean_box(0)]);
    let (a, b) = (leaf(2), leaf(0));
    counts(vec![inc(1, 3)], a);
    counts(vec![dec(1)], a);
    assert_eq!(rc(a), 4);
    counts(vec![inc(1, 3), dec(1)], b);
    assert_eq!(rc(b), 0);
    counts(vec![inc(1, 3), dec(1), dec(1)], lean_box(3));
    let (c, d) = (leaf(2), leaf(3));
    let inner = cell(1, &[d], 0, 1);
    let x = cell(1, &[c, inner], 0, 2);
    counts(vec![dec(1)], x);
    assert_eq!((rc(x), rc(c), rc(d), rc(inner)), (1, 2, 3, 1));
    counts(vec![dec(1)], x);
    assert_eq!(
        (rc(c), rc(d)),
        (1, 2),
        "the last reference frees it and what only it held"
    );
}

/// `Run.del`, `Run.delImm`: the cell alone is freed: its fields' counts stay, and later objects get its
/// memory; a tagged scalar has none.
#[test]
fn a_del_frees_the_cell_and_not_its_fields() {
    let (a, b) = (leaf(2), leaf(1));
    let nine = lean_box(9);
    let del = compile([false; 2], ret(vec![Instr::Del(1)], v(2)));
    let mut addresses = std::collections::HashSet::new();
    for _ in 0..20_000 {
        let x = cell(1, &[a, b], 0, 1);
        addresses.insert(x as usize);
        assert_eq!(del(x, nine), nine);
    }
    assert_eq!((rc(a), rc(b)), (2, 1));
    assert!(addresses.len() < 10_000, "{} cells", addresses.len());
    assert_eq!(del(lean_box(0), nine), nine);
}

/// `Run.jmp`: a join point's parameters are bound to the values given, in order, and nothing is counted.
#[test]
fn a_jump_binds_its_arguments() {
    let (a, b) = (leaf(2), leaf(3));
    let param = |x: u32| Param {
        x,
        borrow: false,
        ty: TObject,
    };
    let pair = set(6, TObject, Expr::Ctor(info(0, 2, 0, 0), vars(&[4, 5])));
    let body = FnBody {
        instrs: vec![Instr::Jdecl(
            3,
            vec![param(4), param(5)],
            ret(vec![pair], v(6)),
        )],
        term: Terminal::Jmp(3, vars(&[2, 1])),
    };
    let y = run([false; 2], body, [a, b]);
    assert_eq!((field(y, 0), field(y, 1), rc(a), rc(b)), (b, a, 2, 3));
}
