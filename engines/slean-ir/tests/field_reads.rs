//! spec 043 FR20, spec 017 FR72: the interpreter and just-in-time code tell of the reads of the fields
//! someone watches, of objects of the shapes they watch. Its own process: what is watched is the
//! process's.

use slean_base::toolchain::Toolchain;
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use slean_ir::abi::{self, Boxed, Held, Obj};
use slean_ir::code::{Code, FnId, intern, name_of};
use slean_ir::field_reads::{Watched, header, watch};
use slean_ir::interp::{Env, run_boxed, with_interpreter};
use slean_ir::jit::{Jit, JitEnv};
use slean_ir::name::Name;
use slean_ir::types::{
    Alt, Arg, CtorInfo, Decl, DeclInfo, Expr, FnBody, Instr, IrType, LitVal, Nat, Param, Terminal,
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

/// The number of [`decls`]' function that lets go of field 1 and gives field 0 back, of an object that it has alone.
const TAKEN_APART: u32 = 102;

/// The same that lets go of both, as the last of them of an object that others don't have either.
const LET_GO: u32 = 103;

/// The same that reads field 0 before it asks whether something else holds the object, as Lean's compiler has it.
const READ_BEFORE: u32 = 104;

/// The number of [`decls`]' function that gives a copy of its object of 5 fields, with field 0 in the place of field 1.
const COPIED: u32 = 105;

/// The number of [`decls`]' function that reads fields 1, 2, 0 and once more 1 right behind each other, and gives a new object with what it got.
const TOGETHER: u32 = 106;

/// The same as [`TAKEN_APART`] that reads both fields before it lets go of the first of them.
const APART_TOGETHER: u32 = 107;

fn read(x: u32, i: u32) -> Instr {
    Instr::Vdecl(x, IrType::TObject, Expr::Proj(i, 1))
}

fn inc(x: u32) -> Instr {
    Instr::Inc {
        x,
        n: 1,
        check: true,
        persistent: false,
    }
}

fn dec(x: u32) -> Instr {
    Instr::Dec {
        x,
        n: 1,
        check: true,
        persistent: false,
    }
}

/// `Test.field102 (x_1 : obj) : tobj` and its kind, which take their object: `before`, and then, where nothing else holds the object, `alone`, and else
/// `shared`; each of them returns what its variable has.
fn taken_apart(before: Vec<Instr>, alone: (Vec<Instr>, u32), shared: (Vec<Instr>, u32)) -> FnBody {
    let alt = |cidx, (instrs, x)| {
        let bit = CtorInfo {
            name: Name::from_dotted("Bool"),
            cidx,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let term = Terminal::Ret(Arg::Var(x));
        Alt::Ctor(bit, FnBody { instrs, term })
    };
    let asked = Instr::Vdecl(5, IrType::UInt8, Expr::IsShared(1));
    FnBody {
        instrs: before.into_iter().chain([asked]).collect(),
        term: Terminal::Case {
            tid: Name::from_dotted("Bool").into(),
            x: 5,
            x_ty: IrType::UInt8,
            alts: vec![alt(0, alone), alt(1, shared)],
        },
    }
}

/// `Test.field<i> (x_1 : @& obj) : tobj := proj[i] x_1`; and
/// `Test.field100`, `proj[3] x_1` in each alternative of a `case` on `x_1`, whose constructors have 8
/// fields and a byte; `Test.field101`, the same with the alternatives the other way round; and [`taken_apart`]'s, which take their object.
fn decls() -> Arc<Decls> {
    let read = |i, x| FnBody {
        instrs: vec![self::read(x, i), inc(x)],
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
    let zero = Instr::Vdecl(
        2,
        IrType::TObject,
        Expr::Lit(LitVal::Num(Nat::from_limbs(vec![100])), Default::default()),
    );
    // (from the last field to the first, as Lean's compiler has it)
    let r = self::read;
    let lost = || vec![r(4, 1), dec(4)];
    let shared = || (vec![r(6, 0), inc(6), dec(1)], 6);
    let taken = [lost(), vec![r(2, 0), Instr::Del(1)]].concat();
    let let_go = [lost(), vec![r(3, 0), dec(3), Instr::Del(1), zero]].concat();
    let together = vec![r(4, 1), r(2, 0), dec(4), Instr::Del(1)];
    let read_before = [lost(), vec![Instr::Del(1)]].concat();
    let apart = [
        (TAKEN_APART, taken_apart(vec![], (taken, 2), shared())),
        (LET_GO, taken_apart(vec![], (let_go, 2), shared())),
        (APART_TOGETHER, taken_apart(vec![], (together, 2), shared())),
        (
            READ_BEFORE,
            taken_apart(vec![r(2, 0)], (read_before, 2), (vec![inc(2), dec(1)], 2)),
        ),
    ];
    let five = CtorInfo {
        name: Name::from_dotted("Test.Five.mk"),
        cidx: 0,
        size: 5,
        usize: 0,
        ssize: 0,
    };
    let fields = [2, 2, 3, 4, 5].map(Arg::Var).to_vec();
    let new = Instr::Vdecl(6, IrType::Object, Expr::Ctor(five.clone(), fields));
    let taken = [(2, 0), (3, 2), (4, 3), (5, 4)].into_iter();
    let taken = taken.flat_map(|(x, i)| [r(x, i), inc(x)]);
    let copied = FnBody {
        instrs: taken.chain([inc(2), new]).collect(),
        term: Terminal::Ret(Arg::Var(6)),
    };
    let four = CtorInfo {
        name: Name::from_dotted("Test.Four.mk"),
        size: 4,
        ..five.clone()
    };
    let reads = [(2, 1), (3, 2), (4, 0), (5, 1)].map(|(x, i)| r(x, i));
    let new = Expr::Ctor(four, [2, 3, 4, 5].map(Arg::Var).to_vec());
    let new = [2, 3, 4, 5]
        .map(inc)
        .into_iter()
        .chain([Instr::Vdecl(6, IrType::Object, new)]);
    let together = FnBody {
        instrs: reads.into_iter().chain(new).collect(),
        term: Terminal::Ret(Arg::Var(6)),
    };
    Arc::new(Decls(
        bodies
            .chain([(COPIED, copied), (TOGETHER, together)])
            .chain(matched)
            .chain(apart)
            .map(|(i, body)| {
                let d = Decl::Fdecl {
                    name: field(i),
                    params: vec![Param {
                        x: 1,
                        borrow: ![TAKEN_APART, LET_GO, READ_BEFORE, APART_TOGETHER].contains(&i),
                        ty: IrType::Object,
                    }],
                    ty: IrType::TObject,
                    body,
                    info: DeclInfo {
                        sorry_dep: None,
                        max_jp: 0,
                        max_var: 6,
                    },
                };
                (field(i), Arc::new(d))
            })
            .collect(),
    ))
}

/// Who was told of a read: the object, 0 for one that nobody may look into, the number of the field that's watched, and what that field holds.
static TOLD: Mutex<Vec<(usize, u32, usize)>> = Mutex::new(Vec::new());

/// The objects and the fields' numbers, each told with `value`: what the function has read.
fn told_with(value: Obj) -> Vec<(usize, u32)> {
    let told = std::mem::take(&mut *TOLD.lock().unwrap()).into_iter();
    told.map(|(o, number, v)| {
        assert_eq!(v, value as usize, "what the field {number} holds");
        (o, number)
    })
    .collect()
}

/// What whoever is told under the number [`MADE`] puts into field 1 of that object, if it's not 0: as an import's map is made when somebody first reads it.
static MAKES: AtomicUsize = AtomicUsize::new(0);

fn tell(number: u32, o: Obj, value: Obj) {
    let told = (o as usize, number, value as usize);
    TOLD.lock().unwrap().push(told);
    let made = MAKES.load(Ordering::Relaxed);
    if number == MADE && made != 0 {
        // SAFETY: a live object with 3 fields, which nobody else has, and an array that's never freed.
        unsafe { abi::lean_ctor_set(o, 1, made as Obj) };
    }
}

/// A constructor object with fields 100, 101, … and `scalars` bytes of others.
fn object(tag: u32, fields: u32, scalars: u32) -> Obj {
    of(
        tag,
        &(100..)
            .map(abi::lean_box)
            .take(fields as usize)
            .collect::<Vec<_>>(),
        scalars,
    )
}

/// The constructor object `tag` with these fields, which it takes, and `scalars` bytes of others.
fn of(tag: u32, fields: &[Obj], scalars: u32) -> Obj {
    // SAFETY: a fresh object, each of its fields set.
    unsafe {
        let o = abi::lean_alloc_ctor(tag, fields.len() as u32, scalars);
        for (i, x) in (0..).zip(fields) {
            abi::lean_ctor_set(o, i, *x);
        }
        o
    }
}

/// A new array without elements.
fn array() -> Obj {
    // SAFETY: a fresh object of this size, its header written, its length and room 0.
    unsafe {
        let o = abi::lean_alloc_object(std::mem::size_of::<abi::lean_array_object>());
        abi::lean_set_st_header(o, abi::LeanArray.into(), 0);
        let a = o.cast::<abi::lean_array_object>();
        ((*a).m_size, (*a).m_capacity) = (0, 0);
        o
    }
}

/// A new text.
fn text() -> Obj {
    // SAFETY: a string with its NUL behind it.
    unsafe { abi::lean_mk_string_unchecked(c"text".as_ptr(), 4, 4) }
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

    // (known by nothing but its header)
    let by_header = |field, header| Watched {
        field,
        header,
        known_by: &[],
        number: field,
        moves: true,
        whole: false,
    };
    // Compiled before anyone watched, and run after.
    let before = compile(5);
    let (h8, h7) = (header(0, 8, 1), header(0, 7, 2));
    // (of the second constructor of a type)
    let h6 = header(1, 6, 0);
    let alone = [(0, h8), (3, h8), (3, h7), (3, h6)].map(|(i, h)| by_header(i, h));
    assert!(watch(&alone, tell), "no code reads fields 0 and 3");
    assert!(watch(&pairs(), tell), "nor in a pair");
    assert_eq!(abi::lean_unbox(before(eight)), 105);
    assert_eq!(told_with(abi::lean_box(105)), []);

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
                let value = run(i, o);
                assert_eq!(abi::lean_unbox(value), 100 + i as usize);
                let tells = i == 3 && (o == eight || o == seven) || i == 0 && o == eight;
                let expected = if tells { vec![(o as usize, i)] } else { vec![] };
                assert_eq!(told_with(value), expected, "field {i}");
            }
        }
        // Where the code knows the constructor: told of the watched one's, and not of the other's, which
        // differs in its tag. Two alternatives that share a block know no header there, whichever comes first.
        for f in [MATCHED, MATCHED_BACK] {
            for (o, expected) in [(eight, vec![(eight as usize, 3)]), (others[0], vec![])] {
                assert_eq!(abi::lean_unbox(run(f, o)), 103);
                let told = told_with(abi::lean_box(103));
                assert_eq!(told, expected, "under a case ({f})");
            }
        }
    }

    // One that's watched of a type's second constructor, and not where the first has the same fields.
    let first = object(0, 6, 0);
    for run in runs {
        for (o, expected) in [(second, vec![(second as usize, 3)]), (first, vec![])] {
            assert_eq!(abi::lean_unbox(run(3, o)), 103);
            let told = told_with(abi::lean_box(103));
            assert_eq!(told, expected, "by its constructor");
        }
    }

    // One that isn't told of what only moves: a copy of the structure with another field 1 in it is made untold, and
    // who reads field 2 out of the object, or of its copy, is told. The field holds a number: another structure of the shape, which holds
    // something else there, is told of to nobody.
    static NUMBERS: [Held; 1] = [holds(2, abi::LeanMPZ, abi::LeanMPZ, Boxed::Any)];
    let five = object(0, 5, 0);
    let moved = Watched {
        number: MOVES,
        moves: false,
        known_by: &NUMBERS,
        ..by_header(2, header(0, 5, 0))
    };
    assert!(watch(&[moved], tell), "no code reads field 2");
    let compiled = [2, COPIED].map(|i| (i, compile(i)));
    let runs: [&dyn Fn(u32, Obj) -> Obj; 2] = [
        &|i, o| {
            let (_, f) = compiled.iter().find(|(j, _)| *j == i).expect("compiled");
            f(o)
        },
        runs[1],
    ];
    for run in runs {
        assert_eq!(abi::lean_unbox(run(2, five)), 102);
        assert_eq!(told_with(abi::lean_box(102)), [(five as usize, MOVES)]);
        let copy = run(COPIED, five);
        assert_eq!(told_with(abi::lean_box(0)), [], "a copy");
        assert_eq!(abi::lean_unbox(run(2, copy)), 102);
        let its = told_with(abi::lean_box(102));
        assert_eq!(its, [(copy as usize, MOVES)], "its field");
        // SAFETY: a string of digits.
        let large = unsafe { abi::lean_cstr_to_nat(c"123456789012345678901234567890".as_ptr()) };
        for (value, is_told) in [(large, true), (object(1, 1, 0), false), (text(), false)] {
            let fields = [0, 1, 2, 3, 4].map(|i| if i == 2 { value } else { abi::lean_box(i) });
            let o = of(0, &fields, 0);
            assert_eq!(run(2, o), value);
            let expected = is_told.then_some((o as usize, MOVES));
            assert_eq!(told_with(value), expected.as_slice(), "what it holds");
        }
    }

    told_by_what_it_holds(&env);
    told_of_reads_behind_each_other(&env);
    nobody_looks_into_what_lost_a_part(&env);
    told_where_a_function_has_all_of_it();

    // Watched again: nothing new.
    assert!(watch(&[by_header(0, h8), by_header(3, h7)], tell));
    // A field that code compiled before reads untold, of this shape or at all: whoever watches it now is
    // told so.
    assert!(!watch(&[by_header(0, h7)], tell));
    assert!(!watch(&[by_header(5, h8)], tell));
}

/// The number under which a field is watched whose watcher isn't told of what only moves.
const MOVES: u32 = 24;

/// The first of the numbers under which fields are watched for functions that go through objects whatever they are.
const WHOLE: u32 = 30;

/// The first of the numbers under which fields are watched that are read right behind each other, and that of one whose watcher makes what's in it.
const BEHIND: u32 = 40;
const MADE: u32 = 50;

/// The numbers under which a file's map is watched, by its text and by its array; a pair of two constructors' objects, the second of which may be `box(0)`,
/// by its first; three such fields, whose code is too large to ask in place; and three fields the first of which is a number.
const MAPS_TEXT: u32 = 20;
const MAPS_ARRAY: u32 = 21;
const TWO: u32 = 22;
const SIX: u32 = 23;
const NUMBER: u32 = 25;
const PIECE: u32 = 26;

const fn holds(field: u8, first: u8, last: u8, boxed: Boxed) -> Held {
    Held {
        field,
        first,
        last,
        boxed,
        a_files: false,
    }
}

static MAP: [Held; 2] = [
    holds(0, abi::LeanString, abi::LeanString, Boxed::None),
    holds(1, abi::LeanArray, abi::LeanArray, Boxed::None),
];
/// (The text of a file whose commands' reads are noted.)
static A_FILES: [Held; 1] = [Held {
    a_files: true,
    ..holds(0, abi::LeanString, abi::LeanString, Boxed::None)
}];
static CONSTRUCTORS: [Held; 2] = [
    holds(0, 0, abi::LeanMaxCtorTag, Boxed::None),
    holds(1, 0, abi::LeanMaxCtorTag, Boxed::Zero),
];

static A_NUMBER: [Held; 1] = [holds(0, abi::LeanMPZ, abi::LeanMPZ, Boxed::Any)];

/// Two structures of one shape, a pair, one of six fields, one of three that has a number, and one of three that has a file's text.
fn pairs() -> [Watched; 6] {
    let known = |field, objs, known_by, number| Watched {
        field,
        header: header(0, objs, 0),
        known_by,
        number,
        moves: true,
        whole: false,
    };
    [
        known(0, 2, &MAP, MAPS_TEXT),
        known(1, 2, &MAP, MAPS_ARRAY),
        known(0, 2, &CONSTRUCTORS, TWO),
        known(0, 6, &CONSTRUCTORS, SIX),
        known(0, 3, &A_NUMBER, NUMBER),
        known(1, 3, &A_FILES, PIECE),
    ]
}

/// The function `Test.field<i>` in code compiled just in time (`quick`: the first tier's), and in the interpreter: each is given its object, which it
/// borrows or takes, and gives what it returns.
fn ways(env: &Arc<Decls>, i: u32) -> Vec<(&'static str, Box<dyn Fn(Obj) -> Obj>)> {
    let f = field(i);
    let _ = intern(&f);
    let compiled = |quick| {
        let mut jit = Jit::new_tier(env.clone(), env.clone(), quick).expect("a JIT");
        let compiled = jit.compile_unregistered(std::slice::from_ref(&f));
        let addr = compiled.expect("compiled")[0].1;
        // (its memory is the process's)
        std::mem::forget(jit);
        // SAFETY: the function takes one object and gives one.
        let f: extern "C" fn(Obj) -> Obj = unsafe { std::mem::transmute(addr) };
        Box::new(move |o| f(o)) as Box<dyn Fn(Obj) -> Obj>
    };
    let env = env.clone();
    let interpreted = move |o| {
        with_interpreter(env.clone(), None, |interp| {
            run_boxed(interp, intern(&field(i)), &mut [o]).expect("it runs")
        })
    };
    vec![
        ("compiled", compiled(false)),
        ("compiled quickly", compiled(true)),
        ("interpreted", Box::new(interpreted)),
    ]
}

/// spec 043 FR20: of objects of one shape only those are told of whose fields hold what the structure is known by. The state of a loop is a pair wherever it's
/// two numbers, and nobody is called for it.
fn told_by_what_it_holds(env: &Arc<Decls>) {
    let (some, none) = (object(1, 1, 0), abi::lean_box(0));
    let numbers = [abi::lean_box(7), abi::lean_box(8)];
    let (text, array) = (text(), array());
    // (what is told of when the first field is read, and when the second is)
    let cases: [([Obj; 2], [&[u32]; 2]); 9] = [
        ([text, array], [&[MAPS_TEXT], &[MAPS_ARRAY]]),
        ([some, some], [&[TWO], &[]]),
        ([some, none], [&[TWO], &[]]),
        ([none, some], [&[], &[]]),
        ([some, numbers[0]], [&[], &[]]),
        ([array, text], [&[], &[]]),
        ([text, none], [&[], &[]]),
        ([numbers[0], array], [&[], &[]]),
        (numbers, [&[], &[]]),
    ];
    for i in [0, 1] {
        for (how, run) in ways(env, i) {
            for (fields, expected) in &cases {
                let o = of(0, fields, 0);
                assert_eq!(run(o), fields[i as usize]);
                let expected: Vec<_> = (expected[i as usize].iter())
                    .map(|n| (o as usize, *n))
                    .collect();
                let told = told_with(fields[i as usize]);
                assert_eq!(told, expected, "field {i} of {fields:?}, {how}");
            }
        }
    }
    // SAFETY: a string of digits.
    let large = unsafe { abi::lean_cstr_to_nat(c"123456789012345678901234567890".as_ptr()) };
    let others = [none, numbers[0], large, some, text, array];
    for (how, run) in ways(env, 0) {
        for (k, first) in others.into_iter().enumerate() {
            let o = of(0, &[first, some, text], 0);
            assert_eq!(run(o), first);
            let expected = (k < 3).then_some((o as usize, NUMBER));
            assert_eq!(told_with(first), expected.as_slice(), "{first:?}, {how}");
        }
    }
    // A piece of a text: told of only where that text says that it's a file's, or where any may be one.
    let [own, another] = [(); 2].map(|()| self::text());
    // SAFETY: a live string, which nothing else holds.
    unsafe { (*own).m_other |= abi::STRING_IS_A_FILES };
    for any in [false, true] {
        for (how, run) in ways(env, 1) {
            for (whose, tells) in [(own, true), (another, any), (some, false), (none, false)] {
                let o = of(0, &[whose, numbers[0], numbers[1]], 0);
                assert_eq!(run(o), numbers[0]);
                let expected = tells.then_some((o as usize, PIECE));
                let told = told_with(numbers[0]);
                assert_eq!(told, expected.as_slice(), "{whose:?}, {how}, {any}");
            }
        }
        abi::ANY_MAY_BE_A_FILES.store(abi::STRING_IS_A_FILES, Ordering::Relaxed);
    }
    abi::ANY_MAY_BE_A_FILES.store(0, Ordering::Relaxed);
    // An object whose shape no code asks about in place: who's called asks.
    let rest = [numbers[0]; 4];
    for (how, run) in ways(env, 0) {
        for (second, tells) in [
            (none, true),
            (some, true),
            (text, false),
            (numbers[0], false),
        ] {
            let o = of(0, &[&[some, second], &rest[..]].concat(), 0);
            assert_eq!(run(o), some);
            let expected = if tells {
                vec![(o as usize, SIX)]
            } else {
                vec![]
            };
            assert_eq!(told_with(some), expected, "{second:?}, {how}");
        }
    }
}

/// spec 043 FR20: code asks once about reads of one object that are right behind each other, before the first of them, by one multiplication of its header and one
/// comparison. Whoever is told of what they read is told the same as by the interpreter, which asks at each read: of objects of many shapes, watched and not, with
/// many things in them, and in the same order. And where the first who's told makes what the field holds, the function gets that at each of its reads.
fn told_of_reads_behind_each_other(env: &Arc<Decls>) {
    static AN_ARRAY: [Held; 1] = [holds(1, abi::LeanArray, abi::LeanArray, Boxed::None)];
    static OR_NONE: [Held; 1] = [holds(2, 0, abi::LeanMaxCtorTag, Boxed::Zero)];
    static BOTH: [Held; 2] = [
        holds(0, abi::LeanString, abi::LeanString, Boxed::None),
        holds(2, abi::LeanMPZ, abi::LeanMPZ, Boxed::Any),
    ];
    // (as a map that waits has something of slean's own there)
    static A_TEXT: [Held; 1] = [holds(2, abi::LeanString, abi::LeanString, Boxed::None)];
    let last = abi::LeanMaxCtorTag;
    let shapes: [(u32, u8, u8, usize, &'static [Held]); 10] = [
        (1, 0, 3, 1, &AN_ARRAY),
        (2, 0, 3, 1, &OR_NONE),
        (1, 0, 4, 0, &BOTH),
        (1, 0, 4, 0, &AN_ARRAY),
        (2, 0, 5, 1, &OR_NONE),
        (1, 0, 5, 1, &BOTH),
        (0, 0, 8, 9, &[]),
        (2, 0, 8, 1, &BOTH),
        (2, last, 3, 0, &OR_NONE),
        (1, last, 3, 0, &A_TEXT),
    ];
    let all = (BEHIND..).zip(shapes);
    let all = all.map(|(number, (field, tag, objs, scalars, known_by))| Watched {
        field,
        header: header(tag, objs, scalars),
        known_by,
        number: if tag == last && field == 1 {
            MADE
        } else {
            number
        },
        moves: true,
        whole: false,
    });
    // (the functions that read one of these alone are compiled by now, and tell of fewer)
    let _ = watch(&all.collect::<Vec<_>>(), tell);
    let (zero, number) = (abi::lean_box(0), abi::lean_box(7));
    let (text, array, some) = (text(), array(), object(1, 1, 0));
    let values = [zero, number, text, array, some];
    let runs = ways(env, TOGETHER);
    let took = || std::mem::take(&mut *TOLD.lock().unwrap());
    let mut told_of = HashMap::new();
    for (tag, objs) in [0, 1, 3, last.into()]
        .into_iter()
        .flat_map(|tag| (3..=9).map(move |n| (tag, n)))
    {
        for (scalars, held) in (0..3 * 125).map(|k| ([0, 1, 9][k / 125], k % 125)) {
            let held = [held / 25, held / 5 % 5, held % 5].map(|k| values[k]);
            let o = of(tag, &[&held[..], &vec![number; objs - 3]].concat(), scalars);
            let mut told = runs.iter().map(|(how, run)| {
                let new = run(o);
                // SAFETY: a new object with four fields.
                let got = [0, 1, 2, 3].map(|i| unsafe { abi::lean_ctor_get(new, i) });
                assert_eq!(got, [1, 2, 0, 1].map(|i| held[i]), "what's read, {how}");
                (*how, took())
            });
            let (_, first) = told.next().expect("one way");
            for (how, others) in told {
                assert_eq!(first, others, "{tag}, {objs}, {scalars}, {held:?}: {how}");
            }
            (first.iter()).for_each(|(_, number, _)| *told_of.entry(*number).or_insert(0) += 1);
        }
    }
    let all = (BEHIND..BEHIND + 9).chain([MADE]);
    assert!(
        all.into_iter().all(|n| told_of.contains_key(&n)),
        "{told_of:?}"
    );
    // Who's told first makes the array, and the function has it at both reads of the field.
    // SAFETY: a live object, which nobody else knows.
    unsafe { (*array).m_rc = 0 };
    MAKES.store(array as usize, Ordering::Relaxed);
    for (how, run) in &runs {
        let new = run(of(last.into(), &[number, zero, text], 0));
        // SAFETY: a new object with four fields.
        let got = [0, 1, 2, 3].map(|i| unsafe { abi::lean_ctor_get(new, i) });
        assert_eq!(got, [array, text, number, array], "{how}");
        let told = took().into_iter().map(|(_, number, value)| (number, value));
        let expected = [zero, array].map(|value| (MADE, value as usize));
        assert_eq!(told.collect::<Vec<_>>(), expected, "{how}");
    }
    MAKES.store(0, Ordering::Relaxed);
}

/// spec 043 FR34: a function that goes through an object whatever it is has all of its fields. Whoever watches a field for that is told of
/// it, in each object that holds what the structure is known by, and nobody else is.
fn told_where_a_function_has_all_of_it() {
    use slean_ir::field_reads::{is_told_whole, read_whole};
    let at = |field, known_by, number, whole| Watched {
        field,
        header: header(2, 11, 0),
        known_by,
        number,
        moves: true,
        whole,
    };
    static TEXT_FIRST: [Held; 1] = [holds(0, abi::LeanString, abi::LeanString, Boxed::None)];
    static MANY_FIRST: [Held; 1] = [holds(0, abi::LeanArray, abi::LeanArray, Boxed::None)];
    let watched = [
        at(9, &TEXT_FIRST, WHOLE, true),
        at(10, &TEXT_FIRST, WHOLE + 1, true),
        at(10, &MANY_FIRST, WHOLE + 2, true),
        at(9, &[], WHOLE + 3, false),
    ];
    assert!(watch(&watched, tell), "no code reads fields 9 and 10");
    let eleven = |first| of(2, &[first; 11], 0);
    let (text, array, number) = (text(), array(), abi::lean_box(7));
    let other = object(0, 11, 0);
    for (first, expected) in [
        (text, vec![WHOLE, WHOLE + 1]),
        (array, vec![WHOLE + 2]),
        (number, vec![]),
    ] {
        let o = eleven(first);
        // SAFETY: live objects, whose fields hold what's live.
        unsafe {
            assert_eq!(is_told_whole(o), !expected.is_empty());
            read_whole(o);
            assert!(!is_told_whole(other));
            read_whole(other);
        }
        let expected: Vec<_> = expected.into_iter().map(|n| (o as usize, n)).collect();
        assert_eq!(told_with(first), expected);
    }
}

/// spec 043 FR20: a function that alone holds a pair lets go of its array. The array is gone then, and its memory may be, so nobody may look at it: the read of
/// the text behind that is told without the object. What is read only to be let go of isn't told. And what is read before the function asks whether something
/// else holds the pair, is told with it. A pair that something else holds, too, or that's never freed, loses nothing, and is told with it in any case.
fn nobody_looks_into_what_lost_a_part(env: &Arc<Decls>) {
    let count = |o: Obj| {
        // SAFETY: a live object.
        unsafe { (*o).m_rc }
    };
    // (whether the object is told where nothing else holds it)
    for (i, alone) in [
        (TAKEN_APART, Some(false)),
        (APART_TOGETHER, Some(false)),
        (LET_GO, None),
        (READ_BEFORE, Some(true)),
    ] {
        for (how, run) in ways(env, i) {
            let told_of = |o: Obj, seen: bool| (if seen { o as usize } else { 0 }, MAPS_TEXT);
            let (text, array) = (text(), array());
            // (counted once more, so that whoever looks finds an array that lives)
            // SAFETY: live objects.
            unsafe { abi::lean_inc(array) };
            let o = of(0, &[text, array], 0);
            let r = run(o);
            let expected: Vec<_> = alone.map(|seen| told_of(o, seen)).into_iter().collect();
            assert_eq!(told_with(text), expected, "Test.field{i}, {how}");
            assert_eq!(
                r,
                if i == LET_GO {
                    abi::lean_box(100)
                } else {
                    text
                }
            );
            assert_eq!(count(array), 1, "let go of once");
            // of a pair with a number where a map has its array: what it lost isn't asked, so it may be one
            let other = self::text();
            let o = of(0, &[other, abi::lean_box(7)], 0);
            let _ = run(o);
            let expected: Vec<_> = (alone == Some(false))
                .then_some((0, MAPS_TEXT))
                .into_iter()
                .collect();
            assert_eq!(
                told_with(other),
                expected,
                "Test.field{i} of a text and a number, {how}"
            );
            let other = self::text();
            let o = of(0, &[other, array], 0);
            // SAFETY: a live object.
            unsafe { abi::lean_inc(o) };
            let _ = run(o);
            assert_eq!(
                told_with(other),
                [told_of(o, true)],
                "Test.field{i} of a shared one, {how}"
            );
            assert_eq!(count(o), 1);
            let (kept, own) = (self::text(), self::array());
            let o = of(0, &[kept, own], 0);
            for part in [kept, own, o] {
                // SAFETY: a live object, which nobody else knows.
                unsafe { (*part).m_rc = 0 };
            }
            let _ = run(o);
            assert_eq!(
                told_with(kept),
                [told_of(o, true)],
                "Test.field{i} of one that's never freed, {how}"
            );
        }
    }
}
