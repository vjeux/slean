//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/CheckResult.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the result of grind's satisfiability procedures, ordered
//! `none < progress < propagated < closed`, with `lt`, `le` and `join`, and its derived `BEq`,
//! `Inhabited` and `Repr` instances. `CheckResult` is an enumeration, so compiled code passes it
//! as a `UInt8` (the constructor index) and boxes it where a value is polymorphic.

use slean_leanobj::crosscheck::Shape;
use slean_leanobj::port;
use slean_leanobj::statics::{ObjOnce, StaticClosure, StaticCtor, StaticString, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Meta.Tactic.Grind.CheckResult";

unsafe extern "C" {
    // `Init` (stays Lean): `f` owned, `prec` borrowed.
    fn l_Repr_addAppParen(f: *mut lean_object, prec: *mut lean_object) -> *mut lean_object;
}

type FnU8U8 = unsafe extern "C" fn(u8, u8) -> u8;
type FnU8 = unsafe extern "C" fn(u8) -> *mut lean_object;
type FnObj1 = unsafe extern "C" fn(*mut lean_object) -> *mut lean_object;
type FnElim = unsafe extern "C" fn(
    *mut lean_object,
    u8,
    *mut lean_object,
    *mut lean_object,
) -> *mut lean_object;
type FnCtorElim = unsafe extern "C" fn(
    *mut lean_object,
    *mut lean_object,
    u8,
    *mut lean_object,
    *mut lean_object,
) -> *mut lean_object;
type FnRepr = unsafe extern "C" fn(u8, *mut lean_object) -> *mut lean_object;

/// `CheckResult`'s constructors, in declaration order. Compiled code treats every index past
/// `propagated` as `closed` (the last case of its matches), and so does [`CheckResult::of`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum CheckResult {
    None,
    Progress,
    Propagated,
    Closed,
}

impl CheckResult {
    fn of(x: u8) -> CheckResult {
        match x {
            0 => CheckResult::None,
            1 => CheckResult::Progress,
            2 => CheckResult::Propagated,
            _ => CheckResult::Closed,
        }
    }

    /// `CheckResult.lt`: the strict order `none < progress < propagated < closed`.
    fn lt(self, other: CheckResult) -> bool {
        self < other
    }

    /// `CheckResult.join`: the larger of the two.
    fn join(self, other: CheckResult) -> CheckResult {
        self.max(other)
    }
}

/// `CheckResult.ctorIdx` (`ctorIdx._impl`): the constructor index, as a `Nat`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_CheckResult_ctorIdx___impl(x: u8) -> *mut lean_object {
    const SYM: &str = "l_Lean_Meta_Grind_CheckResult_ctorIdx___impl";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnU8>(SYM)(x) };
    }
    port::object(
        MODULE,
        "Lean.Meta.Grind.CheckResult.ctorIdx",
        Shape::Full,
        &[],
        || lean_box(x as usize),
        || unsafe { port::original::<FnU8>(SYM)(x) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_CheckResult_ctorIdx___impl___boxed(
    x: *mut lean_object,
) -> *mut lean_object {
    unsafe { l_Lean_Meta_Grind_CheckResult_ctorIdx___impl(lean_unbox(x) as u8) }
}

/// The eliminators (`ctorElim`, `none.elim`, ...) compile to their continuation: the argument
/// `k` (borrowed), returned with a new reference. `_redArg` drops the erased arguments; the
/// `_boxed` entry points own their arguments (erased ones are `box(0)` and need no release).
fn continuation(k: *mut lean_object) -> *mut lean_object {
    unsafe { lean_inc(k) };
    k
}

macro_rules! elim {
    ($red:ident, $red_boxed:ident, $elim:ident, $elim_boxed:ident, $lean:literal) => {
        #[doc = concat!("`", $lean, "` with the erased arguments removed: `k` borrowed.")]
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $red(k: *mut lean_object) -> *mut lean_object {
            if !port::enabled(MODULE) {
                return unsafe { port::original::<FnObj1>(stringify!($red))(k) };
            }
            port::object(
                MODULE,
                concat!($lean, "._redArg"),
                Shape::Full,
                &[],
                || continuation(k),
                || unsafe { port::original::<FnObj1>(stringify!($red))(k) },
            )
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $red_boxed(k: *mut lean_object) -> *mut lean_object {
            unsafe {
                let r = $red(k);
                lean_dec(k);
                r
            }
        }

        #[doc = concat!("`", $lean, " (motive t h k)`: `k` borrowed.")]
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $elim(
            motive: *mut lean_object,
            t: u8,
            h: *mut lean_object,
            k: *mut lean_object,
        ) -> *mut lean_object {
            if !port::enabled(MODULE) {
                return unsafe { port::original::<FnElim>(stringify!($elim))(motive, t, h, k) };
            }
            port::object(
                MODULE,
                $lean,
                Shape::Full,
                &[],
                || continuation(k),
                || unsafe { port::original::<FnElim>(stringify!($elim))(motive, t, h, k) },
            )
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $elim_boxed(
            motive: *mut lean_object,
            t: *mut lean_object,
            h: *mut lean_object,
            k: *mut lean_object,
        ) -> *mut lean_object {
            unsafe {
                let r = $elim(motive, lean_unbox(t) as u8, h, k);
                lean_dec(k);
                r
            }
        }
    };
}

elim!(
    l_Lean_Meta_Grind_CheckResult_none_elim___redArg,
    l_Lean_Meta_Grind_CheckResult_none_elim___redArg___boxed,
    l_Lean_Meta_Grind_CheckResult_none_elim,
    l_Lean_Meta_Grind_CheckResult_none_elim___boxed,
    "Lean.Meta.Grind.CheckResult.none.elim"
);
elim!(
    l_Lean_Meta_Grind_CheckResult_progress_elim___redArg,
    l_Lean_Meta_Grind_CheckResult_progress_elim___redArg___boxed,
    l_Lean_Meta_Grind_CheckResult_progress_elim,
    l_Lean_Meta_Grind_CheckResult_progress_elim___boxed,
    "Lean.Meta.Grind.CheckResult.progress.elim"
);
elim!(
    l_Lean_Meta_Grind_CheckResult_propagated_elim___redArg,
    l_Lean_Meta_Grind_CheckResult_propagated_elim___redArg___boxed,
    l_Lean_Meta_Grind_CheckResult_propagated_elim,
    l_Lean_Meta_Grind_CheckResult_propagated_elim___boxed,
    "Lean.Meta.Grind.CheckResult.propagated.elim"
);
elim!(
    l_Lean_Meta_Grind_CheckResult_closed_elim___redArg,
    l_Lean_Meta_Grind_CheckResult_closed_elim___redArg___boxed,
    l_Lean_Meta_Grind_CheckResult_closed_elim,
    l_Lean_Meta_Grind_CheckResult_closed_elim___boxed,
    "Lean.Meta.Grind.CheckResult.closed.elim"
);

/// `CheckResult.ctorElim` with the erased arguments removed: `k` borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_CheckResult_ctorElim___redArg(
    k: *mut lean_object,
) -> *mut lean_object {
    const SYM: &str = "l_Lean_Meta_Grind_CheckResult_ctorElim___redArg";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>(SYM)(k) };
    }
    port::object(
        MODULE,
        "Lean.Meta.Grind.CheckResult.ctorElim._redArg",
        Shape::Full,
        &[],
        || continuation(k),
        || unsafe { port::original::<FnObj1>(SYM)(k) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_CheckResult_ctorElim___redArg___boxed(
    k: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_Meta_Grind_CheckResult_ctorElim___redArg(k);
        lean_dec(k);
        r
    }
}

/// `CheckResult.ctorElim (motive ctorIdx t h k)`: `ctorIdx` and `k` borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_CheckResult_ctorElim(
    motive: *mut lean_object,
    ctor_idx: *mut lean_object,
    t: u8,
    h: *mut lean_object,
    k: *mut lean_object,
) -> *mut lean_object {
    const SYM: &str = "l_Lean_Meta_Grind_CheckResult_ctorElim";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnCtorElim>(SYM)(motive, ctor_idx, t, h, k) };
    }
    port::object(
        MODULE,
        "Lean.Meta.Grind.CheckResult.ctorElim",
        Shape::Full,
        &[],
        || continuation(k),
        || unsafe { port::original::<FnCtorElim>(SYM)(motive, ctor_idx, t, h, k) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_CheckResult_ctorElim___boxed(
    motive: *mut lean_object,
    ctor_idx: *mut lean_object,
    t: *mut lean_object,
    h: *mut lean_object,
    k: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_Meta_Grind_CheckResult_ctorElim(motive, ctor_idx, lean_unbox(t) as u8, h, k);
        lean_dec(k);
        lean_dec(ctor_idx);
        r
    }
}

/// `instBEqCheckResult.beq` (derived): equal constructors.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_instBEqCheckResult_beq(x: u8, y: u8) -> u8 {
    const SYM: &str = "l_Lean_Meta_Grind_instBEqCheckResult_beq";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnU8U8>(SYM)(x, y) };
    }
    port::scalar(
        MODULE,
        "Lean.Meta.Grind.instBEqCheckResult.beq",
        &[],
        || u8::from(x == y),
        || unsafe { port::original::<FnU8U8>(SYM)(x, y) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_instBEqCheckResult_beq___boxed(
    x: *mut lean_object,
    y: *mut lean_object,
) -> *mut lean_object {
    let r = unsafe {
        l_Lean_Meta_Grind_instBEqCheckResult_beq(lean_unbox(x) as u8, lean_unbox(y) as u8)
    };
    lean_box(r as usize)
}

static BEQ: StaticClosure = StaticClosure::new(
    l_Lean_Meta_Grind_instBEqCheckResult_beq___boxed as *const c_void,
    2,
);

/// `instBEqCheckResult`: the closure of `beq`'s boxed entry point.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instBEqCheckResult: SyncPtr = SyncPtr::of(&BEQ);

/// `instInhabitedCheckResult.default` (`none`), set by the runtime initializer.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instInhabitedCheckResult_default: u8 = 0;

/// `instInhabitedCheckResult`.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instInhabitedCheckResult: u8 = 0;

static NONE_NAME: StaticString<33> =
    slean_leanobj::static_string!("Lean.Meta.Grind.CheckResult.none");
static PROGRESS_NAME: StaticString<37> =
    slean_leanobj::static_string!("Lean.Meta.Grind.CheckResult.progress");
static PROPAGATED_NAME: StaticString<39> =
    slean_leanobj::static_string!("Lean.Meta.Grind.CheckResult.propagated");
static CLOSED_NAME: StaticString<35> =
    slean_leanobj::static_string!("Lean.Meta.Grind.CheckResult.closed");

/// `Format.text name` for each constructor.
static NONE_TEXT: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&NONE_NAME)], []);
static PROGRESS_TEXT: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&PROGRESS_NAME)], []);
static PROPAGATED_TEXT: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&PROPAGATED_NAME)], []);
static CLOSED_TEXT: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&CLOSED_NAME)], []);

/// The `Int` indentations of the derived `Repr`: 2, or 1 at `max_prec` and above.
static INDENT_2: ObjOnce = ObjOnce::new();
static INDENT_1: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn indent_2() -> *mut lean_object {
    unsafe { lean_nat_to_int(lean_unsigned_to_nat(2)) }
}

unsafe extern "C-unwind" fn indent_1() -> *mut lean_object {
    unsafe { lean_nat_to_int(lean_unsigned_to_nat(1)) }
}

/// The derived `reprPrec`: `Repr.addAppParen (Format.group (Format.nest indent (Format.text
/// name))) prec`, with `indent` 1 when `prec ≥ max_prec` (1024) and 2 otherwise.
fn repr(x: u8, prec: *mut lean_object) -> *mut lean_object {
    let text: &'static StaticCtor<1, 0> = match CheckResult::of(x) {
        CheckResult::None => &NONE_TEXT,
        CheckResult::Progress => &PROGRESS_TEXT,
        CheckResult::Propagated => &PROPAGATED_TEXT,
        CheckResult::Closed => &CLOSED_TEXT,
    };
    unsafe {
        let indent = if lean_nat_dec_le(lean_unsigned_to_nat(1024), prec) != 0 {
            INDENT_1.get(indent_1)
        } else {
            INDENT_2.get(indent_2)
        };
        lean_inc(indent);
        let nest = lean_alloc_ctor(4, 2, 0);
        lean_ctor_set(nest, 0, indent);
        lean_ctor_set(nest, 1, text.get());
        let group = lean_alloc_ctor(6, 1, 1);
        lean_ctor_set(group, 0, nest);
        lean_ctor_set_uint8(group, size_of::<*mut lean_object>() as u32, 0);
        l_Repr_addAppParen(group, prec)
    }
}

/// `instReprCheckResult.repr`: `prec` borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_instReprCheckResult_repr(
    x: u8,
    prec: *mut lean_object,
) -> *mut lean_object {
    const SYM: &str = "l_Lean_Meta_Grind_instReprCheckResult_repr";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnRepr>(SYM)(x, prec) };
    }
    port::object(
        MODULE,
        "Lean.Meta.Grind.instReprCheckResult.repr",
        Shape::Full,
        &[],
        || repr(x, prec),
        || unsafe { port::original::<FnRepr>(SYM)(x, prec) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_instReprCheckResult_repr___boxed(
    x: *mut lean_object,
    prec: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_Meta_Grind_instReprCheckResult_repr(lean_unbox(x) as u8, prec);
        lean_dec(prec);
        r
    }
}

static REPR: StaticClosure = StaticClosure::new(
    l_Lean_Meta_Grind_instReprCheckResult_repr___boxed as *const c_void,
    2,
);

/// `instReprCheckResult`: the closure of `repr`'s boxed entry point.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instReprCheckResult: SyncPtr = SyncPtr::of(&REPR);

/// The binary operations on two `UInt8` constructor indices, with their boxed entry points.
macro_rules! binop {
    ($name:ident, $boxed:ident, $lean:literal, $body:expr) => {
        #[doc = concat!("`", $lean, "`.")]
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(a: u8, b: u8) -> u8 {
            if !port::enabled(MODULE) {
                return unsafe { port::original::<FnU8U8>(stringify!($name))(a, b) };
            }
            let body: fn(CheckResult, CheckResult) -> u8 = $body;
            port::scalar(
                MODULE,
                $lean,
                &[],
                || body(CheckResult::of(a), CheckResult::of(b)),
                || unsafe { port::original::<FnU8U8>(stringify!($name))(a, b) },
            )
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(
            a: *mut lean_object,
            b: *mut lean_object,
        ) -> *mut lean_object {
            let r = unsafe { $name(lean_unbox(a) as u8, lean_unbox(b) as u8) };
            lean_box(r as usize)
        }
    };
}

binop!(
    l_Lean_Meta_Grind_CheckResult_lt,
    l_Lean_Meta_Grind_CheckResult_lt___boxed,
    "Lean.Meta.Grind.CheckResult.lt",
    |a, b| u8::from(a.lt(b))
);
binop!(
    l_Lean_Meta_Grind_CheckResult_le,
    l_Lean_Meta_Grind_CheckResult_le___boxed,
    "Lean.Meta.Grind.CheckResult.le",
    // `r₁ == r₂ || r₁.lt r₂`
    |a, b| u8::from(a == b || a.lt(b))
);
binop!(
    l_Lean_Meta_Grind_CheckResult_join,
    l_Lean_Meta_Grind_CheckResult_join___boxed,
    "Lean.Meta.Grind.CheckResult.join",
    |a, b| a.join(b) as u8
);

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_CheckResult, meta_initialize_Lean_Meta_Tactic_Grind_CheckResult, initialize_Lean_Meta_Tactic_Grind_CheckResult;
    // `Init.MetaTypes` is a `meta import`: the compiled module initializes it from its meta
    // initializer; initializing it from the runtime one too only runs it earlier.
    imports: [
        Init_Data_Repr: runtime_initialize_Init_Data_Repr, initialize_Init_Data_Repr,
        Init_MetaTypes: runtime_initialize_Init_MetaTypes, initialize_Init_MetaTypes,
    ];
    globals: [];
    aliases: [l_Lean_Meta_Grind_instBEqCheckResult, l_Lean_Meta_Grind_instReprCheckResult];
    runtime: |_| unsafe {
        l_Lean_Meta_Grind_instInhabitedCheckResult_default = CheckResult::None as u8;
        l_Lean_Meta_Grind_instInhabitedCheckResult = CheckResult::None as u8;
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Grind_CheckResult_ctorIdx___impl as *const (),
        l_Lean_Meta_Grind_CheckResult_ctorIdx___impl___boxed as *const (),
        l_Lean_Meta_Grind_CheckResult_ctorElim___redArg as *const (),
        l_Lean_Meta_Grind_CheckResult_ctorElim___redArg___boxed as *const (),
        l_Lean_Meta_Grind_CheckResult_ctorElim as *const (),
        l_Lean_Meta_Grind_CheckResult_ctorElim___boxed as *const (),
        l_Lean_Meta_Grind_CheckResult_none_elim___redArg as *const (),
        l_Lean_Meta_Grind_CheckResult_none_elim___redArg___boxed as *const (),
        l_Lean_Meta_Grind_CheckResult_none_elim as *const (),
        l_Lean_Meta_Grind_CheckResult_none_elim___boxed as *const (),
        l_Lean_Meta_Grind_CheckResult_progress_elim___redArg as *const (),
        l_Lean_Meta_Grind_CheckResult_progress_elim___redArg___boxed as *const (),
        l_Lean_Meta_Grind_CheckResult_progress_elim as *const (),
        l_Lean_Meta_Grind_CheckResult_progress_elim___boxed as *const (),
        l_Lean_Meta_Grind_CheckResult_propagated_elim___redArg as *const (),
        l_Lean_Meta_Grind_CheckResult_propagated_elim___redArg___boxed as *const (),
        l_Lean_Meta_Grind_CheckResult_propagated_elim as *const (),
        l_Lean_Meta_Grind_CheckResult_propagated_elim___boxed as *const (),
        l_Lean_Meta_Grind_CheckResult_closed_elim___redArg as *const (),
        l_Lean_Meta_Grind_CheckResult_closed_elim___redArg___boxed as *const (),
        l_Lean_Meta_Grind_CheckResult_closed_elim as *const (),
        l_Lean_Meta_Grind_CheckResult_closed_elim___boxed as *const (),
        l_Lean_Meta_Grind_instBEqCheckResult_beq as *const (),
        l_Lean_Meta_Grind_instBEqCheckResult_beq___boxed as *const (),
        &raw const l_Lean_Meta_Grind_instBEqCheckResult as *const (),
        &raw const l_Lean_Meta_Grind_instInhabitedCheckResult_default as *const (),
        &raw const l_Lean_Meta_Grind_instInhabitedCheckResult as *const (),
        l_Lean_Meta_Grind_instReprCheckResult_repr as *const (),
        l_Lean_Meta_Grind_instReprCheckResult_repr___boxed as *const (),
        &raw const l_Lean_Meta_Grind_instReprCheckResult as *const (),
        l_Lean_Meta_Grind_CheckResult_lt as *const (),
        l_Lean_Meta_Grind_CheckResult_lt___boxed as *const (),
        l_Lean_Meta_Grind_CheckResult_le as *const (),
        l_Lean_Meta_Grind_CheckResult_le___boxed as *const (),
        l_Lean_Meta_Grind_CheckResult_join as *const (),
        l_Lean_Meta_Grind_CheckResult_join___boxed as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_CheckResult as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_CheckResult as *const (),
        initialize_Lean_Meta_Tactic_Grind_CheckResult as *const (),
    ]
}
