//! The monads of `grind` and `sym` as compiled code runs them:
//! `SymM := ReaderT Sym.Context (StateRefT Sym.State MetaM)` (`Lean/Meta/Sym/SymM.lean`),
//! `GrindM := ReaderT MethodsRef (ReaderT Grind.Context (StateRefT Grind.State SymM))` and
//! `GoalM := StateRefT Goal GrindM` (`Lean/Meta/Tactic/Grind/Types.lean`).
//!
//! A compiled function in one of them takes, after its own arguments: the goal reference
//! (`GoalM`), the methods, the grind context and the grind state reference (`GrindM`), the sym
//! context and the sym state reference (`SymM`), then `MetaM`'s four (`Meta.Context`, the
//! `Meta.State` reference, `Core.Context`, the `Core.State` reference), all borrowed. The handles
//! below hold them; `call` runs a compiled function on them and the `*_entry!` macros define a
//! ported function with that calling convention.

use slean_leanobj::compiled::{self as obj, Got, M, O};
use slean_leanobj::meta_m::Meta;
use slean_leanobj::obj::ObjRef;
use slean_rt::lean::*;

fn own(o: O) -> ObjRef {
    unsafe { ObjRef::from_owned(o) }
}

/// A `SymM` computation's implicit arguments (borrowed).
#[derive(Clone, Copy)]
pub struct SymM {
    pub ctx: O,
    pub st: O,
    pub meta: Meta,
}

/// A `GrindM` computation's implicit arguments (borrowed).
#[derive(Clone, Copy)]
pub struct GrindM {
    pub methods: O,
    pub ctx: O,
    pub st: O,
    pub sym: SymM,
}

/// A `GoalM` computation's implicit arguments (borrowed).
#[derive(Clone, Copy)]
pub struct GoalM {
    pub goal: O,
    pub grind: GrindM,
}

impl SymM {
    /// The arguments in calling order.
    pub fn args(&self) -> [O; 6] {
        let m = &self.meta;
        [self.ctx, self.st, m.ctx, m.st, m.cctx, m.cst]
    }

    /// Runs the call `f(args)` of a compiled `SymM` function.
    pub fn call(&self, f: impl FnOnce([O; 6]) -> O) -> M<Got> {
        obj::io_get(own(f(self.args())))
    }
}

impl GrindM {
    /// The arguments in calling order.
    pub fn args(&self) -> [O; 9] {
        let [a, b, c, d, e, f] = self.sym.args();
        [self.methods, self.ctx, self.st, a, b, c, d, e, f]
    }

    /// Runs the call `f(args)` of a compiled `GrindM` function.
    pub fn call(&self, f: impl FnOnce([O; 9]) -> O) -> M<Got> {
        obj::io_get(own(f(self.args())))
    }

    pub fn meta(&self) -> Meta {
        self.sym.meta
    }
}

impl GoalM {
    /// The arguments in calling order.
    pub fn args(&self) -> [O; 10] {
        let [a, b, c, d, e, f, g, h, i] = self.grind.args();
        [self.goal, a, b, c, d, e, f, g, h, i]
    }

    /// Runs the call `f(args)` of a compiled `GoalM` function.
    pub fn call(&self, f: impl FnOnce([O; 10]) -> O) -> M<Got> {
        obj::io_get(own(f(self.args())))
    }

    pub fn sym(&self) -> SymM {
        self.grind.sym
    }

    pub fn meta(&self) -> Meta {
        self.grind.sym.meta
    }

    /// `get`: the goal.
    pub fn get(&self) -> ObjRef {
        own(unsafe { lean_st_ref_get(self.goal) })
    }

    /// `modify f` on the goal, `f` seeing it exclusively when nothing else holds it.
    pub fn modify(&self, f: impl FnOnce(ObjRef) -> ObjRef) {
        let g = own(unsafe { lean_st_ref_take(self.goal) });
        let g = f(g);
        unsafe { lean_dec(lean_st_ref_put(self.goal, g.into_raw())) }
    }
}

/// `x.isSome` for an `Option` value.
pub fn is_some(o: &ObjRef) -> bool {
    !o.is_scalar()
}

/// A Lean `Bool` result value.
pub fn bool_of(v: &ObjRef) -> bool {
    lean_unbox(v.raw()) != 0
}

/// Calls a compiled `SymM` function: `sym_call!(s, f(a, b))` passes `a`, `b` and the six
/// implicit arguments.
#[macro_export]
macro_rules! sym_call {
    ($s:expr, $f:ident($($a:expr),* $(,)?)) => {
        $s.call(|i| unsafe { $f($($a,)* i[0], i[1], i[2], i[3], i[4], i[5]) })
    };
}

/// Calls a compiled `GrindM` function (see [`sym_call!`]).
#[macro_export]
macro_rules! grind_call {
    ($s:expr, $f:ident($($a:expr),* $(,)?)) => {
        $s.call(|i| unsafe { $f($($a,)* i[0], i[1], i[2], i[3], i[4], i[5], i[6], i[7], i[8]) })
    };
}

/// Calls a compiled `GoalM` function (see [`sym_call!`]).
#[macro_export]
macro_rules! goal_call {
    ($s:expr, $f:ident($($a:expr),* $(,)?)) => {
        $s.call(|i| unsafe { $f($($a,)* i[0], i[1], i[2], i[3], i[4], i[5], i[6], i[7], i[8], i[9]) })
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __o {
    ($x:ident) => {
        slean_leanobj::compiled::O
    };
}

/// Defines a `GoalM` function with the compiled calling convention: `$sym` takes its own
/// arguments, then the ten implicit ones and the world, runs `$body` (an `M<Got>` that may use
/// `$g: GoalM`) and returns its `EStateM` result. Disabled by `SLEAN_RUST`, it forwards to the
/// original; under `SLEAN_RUST_CHECK` it is compared with it on the five state references.
/// `owned` lists its own arguments it consumes, `borrowed` the others. Also defines `$boxed`, the
/// `_boxed` form (every argument owned).
#[macro_export]
macro_rules! goal_entry {
    ($module:expr, $name:literal, fn $sym:ident($($a:ident),* $(,)?), boxed $boxed:ident, $g:ident,
     owned [$($o:ident),* $(,)?], borrowed [$($b:ident),* $(,)?], $body:expr $(,)?) => {
        #[unsafe(no_mangle)]
        #[allow(unused_unsafe, clippy::too_many_arguments)]
        pub unsafe extern "C" fn $sym(
            $($a: slean_leanobj::compiled::O,)*
            goal: slean_leanobj::compiled::O,
            methods: slean_leanobj::compiled::O,
            gctx: slean_leanobj::compiled::O,
            gst: slean_leanobj::compiled::O,
            sctx: slean_leanobj::compiled::O,
            sst: slean_leanobj::compiled::O,
            ctx: slean_leanobj::compiled::O,
            st: slean_leanobj::compiled::O,
            cctx: slean_leanobj::compiled::O,
            cst: slean_leanobj::compiled::O,
            world: slean_leanobj::compiled::O,
        ) -> slean_leanobj::compiled::O {
            use slean_leanobj::compiled::O;
            static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            type F = unsafe extern "C" fn($($crate::__o!($a),)* O, O, O, O, O, O, O, O, O, O, O) -> O;
            let lean = move || unsafe {
                slean_leanobj::port::original_cached::<F>(&ORIGINAL, stringify!($sym))(
                    $($a,)* goal, methods, gctx, gst, sctx, sst, ctx, st, cctx, cst, world)
            };
            if !slean_leanobj::port::enabled($module) {
                return lean();
            }
            let $g = $crate::monad::GoalM {
                goal,
                grind: $crate::monad::GrindM {
                    methods,
                    ctx: gctx,
                    st: gst,
                    sym: $crate::monad::SymM {
                        ctx: sctx,
                        st: sst,
                        meta: slean_leanobj::meta_m::Meta { ctx, st, cctx, cst },
                    },
                },
            };
            let rust = move || slean_leanobj::meta_m::result(unsafe { $body });
            unsafe {
                $crate::monad::check(
                    $module, $name, &[st, cst], &[goal, gst, sst], &[$($o),*], rust, lean)
            }
        }

        #[unsafe(no_mangle)]
        #[allow(clippy::too_many_arguments)]
        pub unsafe extern "C" fn $boxed(
            $($a: slean_leanobj::compiled::O,)*
            goal: slean_leanobj::compiled::O,
            methods: slean_leanobj::compiled::O,
            gctx: slean_leanobj::compiled::O,
            gst: slean_leanobj::compiled::O,
            sctx: slean_leanobj::compiled::O,
            sst: slean_leanobj::compiled::O,
            ctx: slean_leanobj::compiled::O,
            st: slean_leanobj::compiled::O,
            cctx: slean_leanobj::compiled::O,
            cst: slean_leanobj::compiled::O,
            world: slean_leanobj::compiled::O,
        ) -> slean_leanobj::compiled::O {
            unsafe {
                let r = $sym($($a,)* goal, methods, gctx, gst, sctx, sst, ctx, st, cctx, cst, world);
                for o in [$($b,)* goal, methods, gctx, gst, sctx, sst, ctx, st, cctx, cst] {
                    slean_rt::lean::lean_dec(o);
                }
                r
            }
        }
    };
}

/// [`slean_leanobj::crosscheck_m::monadic`] for `grind` and `sym` functions: the `MetaM` and
/// `CoreM` states in `compared` are compared as usual; the states in `restored` (goal, grind and
/// sym states) are put back between the two runs and end as Lean's run left them, but are not
/// compared, since their address-keyed maps (`ExprPtr`, crates/slean-grind/ADDRESS-KEYS.md) are
/// laid out by the addresses of the objects each run allocates.
///
/// # Safety
/// As for `crosscheck_m::monadic`.
pub unsafe fn check(
    module: &str,
    function: &str,
    compared: &[O],
    restored: &[O],
    owned: &[O],
    port: impl Fn() -> O,
    lean: impl FnOnce() -> O,
) -> O {
    if !slean_leanobj::port::checked(module) {
        return port();
    }
    unsafe {
        let snapshot: Vec<O> = restored.iter().map(|&r| lean_st_ref_get(r)).collect();
        let lean_final = std::cell::RefCell::new(Vec::new());
        let lean = || {
            for (&r, &s) in restored.iter().zip(&snapshot) {
                lean_inc(s);
                lean_dec(lean_st_ref_put(r, s));
            }
            let res = lean();
            *lean_final.borrow_mut() = restored.iter().map(|&r| lean_st_ref_get(r)).collect();
            res
        };
        let res =
            slean_leanobj::crosscheck_m::monadic(module, function, compared, owned, port, lean);
        for (&r, s) in restored.iter().zip(lean_final.into_inner()) {
            lean_dec(lean_st_ref_put(r, s));
        }
        for s in snapshot {
            lean_dec(s);
        }
        res
    }
}
