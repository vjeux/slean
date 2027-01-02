//! spec 015 FR9: a closure over a function compiled just in time that tells evaluations apart ([`crate::fixed::tells`]). In stock Lean it holds the
//! environment that it was made in, and runs in an evaluation of that: in the one that's on, where that's of the same environment. Nearly always it
//! is, so such a closure goes straight into its function's code then, after a comparison of one word.
//!
//! It has two fixed arguments that its function doesn't get. The first one stands for the environment: the object that the evaluation it was made in
//! has for that ([`Interp::home`]), or in a session the environment's number (spec 044 FR32). The second one says where the entry of the function's
//! code is kept ([`EntrySlot`]). Where that doesn't lead straight in, [`go_in`] asks what the interpreter's own closures ask each time
//! ([`run_closure`]). An evaluation that finds there that the environment is its own, as in a task, has the closure's object for it from then on.

use super::*;
use crate::jit::EntrySlot;

/// How many fixed arguments of such a closure its function doesn't get.
pub(super) const CONTEXT: usize = 2;

/// The most parameters that a function can have for such a closure over it: its code takes each argument by itself.
const MOST: usize = abi::LEAN_CLOSURE_MAX_ARGS - CONTEXT;

/// Whether a closure over a function with `params` parameters can be one of these.
pub(crate) fn takes(params: usize) -> bool {
    (1..=MOST).contains(&params)
}

macro_rules! homes {
    ($($params:literal $name:ident: $($a:ident $t:ty),*;)*) => {
        $(
            unsafe extern "C-unwind" fn $name(home: Obj, at: Obj, $($a: $t),*) -> Obj {
                // SAFETY: `lean_apply_<n>` calls it with the arguments of a closure that `closure` made, which it owns: the function has code, which takes
                // and returns objects like this.
                unsafe {
                    if is_on(home) {
                        abi::lean_dec(home);
                        let code: unsafe extern "C-unwind" fn($($t),*) -> Obj = std::mem::transmute(of(at).entry());
                        return code($($a),*);
                    }
                    go_in(home, of(at), &[$($a),*])
                }
            }
        )*
        /// The code of such a closure over a function with `params` parameters ([`takes`]).
        fn code_of(params: usize) -> *mut c_void {
            match params {
                $($params => $name as *mut c_void,)*
                _ => unreachable!("a function that such a closure can't be over"),
            }
        }
    };
}

homes! {
    1 home_1: a1 Obj;
    2 home_2: a1 Obj, a2 Obj;
    3 home_3: a1 Obj, a2 Obj, a3 Obj;
    4 home_4: a1 Obj, a2 Obj, a3 Obj, a4 Obj;
    5 home_5: a1 Obj, a2 Obj, a3 Obj, a4 Obj, a5 Obj;
    6 home_6: a1 Obj, a2 Obj, a3 Obj, a4 Obj, a5 Obj, a6 Obj;
    7 home_7: a1 Obj, a2 Obj, a3 Obj, a4 Obj, a5 Obj, a6 Obj, a7 Obj;
    8 home_8: a1 Obj, a2 Obj, a3 Obj, a4 Obj, a5 Obj, a6 Obj, a7 Obj, a8 Obj;
    9 home_9: a1 Obj, a2 Obj, a3 Obj, a4 Obj, a5 Obj, a6 Obj, a7 Obj, a8 Obj, a9 Obj;
    10 home_10: a1 Obj, a2 Obj, a3 Obj, a4 Obj, a5 Obj, a6 Obj, a7 Obj, a8 Obj, a9 Obj, a10 Obj;
    11 home_11: a1 Obj, a2 Obj, a3 Obj, a4 Obj, a5 Obj, a6 Obj, a7 Obj, a8 Obj, a9 Obj, a10 Obj, a11 Obj;
    12 home_12: a1 Obj, a2 Obj, a3 Obj, a4 Obj, a5 Obj, a6 Obj, a7 Obj, a8 Obj, a9 Obj, a10 Obj, a11 Obj, a12 Obj;
    13 home_13: a1 Obj, a2 Obj, a3 Obj, a4 Obj, a5 Obj, a6 Obj, a7 Obj, a8 Obj, a9 Obj, a10 Obj, a11 Obj, a12 Obj, a13 Obj;
    14 home_14: a1 Obj, a2 Obj, a3 Obj, a4 Obj, a5 Obj, a6 Obj, a7 Obj, a8 Obj, a9 Obj, a10 Obj, a11 Obj, a12 Obj, a13 Obj, a14 Obj;
}

/// Whether an evaluation is on that a closure with the first argument `home` goes straight into.
#[inline(always)]
fn is_on(home: Obj) -> bool {
    // SAFETY: CURRENT points to an interpreter alive further up this thread's stack.
    unsafe { CURRENT.get().as_ref() }.is_some_and(|on| on.lets_in(home))
}

/// The slot `slot` as such a closure holds it, and the one that it holds: its address is even, so it's a scalar with the lowest bit set.
fn held(slot: usize) -> Obj {
    abi::lean_box(slot >> 1)
}

/// # Safety
/// [`held`] gave it.
#[inline(always)]
unsafe fn of(at: Obj) -> &'static EntrySlot {
    // SAFETY: the caller's.
    unsafe { EntrySlot::at(abi::lean_unbox(at) << 1) }
}

/// Whether `f` is the code of such closures.
pub(super) fn is_code(f: usize) -> bool {
    (1..=MOST).any(|params| code_of(params) as usize == f)
}

/// A closure over a function compiled just in time, of `params` parameters ([`takes`]) and with its entry at `slot` ([`EntrySlot::key`]), that tells
/// evaluations apart: it holds the environment of the evaluation that's on, where one is. `args` are the (owned) first arguments of the function.
///
/// # Safety
/// The function takes over and gives objects.
pub(crate) unsafe fn closure(slot: usize, params: usize, args: &[Obj]) -> Option<Obj> {
    // SAFETY: the caller's; CURRENT as in [`is_on`].
    unsafe {
        let has_code = EntrySlot::at(slot).entry() != 0;
        let on = CURRENT.get().as_ref().filter(|_| has_code)?;
        Some(on.closure_at_home(slot, params, args))
    }
}

impl Interp {
    /// What stands for this one's environment in the closures that are made here ([`closure`]), with a reference where it's an object: that has the
    /// two that the interpreter's own closures hold ([`Env::closure_ctx`]), and is made once. In a session it's the environment's number.
    fn home(&self) -> Obj {
        if let Some(n) = self.session_stub_env() {
            let home = abi::lean_box(n as usize);
            self.home.set(home);
            return home;
        }
        let mut both = self.both.get();
        if both.is_null() {
            let (env, opts) = self.env.closure_ctx();
            // (spec 015 FR2: Lean's interpreter makes none)
            // SAFETY: a new object, which takes over the two references.
            both = abi::without_heartbeats(|| unsafe {
                let o = abi::lean_alloc_ctor(0, 2, 0);
                abi::lean_ctor_set(o, 0, env);
                abi::lean_ctor_set(o, 1, opts);
                o
            });
            self.both.set(both);
        }
        self.home.set(both);
        // SAFETY: this interpreter holds it.
        unsafe { abi::lean_inc(both) };
        both
    }

    /// From now on `home` stands for this one's environment here, too, as it does in a closure of that environment which another evaluation made.
    pub(super) fn takes(&self, home: Obj) {
        assert!(
            !self.rechecks || self.is_at(home),
            "an evaluation takes what stands for another environment"
        );
        if !abi::lean_is_scalar(home) && self.both.get() != home {
            // SAFETY: the closure's reference is there still; this interpreter takes one of its own, and lets go of the one that it had.
            unsafe {
                abi::lean_inc(home);
                let had = self.both.replace(home);
                if !had.is_null() {
                    abi::lean_dec(had);
                }
            }
        }
        self.home.set(home);
    }

    /// Whether `home` stands for this one's environment, as far as anybody can say: a number is nobody's once the session is over that it was given in,
    /// also while a closure of that one still runs here. (It was asked when this one took it, and no number is given twice.)
    fn is_at(&self, home: Obj) -> bool {
        let its = match abi::lean_is_scalar(home) {
            true => stub_env(abi::lean_unbox(home) as u64).map(|env| env.identity()),
            // SAFETY: the object that [`Interp::home`] made.
            false => Some(unsafe {
                (
                    abi::lean_ctor_get(home, 0) as usize,
                    abi::lean_ctor_get(home, 1) as usize,
                )
            }),
        };
        its.is_none_or(|its| its == self.env.identity())
    }

    /// Whether the function of a closure with the first argument `home` runs here at once. It holds that object, so nothing else can lie at its
    /// address; and what [`run_closure`] would do besides is nothing: this one waits already, and stands for no machine code of Lean's.
    #[inline(always)]
    fn lets_in(&self, home: Obj) -> bool {
        self.home.get() == home && self.waits.get() && !self.for_native.get() && !self.rechecks
    }

    /// [`closure`], made here.
    ///
    /// # Safety
    /// As [`closure`]'s.
    pub(super) unsafe fn closure_at_home(&self, slot: usize, params: usize, args: &[Obj]) -> Obj {
        // SAFETY: the caller's; a new closure, whose fixed arguments are all set.
        unsafe {
            let (arity, fixed) = (CONTEXT + params, CONTEXT + args.len());
            let c = abi::lean_alloc_closure(code_of(params), arity as u32, fixed as u32);
            abi::lean_closure_set(c, 0, self.home());
            abi::lean_closure_set(c, 1, held(slot));
            for (i, a) in (CONTEXT as u32..).zip(args) {
                abi::lean_closure_set(c, i, *a);
            }
            c
        }
    }
}

/// The two that the interpreter's own closure over `code` holds for the environment that `home` stands for ([`Interp::stub_closure`]), borrowed.
///
/// # Safety
/// `home` is such a closure's first argument.
unsafe fn context(home: Obj, code: &Code) -> (Obj, Obj) {
    match abi::lean_is_scalar(home) {
        true => (home, abi::lean_box(code.world as usize + 1)),
        // SAFETY: the object that [`Interp::home`] made.
        false => unsafe { (abi::lean_ctor_get(home, 0), abi::lean_ctor_get(home, 1)) },
    }
}

/// Runs the function of `slot`, of a closure with the first argument `home`, on `args`, all of its own arguments: where [`is_on`] says no.
#[inline(never)]
unsafe fn go_in(home: Obj, slot: &'static EntrySlot, args: &[Obj]) -> Obj {
    struct Release(Obj);
    impl Drop for Release {
        fn drop(&mut self) {
            // SAFETY: the closure's reference, which the call owns.
            unsafe { abi::lean_dec(self.0) };
        }
    }
    // SAFETY: the arguments of such a closure (`homes`); CURRENT as in [`is_on`].
    let r = unsafe {
        let _release = Release(home);
        let code = slot.code();
        let (a, b) = context(home, code);
        let cur = CURRENT.get().as_ref();
        let here = is_home(cur, a, b);
        if let Some(on) = cur.filter(|on| on.rechecks && on.home.get() == home) {
            // (who compiles a function has others call its entry first, and says only then in the function's code that there is one. Until that's
            // said the interpreter runs the body, which does the same.)
            let is_said = code.jit.get().is_some();
            let enters = || on.jit_native(code).is_some_and(|n| !n.boxed);
            assert!(
                on.is_at(home) && slot.entry() != 0 && (!is_said || enters()),
                "a closure that would go straight into the code of `{}`",
                code.name
            );
        }
        match here {
            Some(on) => {
                let _as_before = on.waiting(true);
                let _runs = on.runs_next(|| code.is_leans(), true);
                Over::Code(code, args, home).run(on, true)
            }
            None => run_elsewhere(cur, a, b, Over::Code(code, args, home)),
        }
    };
    r.unwrap_or_else(|e| reraise(e))
}

/// spec 015 FR86: the interpreter's own closure over the function of `o`, one of these, in the environment that `o` holds: with the same arguments.
///
/// # Safety
/// `o` is such a closure, alive.
pub(super) unsafe fn as_the_interpreters(o: Obj) -> Option<Obj> {
    // SAFETY: the caller's; each argument gets a reference of the new closure's.
    unsafe {
        let get = |i| abi::lean_closure_get(o, i);
        let code = of(get(1)).code();
        let (a, b) = context(get(0), code);
        let cur = CURRENT.get().as_ref();
        let make = |on: &Interp| {
            let fixed = (*(o as *const abi::lean_closure_object)).m_num_fixed;
            let arg = |i| {
                abi::lean_inc(get(i));
                get(i)
            };
            let mut args: Vec<Obj> = (CONTEXT as u32..fixed.into()).map(arg).collect();
            on.stub_closure(code, &mut args)
        };
        if let Some(on) = is_home(cur, a, b) {
            return Some(make(on));
        }
        match home_of(cur, a, b, &Over::Code(code, &[], get(0))).ok()? {
            Home::Here(on, _) => Some(make(on)),
            Home::There(env, _) => Some(enter(env, false, false, &|| None, make)),
            Home::Library(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::jit::compile_hot;
    use crate::jit::test_env::Decls;
    use crate::types::*;

    /// spec 015 FR9: a closure over a compiled function that runs a closure goes straight into its code in the evaluation that made it and in those
    /// after it, and from its second call on in an evaluation of its environment on another thread, as a task's is; but never while the interpreter
    /// stands for machine code of Lean's or waits for nothing, nor in another environment.
    #[test]
    fn a_closure_goes_straight_in_where_its_environment_is_on() {
        crate::abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("its runtime");
        let name = |f: &str| Name::from_dotted(&format!("Home.{f}"));
        let object = |x| Param {
            x,
            borrow: false,
            ty: IrType::Object,
        };
        // `runs f x := f x` and `same x := x`
        let decl = |f: &str, params: u32, does: Option<Expr>| {
            let last = params + u32::from(does.is_some());
            Decl::Fdecl {
                name: name(f),
                params: (1..=params).map(object).collect(),
                ty: IrType::Object,
                body: FnBody {
                    instrs: does
                        .map(|e| Instr::Vdecl(last, IrType::Object, e))
                        .into_iter()
                        .collect(),
                    term: Terminal::Ret(Arg::Var(last)),
                },
                info: DeclInfo {
                    sorry_dep: None,
                    max_jp: 0,
                    max_var: last,
                },
            }
        };
        let decls = || {
            let runs = decl("runs", 2, Some(Expr::Ap(1, vec![Arg::Var(2)])));
            let all = [runs, decl("same", 1, None)].map(Arc::new);
            all.into_iter().map(|d| (d.name().clone(), d)).collect()
        };
        let [env, other] = [(); 2].map(|()| Arc::new(Decls::interpreted_in_lean(decls())));
        let [runs, same] = ["runs", "same"].map(|f| intern(&name(f)));
        for f in [runs, same] {
            let code = env.code(f).expect("its code");
            compile_hot(env.clone(), &code, &|_| None);
            assert_eq!(
                code.jit_code().map(|jit| jit.tells),
                Some(f == runs),
                "compiled"
            );
        }
        let goes = |on: &Interp, c: usize| {
            // SAFETY: a live closure, one of these.
            on.lets_in(unsafe { abi::lean_closure_get(c as Obj, 0) })
        };
        let call = |c: usize| {
            // SAFETY: a live closure that lacks one argument, with a reference for the call.
            unsafe {
                abi::lean_inc(c as Obj);
                let r = abi::lean_apply_n(c as Obj, 1, [abi::lean_box(7)].as_mut_ptr());
                assert_eq!(abi::lean_unbox(r), 7);
            }
        };
        let c = with_interpreter(env.clone(), None, |on| {
            let inner = on.pap(same, &mut []);
            let c = on.pap(runs, &mut [inner]) as usize;
            assert!(goes(on, c));
            on.for_native.set(true);
            assert!(!goes(on, c));
            call(c);
            on.for_native.set(false);
            assert!(goes(on, c));
            let _unawaited = on.waiting(false);
            assert!(!goes(on, c));
            call(c);
            // SAFETY: a live closure, which another thread gets.
            unsafe { abi::lean_mark_mt(c as Obj) };
            c
        });
        with_interpreter(env.clone(), None, |on| {
            assert!(goes(on, c), "the thread's next evaluation");
            with_interpreter(other.clone(), None, |of| assert!(!goes(of, c)));
        });
        slean_base::sync::scope(|s| {
            s.spawn(|| {
                with_interpreter(env.clone(), None, |on| {
                    assert!(!goes(on, c));
                    call(c);
                    assert!(
                        goes(on, c),
                        "it has the closure's word for its environment now"
                    );
                    let inner = on.pap(same, &mut []);
                    let mine = on.pap(runs, &mut [inner]) as usize;
                    assert!(goes(on, mine) && goes(on, c), "and gives it to its own");
                    call(mine);
                });
            });
        });
    }
}
