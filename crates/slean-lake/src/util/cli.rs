//! Port of Lake's `Lake.Util.Cli` (`src/lake/Lake/Util/Cli.lean`): the argument-list state of
//! Lake's CLI monads (`ArgsT`, and the accessors over any `MonadStateOf ArgList`).
//!
//! The accessors take the `MonadStateOf ArgList m` instance (`get`, `set`, `modifyGet`) and hand
//! `modifyGet` the paps of the exported lambdas, as compiled code does. The option processing
//! stays compiled for now.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance").field(i).clone()
}

fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// `modifyGet f` of a `MonadStateOf` instance (its field 2).
fn modify_get(state: &Obj, f: Closure) -> Obj {
    Closure::cast_ref(&field(state, 2)).apply(vec![Obj::boxed(0), f.into_obj()])
}

lean_obj::import! {
    pap fn fst_pap() -> Closure = "l_Lake_ArgsT_run_x27___redArg___lam__0___boxed" / 1;
    pap fn take_arg_q_pap() -> Closure = "l_Lake_takeArg_x3f___redArg___lam__0" / 1;
    pap fn take_arg_d_pap(default: Obj) -> Closure = "l_Lake_takeArgD___redArg___lam__0" / 2;
    pap fn take_args_pap() -> Closure = "l_Lake_takeArgs___redArg___lam__0" / 1;
    pap fn cons_arg_pap(arg: Obj) -> Closure = "l_Lake_consArg___redArg___lam__0" / 2;
}

/// `Lake.ArgList.mk args`.
pub fn arg_list_mk(
    args: &lean_types::List<lean_obj::LString>,
) -> lean_types::List<lean_obj::LString> {
    args.clone()
}

/// `Lake.ArgsT.run args self`: `StateT.run self args`.
pub fn args_t_run(args: lean_types::List<lean_obj::LString>, x: Obj) -> Obj {
    Closure::cast_ref(&x).apply(vec![args.into_obj()])
}

/// `Lake.ArgsT.run' args self`: `StateT.run' self args` (`Prod.fst <$> self args`).
pub fn args_t_run_prime(
    functor: lean_types::init::prelude::Functor<Obj>,
    args: lean_types::List<lean_obj::LString>,
    x: Obj,
) -> Obj {
    let r = Closure::cast_ref(&x).apply(vec![args.into_obj()]);
    let map = field(functor.as_obj(), 0);
    Closure::cast_ref(&map).apply(vec![Obj::boxed(0), Obj::boxed(0), fst_pap().into_obj(), r])
}

/// `Lake.ArgsT.run'._redArg._lam_0`: `Prod.fst`.
pub fn args_t_run_prime_lam_0(p: &Obj) -> Obj {
    field(p, 0)
}

/// `Lake.getArgs`: `get`.
pub fn get_args(state: &lean_types::init::prelude::MonadStateOf<Obj>) -> Obj {
    field(state.as_obj(), 0)
}

/// `Lake.setArgs args`: `set args`.
pub fn set_args(
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    args: lean_types::List<lean_obj::LString>,
) -> Obj {
    Closure::cast_ref(&field(state.as_obj(), 1)).apply(vec![args.into_obj()])
}

/// `Lake.takeArg?`: the first argument, removed.
pub fn take_arg_q(state: lean_types::init::prelude::MonadStateOf<Obj>) -> Obj {
    modify_get(state.as_obj(), take_arg_q_pap())
}

/// `Lake.takeArg?._redArg._lam_0`: `fun | [] => (none, []) | arg :: args => (some arg, args)`.
pub fn take_arg_q_lam_0(args: Obj) -> Obj {
    match args.ctor() {
        None => pair(Obj::boxed(0), args.clone()),
        Some(c) => pair(
            Obj::new_ctor(1, [c.field(0).clone()], 0).finish(),
            c.field(1).clone(),
        ),
    }
}

/// `Lake.takeArgD default`: the first argument, removed, or `default`.
pub fn take_arg_d(
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    default: lean_obj::LString,
) -> Obj {
    modify_get(state.as_obj(), take_arg_d_pap(default.into_obj()))
}

/// `Lake.takeArgD._redArg._lam_0`: `fun | [] => (default, []) | arg :: args => (arg, args)`.
pub fn take_arg_d_lam_0(default: Obj, args: Obj) -> Obj {
    match args.ctor() {
        None => pair(default, args.clone()),
        Some(c) => pair(c.field(0).clone(), c.field(1).clone()),
    }
}

/// `Lake.takeArgs`: every argument, removed.
pub fn take_args(state: lean_types::init::prelude::MonadStateOf<Obj>) -> Obj {
    modify_get(state.as_obj(), take_args_pap())
}

/// `Lake.takeArgs._redArg._lam_0`: `fun args => (args, [])`.
pub fn take_args_lam_0(args: Obj) -> Obj {
    pair(args, Obj::boxed(0))
}

/// `Lake.consArg arg`: `arg` pushed in front of the arguments.
pub fn cons_arg(
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    arg: lean_obj::LString,
) -> Obj {
    modify_get(state.as_obj(), cons_arg_pap(arg.into_obj()))
}

/// `Lake.consArg._redArg._lam_0`: `fun args => ((), arg :: args)`.
pub fn cons_arg_lam_0(arg: Obj, args: Obj) -> Obj {
    pair(Obj::boxed(0), Obj::new_ctor(1, [arg, args], 0).finish())
}
