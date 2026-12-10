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

// ----- Option parsing helpers (over the monad's `bind` and the argument list's `modifyGet`)

lean_obj::import! {
    pap fn opt_handle_char_pap(opt: Obj, handle: Obj) -> Closure = "l_Lake_shortOptionWithEq___redArg___lam__0___boxed" / 3;
    pap fn opt_cons_pap(rest: Obj) -> Closure = "l_Lake_shortOptionWithEq___redArg___lam__1" / 2;
    pap fn opt_handle_prefix_pap(opt: Obj, pos: Obj, handle: Obj) -> Closure = "l_Lake_longOptionOrSpace___redArg___lam__0___boxed" / 4;
    pap fn long_option_or_space_pap(monad: Obj, state: Obj, handle: Obj) -> Closure = "l_Lake_longOptionOrSpace___redArg" / 4;
}

/// `String.Pos.Raw.get s ⟨i⟩`: the character starting at byte `i` (`'A'`, the default, if no
/// character starts there).
fn char_at(s: &str, i: usize) -> char {
    s.char_indices()
        .find(|&(j, _)| j == i)
        .map_or('A', |(_, c)| c)
}

/// The byte position after the first `n` characters (or the end).
fn after_chars(s: &str, n: usize) -> usize {
    s.char_indices().nth(n).map_or(s.len(), |(j, _)| j)
}

/// `consArg rest >>= fun _ => k ()`.
fn cons_then(monad: &Obj, state: &Obj, rest: &str, k: Closure) -> Obj {
    let bind = field(monad, 1);
    let act = modify_get(state, opt_cons_pap(lean_obj::LString::new(rest).into_obj()));
    Closure::cast_ref(&bind).apply(vec![Obj::boxed(0), Obj::boxed(0), act, k.into_obj()])
}

/// `Lake.shortOptionWithEq._redArg._lam_0`: `handle (opt.get ⟨1⟩)`.
pub fn short_option_with_eq_lam_0(opt: &Obj, handle: Obj, _u: Obj) -> Obj {
    let opt = lean_obj::LString::cast_ref(opt);
    let c = char_at(opt.as_str(), 1);
    Closure::cast_ref(&handle).apply1(Obj::boxed(c as usize))
}

/// `Lake.shortOptionWithEq._redArg._lam_1`: `fun args => ((), rest :: args)`.
pub fn short_option_with_eq_lam_1(rest: Obj, args: Obj) -> Obj {
    cons_arg_lam_0(rest, args)
}

/// `Lake.longOptionOrSpace._redArg._lam_0`: `handle (opt.extract 0 pos)`.
pub fn long_option_or_space_lam_0(opt: &Obj, pos: &Obj, handle: Obj, _u: Obj) -> Obj {
    let (opt, pos) = (
        lean_obj::LString::cast_ref(opt),
        lean_obj::Nat::cast_ref(pos),
    );
    let p = pos.to_u64().unwrap_or(0) as usize;
    let s = opt.as_str();
    let head = if p <= s.len() && s.is_char_boundary(p) {
        &s[..p]
    } else {
        ""
    };
    Closure::cast_ref(&handle).apply1(lean_obj::LString::new(head).into_obj())
}

/// `consArg (opt.drop n).copy; handle (opt.get ⟨1⟩)` (with `trim`, the rest's leading whitespace
/// removed).
fn short_with(
    monad: &Obj,
    state: &Obj,
    handle: Obj,
    opt: lean_obj::LString,
    n: usize,
    trim: bool,
) -> Obj {
    let s = opt.as_str();
    let mut rest = &s[after_chars(s, n)..];
    if trim {
        rest = rest.trim_start_matches([' ', '\t', '\r', '\n']);
    }
    let rest = rest.to_string();
    let k = opt_handle_char_pap(opt.clone().into_obj(), handle);
    cons_then(monad, state, &rest, k)
}

/// `Lake.shortOptionWithEq handle opt`: `-x=arg`.
pub fn short_option_with_eq(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
    opt: lean_obj::LString,
) -> Obj {
    short_with(monad.as_obj(), state.as_obj(), handle, opt, 3, false)
}

/// `Lake.shortOptionWithSpace handle opt`: `"-x arg"`.
pub fn short_option_with_space(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
    opt: lean_obj::LString,
) -> Obj {
    short_with(monad.as_obj(), state.as_obj(), handle, opt, 2, true)
}

/// `Lake.shortOptionWithArg handle opt`: `-xarg`.
pub fn short_option_with_arg(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
    opt: lean_obj::LString,
) -> Obj {
    short_with(monad.as_obj(), state.as_obj(), handle, opt, 2, false)
}

/// `handle opt` if `opt` has no `sep`, else `consArg` of what follows it and `handle` of what
/// precedes it.
fn long_split(monad: &Obj, state: &Obj, handle: Obj, opt: lean_obj::LString, sep: char) -> Obj {
    let s = opt.as_str();
    match s.find(sep) {
        None => Closure::cast_ref(&handle).apply1(opt.into_obj()),
        Some(p) => {
            let rest = s[p + sep.len_utf8()..].to_string();
            let pos = lean_obj::Nat::from_u64(p as u64).into_obj();
            let k = opt_handle_prefix_pap(opt.clone().into_obj(), pos, handle);
            cons_then(monad, state, &rest, k)
        }
    }
}

/// `Lake.longOptionOrSpace handle opt`: `"--long arg"`.
pub fn long_option_or_space(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
    opt: lean_obj::LString,
) -> Obj {
    long_split(monad.as_obj(), state.as_obj(), handle, opt, ' ')
}

/// `Lake.longOptionOrEq handle opt`: `--long=arg`.
pub fn long_option_or_eq(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
    opt: lean_obj::LString,
) -> Obj {
    long_split(monad.as_obj(), state.as_obj(), handle, opt, '=')
}

/// `Lake.longOption handle opt`: `longOptionOrEq (longOptionOrSpace handle)`.
pub fn long_option(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
    opt: lean_obj::LString,
) -> Obj {
    let (m, st) = (monad.as_obj().clone(), state.as_obj().clone());
    let inner = long_option_or_space_pap(m.clone(), st.clone(), handle).into_obj();
    long_split(&m, &st, inner, opt, '=')
}

/// `Lake.shortOption shortHandle longHandle opt`: `-x`, `-x=arg`, `"-x arg"` or `-long`.
pub fn short_option(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    short_handle: Obj,
    long_handle: Obj,
    opt: lean_obj::LString,
) -> Obj {
    let s = opt.as_str();
    if s.chars().count() == 2 {
        let c = char_at(s, 1);
        return Closure::cast_ref(&short_handle).apply1(Obj::boxed(c as usize));
    }
    match char_at(s, 2) {
        '=' => short_with(monad.as_obj(), state.as_obj(), short_handle, opt, 3, false),
        ' ' => short_with(monad.as_obj(), state.as_obj(), short_handle, opt, 2, true),
        _ => Closure::cast_ref(&long_handle).apply1(opt.into_obj()),
    }
}
