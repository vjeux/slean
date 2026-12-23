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
#[lean_obj::lean_export("Lake.ArgList.mk", boxed)]
pub fn arg_list_mk(
    args: &lean_types::List<lean_obj::LString>,
) -> lean_types::List<lean_obj::LString> {
    args.clone()
}

/// `Lake.ArgsT.run args self`: `StateT.run self args`.
#[lean_obj::lean_export("Lake.ArgsT.run", erased = [0, 1], red_arg(x2, x3))]
pub fn args_t_run(args: lean_types::List<lean_obj::LString>, x: Obj) -> Obj {
    Closure::from_obj(x).into_apply(vec![args.into_obj()])
}

/// `Lake.ArgsT.run' args self`: `StateT.run' self args` (`Prod.fst <$> self args`).
#[lean_obj::lean_export("Lake.ArgsT.run'", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn args_t_run_prime(
    functor: lean_types::init::prelude::Functor<Obj>,
    args: lean_types::List<lean_obj::LString>,
    x: Obj,
) -> Obj {
    let r = Closure::from_obj(x).into_apply(vec![args.into_obj()]);
    let map = field(functor.as_obj(), 0);
    Closure::from_obj(map).into_apply(vec![Obj::boxed(0), Obj::boxed(0), fst_pap().into_obj(), r])
}

/// `Lake.ArgsT.run'._redArg._lam_0`: `Prod.fst`.
#[lean_obj::lean_export("Lake.ArgsT.run'._redArg._lam_0", boxed)]
pub fn args_t_run_prime_lam_0(p: &Obj) -> Obj {
    field(p, 0)
}

/// `Lake.getArgs`: `get`.
#[lean_obj::lean_export("Lake.getArgs", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn get_args(state: &lean_types::init::prelude::MonadStateOf<Obj>) -> Obj {
    field(state.as_obj(), 0)
}

/// `Lake.setArgs args`: `set args`.
#[lean_obj::lean_export("Lake.setArgs", erased = [0], red_arg(x1, x2))]
pub fn set_args(
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    args: lean_types::List<lean_obj::LString>,
) -> Obj {
    Closure::cast_ref(&field(state.as_obj(), 1)).apply(vec![args.into_obj()])
}

/// `Lake.takeArg?`: the first argument, removed.
#[lean_obj::lean_export("Lake.takeArg?", erased = [0], red_arg(x1))]
pub fn take_arg_q(state: lean_types::init::prelude::MonadStateOf<Obj>) -> Obj {
    modify_get(state.as_obj(), take_arg_q_pap())
}

/// `Lake.takeArg?._redArg._lam_0`: `fun | [] => (none, []) | arg :: args => (some arg, args)`.
#[lean_obj::lean_export("Lake.takeArg?._redArg._lam_0")]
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
#[lean_obj::lean_export("Lake.takeArgD", erased = [0], red_arg(x1, x2))]
pub fn take_arg_d(
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    default: lean_obj::LString,
) -> Obj {
    modify_get(state.as_obj(), take_arg_d_pap(default.into_obj()))
}

/// `Lake.takeArgD._redArg._lam_0`: `fun | [] => (default, []) | arg :: args => (arg, args)`.
#[lean_obj::lean_export("Lake.takeArgD._redArg._lam_0")]
pub fn take_arg_d_lam_0(default: Obj, args: Obj) -> Obj {
    match args.ctor() {
        None => pair(default, args.clone()),
        Some(c) => pair(c.field(0).clone(), c.field(1).clone()),
    }
}

/// `Lake.takeArgs`: every argument, removed.
#[lean_obj::lean_export("Lake.takeArgs", erased = [0], red_arg(x1))]
pub fn take_args(state: lean_types::init::prelude::MonadStateOf<Obj>) -> Obj {
    modify_get(state.as_obj(), take_args_pap())
}

/// `Lake.takeArgs._redArg._lam_0`: `fun args => (args, [])`.
#[lean_obj::lean_export("Lake.takeArgs._redArg._lam_0")]
pub fn take_args_lam_0(args: Obj) -> Obj {
    pair(args, Obj::boxed(0))
}

/// `Lake.consArg arg`: `arg` pushed in front of the arguments.
#[lean_obj::lean_export("Lake.consArg", erased = [0], red_arg(x1, x2))]
pub fn cons_arg(
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    arg: lean_obj::LString,
) -> Obj {
    modify_get(state.as_obj(), cons_arg_pap(arg.into_obj()))
}

/// `Lake.consArg._redArg._lam_0`: `fun args => ((), arg :: args)`.
#[lean_obj::lean_export("Lake.consArg._redArg._lam_0")]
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
    Closure::from_obj(bind).into_apply(vec![Obj::boxed(0), Obj::boxed(0), act, k.into_obj()])
}

/// `Lake.shortOptionWithEq._redArg._lam_0`: `handle (opt.get ⟨1⟩)`.
#[lean_obj::lean_export("Lake.shortOptionWithEq._redArg._lam_0", boxed)]
pub fn short_option_with_eq_lam_0(opt: &Obj, handle: Obj, _u: Obj) -> Obj {
    let opt = lean_obj::LString::cast_ref(opt);
    let c = char_at(opt.as_str(), 1);
    Closure::from_obj(handle).into_apply1(Obj::boxed(c as usize))
}

/// `Lake.shortOptionWithEq._redArg._lam_1`: `fun args => ((), rest :: args)`.
#[lean_obj::lean_export("Lake.shortOptionWithEq._redArg._lam_1")]
pub fn short_option_with_eq_lam_1(rest: Obj, args: Obj) -> Obj {
    cons_arg_lam_0(rest, args)
}

/// `Lake.longOptionOrSpace._redArg._lam_0`: `handle (opt.extract 0 pos)`.
#[lean_obj::lean_export("Lake.longOptionOrSpace._redArg._lam_0", boxed)]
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
    Closure::from_obj(handle).into_apply1(lean_obj::LString::new(head).into_obj())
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
        rest = slean_base::chars::trim_ascii_start(rest);
    }
    let rest = rest.to_string();
    let k = opt_handle_char_pap(opt.clone().into_obj(), handle);
    cons_then(monad, state, &rest, k)
}

/// `Lake.shortOptionWithEq handle opt`: `-x=arg`.
#[lean_obj::lean_export("Lake.shortOptionWithEq", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn short_option_with_eq(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
    opt: lean_obj::LString,
) -> Obj {
    short_with(monad.as_obj(), state.as_obj(), handle, opt, 3, false)
}

/// `Lake.shortOptionWithSpace handle opt`: `"-x arg"`.
#[lean_obj::lean_export("Lake.shortOptionWithSpace", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn short_option_with_space(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
    opt: lean_obj::LString,
) -> Obj {
    short_with(monad.as_obj(), state.as_obj(), handle, opt, 2, true)
}

/// `Lake.shortOptionWithArg handle opt`: `-xarg`.
#[lean_obj::lean_export("Lake.shortOptionWithArg", erased = [0, 3], red_arg(x1, x2, x4, x5))]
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
        None => Closure::from_obj(handle).into_apply1(opt.into_obj()),
        Some(p) => {
            let rest = s[p + sep.len_utf8()..].to_string();
            let pos = lean_obj::Nat::from_u64(p as u64).into_obj();
            let k = opt_handle_prefix_pap(opt.clone().into_obj(), pos, handle);
            cons_then(monad, state, &rest, k)
        }
    }
}

/// `Lake.longOptionOrSpace handle opt`: `"--long arg"`.
#[lean_obj::lean_export("Lake.longOptionOrSpace", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn long_option_or_space(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
    opt: lean_obj::LString,
) -> Obj {
    long_split(monad.as_obj(), state.as_obj(), handle, opt, ' ')
}

/// `Lake.longOptionOrEq handle opt`: `--long=arg`.
#[lean_obj::lean_export("Lake.longOptionOrEq", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn long_option_or_eq(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
    opt: lean_obj::LString,
) -> Obj {
    long_split(monad.as_obj(), state.as_obj(), handle, opt, '=')
}

/// `Lake.longOption handle opt`: `longOptionOrEq (longOptionOrSpace handle)`.
#[lean_obj::lean_export("Lake.longOption", erased = [0, 3], red_arg(x1, x2, x4, x5))]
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
#[lean_obj::lean_export("Lake.shortOption", erased = [0, 3], red_arg(x1, x2, x4, x5, x6))]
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
        return Closure::from_obj(short_handle).into_apply1(Obj::boxed(c as usize));
    }
    match char_at(s, 2) {
        '=' => short_with(monad.as_obj(), state.as_obj(), short_handle, opt, 3, false),
        ' ' => short_with(monad.as_obj(), state.as_obj(), short_handle, opt, 2, true),
        _ => Closure::from_obj(long_handle).into_apply1(opt.into_obj()),
    }
}

// ----- `processLeadingOption(s)`: options at the front of the argument list

lean_obj::import! {
    pap fn plo_k_pap(pure: Obj, handle: Obj, set: Obj, bind: Obj) -> Closure = "l_Lake_processLeadingOption___redArg___lam__2" / 5;
    pap fn plo_handle_pap(handle: Obj, arg: Obj) -> Closure = "l_Lake_processLeadingOption___redArg___lam__0" / 3;
    pap fn plos_rec_pap(monad: Obj, state: Obj, handle: Obj) -> Closure = "l_Lake_processLeadingOptions___redArg___lam__0" / 4;
    pap fn plos_k_pap(handle: Obj, bind: Obj, rec: Obj, pure: Obj, set: Obj, rec2: Obj) -> Closure = "l_Lake_processLeadingOptions___redArg___lam__3" / 7;
    pap fn plos_handle_pap(handle: Obj, arg: Obj, bind: Obj, rec: Obj) -> Closure = "l_Lake_processLeadingOptions___redArg___lam__2" / 5;
}

fn app(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

/// The monad's `pure` and `bind`, and the argument list's `get` and `set`.
fn plo_parts(monad: &Obj, state: &Obj) -> (Obj, Obj, Obj, Obj) {
    let pure = field(&field(monad, 0), 1);
    (pure, field(monad, 1), field(state, 0), field(state, 1))
}

/// An option argument: longer than one character, starting with `-`.
fn is_option_arg(arg: &str) -> bool {
    arg.chars().count() > 1 && char_at(arg, 0) == '-'
}

/// `Lake.processLeadingOption handle`: the first argument handled if it is an option.
#[lean_obj::lean_export("Lake.processLeadingOption", erased = [0], red_arg(x1, x2, x3))]
pub fn process_leading_option(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
) -> Obj {
    let (pure, bind, get, set) = plo_parts(monad.as_obj(), state.as_obj());
    let k = plo_k_pap(pure, handle, set, bind.clone()).into_obj();
    app(&bind, vec![Obj::boxed(0), Obj::boxed(0), get, k])
}

/// `Lake.processLeadingOption._redArg._lam_2`: the step on the argument list.
#[lean_obj::lean_export("Lake.processLeadingOption._redArg._lam_2")]
pub fn process_leading_option_lam_2(pure: Obj, handle: Obj, set: Obj, bind: Obj, args: Obj) -> Obj {
    if let Some(c) = args.ctor() {
        let (arg, rest) = (c.field(0).clone(), c.field(1).clone());
        if is_option_arg(lean_obj::LString::cast_ref(&arg).as_str()) {
            let k = plo_handle_pap(handle, arg).into_obj();
            return app(
                &bind,
                vec![Obj::boxed(0), Obj::boxed(0), app(&set, vec![rest]), k],
            );
        }
    }
    app(&pure, vec![Obj::boxed(0), Obj::boxed(0)])
}

/// `Lake.processLeadingOption._redArg._lam_0`: `fun _ => handle arg`.
#[lean_obj::lean_export("Lake.processLeadingOption._redArg._lam_0")]
pub fn process_leading_option_lam_0(handle: Obj, arg: Obj, _u: Obj) -> Obj {
    app(&handle, vec![arg])
}

/// `Lake.processLeadingOptions handle`: the leading options handled (empty arguments skipped)
/// until a non-option.
#[lean_obj::lean_export("Lake.processLeadingOptions", erased = [0], red_arg(x1, x2, x3))]
pub fn process_leading_options(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
) -> Obj {
    let (m, st) = (monad.as_obj().clone(), state.as_obj().clone());
    let (pure, bind, get, set) = plo_parts(&m, &st);
    let rec = plos_rec_pap(m, st, handle.clone()).into_obj();
    let k = plos_k_pap(handle, bind.clone(), rec.clone(), pure, set, rec).into_obj();
    app(&bind, vec![Obj::boxed(0), Obj::boxed(0), get, k])
}

/// `Lake.processLeadingOptions._redArg._lam_0`: `fun _ => processLeadingOptions handle`.
#[lean_obj::lean_export("Lake.processLeadingOptions._redArg._lam_0")]
pub fn process_leading_options_lam_0(monad: Obj, state: Obj, handle: Obj, _u: Obj) -> Obj {
    process_leading_options(Value::from_obj(monad), Value::from_obj(state), handle)
}

/// `Lake.processLeadingOptions._redArg._lam_3`: the step on the argument list (its captures in
/// v4.34.1's order).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.processLeadingOptions._redArg._lam_3")]
pub fn process_leading_options_lam_3(
    handle: Obj,
    bind: Obj,
    rec: Obj,
    pure: Obj,
    set: Obj,
    rec2: Obj,
    args: Obj,
) -> Obj {
    if let Some(c) = args.ctor() {
        let (arg, rest) = (c.field(0).clone(), c.field(1).clone());
        let s = lean_obj::LString::cast_ref(&arg).as_str().to_string();
        if is_option_arg(&s) {
            let k = plos_handle_pap(handle, arg, bind.clone(), rec).into_obj();
            return app(
                &bind,
                vec![Obj::boxed(0), Obj::boxed(0), app(&set, vec![rest]), k],
            );
        }
        if s.is_empty() {
            return app(
                &bind,
                vec![Obj::boxed(0), Obj::boxed(0), app(&set, vec![rest]), rec2],
            );
        }
    }
    app(&pure, vec![Obj::boxed(0), Obj::boxed(0)])
}

/// `Lake.processLeadingOptions._redArg._lam_2`: `fun _ => handle arg >>= rec`.
#[lean_obj::lean_export("Lake.processLeadingOptions._redArg._lam_2")]
pub fn process_leading_options_lam_2(handle: Obj, arg: Obj, bind: Obj, rec: Obj, _u: Obj) -> Obj {
    let h = app(&handle, vec![arg]);
    app(&bind, vec![Obj::boxed(0), Obj::boxed(0), h, rec])
}

// ----- `multiShortOption`: each character of `-abc` handled in turn

lean_obj::import! {
    pap fn msl_k_pap(opt: Obj, p: Obj, monad: Obj, handle: Obj) -> Closure = "l___private_Lake_Util_Cli_0__Lake_multiShortOption_loop___redArg___lam__0___boxed" / 5;
}

/// `multiShortOption.loop p` (private): `handle (p.get' opt) >>= fun _ => loop (p.next' opt)`,
/// `pure ()` at the end.
#[lean_obj::lean_export("_private.Lake.Util.Cli.0.Lake.multiShortOption.loop", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn multi_short_option_loop(
    monad: lean_types::init::prelude::Monad<Obj>,
    handle: Obj,
    opt: lean_obj::LString,
    p: lean_types::init::prelude::PosRaw,
) -> Obj {
    let p = lean_obj::Nat::from_obj(p.into_obj());
    let m = monad.as_obj().clone();
    let s = opt.as_str();
    let i = p.to_u64().map_or(usize::MAX, |n| n as usize);
    if i >= s.len() {
        let pure = field(&field(&m, 0), 1);
        return app(&pure, vec![Obj::boxed(0), Obj::boxed(0)]);
    }
    let c = s[i..]
        .chars()
        .next()
        .expect("a character at a valid position");
    let bind = field(&m, 1);
    let h = app(&handle, vec![Obj::boxed(c as usize)]);
    let k = msl_k_pap(opt.clone().into_obj(), p.into_obj(), m, handle).into_obj();
    app(&bind, vec![Obj::boxed(0), Obj::boxed(0), h, k])
}

/// `multiShortOption.loop._redArg._lam_0` (private): `fun _ => loop (p.next' opt)`.
#[lean_obj::lean_export(
    "_private.Lake.Util.Cli.0.Lake.multiShortOption.loop._redArg._lam_0",
    boxed
)]
pub fn multi_short_option_loop_lam_0(opt: Obj, p: &Obj, monad: Obj, handle: Obj, _u: Obj) -> Obj {
    let s = lean_obj::LString::cast_ref(&opt).as_str().to_string();
    let i = lean_obj::Nat::cast_ref(p).to_u64().unwrap_or(0) as usize;
    let next = i + s[i..].chars().next().map_or(1, char::len_utf8);
    multi_short_option_loop(
        Value::from_obj(monad),
        handle,
        lean_obj::LString::new(&s),
        Value::from_obj(lean_obj::Nat::from_u64(next as u64).into_obj()),
    )
}

/// `Lake.multiShortOption handle opt`: `-abc` as `-a`, `-b`, `-c`.
#[lean_obj::lean_export("Lake.multiShortOption", erased = [0], red_arg(x1, x2, x3))]
pub fn multi_short_option(
    monad: lean_types::init::prelude::Monad<Obj>,
    handle: Obj,
    opt: lean_obj::LString,
) -> Obj {
    multi_short_option_loop(
        monad,
        handle,
        opt,
        Value::from_obj(lean_obj::Nat::from_u64(1).into_obj()),
    )
}

// ----- `option`, `collectArgs` and `processOptions`

lean_obj::import! {
    pap fn collect_args_rec_pap(monad: Obj, state: Obj, option: Obj, args: Obj) -> Closure = "l_Lake_collectArgs___redArg___lam__1" / 5;
    pap fn collect_args_k_pap(args: Obj, monad: Obj, state: Obj, option: Obj, bind: Obj, rec: Obj, pure: Obj) -> Closure = "l_Lake_collectArgs___redArg___lam__3" / 8;
    pap fn process_options_k_pap(state: Obj) -> Closure = "l_Lake_processOptions___redArg___lam__0" / 2;
}

/// `Lake.option handlers opt`: a long option (`--…`, the `long` handler) or a short one (the
/// `short` handler, `longShort` for its long form).
#[lean_obj::lean_export("Lake.option", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn option(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handlers: Obj,
    opt: lean_obj::LString,
) -> Obj {
    let c = handlers.ctor().expect("an OptionHandlers").clone();
    if char_at(opt.as_str(), 1) == '-' {
        long_option(monad, state, c.field(1).clone(), opt)
    } else {
        short_option(monad, state, c.field(0).clone(), c.field(2).clone(), opt)
    }
}

/// `Lake.collectArgs option args`: the remaining arguments, each option (longer than one
/// character, starting with `-`) handled by `option`, empty arguments skipped.
#[lean_obj::lean_export("Lake.collectArgs", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn collect_args(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    option: Obj,
    args: lean_obj::LArray<lean_obj::LString>,
) -> Obj {
    let args = args.into_obj();
    let (m, st) = (monad.as_obj().clone(), state.as_obj().clone());
    let (pure, bind, _, _) = plo_parts(&m, &st);
    // `takeArg?`.
    let take = app(
        &field(&st, 2),
        vec![Obj::boxed(0), take_arg_q_pap().into_obj()],
    );
    let rec = collect_args_rec_pap(m.clone(), st.clone(), option.clone(), args.clone()).into_obj();
    let k = collect_args_k_pap(args, m, st, option, bind.clone(), rec, pure).into_obj();
    app(&bind, vec![Obj::boxed(0), Obj::boxed(0), take, k])
}

/// `Lake.collectArgs._redArg._lam_1`: `fun _ => collectArgs option args`.
#[lean_obj::lean_export("Lake.collectArgs._redArg._lam_1")]
pub fn collect_args_lam_1(monad: Obj, state: Obj, option: Obj, args: Obj, _u: Obj) -> Obj {
    collect_args(
        Value::from_obj(monad),
        Value::from_obj(state),
        option,
        Value::from_obj(args),
    )
}

/// `Lake.collectArgs._redArg._lam_3`: the step on `takeArg?`'s result.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.collectArgs._redArg._lam_3")]
pub fn collect_args_lam_3(
    args: Obj,
    monad: Obj,
    state: Obj,
    option: Obj,
    bind: Obj,
    rec: Obj,
    pure: Obj,
    arg_q: Obj,
) -> Obj {
    let Some(c) = arg_q.ctor() else {
        return app(&pure, vec![Obj::boxed(0), args]);
    };
    let arg = c.field(0).clone();
    let s = lean_obj::LString::cast_ref(&arg).as_str();
    let len = s.chars().count();
    if len > 1 && char_at(s, 0) == '-' {
        return app(
            &bind,
            vec![Obj::boxed(0), Obj::boxed(0), app(&option, vec![arg]), rec],
        );
    }
    let args = if len == 0 {
        args
    } else {
        let mut v: Vec<Obj> = lean_obj::LArray::<Obj>::from_obj(args)
            .iter()
            .cloned()
            .collect();
        v.push(arg);
        lean_obj::LArray::from_vec(v).into_obj()
    };
    collect_args(
        Value::from_obj(monad),
        Value::from_obj(state),
        option,
        Value::from_obj(args),
    )
}

/// `Lake.processOptions handle`: every option handled (`collectArgs`), the other arguments kept.
#[lean_obj::lean_export("Lake.processOptions", erased = [0], red_arg(x1, x2, x3))]
pub fn process_options(
    monad: lean_types::init::prelude::Monad<Obj>,
    state: lean_types::init::prelude::MonadStateOf<Obj>,
    handle: Obj,
) -> Obj {
    let (m, st) = (monad.as_obj().clone(), state.as_obj().clone());
    let bind = field(&m, 1);
    let collected = collect_args(monad, state, handle, lean_obj::LArray::from_vec(vec![]));
    app(
        &bind,
        vec![
            Obj::boxed(0),
            Obj::boxed(0),
            collected,
            process_options_k_pap(st).into_obj(),
        ],
    )
}

/// `Lake.processOptions._redArg._lam_0`: `setArgs args.toList`.
#[lean_obj::lean_export("Lake.processOptions._redArg._lam_0")]
pub fn process_options_lam_0(state: Obj, args: Obj) -> Obj {
    use lean_types::prelude::*;
    let list: Vec<Obj> = lean_obj::LArray::<Obj>::from_obj(args)
        .iter()
        .cloned()
        .collect();
    app(
        &field(&state, 1),
        vec![lean_types::List::from_vec(list).into_obj()],
    )
}
