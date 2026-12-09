//! Port of Lean v4.36.0's `src/Lean/Elab/Level.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the universe level elaborator, in `LevelElabM := ReaderT Context (EStateM Exception
//! State)`. Its entries take the context and state and return the `EStateM.Result`.

use lean_calls::init::meta::defs::{curr, is_nat_lit_q, lean_mk_ident, next};
use lean_calls::init::prelude::{get_arg, get_args, get_id, get_kind};
use lean_calls::lean::level::{
    add_offset, mk_level_i_max_prime, mk_level_m_var, mk_level_max_prime, mk_level_param, of_nat,
};
use lean_calls::lean::message::{note, of_format, of_syntax, string_to_message_data};
use lean_calls::lean::metavar_context::add_level_m_var_decl;
use lean_obj::{HashEq, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::{Name, NameApi, Result as EResult, ResultApi, Syntax, TSyntaxApi};
use lean_types::lean::data::kv_map::{DataValue, DataValueView};
use lean_types::lean::data::options::{Options, OptionsApi};
use lean_types::lean::elab::level::{Context, ContextApi, State, StateApi};
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::level::{Level, LevelMVarId};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::{List, ListApi, OptionApi};

/// A `LevelElabM` outcome: the value and the final state, or the exception and the state.
type LRes<T> = Result<(T, State), (Exception, State)>;

fn name_of(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

static PAREN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Level", "paren"]));
static MAX: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Level", "max"]));
static IMAX: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Level", "imax"]));
static HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Level", "hole"]));
static ADD_LIT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Level", "addLit"]));
static NUM: LeanLazy<Name> = LeanLazy::new(|| name_of(&["num"]));
static IDENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));
static MAX_UNIVERSE_OFFSET: LeanLazy<Name> = LeanLazy::new(|| name_of(&["maxUniverseOffset"]));
static RELAXED_AUTO_IMPLICIT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["relaxedAutoImplicit"]));

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `Options` lookup (`opts.map`, a `NameMap DataValue`): the value at `name`.
fn option_value(opts: &Options, name: &Name) -> Option<DataValue> {
    let mut t: &Obj = opts.map();
    loop {
        let c = t.ctor().filter(|c| c.tag() == 0)?;
        match lean_containers::name::quick_cmp(name, Name::cast_ref(c.field(1))) {
            std::cmp::Ordering::Less => t = c.field(3),
            std::cmp::Ordering::Greater => t = c.field(4),
            std::cmp::Ordering::Equal => return Some(DataValue::cast_ref(c.field(2)).clone()),
        }
    }
}

/// `opt.get opts` for a natural number option.
fn get_nat_option(opts: &Options, name: &Name, default: u64) -> Nat {
    match option_value(opts, name) {
        Some(v) => match v.view() {
            DataValueView::OfNat { v } => v.clone(),
            _ => Nat::from_u64(default),
        },
        None => Nat::from_u64(default),
    }
}

/// `opt.get opts` for a Boolean option.
fn get_bool_option(opts: &Options, name: &Name, default: bool) -> bool {
    match option_value(opts, name).map(|v| match v.view() {
        DataValueView::OfBool { v } => Some(v),
        _ => None,
    }) {
        Some(Some(b)) => b,
        _ => default,
    }
}

fn text(s: &str) -> MessageData {
    string_to_message_data(LString::new(s))
}

/// `throwError msg` in `LevelElabM` (no message context): at the context's reference.
fn throw<T>(ctx: &Context, st: State, msg: MessageData) -> LRes<T> {
    Err((Exception::error(ctx.r#ref().clone(), msg), st))
}

/// `mkFreshLevelMVar`: a fresh universe metavariable, declared in the metavariable context.
fn mk_fresh_level_mvar_r(st: State) -> (Level, State) {
    let ngen = st.ngen().clone();
    let id = LevelMVarId::from_obj(curr(ngen.clone()).into_obj());
    let ngen = next(ngen);
    let mctx = add_level_m_var_decl(st.mctx().clone(), id.clone());
    (mk_level_m_var(id), st.with_ngen(ngen).with_mctx(mctx))
}

/// `checkUniverseOffset n`: Lean's error when `n` exceeds `maxUniverseOffset`.
fn check_universe_offset(ctx: &Context, st: State, n: &Nat) -> LRes<()> {
    let max = get_nat_option(ctx.options(), MAX_UNIVERSE_OFFSET.get(), 32);
    if n <= &max {
        return Ok(((), st));
    }
    let nat_msg = |n: &Nat| of_format(Format::text(LString::new(&n.to_string())));
    let msg = MessageData::compose(
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    MessageData::compose(text("Universe level offset `"), nat_msg(n)),
                    text("` exceeds maximum offset `"),
                ),
                nat_msg(&max),
            ),
            text("`"),
        ),
        note(text(
            "This code is probably misusing universe levels, since they are usually small natural numbers. If you are confident this is not the case, you can increase the limit using `set_option maxUniverseOffset <limit>`",
        )),
    );
    throw(ctx, st, msg)
}

fn arg(stx: &Syntax, i: u64) -> Syntax {
    get_arg(stx, &Nat::from_u64(i))
}

/// The `max`/`imax` fold: the last argument first, then the others right to left.
fn elab_fold(
    stx: &Syntax,
    ctx: &Context,
    st: State,
    combine: fn(Level, Level) -> Level,
) -> LRes<Level> {
    let args = get_args(&arg(stx, 1));
    let n = args.len();
    let last = args
        .get(n - 1)
        .expect("a level list is never empty")
        .clone();
    let (mut lvl, mut st) = elab_level_r(&last, ctx, st)?;
    for i in (0..n - 1).rev() {
        let (l, s) = elab_level_r(args.get(i).unwrap(), ctx, st)?;
        lvl = combine(l, lvl);
        st = s;
    }
    Ok((lvl, st))
}

/// `elabLevel stx`.
fn elab_level_r(stx: &Syntax, ctx: &Context, st: State) -> LRes<Level> {
    let ctx = &ctx.clone().with_ref(stx.clone());
    let kind = get_kind(stx.clone());
    if name_beq(&kind, PAREN.get()) {
        elab_level_r(&arg(stx, 1), ctx, st)
    } else if name_beq(&kind, MAX.get()) {
        elab_fold(stx, ctx, st, mk_level_max_prime)
    } else if name_beq(&kind, IMAX.get()) {
        elab_fold(stx, ctx, st, mk_level_i_max_prime)
    } else if name_beq(&kind, HOLE.get()) {
        Ok(mk_fresh_level_mvar_r(st))
    } else if name_beq(&kind, NUM.get()) {
        match is_nat_lit_q(stx).get().cloned() {
            Some(val) => {
                let ((), st) = check_universe_offset(ctx, st, &val)?;
                Ok((of_nat(&val), st))
            }
            None => throw(ctx, st, text("ill-formed syntax")),
        }
    } else if name_beq(&kind, IDENT.get()) {
        let param_name = get_id(stx);
        let mut st = st;
        if !st.level_names().iter().any(|n| name_beq(n, &param_name)) {
            let relaxed = get_bool_option(ctx.options(), RELAXED_AUTO_IMPLICIT.get(), true);
            if ctx.auto_bound_implicit()
                && crate::auto_bound::is_valid_auto_bound_level_name(param_name.clone(), relaxed)
            {
                let names = List::cons(param_name.clone(), st.level_names().clone());
                st = st.with_level_names(names);
            } else {
                let ident = lean_mk_ident(param_name).raw().clone();
                let msg = MessageData::compose(
                    MessageData::compose(text("unknown universe level `"), of_syntax(ident)),
                    text("`"),
                );
                return throw(ctx, st, msg);
            }
        }
        Ok((mk_level_param(param_name), st))
    } else if name_beq(&kind, ADD_LIT.get()) {
        let (lvl, st) = elab_level_r(&arg(stx, 0), ctx, st)?;
        match is_nat_lit_q(&arg(stx, 2)).get().cloned() {
            Some(val) => {
                let ((), st) = check_universe_offset(ctx, st, &val)?;
                Ok((add_offset(lvl, val), st))
            }
            None => throw(ctx, st, text("ill-formed syntax")),
        }
    } else {
        throw(ctx, st, text("unexpected universe level syntax kind"))
    }
}

fn to_result<T: Value>(r: LRes<T>) -> EResult<Exception, State, T> {
    match r {
        Ok((v, s)) => EResult::ok(v, s),
        Err((e, s)) => EResult::error(e, s),
    }
}

/// `elabLevel stx` as an `EStateM` entry: `stx` elaborated as a universe level.
pub fn elab_level(stx: Syntax, ctx: Context, st: State) -> EResult<Exception, State, Level> {
    to_result(elab_level_r(&stx, &ctx, st))
}

/// `mkFreshLevelMVar` as an `EStateM` entry.
pub fn mk_fresh_level_mvar(ctx: &Context, st: State) -> EResult<Exception, State, Level> {
    let _ = ctx;
    to_result(Ok(mk_fresh_level_mvar_r(st)))
}
