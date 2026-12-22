//! Port of Lean v4.36.0's `src/Lean/Elab/Level.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the universe level elaborator, in `LevelElabM := ReaderT Context (EStateM Exception
//! State)`. Its entries take the context and state and return the `EStateM.Result`.

use crate::core::rt::options::get_nat;
use crate::data::vocab::level::{mk_level_imax_prime as mk_level_i_max_prime, mk_level_max_prime};
use crate::elab::options::{get_bool_option, name_of};
use crate::elab::port_util::text;
use lean_obj::{HashEq, LString, LeanLazy, Nat, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::{Name, Result as EResult, ResultApi, Syntax, TSyntaxApi};
use lean_types::lean::elab::level::{Context, ContextApi, State, StateApi};
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::level::{Level, LevelMVarId};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::{List, ListApi, OptionApi};

/// A `LevelElabM` outcome: the value and the final state, or the exception and the state.
type LRes<T> = Result<(T, State), (Exception, State)>;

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

/// `throwError msg` in `LevelElabM` (no message context): at the context's reference.
fn throw<T>(ctx: &Context, st: State, msg: MessageData) -> LRes<T> {
    Err((Exception::error(ctx.r#ref().clone(), msg), st))
}

/// `mkFreshLevelMVar`: a fresh universe metavariable, declared in the metavariable context.
fn mk_fresh_level_mvar_r(st: State) -> (Level, State) {
    let ngen = st.ngen().clone();
    let id = LevelMVarId::from_obj(
        slean_init::core_data::init::meta::defs::name_generator_curr(ngen.clone()).into_obj(),
    );
    let ngen = slean_init::core_data::init::meta::defs::name_generator_next(ngen);
    let mctx =
        crate::data::vocab::metavar_context::add_level_mvar_decl(st.mctx().clone(), id.clone());
    (
        crate::data::vocab::level::mk_level_mvar(id),
        st.with_ngen(ngen).with_mctx(mctx),
    )
}

/// `checkUniverseOffset n`: Lean's error when `n` exceeds `maxUniverseOffset`.
fn check_universe_offset(ctx: &Context, st: State, n: &Nat) -> LRes<()> {
    let max = get_nat(ctx.options(), MAX_UNIVERSE_OFFSET.get(), 32);
    if n <= &max {
        return Ok(((), st));
    }
    let nat_msg = |n: &Nat| {
        crate::data::vocab::message::message_of_format(Format::text(LString::new(&n.to_string())))
    };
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
        crate::data::vocab::message::message_note(text(
            "This code is probably misusing universe levels, since they are usually small natural numbers. If you are confident this is not the case, you can increase the limit using `set_option maxUniverseOffset <limit>`",
        )),
    );
    throw(ctx, st, msg)
}

fn arg(stx: &Syntax, i: u64) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i))
}

/// The `max`/`imax` fold: the last argument first, then the others right to left.
fn elab_fold(
    stx: &Syntax,
    ctx: &Context,
    st: State,
    combine: fn(Level, Level) -> Level,
) -> LRes<Level> {
    let args = slean_init::core_data::init::prelude::syntax_get_args(&arg(stx, 1));
    let n = args.len();
    let last = n.checked_sub(1).and_then(|i| args.get(i).cloned());
    let last = last.unwrap_or_else(|| {
        // `args.back!`
        crate::data::panic::panic_with_pos(
            lean_types::init::prelude::SyntaxApi::missing(),
            "Init.GetElem",
            "outOfBounds",
            11,
            2,
            "index out of bounds",
        )
    });
    let (mut lvl, mut st) = elab_level_r(&last, ctx, st)?;
    for i in (0..n.saturating_sub(1)).rev() {
        let (l, s) = elab_level_r(args.get(i).unwrap(), ctx, st)?;
        lvl = combine(l, lvl);
        st = s;
    }
    Ok((lvl, st))
}

/// `elabLevel stx`.
fn elab_level_r(stx: &Syntax, ctx: &Context, st: State) -> LRes<Level> {
    // (`withRef`: syntax without a position keeps the reference there is)
    let r = slean_init::core_data::init::prelude::replace_ref(stx, ctx.r#ref());
    let ctx = &ctx.clone().with_ref(r);
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if name_beq(&kind, PAREN.get()) {
        elab_level_r(&arg(stx, 1), ctx, st)
    } else if name_beq(&kind, MAX.get()) {
        elab_fold(stx, ctx, st, mk_level_max_prime)
    } else if name_beq(&kind, IMAX.get()) {
        elab_fold(stx, ctx, st, mk_level_i_max_prime)
    } else if name_beq(&kind, HOLE.get()) {
        Ok(mk_fresh_level_mvar_r(st))
    } else if name_beq(&kind, NUM.get()) {
        match slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(stx)
            .get()
            .cloned()
        {
            Some(val) => {
                let ((), st) = check_universe_offset(ctx, st, &val)?;
                Ok((crate::data::vocab::level::of_nat(&val), st))
            }
            None => throw(ctx, st, text("ill-formed syntax")),
        }
    } else if name_beq(&kind, IDENT.get()) {
        let param_name = slean_init::core_data::init::prelude::syntax_get_id(stx);
        let mut st = st;
        if !st.level_names().iter().any(|n| name_beq(n, &param_name)) {
            let relaxed = get_bool_option(ctx.options(), RELAXED_AUTO_IMPLICIT.get(), true);
            if ctx.auto_bound_implicit()
                && crate::elab::auto_bound::is_valid_auto_bound_level_name(
                    param_name.clone(),
                    relaxed,
                )
            {
                let names = List::cons(param_name.clone(), st.level_names().clone());
                st = st.with_level_names(names);
            } else {
                let ident = slean_init::core_data::init::meta::defs::mk_ident(param_name)
                    .raw()
                    .clone();
                let msg = MessageData::compose(
                    MessageData::compose(
                        text("unknown universe level `"),
                        crate::data::vocab::message_format::of_syntax(ident),
                    ),
                    text("`"),
                );
                return throw(ctx, st, msg);
            }
        }
        Ok((crate::data::vocab::level::mk_level_param(param_name), st))
    } else if name_beq(&kind, ADD_LIT.get()) {
        let (lvl, st) = elab_level_r(&arg(stx, 0), ctx, st)?;
        match slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&arg(stx, 2))
            .get()
            .cloned()
        {
            Some(val) => {
                let ((), st) = check_universe_offset(ctx, st, &val)?;
                Ok((crate::data::vocab::level::add_offset(lvl, val), st))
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
#[lean_obj::lean_export("Lean.Elab.Level.elabLevel")]
pub fn elab_level(stx: Syntax, ctx: Context, st: State) -> EResult<Exception, State, Level> {
    to_result(elab_level_r(&stx, &ctx, st))
}

/// `mkFreshLevelMVar` as an `EStateM` entry.
#[lean_obj::lean_export("Lean.Elab.Level.mkFreshLevelMVar", boxed)]
pub fn mk_fresh_level_mvar(ctx: &Context, st: State) -> EResult<Exception, State, Level> {
    let _ = ctx;
    to_result(Ok(mk_fresh_level_mvar_r(st)))
}

/// The `addMessageContext` of `instAddMessageContextLevelElabM` (its `_lam_0`): the message as is
/// (`EStateM.Result.ok msg s`).
#[lean_obj::lean_export("Lean.Elab.Level.instAddMessageContextLevelElabM._lam_0", boxed)]
pub fn inst_add_message_context_level_elab_m_lam_0(
    msg: lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::ResultApi as _;
    lean_types::init::prelude::Result::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::ok(msg, s)
        .into_obj()
}

mod add_message_context_paps {
    lean_obj::import! {
        pub pap fn add_message_context() -> lean_obj::closure::Closure = "l_Lean_Elab_Level_instAddMessageContextLevelElabM___lam__0___boxed" / 3;
    }
}

/// `instAddMessageContextLevelElabM : AddMessageContext LevelElabM`.
#[lean_obj::lean_export(
    "Lean.Elab.Level.instAddMessageContextLevelElabM",
    module = "Lean.Elab.Level"
)]
pub fn inst_add_message_context_level_elab_m() -> lean_obj::Obj {
    use lean_obj::Value as _;
    add_message_context_paps::add_message_context().into_obj()
}

/// `instMonadNameGeneratorLevelElabM`'s `getNGen` start (its `_lam_0`, `get` of `EStateM`): the
/// state as the value.
#[lean_obj::lean_export("Lean.Elab.Level.instMonadNameGeneratorLevelElabM._lam_0", boxed)]
pub fn inst_monad_name_generator_lam_0(_ctx: &lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    EResult::<Exception, State, State>::ok(State::from_obj(s.clone()), State::from_obj(s))
        .into_obj()
}

/// `instMonadNameGeneratorLevelElabM`'s `getNGen` (its `_lam_1`, after `get`): the state's name
/// generator.
#[lean_obj::lean_export("Lean.Elab.Level.instMonadNameGeneratorLevelElabM._lam_1", boxed)]
pub fn inst_monad_name_generator_lam_1(
    st: &lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    let ngen = State::cast_ref(st).ngen().clone();
    EResult::<Exception, State, lean_obj::Obj>::ok(ngen.into_obj(), State::from_obj(s)).into_obj()
}

/// `instMonadNameGeneratorLevelElabM`'s `setNGen ngen` (its `_lam_2`): the state with the name
/// generator replaced.
#[lean_obj::lean_export("Lean.Elab.Level.instMonadNameGeneratorLevelElabM._lam_2", boxed)]
pub fn inst_monad_name_generator_lam_2(
    ngen: lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    let s =
        State::from_obj(s).with_ngen(lean_types::init::meta_types::NameGenerator::from_obj(ngen));
    EResult::<Exception, State, lean_obj::Obj>::ok(lean_obj::Obj::boxed(0), s).into_obj()
}

/// `instMonadOptionsLevelElabM`'s `getOptions` (its `_lam_0`, after `read`): the context's
/// options.
#[lean_obj::lean_export("Lean.Elab.Level.instMonadOptionsLevelElabM._lam_0", boxed)]
pub fn inst_monad_options_lam_0(
    ctx: &lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    let opts = Context::cast_ref(ctx).options().clone();
    EResult::<Exception, State, lean_obj::Obj>::ok(opts.into_obj(), State::from_obj(s)).into_obj()
}

/// `instMonadRefLevelElabM`'s `getRef` (its `_lam_0`, after `read`): the context's reference.
#[lean_obj::lean_export("Lean.Elab.Level.instMonadRefLevelElabM._lam_0", boxed)]
pub fn inst_monad_ref_lam_0(
    ctx: &lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    let r = Context::cast_ref(ctx).r#ref().clone();
    EResult::<Exception, State, lean_obj::Obj>::ok(r.into_obj(), State::from_obj(s)).into_obj()
}

/// `instMonadRefLevelElabM`'s `withRef ref x` (its `_lam_1`): `x` with the context's reference
/// replaced by `ref`.
#[lean_obj::lean_export("Lean.Elab.Level.instMonadRefLevelElabM._lam_1", erased = [0], boxed)]
pub fn inst_monad_ref_lam_1(
    r: lean_obj::Obj,
    x: lean_obj::Obj,
    ctx: &lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    let ctx = Context::from_obj(ctx.clone()).with_ref(Syntax::from_obj(r));
    lean_obj::closure::Closure::cast_ref(&x).apply2(ctx.into_obj(), s)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        pap fn p_l_estatem_bind_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_EStateM_bind" / 7;
        pap fn p_l_estatem_instmonad_redarg_lam_0_0() -> lean_obj::closure::Closure = "l_EStateM_instMonad___redArg___lam__0" / 5;
        pap fn p_l_estatem_instmonad_redarg_lam_1_0() -> lean_obj::closure::Closure = "l_EStateM_instMonad___redArg___lam__1" / 5;
        pap fn p_l_estatem_instmonad_redarg_lam_2_0() -> lean_obj::closure::Closure = "l_EStateM_instMonad___redArg___lam__2" / 5;
        pap fn p_l_estatem_map_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_EStateM_map" / 7;
        pap fn p_l_estatem_pure_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_EStateM_pure" / 5;
        pap fn p_l_estatem_seqright_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_EStateM_seqRight" / 7;
        pap fn p_l_lean_elab_level_instmonadnamegeneratorlevelelabm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Level_instMonadNameGeneratorLevelElabM___lam__0___boxed" / 2;
        pap fn p_l_lean_elab_level_instmonadnamegeneratorlevelelabm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Level_instMonadNameGeneratorLevelElabM___lam__1___boxed" / 3;
        pap fn p_l_lean_elab_level_instmonadnamegeneratorlevelelabm_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Level_instMonadNameGeneratorLevelElabM___lam__2___boxed" / 3;
        pap fn p_l_lean_elab_level_instmonadoptionslevelelabm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Level_instMonadOptionsLevelElabM___lam__0___boxed" / 3;
        pap fn p_l_lean_elab_level_instmonadreflevelelabm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Level_instMonadRefLevelElabM___lam__0___boxed" / 3;
        pap fn p_l_lean_elab_level_instmonadreflevelelabm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Level_instMonadRefLevelElabM___lam__1___boxed" / 5;
        pap fn p_l_readert_bind_boxed_7(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_bind___boxed" / 8;
        pap fn p_l_readert_read_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_read___boxed" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Level.instMonadNameGeneratorLevelElabM", module = "Lean.Elab.Level")] pub c_l_lean_elab_level_instmonadnamegeneratorlevelelabm "Lean.Elab.Level.instMonadNameGeneratorLevelElabM" = {
        let v372_x_1 = obj(p_l_lean_elab_level_instmonadnamegeneratorlevelelabm_lam_2_boxed_0());
        let v371_x_1 = obj(p_l_lean_elab_level_instmonadnamegeneratorlevelelabm_lam_1_boxed_0());
        let v371_x_2 = obj(p_l_lean_elab_level_instmonadnamegeneratorlevelelabm_lam_0_boxed_0());
        let v371_x_3 = c_l_lean_elab_level_instmonadoptionslevelelabm_closed_10();
        let v372_x_2 = obj(p_l_readert_bind_boxed_7(boxed(0), boxed(0), v371_x_3.clone(), boxed(0), boxed(0), v371_x_2.clone(), v371_x_1.clone()));
        ctor(0, [v372_x_2.clone(), v372_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Level.instMonadOptionsLevelElabM", module = "Lean.Elab.Level")] pub c_l_lean_elab_level_instmonadoptionslevelelabm "Lean.Elab.Level.instMonadOptionsLevelElabM" = {
        let v375_x_1 = obj(p_l_lean_elab_level_instmonadoptionslevelelabm_lam_0_boxed_0());
        let v375_x_2 = c_l_lean_elab_level_instmonadoptionslevelelabm_closed_11();
        let v375_x_3 = c_l_lean_elab_level_instmonadoptionslevelelabm_closed_10();
        let v376_x_1 = obj(p_l_readert_bind_boxed_7(boxed(0), boxed(0), v375_x_3.clone(), boxed(0), boxed(0), v375_x_2.clone(), v375_x_1.clone()));
        ctor(0, [v376_x_1.clone(), v376_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_level_instmonadoptionslevelelabm_closed_10 "Lean.Elab.Level.instMonadOptionsLevelElabM._closed_10" = {
        let x_1 = obj(p_l_estatem_bind_2(boxed(0), boxed(0)));
        let v383_x_1 = obj(p_l_estatem_seqright_2(boxed(0), boxed(0)));
        let v383_x_2 = obj(p_l_estatem_instmonad_redarg_lam_2_0());
        let v383_x_3 = obj(p_l_estatem_instmonad_redarg_lam_1_0());
        let v383_x_4 = obj(p_l_estatem_pure_2(boxed(0), boxed(0)));
        let v380_x_1 = obj(p_l_estatem_instmonad_redarg_lam_0_0());
        let v380_x_2 = obj(p_l_estatem_map_2(boxed(0), boxed(0)));
        let v383_x_5 = ctor(0, [v380_x_2.clone(), v380_x_1.clone()], 0).finish();
        let x_2 = ctor(0, [v383_x_5.clone(), v383_x_4.clone(), v383_x_3.clone(), v383_x_2.clone(), v383_x_1.clone()], 0).finish();
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_level_instmonadoptionslevelelabm_closed_11 "Lean.Elab.Level.instMonadOptionsLevelElabM._closed_11" = {
        let x_1 = c_l_lean_elab_level_instmonadoptionslevelelabm_closed_10();
        obj(p_l_readert_read_boxed_3(boxed(0), boxed(0), x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Level.instMonadRefLevelElabM", module = "Lean.Elab.Level")] pub c_l_lean_elab_level_instmonadreflevelelabm "Lean.Elab.Level.instMonadRefLevelElabM" = {
        let v388_x_1 = obj(p_l_lean_elab_level_instmonadreflevelelabm_lam_1_boxed_0());
        let v387_x_1 = obj(p_l_lean_elab_level_instmonadreflevelelabm_lam_0_boxed_0());
        let v387_x_2 = c_l_lean_elab_level_instmonadoptionslevelelabm_closed_11();
        let v387_x_3 = c_l_lean_elab_level_instmonadoptionslevelelabm_closed_10();
        let v388_x_2 = obj(p_l_readert_bind_boxed_7(boxed(0), boxed(0), v387_x_3.clone(), boxed(0), boxed(0), v387_x_2.clone(), v387_x_1.clone()));
        ctor(0, [v388_x_2.clone(), v388_x_1.clone()], 0).finish()
    } }
}
