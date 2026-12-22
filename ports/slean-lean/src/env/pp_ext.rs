//! Lean/Util/PPExt.lean: the pretty printer's entry points (`ppExprWithInfos`,
//! `ppConstNameWithInfos`, `ppTerm`, `ppLevel`, `ppGoal`) through the functions `ppExt` holds,
//! with the raw printers (`formatRawTerm`, `formatRawGoal`) and the error fallbacks.

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LString, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Options;
use lean_types::lean::data::pp_context::{PPContext, PPContextApi};
use lean_types::lean::environment::{EnvExtension, EnvExtensionApi};
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::util::pp_ext::{FormatWithInfos, FormatWithInfosApi, PPFns, PPFnsApi};
use lean_types::prelude::*;

fn opt(s: &str) -> Name {
    crate::data::data::options::name(s)
}
fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}
fn app(a: Format, b: Format) -> Format {
    Format::append(a, b)
}
fn with_infos(f: Format) -> FormatWithInfos {
    use slean_rt::containers::TreeMapExt;
    FormatWithInfos::mk(
        f,
        lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
    )
}
fn opts_of(ctx: &PPContext) -> &Options {
    ctx.opts()
}
/// `PPContext.unrestricted ctx`: the environment without dependency recording (rendering cannot
/// affect a recorded result).
pub fn pp_context_unrestricted(ctx: PPContext) -> PPContext {
    let env = crate::env::environment::set_recording_deps(ctx.env().clone(), false);
    PPContext::mk(
        env,
        ctx.mctx().clone(),
        ctx.lctx().clone(),
        ctx.opts().clone(),
        ctx.curr_namespace().clone(),
        ctx.open_decls().clone(),
    )
}
/// `formatRawTerm ctx stx`: `formatStx` with `pp.raw.maxDepth` and `pp.raw.showInfo`.
pub fn format_raw_term(ctx: &PPContext, stx: TSyntax) -> Format {
    let o = opts_of(ctx);
    let depth = crate::data::data::options::get_nat(o, &opt("pp.raw.maxDepth"), 32);
    let show = crate::data::data::options::get_bool(o, &opt("pp.raw.showInfo"), false);
    slean_init::core_data::init::data::format::syntax::syntax_format_stx(
        Syntax::from_obj(stx.into_obj()),
        lean_types::Option::some(depth),
        show,
    )
}
fn expr_text(e: &Expr) -> Format {
    Format::text(slean_leanobj::print::dbg_to_string(e))
}
/// `formatRawGoal mvarId`: `goal ?m`.
pub fn format_raw_goal(mvar_id: MVarId) -> Format {
    let e = crate::data::vocab::expr::mk_mvar(mvar_id);
    app(text("goal "), expr_text(&e))
}
/// The extension's printers in the context's environment.
fn pp_fns(ctx: &PPContext) -> PPFns {
    let ext = crate::lean_globals::lean::util::pp_ext::PP_EXT.get();
    let ext = EnvExtension::<Obj>::cast_ref(ext.as_obj());
    let mode = ext.async_mode().clone();
    let s = crate::env::environment::env_state_ref(
        || {
            crate::lean_globals::lean::util::pp_ext::INST_INHABITED_PP_FNS
                .get()
                .default()
                .clone()
                .into_obj()
        },
        ext,
        ctx.env(),
        &mode,
        &Name::anonymous(),
        false,
    );
    PPFns::from_obj(s)
}
thread_local! {
    /// How many printers this thread is running.
    static PRINTING: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// Whether this thread is printing a term: what it asks of Meta is the printer's.
pub(crate) fn printing() -> bool {
    PRINTING.with(|p| p.get()) > 0
}

/// Runs one of the printers (`IO`): its result, or the error.
fn run(f: &Obj, ctx: &PPContext, x: Obj) -> Result<Obj, IoError> {
    struct Leave;
    impl Drop for Leave {
        fn drop(&mut self) {
            PRINTING.with(|p| p.set(p.get() - 1));
        }
    }
    PRINTING.with(|p| p.set(p.get() + 1));
    let _leave = Leave;
    let r = Closure::cast_ref(f).apply3(ctx.clone().into_obj(), x, Obj::boxed(0));
    decode_est_out(r).map_err(IoError::from_obj)
}
fn err_text(e: IoError) -> Format {
    Format::text(slean_init::system::init::system::io_error::to_string(e))
}
/// The fallback for a failed printer: the raw form after the error under `pp.rawOnError`.
fn fallback(ctx: &PPContext, what: &str, ex: IoError, raw: impl FnOnce() -> Format) -> Format {
    if crate::data::data::options::get_bool(opts_of(ctx), &opt("pp.rawOnError"), false) {
        let f = app(
            text(&format!("[Error pretty printing {what}: ")),
            err_text(ex),
        );
        let f = app(f, text(". Falling back to raw printer.]"));
        app(app(f, Format::line()), raw())
    } else {
        // `ppTerm` says "syntax" above but "term" here.
        let what = if what == "syntax" { "term" } else { what };
        text(&format!(
            "failed to pretty print {what} (use 'set_option pp.rawOnError true' for raw representation)"
        ))
    }
}
/// `ppExprWithInfos ctx e`.
pub fn pp_expr_with_infos(ctx: PPContext, e: Expr) -> FormatWithInfos {
    let ctx = pp_context_unrestricted(ctx);
    if crate::data::data::options::get_bool(opts_of(&ctx), &opt("pp.raw"), false) {
        let r = crate::data::vocab::metavar_context::instantiate::instantiate_mvars_core(
            ctx.mctx().clone(),
            e,
        );
        return with_infos(expr_text(r.fst()));
    }
    let fns = pp_fns(&ctx);
    match run(fns.pp_expr_with_infos(), &ctx, e.clone().into_obj()) {
        Ok(f) => FormatWithInfos::from_obj(f),
        Err(ex) => with_infos(fallback(&ctx, "expression", ex, || expr_text(&e))),
    }
}
/// `ppConstNameWithInfos ctx n`.
pub fn pp_const_name_with_infos(ctx: PPContext, n: Name) -> FormatWithInfos {
    let ctx = pp_context_unrestricted(ctx);
    let fns = pp_fns(&ctx);
    match run(fns.pp_const_name_with_infos(), &ctx, n.clone().into_obj()) {
        Ok(f) => FormatWithInfos::from_obj(f),
        Err(ex) => with_infos(fallback(&ctx, "constant", ex, || {
            Format::text(
                slean_init::core_data::init::data::to_string::name::name_to_string(n, true),
            )
        })),
    }
}
/// `ppTerm ctx stx`.
pub fn pp_term(ctx: PPContext, stx: TSyntax) -> Format {
    let ctx = pp_context_unrestricted(ctx);
    if crate::data::data::options::get_bool(opts_of(&ctx), &opt("pp.raw"), false) {
        return format_raw_term(&ctx, stx);
    }
    let fns = pp_fns(&ctx);
    match run(fns.pp_term(), &ctx, stx.clone().into_obj()) {
        Ok(f) => Format::from_obj(f),
        Err(ex) => fallback(&ctx, "syntax", ex, || format_raw_term(&ctx, stx)),
    }
}
/// `ppLevel ctx l`.
pub fn pp_level(ctx: PPContext, l: Level) -> Format {
    let ctx = pp_context_unrestricted(ctx);
    let fns = pp_fns(&ctx);
    match run(fns.pp_level(), &ctx, l.clone().into_obj()) {
        Ok(f) => Format::from_obj(f),
        Err(ex) => fallback(&ctx, "level", ex, || {
            crate::data::vocab::level_pp::format_entries::level_format(l, true, {
                let mctx = ctx.mctx().clone().into_obj();
                Closure::from_fn_with(vec![mctx], 1, |c, mut args| {
                    let m = lean_types::lean::level::LevelMVarId::from_obj(
                        args.pop().expect("a level metavariable"),
                    );
                    let mctx = lean_types::lean::metavar_context::MetavarContext::cast_ref(&c[0]);
                    crate::data::vocab::metavar_context::find_level_index_q(mctx, &m).into_obj()
                })
                .into_obj()
            })
        }),
    }
}
/// `ppGoal ctx mvarId`.
pub fn pp_goal(ctx: PPContext, mvar_id: MVarId) -> Format {
    let ctx = pp_context_unrestricted(ctx);
    let fns = pp_fns(&ctx);
    match run(fns.pp_goal(), &ctx, mvar_id.clone().into_obj()) {
        Ok(f) => Format::from_obj(f),
        Err(ex) => fallback(&ctx, "goal", ex, || format_raw_goal(mvar_id)),
    }
}

lean_obj::import! {
    pap fn coe_format_with_infos_lam_0_pap() -> Closure = "l_Lean_instCoeFormatFormatWithInfos___lam__0" / 1;
}

/// `instance : Coe Format FormatWithInfos where coe fmt := { fmt, infos := ∅ }`'s function
/// (`_lam_0`, src/Lean/Util/PPExt.lean): the empty `InfoPerPos` is the tree map's `.leaf`.
#[lean_obj::lean_export("Lean.instCoeFormatFormatWithInfos._lam_0")]
pub fn coe_format_with_infos_lam_0(fmt: Obj) -> Obj {
    Obj::new_ctor(0, [fmt, Obj::boxed(1)], 0).finish()
}

/// `instance : Coe Format FormatWithInfos`: its function's closure.
#[lean_obj::lean_export("Lean.instCoeFormatFormatWithInfos", module = "Lean.Util.PPExt")]
pub fn inst_coe_format_with_infos() -> Obj {
    coe_format_with_infos_lam_0_pap().into_obj()
}
