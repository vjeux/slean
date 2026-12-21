//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinTerm.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the builtin term elaborators for sorts, holes, literals, `by`, and the
//! `ensure_type_of%`/`ensure_expected_type%`/`no_implicit_lambda%`/`wait_for_expected_type%`
//! helpers. `elabSyntheticHole`, `elabLetMVar`, the completion and `valueOf`/`declName`/`open`/
//! `set_option` elaborators stay compiled for now.

use crate::elab::options::name_of;
use crate::elab::term::term_elab_m as tem;
use lean_obj::{LString, LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi};

type Result<T> = core::result::Result<T, Exception>;

fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn throw_error<T>(m: &mut TermM<'_>, msg: MessageData) -> Result<T> {
    crate::elab::term::term_elab_m::throw_error_spec(m, msg)
        .map(|_| unreachable!("throwError returns no value"))
}

/// `throwIllFormedSyntax`.
fn throw_ill_formed<T>(m: &mut TermM<'_>) -> Result<T> {
    throw_error(m, text("ill-formed syntax"))
}

fn arg(stx: &Syntax, i: u64) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i))
}

// ---------------------------------------------------------------------------------------------
// The monad operations these elaborators run at `TermElabM`, in Rust (no compiled
// specializations of them).

/// `Lean.Elab.SetOption`'s operations at `TermElabM` (`getRef`, `getOptions` as `CoreM` checks
/// it, `throwError`, `logWarning`).
impl crate::elab::set_option::SetOptionM for TermM<'_> {
    fn get_ref(&mut self) -> Syntax {
        use lean_types::lean::core_m::ContextApi as _;
        self.inner().inner().ctx().r#ref().clone()
    }
    fn get_options(&mut self) -> lean_types::lean::data::options::Options {
        crate::env::core_m_ops::checked_options(self.inner().inner().ctx())
    }
    fn throw_error<T>(&mut self, msg: MessageData) -> Result<T> {
        throw_error(self, msg)
    }
    fn log_warning(&mut self, msg: MessageData) -> Result<()> {
        crate::core::rt::log::log_warning(self, msg)
    }
    fn get_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        crate::core::rt::core_m::CoreOps::env(self.inner().inner())
    }
}

/// `withLCtx lctx localInsts x` at `TermElabM` (`mapMetaM` over `withLocalContextImp`).
fn term_with_lctx<T>(
    m: &mut TermM<'_>,
    lctx: lean_types::lean::local_context::LocalContext,
    local_insts: lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    x: impl FnOnce(&mut TermM<'_>) -> Result<T>,
) -> Result<T> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let ctx = m
        .inner()
        .ctx()
        .clone()
        .with_lctx(lctx)
        .with_local_instances(local_insts);
    m.with_inner(|meta| meta.rebind(&ctx), |m| x(m))
}

/// `withErasedFVars fvarIds k` at `TermElabM`: `k` in the local context with the variables
/// erased and without the local instances on them.
fn term_with_erased_fvars<T>(
    m: &mut TermM<'_>,
    fvar_ids: &[lean_types::lean::expr::FVarId],
    k: impl FnOnce(&mut TermM<'_>) -> Result<T>,
) -> Result<T> {
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    let same = |a: &lean_types::lean::expr::FVarId, b: &lean_types::lean::expr::FVarId| {
        lean_types::externs::init::prelude::name_beq(
            Name::cast_ref(a.as_obj()),
            Name::cast_ref(b.as_obj()),
        )
    };
    let meta_ctx = m.inner().ctx().clone();
    let mut lctx = meta_ctx.lctx().clone();
    for f in fvar_ids {
        lctx = crate::data::vocab::local_context::erase(lctx, f);
    }
    let insts: Vec<_> = meta_ctx
        .local_instances()
        .iter()
        .filter(|li| match li.fvar().view() {
            ExprView::Fvar { fvar_id } => !fvar_ids.iter().any(|f| same(f, fvar_id)),
            // `fvarId!` of a non-variable (never a local instance) is the default id.
            _ => true,
        })
        .cloned()
        .collect();
    term_with_lctx(m, lctx, lean_obj::LArray::from_vec(insts), k)
}

/// `pushScope` (or `popScope`) at `TermElabM`: each registered scoped extension's scope pushed
/// (or popped), through `MetaM`'s `modifyEnv`.
fn term_push_pop_scope(m: &mut TermM<'_>, push: bool) {
    let exts = lean_obj::monad::LeanRef::<lean_obj::LArray<lean_obj::Obj>>::new(
        crate::lean_globals::lean::scoped_env_extension::SCOPED_ENV_EXTENSIONS_REF
            .get()
            .clone(),
    )
    .expect("scopedEnvExtensionsRef: an IO.Ref")
    .get();
    for ext in exts.iter() {
        let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
            lean_obj::Obj,
            lean_obj::Obj,
            lean_obj::Obj,
        >::from_obj(ext.clone());
        crate::elab::port_util::meta_modify_env(m.inner_mut(), |env| {
            if push {
                crate::env::scoped_env_extension::push_scope(ext, env)
            } else {
                crate::env::scoped_env_extension::pop_scope(ext, env)
            }
        });
    }
}

/// `withExporting x` at `MetaM`: `x` with the environment's exporting flag on (module files
/// only; `modifyEnv` resets the caches, so it is skipped when the flag does not change), the flag
/// restored afterwards, also when `x` throws.
fn meta_with_exporting<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    x: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> Result<T>,
) -> Result<T> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let env = m.inner().env().clone();
    let old = env.is_exporting();
    if !crate::env::environment::header(&env).is_module() || old {
        return x(m);
    }
    crate::elab::port_util::meta_modify_env(m, |e| crate::env::environment::set_exporting(e, true));
    let r = x(m);
    crate::elab::port_util::meta_modify_env(m, |e| crate::env::environment::set_exporting(e, old));
    r
}

static WAIT_FOR_EXPECTED_TYPE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "waitForExpectedType"]));
static TACTIC_SEQ1_INDENTED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Tactic", "tacticSeq1Indented"]));
static OF_NAT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["OfNat"]));
static OF_NAT_OF_NAT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["OfNat", "ofNat"]));
static OF_SCIENTIFIC: LeanLazy<Name> = LeanLazy::new(|| name_of(&["OfScientific"]));
static OF_SCIENTIFIC_OF_SCIENTIFIC: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["OfScientific", "ofScientific"]));
static CHAR_OF_NAT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Char", "ofNat"]));
static BOOL_TRUE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Bool", "true"]));
static BOOL_FALSE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Bool", "false"]));
static SILENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["_silent"]));

/// `elabProp`: `Prop`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.prop",
    decl = "Lean.Elab.Term.elabProp",
    lean_src = "Lean/Elab/BuiltinTerm.lean:15",
    range = "15:28-16:25",
    selection = "15:32-15:40"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabProp", boxed, red_arg(void), red_arg_boxed)]
pub fn elab_prop(
    _m: &mut TermM<'_>,
    _stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    Ok(Expr::sort(Level::zero()))
}

/// `elabOptLevel stx`: the level, or `0` when absent.
#[lean_obj::lean_export("_private.Lean.Elab.BuiltinTerm.0.Lean.Elab.Term.elabOptLevel", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn elab_opt_level(m: &mut TermM<'_>, stx: &Syntax) -> Result<Level> {
    if slean_init::core_data::init::meta::defs::syntax_is_none(stx) {
        Ok(Level::zero())
    } else {
        tem::elab_level(m, arg(stx, 0))
    }
}

/// `elabSort`: `Sort u`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.sort",
    decl = "Lean.Elab.Term.elabSort",
    lean_src = "Lean/Elab/BuiltinTerm.lean:24",
    range = "24:28-25:39",
    selection = "24:32-24:40"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabSort", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_sort(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    Ok(Expr::sort(elab_opt_level(m, &arg(stx, 1))?))
}

/// `elabTypeStx`: `Type u`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.type",
    decl = "Lean.Elab.Term.elabTypeStx",
    lean_src = "Lean/Elab/BuiltinTerm.lean:27",
    range = "27:28-28:53",
    selection = "27:32-27:43"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabTypeStx", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_type_stx(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    let u = elab_opt_level(m, &arg(stx, 1))?;
    Ok(Expr::sort(crate::data::vocab::level::mk_level_succ(u)))
}

/// `elabHole`: a fresh metavariable (synthetic opaque when holes must not be assigned by
/// unification).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.hole",
    decl = "Lean.Elab.Term.elabHole",
    lean_src = "Lean/Elab/BuiltinTerm.lean:59",
    range = "59:28-63:11",
    selection = "59:32-59:40"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabHole", boxed)]
pub fn elab_hole(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    use lean_types::lean::metavar_context::MetavarKind;
    let kind = if m.ctx().in_pattern() || !m.ctx().holes_as_synthetic_opaque() {
        MetavarKind::Natural
    } else {
        MetavarKind::SyntheticOpaque
    };
    let mvar = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m.inner_mut(),
        expected_type_q,
        lean_types::lean::metavar_context::MetavarKind::from_repr(kind as u8),
        Name::anonymous(),
    )?;
    tem::register_mvar_error_hole_info(m, mvar_id_of(&mvar), stx)?;
    Ok(mvar)
}

fn mvar_id_of(e: &Expr) -> lean_types::lean::expr::MVarId {
    match e.view() {
        lean_types::lean::expr::ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => panic!("mvarId!: not a metavariable"),
    }
}

/// `elabWaitForExpectedType`: `wait_for_expected_type% e` postpones until the expected type is
/// known.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.waitForExpectedType",
    decl = "Lean.Elab.Term.elabWaitForExpectedType",
    lean_src = "Lean/Elab/BuiltinTerm.lean:160"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabWaitForExpectedType", boxed)]
pub fn elab_wait_for_expected_type(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        WAIT_FOR_EXPECTED_TYPE.get(),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let e = arg(&stx, 1);
    tem::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    tem::elab_term(m, e, expected_type_q, true, true)
}

/// `isEmptyByBlock stx`: a `by` block whose tactic sequence is empty (not missing).
#[lean_obj::lean_export("Lean.Elab.Term.isEmptyByBlock", boxed)]
pub fn is_empty_by_block(stx: &Syntax) -> bool {
    let n = |s: &Syntax| slean_init::core_data::init::prelude::syntax_get_num_args(s);
    let s1 = arg(stx, 1);
    let s10 = arg(&s1, 0);
    let s100 = arg(&s10, 0);
    n(stx) == Nat::from_u64(2)
        && n(&s1) >= Nat::from_u64(1)
        && slean_init::core_data::init::prelude::syntax_is_of_kind(
            s10.clone(),
            TACTIC_SEQ1_INDENTED.get(),
        )
        && n(&s10) >= Nat::from_u64(1)
        && n(&s100) == Nat::from_u64(0)
        && !slean_init::core_data::init::prelude::syntax_is_missing(&s100)
}

/// `elabByTactic`: a tactic block, run later as a synthetic metavariable.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.byTactic",
    decl = "Lean.Elab.Term.elabByTactic",
    lean_src = "Lean/Elab/BuiltinTerm.lean:166",
    range = "166:30-175:75",
    selection = "166:34-166:46"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabByTactic", boxed)]
pub fn elab_by_tactic(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_types::lean::elab::term::term_elab_m::{TacticMVarKind, TacticMVarKindApi};
    match expected_type_q.get() {
        Some(expected_type) => {
            let delay = by_tactic_delay(m);
            tem::mk_tactic_mvar(m, expected_type.clone(), stx, TacticMVarKind::term(), delay)
        }
        None => {
            tem::try_postpone(m)?;
            throw_error(
                m,
                text("invalid 'by' tactic, expected type has not been provided"),
            )
        }
    }
}

/// `elabByTactic`'s `delayOnMVars`: `(← getEnv).isExporting && !proofs_in_public`.
fn by_tactic_delay(m: &TermM<'_>) -> bool {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::data::options::OptionApi as _;
    let core = m.inner().inner();
    let env = core.with_state(|s| s.env().clone());
    env.is_exporting() && {
        let opts = crate::env::core_m_ops::checked_options(core.ctx());
        let decl = crate::lean_globals::lean::elab::synthetic_m_vars::PROOFS_IN_PUBLIC.get();
        !crate::elab::options::get_bool_option(&opts, decl.name(), decl.def_value().get())
    }
}

/// `mkTacticMVar`'s registration of the block `stx` (`.tactic stx (← saveContext) .term delay`),
/// for the native elaborator's tactic blocks (spec 027 FR28).
pub(crate) fn by_tactic_kind(
    m: &mut TermM<'_>,
    stx: Syntax,
) -> Result<lean_types::lean::elab::term::term_elab_m::SyntheticMVarKind> {
    use lean_types::lean::elab::term::term_elab_m::{
        SyntheticMVarKind, SyntheticMVarKindApi as _, TacticMVarKind, TacticMVarKindApi as _,
    };
    let delay = by_tactic_delay(m);
    let saved = tem::save_context(m)?;
    Ok(SyntheticMVarKind::tactic(
        stx,
        saved,
        TacticMVarKind::term(),
        delay,
    ))
}

/// Whether `debug.byAsSorry` is set (`mkTacticMVar` makes a proposition's block a `sorry`).
pub(crate) fn by_as_sorry(m: &TermM<'_>) -> bool {
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    crate::elab::options::get_bool_option(&opts, tem::DEBUG_BY_AS_SORRY.get(), false)
}

/// `elabNoImplicitLambda`: the term elaborated with implicit lambdas off for its expected type.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.noImplicitLambda",
    decl = "Lean.Elab.Term.elabNoImplicitLambda",
    lean_src = "Lean/Elab/BuiltinTerm.lean:177",
    range = "177:38-178:66",
    selection = "177:42-177:62"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabNoImplicitLambda", boxed)]
pub fn elab_no_implicit_lambda(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let ty = match expected_type_q.get() {
        Some(t) => LOption::some(tem::mk_no_implicit_lambda_annotation(t.clone())),
        None => LOption::none(),
    };
    tem::elab_term(m, arg(stx, 1), ty, true, true)
}

/// `elabStrLit`: a string literal.
#[lean_obj::builtin_term_elab(
    "str",
    decl = "Lean.Elab.Term.elabStrLit",
    lean_src = "Lean/Elab/BuiltinTerm.lean:186",
    range = "186:25-189:36",
    selection = "186:29-186:39"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabStrLit", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_str_lit(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    match slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(stx).get() {
        Some(val) => Ok(crate::data::vocab::expr::mk_str_lit(val.clone())),
        None => throw_ill_formed(m),
    }
}

/// `mkFreshTypeMVarFor expectedType?`: a fresh synthetic type metavariable, unified with the
/// expected type when there is one.
#[lean_obj::lean_export("_private.Lean.Elab.BuiltinTerm.0.Lean.Elab.Term.mkFreshTypeMVarFor", boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn mk_fresh_type_mvar_for(m: &mut TermM<'_>, expected_type_q: LOption<Expr>) -> Result<Expr> {
    use lean_types::lean::metavar_context::MetavarKind;
    let type_mvar = crate::meta::meta_basic::exports::mk_fresh_type_mvar(
        m.inner_mut(),
        MetavarKind::Synthetic,
        Name::anonymous(),
    )?;
    if let Some(expected_type) = expected_type_q.get() {
        crate::meta::meta_basic::exports::is_expr_def_eq(
            m.inner_mut(),
            expected_type.clone(),
            type_mvar.clone(),
        )?;
    }
    Ok(type_mvar)
}

fn nat_msg(n: &Nat) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(LString::new(&n.to_string())))
}

/// `elabNumLit`: `OfNat.ofNat (α := ?α) n ?inst`, with `?α` a fresh type metavariable.
#[lean_obj::builtin_term_elab(
    "num",
    decl = "Lean.Elab.Term.elabNumLit",
    lean_src = "Lean/Elab/BuiltinTerm.lean:198",
    range = "198:25-217:10",
    selection = "198:29-198:39"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabNumLit", boxed)]
pub fn elab_num_lit(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let Some(val) = slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&stx)
        .get()
        .cloned()
    else {
        return throw_ill_formed(m);
    };
    let type_mvar = mk_fresh_type_mvar_for(m, expected_type_q.clone())?;
    let u = match crate::meta::dec_level::exports::get_dec_level(m.inner_mut(), type_mvar.clone()) {
        Ok(u) => u,
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                return Err(ex);
            }
            let Some(expected_type) = expected_type_q.get().cloned() else {
                return Err(ex);
            };
            if crate::meta::infer_type::exports::is_prop(m.inner_mut(), expected_type.clone())? {
                let msg = MessageData::compose(
                    MessageData::compose(
                        text("numerals are data in Lean, but the expected type is a proposition"),
                        crate::data::vocab::message_format::indent_expr_port(expected_type),
                    ),
                    text(" : Prop"),
                );
                return throw_error(m, msg);
            }
            let ty = crate::meta::infer_type::exports::infer_type_imp(
                m.inner_mut(),
                expected_type.clone(),
            )?;
            let msg = MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        text(
                            "numerals are data in Lean, but the expected type is universe polymorphic and may be a proposition",
                        ),
                        crate::data::vocab::message_format::indent_expr_port(expected_type),
                    ),
                    text(" : "),
                ),
                crate::data::vocab::message_format::of_expr_port(ty),
            );
            return throw_error(m, msg);
        }
    };
    let extra_msg = MessageData::compose(
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    text("numerals are polymorphic in Lean, but the numeral `"),
                    nat_msg(&val),
                ),
                text("` cannot be used in a context where the expected type is"),
            ),
            crate::data::vocab::message_format::indent_expr_port(type_mvar.clone()),
        ),
        text("\ndue to the absence of the instance above"),
    );
    let us = lean_types::List::from_vec(vec![u]);
    let lit = crate::data::vocab::expr::mk_raw_nat_lit(val);
    let inst_type = Expr::app(
        Expr::app(
            Expr::r#const(OF_NAT.get().clone(), us.clone()),
            type_mvar.clone(),
        ),
        lit.clone(),
    );
    let mvar = tem::mk_inst_mvar(m, inst_type, LOption::some(extra_msg))?;
    let r = Expr::app(
        Expr::app(
            Expr::app(Expr::r#const(OF_NAT_OF_NAT.get().clone(), us), type_mvar),
            lit,
        ),
        mvar.clone(),
    );
    crate::elab::term::term_elab_m::register_mvar_error_implicit_arg_info(
        m,
        mvar_id_of(&mvar),
        stx,
        r.clone(),
    )?;
    Ok(r)
}

/// `elabRawNatLit`: `nat_lit n`.
#[lean_obj::builtin_term_elab(
    "rawNatLit",
    decl = "Lean.Elab.Term.elabRawNatLit",
    lean_src = "Lean/Elab/BuiltinTerm.lean:219",
    range = "219:31-222:36",
    selection = "219:35-219:48"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabRawNatLit", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_raw_nat_lit(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    match slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&arg(stx, 1)).get() {
        Some(val) => Ok(crate::data::vocab::expr::mk_raw_nat_lit(val.clone())),
        None => throw_ill_formed(m),
    }
}

/// `elabScientificLit`: `OfScientific.ofScientific (α := ?α) ?inst m sign e`.
#[lean_obj::builtin_term_elab(
    "scientific",
    decl = "Lean.Elab.Term.elabScientificLit",
    lean_src = "Lean/Elab/BuiltinTerm.lean:225",
    range = "225:0-234:12",
    selection = "225:4-225:21"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabScientificLit", boxed)]
pub fn elab_scientific_lit(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_types::ProdApi;
    let Some(p) = slean_init::core_data::init::meta::defs::syntax_is_scientific_lit_q(&stx)
        .get()
        .cloned()
    else {
        return throw_ill_formed(m);
    };
    let mantissa = p.fst().clone();
    let (sign, exponent) = (p.snd().fst().get(), p.snd().snd().clone());
    let type_mvar = mk_fresh_type_mvar_for(m, expected_type_q)?;
    let u = crate::meta::dec_level::exports::get_dec_level(m.inner_mut(), type_mvar.clone())?;
    let us = lean_types::List::from_vec(vec![u]);
    let mvar = tem::mk_inst_mvar(
        m,
        Expr::app(
            Expr::r#const(OF_SCIENTIFIC.get().clone(), us.clone()),
            type_mvar.clone(),
        ),
        LOption::none(),
    )?;
    let sign_e = Expr::r#const(
        if sign {
            BOOL_TRUE.get().clone()
        } else {
            BOOL_FALSE.get().clone()
        },
        lean_types::List::from_vec(vec![]),
    );
    let r = crate::data::vocab::expr::mk_app5(
        Expr::r#const(OF_SCIENTIFIC_OF_SCIENTIFIC.get().clone(), us),
        type_mvar,
        mvar.clone(),
        crate::data::vocab::expr::mk_raw_nat_lit(mantissa),
        sign_e,
        crate::data::vocab::expr::mk_raw_nat_lit(exponent),
    );
    crate::elab::term::term_elab_m::register_mvar_error_implicit_arg_info(
        m,
        mvar_id_of(&mvar),
        stx,
        r.clone(),
    )?;
    Ok(r)
}

/// `elabCharLit`: `Char.ofNat n`.
#[lean_obj::builtin_term_elab(
    "char",
    decl = "Lean.Elab.Term.elabCharLit",
    lean_src = "Lean/Elab/BuiltinTerm.lean:236",
    range = "236:26-239:36",
    selection = "236:30-236:41"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabCharLit", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_char_lit(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    match slean_init::core_data::init::meta::defs::syntax_is_char_lit_q(stx).get() {
        Some(c) => Ok(Expr::app(
            Expr::r#const(
                CHAR_OF_NAT.get().clone(),
                lean_types::List::from_vec(vec![]),
            ),
            crate::data::vocab::expr::mk_raw_nat_lit(Nat::from_u64(c.get() as u64)),
        )),
        None => throw_ill_formed(m),
    }
}

/// `elabQuotedName`: `` `n `` as a `Name` expression.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.quotedName",
    decl = "Lean.Elab.Term.elabQuotedName",
    lean_src = "Lean/Elab/BuiltinTerm.lean:241",
    range = "241:32-244:36",
    selection = "241:36-241:50"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabQuotedName", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_quoted_name(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    match slean_init::core_data::init::meta::defs::syntax_is_name_lit_q(&arg(stx, 0)).get() {
        Some(val) => Ok(crate::data::vocab::to_expr::name_to_expr_aux(val.clone())),
        None => throw_ill_formed(m),
    }
}

/// `elabTypeOf`: `type_of% e`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.typeOf",
    decl = "Lean.Elab.Term.elabTypeOf",
    lean_src = "Lean/Elab/BuiltinTerm.lean:260",
    range = "260:28-261:36",
    selection = "260:32-260:42"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabTypeOf", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_type_of(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    let e = tem::elab_term(m, arg(stx, 1), LOption::none(), true, true)?;
    crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e)
}

/// `mkSilentAnnotationIfHole e`: `e` under a `_silent` annotation when it is a tactic block or
/// postponed hole (so its term info is still recorded).
#[lean_obj::lean_export("_private.Lean.Elab.BuiltinTerm.0.Lean.Elab.Term.mkSilentAnnotationIfHole", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn mk_silent_annotation_if_hole(m: &mut TermM<'_>, e: Expr) -> Result<Expr> {
    if tem::is_tactic_or_postponed_hole_q(m, &e)?.get().is_some() {
        Ok(crate::data::vocab::expr3::mk_annotation(
            SILENT.get().clone(),
            e,
        ))
    } else {
        Ok(e)
    }
}

/// `elabEnsureTypeOf`: `ensure_type_of% s msg e`: `e` elaborated with `s`'s type.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.ensureTypeOf",
    decl = "Lean.Elab.Term.elabEnsureTypeOf",
    lean_src = "Lean/Elab/BuiltinTerm.lean:291",
    range = "291:34-298:97",
    selection = "291:38-291:54"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabEnsureTypeOf", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_ensure_type_of(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    let Some(msg) = slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(&arg(stx, 2))
        .get()
        .cloned()
    else {
        return throw_ill_formed(m);
    };
    let ref_term = tem::elab_term(m, arg(stx, 1), LOption::none(), true, true)?;
    let ref_term_type = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), ref_term)?;
    let e = tem::elab_term_ensuring_type(
        m,
        arg(stx, 3),
        LOption::some(ref_term_type),
        true,
        true,
        LOption::some(msg),
    )?;
    mk_silent_annotation_if_hole(m, e)
}

/// `elabEnsureExpectedType`: `ensure_expected_type% msg e`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.ensureExpectedType",
    decl = "Lean.Elab.Term.elabEnsureExpectedType",
    lean_src = "Lean/Elab/BuiltinTerm.lean:300",
    range = "300:40-303:82",
    selection = "300:44-300:66"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabEnsureExpectedType", boxed)]
pub fn elab_ensure_expected_type(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let Some(msg) = slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(&arg(stx, 1))
        .get()
        .cloned()
    else {
        return throw_ill_formed(m);
    };
    tem::elab_term_ensuring_type(
        m,
        arg(stx, 2),
        expected_type_q,
        true,
        true,
        LOption::some(msg),
    )
}

// ---------------------------------------------------------------------------------------------
// Synthetic holes and the metavariable-waiting notations.

static WAIT_IF_TYPE_MVAR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "waitIfTypeMVar"]));
static WAIT_IF_TYPE_CONTAINS_MVAR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "waitIfTypeContainsMVar"]));
static WAIT_IF_CONTAINS_MVAR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "waitIfContainsMVar"]));
static LET_MVAR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letMVar"]));

fn unsupported<T>() -> Result<T> {
    Err(crate::elab::exception::unsupported_syntax_exception())
}

fn quoted_mvar_msg(prefix: &str, n: Name, suffix: &str) -> MessageData {
    MessageData::compose(
        MessageData::compose(
            text(prefix),
            crate::data::vocab::message::message_of_name(n),
        ),
        text(suffix),
    )
}

/// `elabSyntheticHole`: `?x` (the metavariable named `x`, reused when its context allows) and
/// `?_`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.syntheticHole",
    decl = "Lean.Elab.Term.elabSyntheticHole",
    lean_src = "Lean/Elab/BuiltinTerm.lean:65",
    range = "65:37-101:97",
    selection = "65:41-65:58"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabSyntheticHole", boxed)]
pub fn elab_synthetic_hole(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_types::lean::meta::basic::{ContextApi as _, StateApi as _};
    use lean_types::lean::metavar_context::{MetavarDeclApi as _, MetavarKind};
    let a = arg(&stx, 1);
    let user_name = if slean_init::core_data::init::prelude::syntax_is_ident(&a) {
        slean_init::core_data::init::prelude::syntax_get_id(&a)
    } else {
        Name::anonymous()
    };
    let mk_new_hole = |m: &mut TermM<'_>| -> Result<Expr> {
        let kind = if m.ctx().in_pattern() {
            MetavarKind::Natural
        } else {
            MetavarKind::SyntheticOpaque
        };
        let mvar = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
            m.inner_mut(),
            expected_type_q.clone(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(kind as u8),
            user_name.clone(),
        )?;
        tem::register_mvar_error_hole_info(m, mvar_id_of(&mvar), stx.clone())?;
        Ok(mvar)
    };
    if crate::data::data::name::is_anonymous(&user_name) || m.ctx().in_pattern() {
        return mk_new_hole(m);
    }
    let mctx = m.inner().with_state(|s| s.mctx().clone());
    let Some(mvar_id) = crate::data::vocab::metavar_context::find_user_name_q(&mctx, &user_name)
        .get()
        .cloned()
    else {
        return mk_new_hole(m);
    };
    let mvar = Expr::mvar(mvar_id.clone());
    let decl = crate::elab::term::term_elab_m::get_mvar_decl(m, mvar_id.clone())?;
    let lctx = m.inner().ctx().lctx().clone();
    if crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
        decl.lctx(),
        &lctx,
        &lean_obj::LArray::new(),
    ) {
        return Ok(mvar);
    }
    match crate::elab::builtin_term::get_expr_mvar_assignment_typed(m, &mvar_id)?
        .get()
        .cloned()
    {
        Some(val) => {
            let val = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
                m, val,
            )?);
            let mctx = {
                use lean_types::lean::meta::basic::StateApi as _;
                m.inner().with_state(|s| s.mctx().clone())
            };
            if crate::data::vocab::metavar_context::is_well_formed::is_well_formed_in(
                &mctx, &lctx, &val,
            ) {
                return Ok(val);
            }
            let msg = MessageData::compose(
                text(
                    "synthetic hole has already been defined and assigned to value incompatible with the current context",
                ),
                crate::data::vocab::message_format::indent_expr_port(val),
            );
            term_with_lctx(
                m,
                decl.lctx().clone(),
                decl.local_instances().clone(),
                |m| throw_error(m, msg),
            )
        }
        None => {
            if crate::elab::builtin_term::is_delayed_assigned_typed(m, &mvar_id)? {
                return throw_error(
                    m,
                    text(
                        "synthetic hole has already been defined and delayed-assigned with an incompatible local context",
                    ),
                );
            }
            if crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
                &lctx,
                decl.lctx(),
                &lean_obj::LArray::new(),
            ) {
                let mvar_new = mk_new_hole(m)?;
                crate::elab::builtin_term::mvar_id_assign_spec(m, mvar_id, mvar_new.clone())?;
                return Ok(mvar_new);
            }
            throw_error(
                m,
                text("synthetic hole has already been defined with an incompatible local context"),
            )
        }
    }
}

/// `elabOmission`: `⋯`, elaborated like `_` after a warning.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.omission",
    decl = "Lean.Elab.Term.elabOmission",
    lean_src = "Lean/Elab/BuiltinTerm.lean:103",
    range = "103:47-109:28",
    selection = "103:51-103:63"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabOmission", boxed)]
pub fn elab_omission(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let msg = text(
        "The '⋯' token is used by the pretty printer to indicate omitted terms, and it should not be used directly. \
         It logs this warning and then elaborates like '_'.\n\n\
         The presence of '⋯' in pretty printing output is controlled by the 'pp.maxSteps', 'pp.deepTerms' and 'pp.proofs' options. \
         These options can be further adjusted using 'pp.deepTerms.threshold' and 'pp.proofs.threshold'. \
         If this '⋯' was copied from the Infoview, the hover there for the original '⋯' explains which of these options led to the omission.",
    );
    crate::elab::log_at::log_warning(m, msg)?;
    elab_hole(m, stx, expected_type_q)
}

/// `getMVarFromUserName ident`: the instantiated metavariable named `ident`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinTerm.0.Lean.Elab.Term.getMVarFromUserName",
    boxed
)]
pub fn get_mvar_from_user_name(
    m: &mut lean_types::monad::MetaM<'_>,
    ident: &Syntax,
) -> Result<Expr> {
    use lean_types::lean::meta::basic::StateApi as _;
    let id = slean_init::core_data::init::prelude::syntax_get_id(ident);
    let mctx = m.with_state(|s| s.mctx().clone());
    match crate::data::vocab::metavar_context::find_user_name_q(&mctx, &id)
        .get()
        .cloned()
    {
        None => {
            let msg = quoted_mvar_msg("unknown metavariable `?", id, "`");
            ::lean_obj::retype_result(crate::elab::app::throw_error_meta_spec(
                m,
                ::lean_obj::retype(msg),
            ))
        }
        Some(mvar_id) => ::lean_obj::retype_result(crate::elab::app::instantiate_mvars_meta_spec(
            m,
            Expr::mvar(mvar_id),
        )),
    }
}

/// `elabWaitIfTypeMVar`: `wait_if_type_mvar% ?n; b`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.waitIfTypeMVar",
    decl = "Lean.Elab.Term.elabWaitIfTypeMVar",
    lean_src = "Lean/Elab/BuiltinTerm.lean:130",
    range = "130:38-135:31",
    selection = "130:42-130:60"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabWaitIfTypeMVar", boxed)]
pub fn elab_wait_if_type_mvar(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        WAIT_IF_TYPE_MVAR.get(),
    ) {
        return unsupported();
    }
    let (n, b) = (arg(&stx, 2), arg(&stx, 4));
    let mv = get_mvar_from_user_name(m.inner_mut(), &n)?;
    let t = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), mv)?;
    tem::try_postpone_if_mvar(m, t)?;
    tem::elab_term(m, b, expected_type_q, true, true)
}

/// `elabWaitIfTypeContainsMVar`: `wait_if_type_contains_mvar% ?n; b`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.waitIfTypeContainsMVar",
    decl = "Lean.Elab.Term.elabWaitIfTypeContainsMVar",
    lean_src = "Lean/Elab/BuiltinTerm.lean:137",
    range = "137:46-143:31",
    selection = "137:50-137:76"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabWaitIfTypeContainsMVar", boxed)]
pub fn elab_wait_if_type_contains_mvar(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        WAIT_IF_TYPE_CONTAINS_MVAR.get(),
    ) {
        return unsupported();
    }
    let (n, b) = (arg(&stx, 2), arg(&stx, 4));
    let mv = get_mvar_from_user_name(m.inner_mut(), &n)?;
    let t = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), mv)?;
    let t = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, t)?;
    if t.has_expr_mvar() {
        tem::try_postpone(m)?;
    }
    tem::elab_term(m, b, expected_type_q, true, true)
}

/// `elabWaitIfContainsMVar`: `wait_if_contains_mvar% ?n; b`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.waitIfContainsMVar",
    decl = "Lean.Elab.Term.elabWaitIfContainsMVar",
    lean_src = "Lean/Elab/BuiltinTerm.lean:145",
    range = "145:42-151:31",
    selection = "145:46-145:68"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabWaitIfContainsMVar", boxed)]
pub fn elab_wait_if_contains_mvar(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        WAIT_IF_CONTAINS_MVAR.get(),
    ) {
        return unsupported();
    }
    let (n, b) = (arg(&stx, 2), arg(&stx, 4));
    if get_mvar_from_user_name(m.inner_mut(), &n)?.has_expr_mvar() {
        tem::try_postpone(m)?;
    }
    tem::elab_term(m, b, expected_type_q, true, true)
}

/// `elabLetMVar`: `let_mvar% ?n := e; b`: a synthetic opaque metavariable named `n`, assigned
/// `e`, then `b`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.letMVar",
    decl = "Lean.Elab.Term.elabLetMVar",
    lean_src = "Lean/Elab/BuiltinTerm.lean:111",
    range = "111:31-122:31",
    selection = "111:35-111:46"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabLetMVar", boxed)]
pub fn elab_let_mvar(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::metavar_context::MetavarKind;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), LET_MVAR.get()) {
        return unsupported();
    }
    let (n, e, b) = (arg(&stx, 2), arg(&stx, 4), arg(&stx, 6));
    let id = slean_init::core_data::init::prelude::syntax_get_id(&n);
    let mctx = m.inner().with_state(|s| s.mctx().clone());
    if crate::data::vocab::metavar_context::find_user_name_q(&mctx, &id)
        .get()
        .is_some()
    {
        let msg = quoted_mvar_msg(
            "invalid `let_mvar%`, metavariable `?",
            id,
            "` has already been used",
        );
        return throw_error(m, msg);
    }
    let e = tem::elab_term(m, e, LOption::none(), true, true)?;
    let t = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
    let mvar = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m.inner_mut(),
        LOption::some(t),
        MetavarKind::SyntheticOpaque,
        id,
    )?;
    crate::elab::builtin_term::mvar_id_assign_spec(m, mvar_id_of(&mvar), e)?;
    let body = tem::elab_term(m, b, expected_type_q, true, true)?;
    Ok(crate::elab::term::term_elab_m::mk_save_info_annotation(
        body,
    ))
}

// ---------------------------------------------------------------------------------------------
// `with_annotate_term`, `with_decl_name%`, named-pattern and cdot errors.

static WITH_ANNOTATE_TERM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "withAnnotateTerm"]));

/// `elabWithAnnotateTerm`: `with_annotate_term stx e`: `e` with term info on `stx`.
#[lean_obj::builtin_term_elab(
    "Lean.withAnnotateTerm",
    decl = "Lean.Elab.Term.elabWithAnnotateTerm",
    lean_src = "Lean/Elab/BuiltinTerm.lean:344",
    range = "344:38-348:31",
    selection = "344:42-344:62"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabWithAnnotateTerm", boxed)]
pub fn elab_with_annotate_term(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        WITH_ANNOTATE_TERM.get(),
    ) {
        return unsupported();
    }
    let (s, e) = (arg(&stx, 1), arg(&stx, 2));
    let et = expected_type_q.clone();
    let x = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![e.clone().into_obj(), et.clone().into_obj()],
        0,
        move |m, caps, _| {
            tem::elab_term(
                m,
                Syntax::from_obj(caps[0].clone()),
                LOption::<Expr>::from_obj(caps[1].clone()),
                true,
                true,
            )
            .map(lean_obj::Value::into_obj)
            .map_err(|e| e.into_obj())
        },
    );
    tem::with_term_info_context_prime(
        m,
        Name::anonymous(),
        s,
        lean_obj::Value::into_obj(x),
        expected_type_q,
        LOption::none(),
        false,
        false,
    )
}

/// `elabNamedPatternErr`: `x@e` outside a pattern.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.namedPattern",
    decl = "Lean.Elab.Term.elabNamedPatternErr",
    lean_src = "Lean/Elab/BuiltinTerm.lean:448"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabNamedPatternErr", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_named_pattern_err(
    m: &mut TermM<'_>,
    stx: Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    let msg = MessageData::compose(
        text(
            "`<identifier>@<term>` is a named pattern and can only be used in pattern matching contexts",
        ),
        crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(stx)),
    );
    throw_error(m, msg)
}

/// `elabWithDeclName`: `with_decl_name% [?]id e`: `e` elaborated as if in the declaration `id`
/// (prefixed by the current namespace with `?`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.withDeclName",
    decl = "Lean.Elab.Term.elabWithDeclName",
    lean_src = "Lean/Elab/BuiltinTerm.lean:254",
    range = "254:46-258:73",
    selection = "254:50-254:66"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabWithDeclName", boxed)]
pub fn elab_with_decl_name(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_types::lean::core_m::ContextApi as _;
    let id = slean_init::core_data::init::prelude::syntax_get_id(&arg(&stx, 2));
    let id = if slean_init::core_data::init::meta::defs::syntax_is_none(&arg(&stx, 1)) {
        id
    } else {
        let ns = m.inner().inner().ctx().to_cold().curr_namespace().clone();
        slean_init::core_data::init::prelude::name_append(ns, id)
    };
    let e = arg(&stx, 3);
    // `withDeclName id <| elabTerm e expectedType?`: `withDeclName` also saves the parent
    // declaration's info context and sets the declaration used for auxiliary names.
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![
            e.clone().into_obj(),
            expected_type_q.into_obj(),
            id.clone().into_obj(),
        ],
        0,
        |m, caps, _| {
            let id = Name::from_obj(caps[2].clone());
            let x = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                vec![caps[0].clone(), caps[1].clone()],
                0,
                move |m, caps, _| {
                    tem::elab_term(
                        m,
                        Syntax::from_obj(caps[0].clone()),
                        LOption::<Expr>::from_obj(caps[1].clone()),
                        true,
                        true,
                    )
                    .map(lean_obj::Value::into_obj)
                    .map_err(|e| e.into_obj())
                },
            );
            crate::elab::term::term_elab_m::with_decl_name(
                m,
                id.clone(),
                lean_obj::Value::into_obj(x),
            )
            .map_err(|e| e.into_obj())
        },
    );
    let r = crate::elab::builtin_term::with_macro_expansion_spec(
        m,
        ::lean_obj::retype(stx),
        ::lean_obj::retype(e),
        lean_obj::Value::into_obj(k),
    )?;
    Ok(Expr::from_obj(r))
}

/// `elabBadCDot`: `·` outside parentheses (with dot completion info for `.`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.cdot",
    decl = "Lean.Elab.Term.elabBadCDot",
    lean_src = "Lean/Elab/BuiltinTerm.lean:180",
    range = "180:43-184:104",
    selection = "180:47-180:58"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabBadCDot", boxed)]
pub fn elab_bad_cdot(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi};
    use lean_types::lean::meta::basic::ContextApi as _;
    let atom = crate::data::vocab::syntax::get_atom_val(&arg(&stx, 0));
    if atom.as_str() == "." {
        let lctx = m.inner().ctx().lctx().clone();
        let info = CompletionInfo::dot_id(stx, Name::anonymous(), lctx, expected_type_q);
        crate::elab::app::add_completion_info_term_spec(
            m,
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(info)),
        )?;
    }
    throw_error(
        m,
        text(
            "invalid occurrence of `·` notation, it must be surrounded by parentheses (e.g. `(· + 1)`)",
        ),
    )
}

// ---------------------------------------------------------------------------------------------
// Completion, `value_of%` and instance-implicit resynthesis.

const FIELD_NOTATION_ERROR: &str = "Invalid field notation: Identifier or numeral expected";

/// `elabPipeCompletion`: `e |>.` with nothing after the dot: completion info, then an error.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.pipeCompletion",
    decl = "Lean.Elab.Term.elabPipeCompletion",
    lean_src = "Lean/Elab/BuiltinTerm.lean:36",
    range = "36:38-40:78",
    selection = "36:42-36:60"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabPipeCompletion", boxed)]
pub fn elab_pipe_completion(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let n = |i: u64| Nat::from_u64(i);
    let e = tem::elab_term(
        m,
        slean_init::core_data::init::prelude::syntax_get_arg(&stx, &n(0)),
        LOption::none(),
        true,
        true,
    )?;
    if !crate::data::util::sorry::is_sorry(&e) {
        tem::add_dot_completion_info(m, stx.clone(), e, expected_type_q)?;
    }
    crate::elab::log::term_throw_error_at::<lean_obj::Obj>(
        m,
        &slean_init::core_data::init::prelude::syntax_get_arg(&stx, &n(1)),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            FIELD_NOTATION_ERROR,
        )),
    )?;
    unreachable!("throwErrorAt returns no value")
}

/// `elabCompletion`: `x.` with nothing after the dot: both identifier and field completion info,
/// then an error.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.completion",
    decl = "Lean.Elab.Term.elabCompletion",
    lean_src = "Lean/Elab/BuiltinTerm.lean:42",
    range = "42:34-57:40",
    selection = "42:38-42:52"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabCompletion", boxed)]
pub fn elab_completion(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi};
    use lean_types::lean::meta::basic::ContextApi as _;
    let n = |i: u64| Nat::from_u64(i);
    let a0 = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &n(0));
    if !slean_init::core_data::init::prelude::syntax_is_ident(&a0) {
        return elab_pipe_completion(m, stx, expected_type_q);
    }
    let lctx = m.inner().ctx().lctx().clone();
    let info = CompletionInfo::id(
        stx.clone(),
        slean_init::core_data::init::prelude::syntax_get_id(&a0),
        true,
        lctx,
        expected_type_q.clone(),
    );
    crate::elab::info_tree::main::add_completion_info(m, info);
    let s = tem::save_state(m)?;
    let r = (|| -> Result<()> {
        let e = tem::elab_term(m, a0.clone(), LOption::none(), true, true)?;
        tem::add_dot_completion_info(m, stx.clone(), e, expected_type_q.clone())
    })();
    match r {
        Ok(()) => {}
        Err(ex)
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone()) =>
        {
            return Err(ex);
        }
        Err(_) => tem::saved_state_restore(m, s, false)?,
    }
    crate::elab::log::term_throw_error_at::<lean_obj::Obj>(
        m,
        &slean_init::core_data::init::prelude::syntax_get_arg(&stx, &n(1)),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            FIELD_NOTATION_ERROR,
        )),
    )?;
    unreachable!("throwErrorAt returns no value")
}

/// `resynthInstImplicitArgs type`: `type` with its head's instance-implicit arguments replaced
/// by fresh instance metavariables.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinTerm.0.Lean.Elab.Term.resynthInstImplicitArgs",
    boxed
)]
pub fn resynth_inst_implicit_args(m: &mut TermM<'_>, ty: Expr) -> Result<Expr> {
    use lean_types::ProdApi;
    use lean_types::lean::expr::BinderInfo;
    let f = crate::data::vocab::expr::get_app_fn(&ty);
    let args: Vec<Expr> = crate::data::vocab::expr::get_app_args(ty.clone())
        .iter()
        .cloned()
        .collect();
    let fty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), f.clone())?;
    let r = crate::meta::meta_telescope::exports::forall_meta_telescope(
        m.inner_mut(),
        fty,
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    let mvars = r.fst().clone();
    let bis = r.snd().fst().clone();
    for (i, mv) in mvars.iter().enumerate() {
        let id = crate::data::vocab::expr::mvar_id_bang(mv);
        if bis
            .get(i)
            .map(|b| lean_types::BoxedApi::get(b) == BinderInfo::InstImplicit)
            .unwrap_or(false)
        {
            let t = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), mv.clone())?;
            let inst = crate::elab::term::term_elab_m::mk_inst_mvar(m, t, LOption::none())?;
            crate::elab::builtin_term::mvar_id_assign_spec(m, id, inst)?;
        } else {
            let a = args.get(i).cloned().unwrap_or_else(|| {
                crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                    .get()
                    .default()
                    .clone()
            });
            crate::elab::builtin_term::mvar_id_assign_spec(m, id, a)?;
        }
    }
    let mut all: Vec<Expr> = mvars.iter().cloned().collect();
    all.extend(args.into_iter().skip(mvars.len()));
    let e = crate::data::vocab::expr::mk_app_n(f, &lean_obj::LArray::from_vec(all));
    ::lean_obj::retype_result(crate::elab::term::term_elab_m::instantiate_mvars_spec(m, e))
}

/// `elabValueOf`: `value_of% c`: the value of a definition or local `let`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.valueOf",
    decl = "Lean.Elab.Term.elabValueOf",
    lean_src = "Lean/Elab/BuiltinTerm.lean:321"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabValueOf", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_value_of(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    use lean_types::lean::expr::ExprView;
    let ident = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(1));
    let Some(e) = tem::resolve_id_q(m, ident.clone(), LString::new("term"), true)?
        .get()
        .cloned()
    else {
        let n = slean_init::core_data::init::prelude::syntax_get_id(&ident);
        return crate::elab::term_ops::throw_unknown_constant_at(m, ident.clone(), n);
    };
    match e.view() {
        ExprView::Const { decl_name, us } => {
            let cinfo = crate::elab::term_ops::get_const_info(m, decl_name.clone())?;
            if !crate::data::vocab::declaration::has_value(&cinfo, false) {
                crate::elab::log::term_throw_error_at::<lean_obj::Obj>(
                    m,
                    &ident,
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "Constant has no value.",
                    )),
                )?;
                unreachable!("throwErrorAt returns no value");
            }
            Ok(
                crate::env::environment::instantiate_value_level_params_bang(
                    &cinfo,
                    us.clone(),
                    false,
                ),
            )
        }
        ExprView::Fvar { fvar_id } => {
            match crate::meta::meta_basic::exports::fvar_id_get_value_q(
                m.inner_mut(),
                fvar_id.clone(),
                false,
            )?
            .get()
            .cloned()
            {
                Some(v) => Ok(v),
                None => {
                    crate::elab::log::term_throw_error_at::<lean_obj::Obj>(
                        m,
                        &ident,
                        crate::data::vocab::message_format::string_to_message_data_port(
                            LString::new("Local declaration has no value."),
                        ),
                    )?;
                    unreachable!("throwErrorAt returns no value")
                }
            }
        }
        _ => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Elab.BuiltinTerm"),
                &LString::new("Lean.Elab.Term.elabValueOf"),
                Nat::from_u64(333),
                Nat::from_u64(9),
                &LString::new("resolveId? returned an unexpected expression"),
            );
            let r = crate::elab::builtin_term::panic_spec(m, ::lean_obj::retype(msg))?;
            Ok(Expr::from_obj(r))
        }
    }
}

/// `elabClear`: `clear x; e`: `e` without the local `x` in scope, when nothing else depends on it.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.clear",
    decl = "Lean.Elab.Term.elabClear",
    lean_src = "Lean/Elab/BuiltinTerm.lean:305",
    range = "305:27-323:31",
    selection = "305:31-305:40"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabClear", boxed)]
pub fn elab_clear(m: &mut TermM<'_>, stx: &Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::meta::basic::ContextApi as _;
    let n = |i: u64| Nat::from_u64(i);
    let a1 = slean_init::core_data::init::prelude::syntax_get_arg(stx, &n(1));
    let fvar_id = match tem::is_local_ident_q(m, a1.clone())?
        .get()
        .map(|e| e.view())
    {
        Some(ExprView::Fvar { fvar_id }) => fvar_id.clone(),
        _ => {
            crate::elab::log::term_throw_error_at::<lean_obj::Obj>(
                m,
                &a1,
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "not in scope",
                )),
            )?;
            unreachable!("throwErrorAt returns no value");
        }
    };
    let body = slean_init::core_data::init::prelude::syntax_get_arg(stx, &n(3));
    let can_clear = (|| -> Result<bool> {
        if let Some(et) = expected_type_q.get().cloned() {
            if crate::meta::depends_on::expr_depends_on(m.inner_mut(), &et, &fvar_id)? {
                return Ok(false);
            }
        }
        let lctx = m.inner().ctx().lctx().clone();
        use lean_types::lean::local_context::LocalContextApi as _;
        let decls = crate::data::data::persistent_array::to_array(lctx.decls());
        for decl in decls.iter().filter_map(|d| d.get().cloned()) {
            if slean_rt::containers::name::quick_cmp(
                Name::cast_ref(crate::data::vocab::local_context::fvar_id(&decl).as_obj()),
                Name::cast_ref(fvar_id.as_obj()),
            ) != std::cmp::Ordering::Equal
                && crate::elab::term::term_elab_m::local_decl_depends_on(
                    m,
                    decl.clone(),
                    fvar_id.clone(),
                    true,
                )?
            {
                return Ok(false);
            }
        }
        Ok(true)
    })()?;
    if !can_clear {
        return tem::elab_term(m, body, expected_type_q, true, true);
    }
    term_with_erased_fvars(m, &[fvar_id], move |m| {
        tem::elab_term(m, body, expected_type_q, true, true)
    })
}

/// `elabDoubleQuotedName`: ``` ``c ```: the resolved constant name as an expression (private
/// names allowed).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.doubleQuotedName",
    decl = "Lean.Elab.Term.elabDoubleQuotedName",
    lean_src = "Lean/Elab/BuiltinTerm.lean:246",
    range = "246:38-247:63",
    selection = "246:42-246:62"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabDoubleQuotedName", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_double_quoted_name(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    let id = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(2));
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![id.into_obj()],
        0,
        |m, caps, _args| {
            let id = Syntax::from_obj(caps[0].clone());
            (|| -> Result<Expr> {
                let n = crate::elab::info_tree::main::realize_global_const_no_overload_with_info(
                    m.inner_mut().inner_mut(),
                    &id,
                    None,
                )?;
                crate::elab::term_ops::record_extra_mod_use_from_decl(m, n.clone(), false)?;
                Ok(crate::data::vocab::to_expr::name_to_expr_aux(n))
            })()
            .map(Value::into_obj)
            .map_err(|e| e.into_obj())
        },
    );
    let r = crate::elab::app::without_exporting_typed(m, k.into_obj(), true)?;
    Ok(Expr::from_obj(r))
}

static TERM_OPEN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "open"]));

/// `elabOpen`: `open decls in e`: `e` elaborated with the namespaces opened (in a new scope).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.open",
    decl = "Lean.Elab.Term.elabOpen",
    lean_src = "Lean/Elab/BuiltinTerm.lean:325",
    range = "325:28-333:12",
    selection = "325:32-325:40"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabOpen", boxed)]
pub fn elab_open(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), TERM_OPEN.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let decl = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(1));
    let e = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(3));
    let r = (|| -> Result<Expr> {
        term_push_pop_scope(m, true);
        let open_decls = crate::elab::open::elab_open_decl(m, &decl)?;
        let core_ctx = m.inner().inner().ctx().clone();
        let cold = core_ctx.to_cold().clone().with_open_decls(open_decls);
        let core_ctx = core_ctx.with_to_cold(cold);
        let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
            vec![e.clone().into_obj(), expected_type_q.clone().into_obj()],
            0,
            move |m, caps, _args| {
                tem::elab_term(
                    m,
                    Syntax::from_obj(caps[0].clone()),
                    LOption::<Expr>::from_obj(caps[1].clone()),
                    true,
                    true,
                )
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
            },
        );
        let r = m.with_inner(
            |meta| meta.map_inner(|core| core.rebind(&core_ctx)),
            |m| crate::elab::builtin_term::with_save_info_context_spec(m, k.into_obj()),
        )?;
        Ok(Expr::from_obj(r))
    })();
    term_push_pop_scope(m, false);
    r
}

/// `elabDeclName`: `decl_name%`: the current declaration's name as a quoted name term.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.declName",
    decl = "Lean.Elab.Term.elabDeclName",
    lean_src = "Lean/Elab/BuiltinTerm.lean:249",
    range = "249:30-252:32",
    selection = "249:34-249:46"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabDeclName", boxed)]
pub fn elab_decl_name(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: lean_types::Option<Expr>,
) -> core::result::Result<Expr, Exception> {
    let exp = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        |m, _args| {
            (|| -> core::result::Result<lean_obj::Obj, Exception> {
                let Some(n) = tem::get_decl_name_q(m)?.get().cloned() else {
                    let msg = crate::data::vocab::message_format::string_to_message_data_port(
                        LString::new(
                            "invalid `decl_name%` macro, the declaration name is not available",
                        ),
                    );
                    crate::elab::term::term_elab_m::throw_error_spec(m, msg)?;
                    unreachable!("throwError returns no value")
                };
                use lean_types::init::meta::defs::QuoteApi as _;
                let quote = slean_init::lean_globals::init::meta::defs::INST_QUOTE_NAME_MK_STR1
                    .get()
                    .quote()
                    .clone();
                Ok(lean_obj::closure::Closure::cast_ref(&quote).apply1(n.into_obj()))
            })()
            .map_err(|e| e.into_obj())
        },
    );
    tem::adapt_expander(m, exp.into_obj(), stx, expected_type_q)
}

/// `Lean.isNoncomputable env declName` at its default `asyncMode`
/// (`noncomputableExt.toEnvExtension.asyncMode`).
pub fn is_noncomputable_decl(
    env: lean_types::lean::environment::LeanEnvironment,
    decl_name: Name,
) -> bool {
    let ext = crate::lean_globals::lean::compiler::noncomputable_attr::NONCOMPUTABLE_EXT.get();
    let env_ext = ext
        .ctor()
        .expect("noncomputableExt is a structure")
        .field(0)
        .clone();
    let mode = env_ext
        .ctor()
        .expect("EnvExtension is a structure")
        .field(2)
        .clone();
    let mode = lean_types::lean::environment::AsyncMode::from_obj(mode);
    crate::compiler_ir::compiler::noncomputable_attr::is_noncomputable(env, decl_name, &mode)
}

/// `elabPrivateDecl`: `private_decl% e`: while exporting, `e` elaborated into a private auxiliary
/// definition (inlined, compiled) and referenced; otherwise `e` itself.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.privateDecl",
    decl = "Lean.Elab.Term.elabPrivateDecl",
    lean_src = "Lean/Elab/BuiltinTerm.lean:451"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabPrivateDecl", boxed)]
pub fn elab_private_decl(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> core::result::Result<Expr, Exception> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &name_of(&["Lean", "Parser", "Term", "privateDecl"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let e = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(1));
    let env = m.inner().inner().with_state(|s| s.env().clone());
    if !env.is_exporting() {
        return tem::elab_term(m, e, expected_type_q, true, true);
    }
    let name = crate::elab::binders::term_mk_aux_decl_name(m, name_of(&["_private"]));
    let caps = vec![
        e.clone().into_obj(),
        expected_type_q.clone().into_obj(),
        name.clone().into_obj(),
    ];
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        caps,
        0,
        |m, caps, _args| {
            let e = Syntax::from_obj(caps[0].clone());
            let expected_type_q = LOption::<Expr>::from_obj(caps[1].clone());
            let name = Name::from_obj(caps[2].clone());
            (|| -> core::result::Result<Expr, Exception> {
                let v = crate::elab::synthetic_m_vars::elab_term_and_synthesize(
                    m,
                    e.clone(),
                    expected_type_q.clone(),
                )?;
                let v = crate::meta::closure::exports::mk_aux_definition_for(
                    m.inner_mut(),
                    name.clone(),
                    v,
                    false,
                    false,
                    true,
                )?;
                // `InlineAttributeKind.inline` = 0.
                crate::meta::basic_misc::exports::set_inline_attribute(
                    m.inner_mut(),
                    name.clone(),
                    lean_types::lean::compiler::inline_attrs::InlineAttributeKind::from_repr(0),
                )?;
                let decl_name_q = m.ctx().decl_name_q().clone();
                let env = m.inner().inner().with_state(|s| s.env().clone());
                if decl_name_q.get().is_some_and(|d| {
                    crate::compiler_ir::compiler::meta_attr::is_marked_meta(env.clone(), d.clone())
                }) {
                    let n = name.clone();
                    crate::elab::port_util::meta_modify_env(m.inner_mut(), |env| {
                        crate::compiler_ir::compiler::meta_attr::mark_meta(env, n)
                    });
                }
                let env = m.inner().inner().with_state(|s| s.env().clone());
                let log = !m.ctx().is_noncomputable_section()
                    && !decl_name_q
                        .get()
                        .is_some_and(|d| is_noncomputable_decl(env.clone(), d.clone()));
                crate::env::core_m_ops::compile_decls(
                    m.inner_mut().inner_mut(),
                    lean_obj::LArray::from_vec(vec![name.clone()]),
                    log,
                )?;
                Ok(v)
            })()
            .map(Value::into_obj)
            .map_err(|e| e.into_obj())
        },
    );
    let r = crate::elab::app::without_exporting_typed(m, k.into_obj(), true)?;
    Ok(Expr::from_obj(r))
}

/// `elabInferInstanceAs`: `inferInstanceAs T`: the instance of `T` synthesized and (with
/// `backward.inferInstanceAs.wrap`, the default) wrapped so its type is the expected type exactly.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.inferInstanceAs",
    decl = "Lean.Elab.Term.elabInferInstanceAs",
    lean_src = "Lean/Elab/BuiltinTerm.lean:352"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabInferInstanceAs", boxed)]
pub fn elab_infer_instance_as(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> core::result::Result<Expr, Exception> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::init::prelude::{Preresolved, PreresolvedApi, SyntaxApi};
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    use lean_types::lean::elab::synthetic_m_vars::PostponeBehavior;
    let n = slean_init::core_data::init::prelude::syntax_get_num_args(stx);
    let last = n.to_u64().unwrap_or(0).saturating_sub(1);
    let type_stx = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(last));
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let wrap = crate::core::rt::options::get_bool(
        &opts,
        &name_of(&["backward", "inferInstanceAs", "wrap"]),
        true,
    );
    if !wrap {
        // `(_root_.inferInstanceAs $typeStx)`
        let r#ref = m.inner().inner().ctx().r#ref().clone();
        let info = slean_init::core_data::init::prelude::source_info_from_ref(&r#ref, false);
        let cold = m.inner().inner().ctx().to_cold().clone();
        let val = slean_init::core_data::init::prelude::add_macro_scope(
            cold.quot_context().clone(),
            name_of(&["_root_", "inferInstanceAs"]),
            cold.curr_macro_scope().clone(),
        );
        let pre = lean_types::List::from_vec(vec![Preresolved::decl(
            name_of(&["inferInstanceAs"]),
            lean_types::List::from_vec(vec![]),
        )]);
        let raw = slean_init::core_data::init::prelude::string_to_raw_substring_prime(
            LString::new("_root_.inferInstanceAs"),
        );
        let ident = Syntax::ident(info.clone(), raw, val, pre);
        let args = slean_init::core_data::init::prelude::syntax_node1(
            info.clone(),
            name_of(&["null"]),
            type_stx,
        );
        let app = slean_init::core_data::init::prelude::syntax_node2(
            info,
            name_of(&["Lean", "Parser", "Term", "app"]),
            ident,
            args,
        );
        return tem::elab_term(m, app, expected_type_q, true, true);
    }
    let Some(expected_type) = tem::try_postpone_if_has_mvars_q(m, expected_type_q.clone())?
        .get()
        .cloned()
    else {
        let shown = match expected_type_q.get() {
            Some(e) => crate::data::vocab::message_format::of_expr_port(e.clone()),
            None => {
                crate::data::vocab::message::message_of_format(Format::text(LString::new("none")))
            }
        };
        let note = crate::data::vocab::message::message_note(
            crate::data::vocab::message::message_of_format(Format::text(LString::new(
                "`inferInstanceAs` requires full knowledge of the expected (\"target\") type to do its instance translation. If you do not intend to transport instances between two types, consider using `inferInstance` or `(inferInstance : expectedType)` instead.",
            ))),
        );
        let msg = MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "`inferInstanceAs` failed, expected type contains metavariables",
                )),
                crate::data::vocab::message::indent_d(shown),
            ),
            note,
        );
        crate::elab::term::term_elab_m::throw_error_spec(m, msg)?;
        unreachable!("throwError returns no value")
    };
    let k1 = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![
            type_stx.clone().into_obj(),
            expected_type.clone().into_obj(),
        ],
        0,
        |m, caps, _args| {
            (|| -> core::result::Result<Expr, Exception> {
                let ty = tem::elab_type(m, Syntax::from_obj(caps[0].clone()))?;
                crate::meta::meta_basic::exports::is_expr_def_eq(
                    m.inner_mut(),
                    ty.clone(),
                    Expr::from_obj(caps[1].clone()),
                )?;
                Ok(ty)
            })()
            .map(Value::into_obj)
            .map_err(|e| e.into_obj())
        },
    );
    let ty = Expr::from_obj(crate::elab::synthetic_m_vars::with_synthesize_imp(
        m,
        k1.into_obj(),
        PostponeBehavior::No,
    )?);
    let k2 = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![ty.into_obj()],
        0,
        |m, caps, _args| {
            resynth_inst_implicit_args(m, Expr::from_obj(caps[0].clone()))
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
        },
    );
    let ty = Expr::from_obj(crate::elab::synthetic_m_vars::with_synthesize_imp(
        m,
        k2.into_obj(),
        PostponeBehavior::No,
    )?);
    let ty = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, ty)?;
    let inst = crate::meta::synth_instance::exports::synth_instance(
        m.inner_mut(),
        ty.clone(),
        LOption::none(),
    )?;
    let decl_name_q = m.ctx().decl_name_q().clone();
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let log = !m.ctx().is_noncomputable_section()
        && !decl_name_q
            .get()
            .is_some_and(|d| is_noncomputable_decl(env.clone(), d.clone()));
    let is_meta = decl_name_q.get().is_some_and(|d| {
        crate::compiler_ir::compiler::meta_attr::is_marked_meta(env.clone(), d.clone())
    });
    // `withExporting <| isDefEqGuarded type expectedType`.
    // version-diff 4.33..4.34 (V4_34): v4.33 has no `exposeAux` and makes no such check.
    let et = expected_type.clone();
    let exposed = meta_with_exporting(m.inner_mut(), move |mm| {
        crate::meta::basic_misc::exports::is_def_eq_guarded(mm, ty, et)
    })?;
    let inst = crate::meta::wrap_instance::exports::wrap_instance(
        m.inner_mut(),
        inst,
        expected_type,
        true,
        log,
        is_meta,
        exposed,
    )?;
    crate::elab::term::term_elab_m::ensure_has_type(
        m,
        expected_type_q,
        inst,
        LOption::none(),
        LOption::none(),
    )
}

/// `elabSetOption` (term `set_option o v in e`): `e` elaborated (with its info context saved)
/// under the updated options, the deprecation of `o` checked first; the diagnostics report runs
/// afterwards when `o` is `diagnostics`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.set_option",
    decl = "Lean.Elab.Term.elabSetOption",
    lean_src = "Lean/Elab/BuiltinTerm.lean:335",
    range = "335:34-342:18",
    selection = "335:38-335:51"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabSetOption", boxed)]
pub fn elab_set_option(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_obj::closure::Closure;
    let (id, val) = (
        crate::elab::quot::arg(stx, 1),
        crate::elab::quot::arg(stx, 3),
    );
    let (options, decl) = crate::elab::set_option::elab_set_option(m, &id, &val)?;
    let name = slean_init::core_data::init::prelude::syntax_get_id(&id);
    let erased = slean_init::core_data::init::prelude::name_erase_macro_scopes(&name);
    tem::with_ref(m, &id, |m| {
        crate::elab::set_option::check_deprecated_option(m, &erased, &decl)
    })?;
    let is_diag = slean_rt::containers::name::quick_cmp(&name, &name_of(&["diagnostics"]))
        == std::cmp::Ordering::Equal;
    let body = crate::elab::quot::arg(stx, 5);
    crate::elab::port_util::with_options_t(
        m,
        move |_| options,
        move |m| {
            let x = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                vec![body.clone().into_obj(), expected_type_q.clone().into_obj()],
                0,
                |m, caps, _| {
                    tem::elab_term(
                        m,
                        Syntax::from_obj(caps[0].clone()),
                        LOption::<Expr>::from_obj(caps[1].clone()),
                        true,
                        true,
                    )
                    .map(Value::into_obj)
                    .map_err(|e| e.into_obj())
                },
            );
            let r = crate::elab::builtin_term::with_save_info_context_spec(m, x.into_obj());
            // `finally`: the diagnostics report, whose error wins.
            if is_diag {
                crate::meta::diagnostics::exports::report_diag(m.inner_mut())?;
            }
            Ok(Expr::from_obj(r?))
        },
    )
}

static INCLUDE_STR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "includeStr"]));
static FILE_PATH: LeanLazy<Name> = LeanLazy::new(|| name_of(&["System", "FilePath"]));

/// `evalFilePathUnsafe stx` (private in Lean): the `System.FilePath` value of the term `stx`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinTerm.0.Lean.Elab.Term.evalFilePathUnsafe",
    boxed
)]
pub fn eval_file_path_unsafe(
    m: &mut TermM<'_>,
    stx: Syntax,
) -> Result<lean_types::init::system::file_path::FilePath> {
    let ty = crate::data::vocab::expr::mk_const(FILE_PATH.get().clone(), lean_types::List::nil());
    // `DefinitionSafety.safe`.
    ::lean_obj::retype_result(crate::elab::eval::entry_eval_term(
        m,
        ty,
        stx,
        lean_types::lean::declaration::DefinitionSafety::from_repr(1),
    ))
}

/// `elabIncludeStr` without its unused expected type: the contents of the file at the path
/// (relative to the current file's directory) as a string literal.
#[lean_obj::lean_export(
    "Lean.Elab.Term.elabIncludeStr._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn elab_include_str_red_arg(m: &mut TermM<'_>, stx: lean_obj::Obj) -> Result<Expr> {
    elab_include_str_core(m, Syntax::from_obj(stx))
}

fn elab_include_str_core(m: &mut TermM<'_>, stx: Syntax) -> Result<Expr> {
    use lean_types::init::data::format::basic::FormatApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), INCLUDE_STR.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let path = eval_file_path_unsafe(m, arg(&stx, 1))?;
    let core_ctx = m.inner().inner().ctx().clone();
    let file_name = core_ctx.to_cold().file_name().clone();
    let src_path: lean_types::init::system::file_path::FilePath =
        Value::from_obj(file_name.clone().into_obj());
    let Some(src_dir) = slean_init::system::init::system::file_path::parent(src_path)
        .get()
        .cloned()
    else {
        let fmt = lean_types::init::data::format::basic::Format::text(file_name);
        let msg = MessageData::compose(
            MessageData::compose(
                text("cannot compute parent directory of `"),
                crate::data::vocab::message::message_of_format(fmt),
            ),
            text("`"),
        );
        return throw_error(m, msg);
    };
    let full = slean_init::system::init::system::file_path::join(src_dir, path);
    match slean_init::system::init::system::io::read_file(&full) {
        Ok(s) => Ok(crate::data::vocab::expr::mk_str_lit(s)),
        Err(e) => {
            let fmt = lean_types::init::data::format::basic::Format::text(
                slean_init::system::init::system::io_error::to_string(e),
            );
            Err(Exception::error(
                core_ctx.r#ref().clone(),
                crate::data::vocab::message::message_of_format(fmt),
            ))
        }
    }
}

/// `elabIncludeStr : TermElab` (`include_str path`).
#[lean_obj::builtin_term_elab(
    "Lean.includeStr",
    decl = "Lean.Elab.Term.elabIncludeStr",
    lean_src = "Lean/Elab/BuiltinTerm.lean:356",
    range = "356:32-365:34",
    selection = "356:36-356:50"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabIncludeStr", boxed)]
pub fn elab_include_str(
    m: &mut TermM<'_>,
    stx: Syntax,
    _expected_type_q: &LOption<Expr>,
) -> Result<Expr> {
    elab_include_str_core(m, stx)
}

/// `withMacroExpansion before after k` specialized in `elabWithDeclName` (`TermElabM`).
#[lean_obj::lean_export(
    "Lean.Elab.Term.withMacroExpansion._at_.Lean.Elab.Term.elabWithDeclName.spec_0._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn with_macro_expansion_spec(
    m: &mut lean_types::monad::TermM<'_>,
    before: lean_obj::Obj,
    after: lean_obj::Obj,
    k: lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    crate::elab::term::term_elab_m::with_macro_expansion(
        m,
        Syntax::from_obj(before),
        Syntax::from_obj(after),
        k,
    )
}

/// `withSaveInfoContext x` specialized in `elabOpen` (`TermElabM`).
#[lean_obj::lean_export(
    "Lean.Elab.withSaveInfoContext._at_.Lean.Elab.Term.elabOpen.spec_3._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn with_save_info_context_spec(
    m: &mut lean_types::monad::TermM<'_>,
    x: lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    crate::elab::info_tree::main::with_save_info_context_meta(
        m,
        |t| t.inner_mut(),
        |m| crate::elab::term::term_elab_m::run_action(m, &x),
    )
}

/// [`is_delayed_assigned_spec`] with typed views (spec 016: Rust callers call it directly).
pub fn is_delayed_assigned_typed(
    m: &mut lean_types::monad::TermM<'_>,
    mvar_id: &lean_types::lean::expr::MVarId,
) -> core::result::Result<bool, lean_types::lean::exception::Exception> {
    Ok(is_delayed_assigned_spec(m, lean_obj::Value::as_obj(mvar_id))?.unbox() == Some(1))
}

/// [`get_expr_mvar_assignment_spec`] with typed views (spec 016).
pub fn get_expr_mvar_assignment_typed(
    m: &mut lean_types::monad::TermM<'_>,
    mvar_id: &lean_types::lean::expr::MVarId,
) -> core::result::Result<
    lean_types::Option<lean_types::lean::expr::Expr>,
    lean_types::lean::exception::Exception,
> {
    get_expr_mvar_assignment_spec(m, lean_obj::Value::as_obj(mvar_id))
        .map(lean_obj::Value::from_obj)
}

/// `mvarId.isDelayedAssigned` specialized in `elabSyntheticHole` (`TermElabM`): whether the metavariable context has a delayed assignment for it.
#[lean_obj::lean_export(
    "Lean.MVarId.isDelayedAssigned._at_.Lean.Elab.Term.elabSyntheticHole.spec_1",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn is_delayed_assigned_spec(
    m: &mut lean_types::monad::TermM<'_>,
    mvar_id: &lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let mvar_id = lean_types::lean::expr::MVarId::cast_ref(mvar_id);
    let r = m
        .inner()
        .with_state(|s| s.mctx().d_assignment().contains(mvar_id));
    Ok(lean_obj::Obj::boxed(r as usize))
}

/// `getExprMVarAssignment? mvarId` specialized in `elabSyntheticHole` (`TermElabM`).
#[lean_obj::lean_export(
    "Lean.getExprMVarAssignment?._at_.Lean.Elab.Term.elabSyntheticHole.spec_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn get_expr_mvar_assignment_spec(
    m: &mut lean_types::monad::TermM<'_>,
    mvar_id: &lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use crate::meta::basic::MetaOps as _;
    let r = m
        .inner()
        .get_expr_mvar_assignment(lean_types::lean::expr::MVarId::cast_ref(mvar_id));
    Ok(match r {
        Some(e) => lean_types::Option::some(e),
        None => lean_types::Option::none(),
    }
    .into_obj())
}

/// `mvarId.assign val` specialized in `elabSyntheticHole` (`TermElabM`):
/// the assignment inserted into the metavariable context.
#[lean_obj::lean_export(
    "Lean.MVarId.assign._at_.Lean.Elab.Term.elabSyntheticHole.spec_2",
    via = "Lean.Elab.Term.TermElabM",
    boxed,
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn mvar_id_assign_spec<I: lean_obj::Value, V: lean_obj::Value>(
    m: &mut lean_types::monad::TermM<'_>,
    mvar_id: I,
    val: V,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    // Over any views of its arguments (spec 016): callers hold an `MVarId` and an `Expr`, the
    // glue `Obj`s; the same objects.
    let (mvar_id, val) = (mvar_id.into_obj(), val.into_obj());
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let (mvar_id, val) = (
        lean_types::lean::expr::MVarId::from_obj(mvar_id),
        lean_types::lean::expr::Expr::from_obj(val),
    );
    m.inner_mut()
        .modify_mctx(|mctx| mctx.update_e_assignment(|a| a.insert(mvar_id, val)));
    Ok(lean_obj::Obj::boxed(0))
}

/// `panic msg` specialized in `elabValueOf` (`TermElabM`).
#[lean_obj::lean_export(
    "panic._at_.Lean.Elab.Term.elabValueOf.spec_1",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn panic_spec(
    _m: &mut lean_types::monad::TermM<'_>,
    msg: lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    crate::elab::term::term_elab_m::term_panic(lean_obj::LString::from_obj(msg))
}
