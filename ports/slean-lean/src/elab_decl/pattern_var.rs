//! Port of Lean v4.36.0's `src/Lean/Elab/PatternVar.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): collecting the pattern variables of `match` alternatives, and their errors (the
//! constructor suggestions of `throwCtorExpected`, the parameter-name hints of
//! `throwInvalidNamedArgs`). All of it is ported.

use crate::elab_decl::util::*;
use lean_obj::monad::MonadHandle;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax, TSyntaxApi};
use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi};
use lean_types::lean::elab::arg::{Arg, ArgView, NamedArg, NamedArgApi};
use lean_types::lean::elab::info_tree::types::Info;
use lean_types::lean::elab::match_alt_view::{MatchAltView, MatchAltViewApi};
use lean_types::lean::elab::pattern_var::{Context, ContextApi, State, StateApi};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::local_context::LocalDecl;
use lean_types::monad::{CollectPatternVarsM, TermM};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, List, Option as LOption, Prod, ProdApi};

static_names! {
    ELAB_MATCH = "Elab.match";
}

type M<'a> = CollectPatternVarsM<'a>;

/// `{} : State` (`CollectPatternVars.State`'s defaults).
fn empty_state() -> State {
    use slean_rt::containers::tree_set::TreeSetExt;

    State::mk(
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        LArray::new(),
        LArray::new(),
    )
}

/// `isDone ctx`: every parameter was processed.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.isDone",
    boxed
)]
pub fn is_done(ctx: &Context) -> bool {
    ctx.param_decl_idx()
        .ge(&Nat::from_u64(ctx.param_decls().len() as u64))
}

/// `getNextParam ctx`: the next parameter, and the context past it.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.getNextParam"
)]
pub fn get_next_param(ctx: Context) -> Prod<Prod<Name, Boxed<BinderInfo>>, Context> {
    let i = nat_usize(ctx.param_decl_idx());
    let d = get_bang(ctx.param_decls(), i, || {
        Prod::new(Name::anonymous(), Boxed::new(BinderInfo::Default))
    });
    let next = ctx.param_decl_idx().add(&Nat::from_u64(1));
    Prod::new(d, ctx.with_param_decl_idx(next))
}

/// `throwWrongArgCount ctx tooMany`: Lean's "too many"/"not enough" arguments error (after the
/// named-argument check when arguments are missing).
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.throwWrongArgCount", erased = [0], monad = CollectPatternVarsM, boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn throw_wrong_arg_count(m: &mut M<'_>, ctx: Context, too_many: bool) -> R<lean_obj::Obj> {
    let num_expected_args = if ctx.explicit() {
        ctx.param_decls().len()
    } else {
        ctx.param_decls()
            .iter()
            .filter(|d| d.snd().get() == BinderInfo::Default)
            .count()
    };
    if !too_many && !ctx.named_args().is_empty() {
        check_named_args(m, ctx.clone())?;
    }
    let arg_kind = if ctx.explicit() { "" } else { "explicit " };
    let arg_word = if num_expected_args == 1 {
        "argument"
    } else {
        "arguments"
    };
    let discrepancy_kind = if too_many { "Too many" } else { "Not enough" };
    let mut msg = crate::m!(
        "Invalid pattern: ",
        text(discrepancy_kind),
        " arguments to `",
        crate::data::vocab::message_format::of_syntax(ctx.fun_id().raw().clone()),
        "`; expected ",
        num_expected_args,
        " ",
        text(arg_kind),
        text(arg_word)
    );
    if !too_many {
        msg = cat(
            msg,
            crate::data::vocab::message::message_hint_prime(text(
                "To ignore all remaining arguments, use the ellipsis notation `..`",
            )),
        );
    }
    throw_error(m, msg)
}

/// `throwWrongArgCount.checkNamedArgs`: the named arguments that match none of the remaining
/// parameters are reported (`throwInvalidNamedArgs`).
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.throwWrongArgCount.checkNamedArgs", monad = CollectPatternVarsM, boxed, types(ret = "()"))]
pub fn check_named_args(m: &mut M<'_>, ctx: Context) -> R<lean_obj::Obj> {
    use slean_rt::containers::hash_set::HashSetExt;
    let mut ctx = ctx;
    while !is_done(&ctx) {
        let p = get_next_param(ctx.clone());
        let (name, ctx2) = (p.fst().fst().clone(), p.snd().clone());
        ctx = ctx2.clone();
        let idx = ctx2
            .named_args()
            .iter()
            .position(|na| name_eq(na.name(), &name));
        if let Some(idx) = idx {
            let named_args = erase_idx(ctx.named_args().clone(), idx);
            let used_names = ctx.used_names().clone().insert(name.clone());
            ctx = ctx.with_named_args(named_args).with_used_names(used_names);
        }
    }
    if !ctx.named_args().is_empty() {
        return throw_invalid_named_args_t(m.inner_mut().inner_mut(), ctx);
    }
    Ok(unit())
}

/// `a.eraseIdx i`: the array without element `i`.
fn erase_idx<T: Value + Clone>(a: LArray<T>, i: usize) -> LArray<T> {
    let v: Vec<T> = a
        .iter()
        .enumerate()
        .filter(|(j, _)| *j != i)
        .map(|(_, x)| x.clone())
        .collect();
    LArray::from_vec(v)
}

/// `isNextArgAccessible ctx`: constructor fields, and the explicit parameters of
/// `[match_pattern]` functions, are accessible.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.isNextArgAccessible",
    boxed
)]
pub fn is_next_arg_accessible(ctx: &Context) -> bool {
    let i = nat_usize(ctx.param_decl_idx());
    match ctx.ctor_val_q().get() {
        Some(ctor_val) => i >= nat_usize(ctor_val.num_params()),
        None => match ctx.param_decls().get(i) {
            Some(d) => d.snd().get() == BinderInfo::Default,
            None => false,
        },
    }
}

/// `processVar idStx`: records a new pattern variable (atomic, not seen before).
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.processVar", monad = CollectPatternVarsM, boxed)]
pub fn process_var(m: &mut M<'_>, id_stx: Syntax) -> R<Syntax> {
    use slean_rt::containers::tree_set::TreeSetExt;
    if !is_ident(&id_stx) {
        let msg = cat(
            text("Invalid pattern variable: Identifier expected, but found"),
            crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
                id_stx.clone(),
            )),
        );
        return throw_error_at(m, &id_stx, msg);
    }
    let id = get_id(&id_stx);
    if !crate::data::data::name::is_atomic(
        &slean_init::core_data::init::prelude::name_erase_macro_scopes(&id),
    ) {
        let msg = crate::m!(
            "Invalid pattern variable: Variable name must be atomic, but `",
            id,
            "` has multiple components"
        );
        return throw_error(m, msg);
    }
    let qc = slean_rt::containers::name::quick_cmp;
    if m.with_state(|s| s.found().contains(qc, &id)) {
        let msg = crate::m!(
            "Invalid pattern variable: Variable name `",
            id,
            "` was already used"
        );
        return throw_error(m, msg);
    }
    m.state().update(|s| {
        let vars = s.vars().clone().push(id_stx.clone());
        let found = s.found().clone().insert(qc, id.clone());
        s.with_vars(vars).with_found(found)
    });
    Ok(id_stx)
}

/// `samePatternsVariables startingAt s₁ s₂`: the two states found the same variables past
/// `startingAt` (`Syntax` equality is `structEq`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.samePatternsVariables",
    boxed
)]
pub fn same_patterns_variables(starting_at: Nat, s1: &State, s2: &State) -> bool {
    let (v1, v2) = (s1.vars(), s2.vars());
    if v1.len() != v2.len() {
        return false;
    }
    let start = nat_usize(&starting_at);
    (start..v1.len()).all(|i| {
        slean_init::core_data::init::meta::defs::syntax_struct_eq(
            v1.get(i).expect("in bounds"),
            v2.get(i).expect("in bounds"),
        )
    })
}

/// `collect.processCtor stx`: a constructor (or `[match_pattern]` function) without arguments.
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.collect.processCtor", monad = CollectPatternVarsM, boxed)]
pub fn process_ctor(m: &mut M<'_>, stx: Syntax) -> R<Syntax> {
    process_ctor_app_core(m, stx, LArray::new(), LArray::new(), false)
}

/// `collect.processId stx`: an identifier is a constructor-like constant or a pattern variable.
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.collect.processId", monad = CollectPatternVarsM, boxed)]
pub fn process_id(m: &mut M<'_>, stx: Syntax) -> R<Syntax> {
    // v4.37 resolves under `withoutCheckDeprecated` (deprecated constructors are reported when the
    // pattern is elaborated; variables are not uses).
    let resolve = |m: &mut lean_types::monad::TermM<'_>| {
        crate::elab::term::term_elab_m::resolve_id_q(m, stx.clone(), LString::new("pattern"), false)
    };
    let f = crate::elab::term::term_elab_m::without_check_deprecated(m.inner_mut(), resolve)?;
    let Some(f) = f.get().cloned() else {
        return process_var(m, stx);
    };
    match f.view() {
        ExprView::Const { decl_name, .. } => {
            let env = m.inner().inner().inner().with_state(|s| s.env().clone());
            let info = crate::env::environment::find_q(env.clone(), decl_name.clone(), false);
            match info.get().map(|i| i.view()) {
                Some(ConstantInfoView::CtorInfo { .. }) => process_ctor(m, stx),
                Some(_) => {
                    if crate::meta_match::match_::match_pattern_attr::exports::has_match_pattern_attribute(
                        env,
                        decl_name.clone(),
                    ) {
                        process_ctor(m, stx)
                    } else {
                        process_var(m, stx)
                    }
                }
                None => throw_ctor_expected_t(m, LOption::some(stx)),
            }
        }
        _ => process_var(m, stx),
    }
}

/// `collect.pushNewArg accessible ctx arg`: the argument, collected when accessible.
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.collect.pushNewArg", monad = CollectPatternVarsM, boxed)]
pub fn push_new_arg(m: &mut M<'_>, accessible: bool, ctx: Context, arg: Arg) -> R<Context> {
    match arg.view() {
        ArgView::Stx { val } => {
            let stx = if accessible {
                crate::elab_decl::pattern_var::collect(m, val.clone())?
            } else {
                val.clone()
            };
            let new_args = ctx.new_args().clone().push(TSyntax::mk(stx));
            Ok(ctx.with_new_args(new_args))
        }
        _ => {
            let msg = unreachable_msg(
                "Lean.Elab.PatternVar",
                "_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.collect.pushNewArg",
                364,
                11,
            );
            let _ = ctx;
            panic_meta_msg(msg)
        }
    }
}

/// `collect.processCtorAppContext ctx`: the arguments for the remaining parameters, from the named
/// arguments, the positional ones or holes.
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.collect.processCtorAppContext", monad = CollectPatternVarsM, boxed)]
pub fn process_ctor_app_context(m: &mut M<'_>, ctx: Context) -> R<Syntax> {
    use slean_rt::containers::hash_set::HashSetExt;
    let mut ctx = ctx;
    loop {
        if is_done(&ctx) {
            return crate::elab_decl::pattern_var::finalize(m, ctx);
        }
        let accessible = is_next_arg_accessible(&ctx);
        let p = get_next_param(ctx);
        let (d, next) = (p.fst().clone(), p.snd().clone());
        ctx = next;
        let idx = ctx
            .named_args()
            .iter()
            .position(|na| name_eq(na.name(), d.fst()));
        match idx {
            Some(idx) => {
                let arg = ctx.named_args().get(idx).expect("in bounds").clone();
                let named_args = erase_idx(ctx.named_args().clone(), idx);
                let used_names = ctx.used_names().clone().insert(arg.name().clone());
                let c = ctx.with_named_args(named_args).with_used_names(used_names);
                ctx = push_new_arg(m, accessible, c, arg.val().clone())?;
            }
            None => {
                ctx = match d.snd().get() {
                    BinderInfo::Implicit
                    | BinderInfo::StrictImplicit
                    | BinderInfo::InstImplicit => {
                        crate::elab_decl::pattern_var::process_implicit_arg(m, accessible, ctx)?
                    }
                    _ => crate::elab_decl::pattern_var::process_explicit_arg(m, accessible, ctx)?,
                };
            }
        }
    }
}

static_names! {
    TERM_EXPLICIT = "Lean.Parser.Term.explicit";
}

/// `collect.processCtorAppCore f namedArgs args ellipsis`: a constructor application (or a
/// `[match_pattern]` function's), its parameters read off the function's type.
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.collect.processCtorAppCore", monad = CollectPatternVarsM, boxed)]
pub fn process_ctor_app_core(
    m: &mut M<'_>,
    f: Syntax,
    named_args: LArray<NamedArg>,
    args: LArray<Arg>,
    ellipsis: bool,
) -> R<Syntax> {
    let args: List<Arg> = List::from_vec(args.iter().cloned().collect());
    // `($fId:ident)` and `(@$fId:ident)`.
    let (f_id, explicit) = if is_of_kind(&f, IDENT_KIND.get()) {
        (f.clone(), false)
    } else if is_of_kind(&f, TERM_EXPLICIT.get()) && is_of_kind(&arg(&f, 1), IDENT_KIND.get()) {
        (arg(&f, 1), true)
    } else {
        let msg = cat(
            text("Invalid pattern: Expected an identifier in function position, but found"),
            crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(f)),
        );
        return throw_error(m, msg);
    };
    // v4.37 resolves under `withoutCheckDeprecated` (deprecated constructors are reported when the
    // pattern is elaborated).
    let resolve = |m: &mut lean_types::monad::TermM<'_>| {
        crate::elab::term::term_elab_m::resolve_id_q(m, f_id.clone(), LString::new("pattern"), true)
    };
    let r = crate::elab::term::term_elab_m::without_check_deprecated(m.inner_mut(), resolve)?;
    let f_name = match r.get().map(|e| e.view()) {
        Some(ExprView::Const { decl_name, .. }) => decl_name.clone(),
        _ => return throw_ctor_expected_t(m, LOption::some(f_id)),
    };
    let f_info =
        crate::core::rt::monad_env::get_const_info(m.inner_mut().inner_mut(), f_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&f_info);
    let param_decls = param_decls_of(m.inner_mut(), ty)?;
    let mk = |ctor_val| {
        Context::mk(
            TSyntax::mk(f_id.clone()),
            ctor_val,
            explicit,
            ellipsis,
            param_decls.clone(),
            Nat::from_u64(0),
            named_args.clone(),
            slean_rt::containers::hash_set::HashSetExt::empty(),
            args.clone(),
            LArray::new(),
        )
    };
    match f_info.view() {
        ConstantInfoView::CtorInfo { val } => {
            let ctx = mk(LOption::some(val.clone()));
            process_ctor_app_context(m, ctx)
        }
        _ => {
            let env = m.inner().inner().inner().with_state(|s| s.env().clone());
            if crate::meta_match::match_::match_pattern_attr::exports::has_match_pattern_attribute(
                env, f_name,
            ) {
                let ctx = mk(LOption::none());
                process_ctor_app_context(m, ctx)
            } else {
                throw_ctor_expected_t(m, LOption::some(f_id))
            }
        }
    }
}

/// `forallTelescopeReducing fInfo.type fun xs _ => xs.mapM fun x => do let d ← getFVarLocalDecl x;
/// return (d.userName, d.binderInfo)`.
fn param_decls_of(m: &mut TermM<'_>, ty: Expr) -> R<LArray<Prod<Name, Boxed<BinderInfo>>>> {
    let xs = crate::elab_decl::term::forall_telescope_reducing_fvars(m.inner_mut(), ty)?;
    let mut out = Vec::with_capacity(xs.1.len());
    for x in xs.1.iter() {
        let d: LocalDecl = crate::elab_decl::term::get_fvar_local_decl_in(&xs.0, x);
        let n = crate::data::vocab::local_context::user_name(&d);
        let bi = BinderInfo::from_repr(crate::data::vocab::local_context::binder_info(&d) as u8);
        out.push(Prod::new(n, Boxed::new(bi)));
    }
    Ok(LArray::from_vec(out))
}

/// `CollectPatternVars.main alt`: the alternative with its patterns' variables collected.
#[lean_obj::lean_export("Lean.Elab.Term.CollectPatternVars.main", monad = CollectPatternVarsM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn main(m: &mut M<'_>, k: &List<Name>, alt: MatchAltView) -> R<MatchAltView> {
    let _ = k;
    let mut patterns = Vec::with_capacity(alt.patterns().len());
    for p in alt.patterns().iter() {
        trace(m, ELAB_MATCH.get(), || {
            cat(
                text("collecting variables at pattern: "),
                crate::data::vocab::message_format::of_syntax(p.clone()),
            )
        })?;
        patterns.push(crate::elab_decl::pattern_var::collect(m, p.clone())?);
    }
    Ok(alt.with_patterns(LArray::from_vec(patterns)))
}

/// `collectPatternVars alt`: the alternative's pattern variables and the updated alternative; the
/// `choice` nodes the collector resolved are recorded in the info tree.
#[lean_obj::lean_export("Lean.Elab.Term.collectPatternVars", boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn collect_pattern_vars(
    m: &mut TermM<'_>,
    k: &List<Name>,
    alt: MatchAltView,
) -> R<Prod<LArray<Syntax>, MatchAltView>> {
    let (r, s) = lean_obj::monad::StateLayer::run(empty_state(), m.reborrow(), |sm| {
        main(&mut sm.reborrow(), k, alt)
    });
    let alt = r?;

    for info in s.choice_resolutions().iter() {
        crate::elab::info_tree::main::push_info_leaf(
            m,
            Info::of_choice_resolution_info(info.clone()),
        );
    }

    Ok(Prod::new(s.vars().clone(), alt))
}

/// `getPatternVars patternStx`: the pattern variables of a pattern (after expanding its macros).
#[lean_obj::lean_export("Lean.Elab.Term.getPatternVars", boxed)]
pub fn get_pattern_vars(m: &mut TermM<'_>, pattern_stx: Syntax) -> R<LArray<Syntax>> {
    let pattern_stx = crate::elab_decl::term::expand_macros(m, pattern_stx)?;
    let (r, s) = lean_obj::monad::StateLayer::run(empty_state(), m.reborrow(), |sm| {
        crate::elab_decl::pattern_var::collect(&mut sm.reborrow(), pattern_stx)
    });
    r?;
    Ok(s.vars().clone())
}

/// `getPatternsVars patterns`: the pattern variables of several patterns.
#[lean_obj::lean_export("Lean.Elab.Term.getPatternsVars", boxed)]
pub fn get_patterns_vars(m: &mut TermM<'_>, patterns: &LArray<Syntax>) -> R<LArray<Syntax>> {
    let (r, s) = lean_obj::monad::StateLayer::run(empty_state(), m.reborrow(), |sm| {
        let sm = &mut sm.reborrow();
        for pattern in patterns.iter() {
            let p = crate::elab_decl::term::expand_macros(sm.inner_mut(), pattern.clone())?;
            crate::elab_decl::pattern_var::collect(sm, p)?;
        }
        Ok::<(), lean_types::lean::exception::Exception>(())
    });
    r?;
    Ok(s.vars().clone())
}

/// `getPatternVarNames pvars`.
#[lean_obj::lean_export("Lean.Elab.Term.getPatternVarNames")]
pub fn get_pattern_var_names(pvars: LArray<Syntax>) -> LArray<Name> {
    LArray::from_vec(pvars.iter().map(get_id).collect())
}

// ------------------------------------------------------------------ `collect` and its helpers

static_names! {
    K_IDENT = "ident";
    K_APP = "Lean.Parser.Term.app";
    K_ANONYMOUS_CTOR = "Lean.Parser.Term.anonymousCtor";
    K_DOT_IDENT = "Lean.Parser.Term.dotIdent";
    K_HOLE = "Lean.Parser.Term.hole";
    K_SYNTHETIC_HOLE = "Lean.Parser.Term.syntheticHole";
    K_TYPE_ASCRIPTION = "Lean.Parser.Term.typeAscription";
    K_EXPLICIT_UNIV = "Lean.Parser.Term.explicitUniv";
    K_EXPLICIT = "Lean.Parser.Term.explicit";
    K_NAMED_PATTERN = "Lean.Parser.Term.namedPattern";
    K_BINOP = "Lean.Parser.Term.binop";
    K_UNOP = "Lean.Parser.Term.unop";
    K_INACCESSIBLE = "Lean.Parser.Term.inaccessible";
    K_STR = "str";
    K_NUM = "num";
    K_SCIENTIFIC = "scientific";
    K_CHAR = "char";
    K_QUOTED_NAME = "Lean.Parser.Term.quotedName";
    K_DOUBLE_QUOTED_NAME = "Lean.Parser.Term.doubleQuotedName";
    K_CHOICE = "choice";
    K_STRUCT_INST = "Lean.Parser.Term.structInst";
    K_STRUCT_INST_FIELDS = "Lean.Parser.Term.structInstFields";
    K_STRUCT_INST_FIELD = "Lean.Parser.Term.structInstField";
    K_STRUCT_INST_LVAL = "Lean.Parser.Term.structInstLVal";
    K_STRUCT_INST_FIELD_DEF = "Lean.Parser.Term.structInstFieldDef";
    K_OPT_ELLIPSIS = "Lean.Parser.Term.optEllipsis";
    K_ELLIPSIS = "Lean.Parser.Term.ellipsis";
    K_NAMED_ARGUMENT = "Lean.Parser.Term.namedArgument";
    K_NULL = "null";
    N_H = "h";
    N_ROOT_NAMED_PATTERN = "_root_.namedPattern";
    N_NAMED_PATTERN = "namedPattern";
}

/// `withRef ref x` at `M` with the core context `ctx` (already carrying the new reference).
fn with_core_ctx<T>(
    m: &mut M<'_>,
    ctx: &lean_types::lean::core_m::Context,
    x: impl FnOnce(&mut M<'_>) -> R<T>,
) -> R<T> {
    let mut m2 = m.map_inner(|t| t.map_inner(|meta| meta.map_inner(|c| c.rebind(ctx))));
    x(&mut m2)
}

/// The current reference.
fn cur_ref(m: &M<'_>) -> Syntax {
    use crate::core::rt::CoreOps;
    m.inner().inner().inner().ref_()
}

/// `SourceInfo.fromRef (← getRef)`: the info of a quotation's nodes and atoms.
fn quote_info(m: &M<'_>) -> lean_types::init::prelude::SourceInfo {
    slean_init::core_data::init::prelude::source_info_from_ref(&cur_ref(m), false)
}

/// A hygienic identifier as a quotation builds it: `name` with the current macro scope.
fn quote_ident(
    m: &M<'_>,
    info: lean_types::init::prelude::SourceInfo,
    raw: &str,
    name: &Name,
    preresolved: lean_types::List<lean_types::init::prelude::Preresolved>,
) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
    let cold = CoreContextApi::to_cold(m.inner().inner().inner().ctx());
    let val = slean_init::core_data::init::prelude::add_macro_scope(
        cold.quot_context().clone(),
        name.clone(),
        cold.curr_macro_scope().clone(),
    );
    <Syntax as SyntaxApi>::ident(
        info,
        slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new(raw)),
        val,
        preresolved,
    )
}

fn node_of(info: lean_types::init::prelude::SourceInfo, k: &Name, args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    <Syntax as SyntaxApi>::node(info, k.clone(), LArray::from_vec(args))
}

fn atom_of(info: &lean_types::init::prelude::SourceInfo, s: &str) -> Syntax {
    Syntax::atom(info.clone(), LString::new(s))
}

/// `` `(_) ``.
fn quote_hole(m: &M<'_>) -> Syntax {
    let info = quote_info(m);
    node_of(info.clone(), K_HOLE.get(), vec![atom_of(&info, "_")])
}

fn set_arg(stx: Syntax, i: u64, a: Syntax) -> Syntax {
    slean_init::core_data::init::syntax::syntax_set_arg(stx, &Nat::from_u64(i), a)
}

/// `collect stx`: the pattern variables of `stx` recorded, and `stx` rewritten into the form the
/// pattern elaborator expects (holes as inaccessible terms, constructor applications completed).
#[lean_obj::lean_export("Lean.Elab.Term.CollectPatternVars.collect", monad = CollectPatternVarsM, boxed)]
pub fn collect(m: &mut M<'_>, stx: Syntax) -> R<Syntax> {
    // version-diff 4.35..4.36 (V4_36): a `choice` node with a `structInst` alternative, see
    // collect_choice (`if_else_ge_4_36!`).
    use crate::core::rt::CoreOps;
    use lean_types::lean::core_m::{
        ColdApi, ContextApi as CoreContextApi, StateApi as CoreStateApi,
    };
    // `withRef stx <| withFreshMacroScope do …`
    let core = m.inner_mut().inner_mut().inner_mut();
    let r = replace_ref(&stx, &core.ref_());
    let fresh = core.with_state(|s| s.next_macro_scope().clone());
    let next = fresh.add(&Nat::from_u64(1));
    core.state().update(|s| s.with_next_macro_scope(next));
    let ctx = core.ctx().clone();
    let cold = crate::core::rt::core_m::copy_of(ctx.to_cold()).with_curr_macro_scope(fresh);
    let ctx = CoreContextApi::with_to_cold(CoreContextApi::with_ref(ctx, r), cold);
    with_core_ctx(m, &ctx, |m| collect_core(m, stx))
}

/// The body of `collect`, under its reference and fresh macro scope.
fn collect_core(m: &mut M<'_>, stx: Syntax) -> R<Syntax> {
    let k = kind(&stx);
    let is = |n: &Name| name_eq(&k, n);
    if is(K_IDENT.get()) {
        return process_id(m, stx);
    }
    if is(K_APP.get()) {
        return process_ctor_app(m, stx);
    }
    if is(K_ANONYMOUS_CTOR.get()) {
        let args = args(&arg(&stx, 1));
        let mut elems = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            elems.push(if i % 2 == 0 {
                collect(m, a.clone())?
            } else {
                a.clone()
            });
        }
        let null = node_of(
            lean_types::init::prelude::SourceInfo::none(),
            K_NULL.get(),
            elems,
        );
        return Ok(set_arg(stx, 1, null));
    }
    if is(K_DOT_IDENT.get()) {
        return Ok(stx);
    }
    if is(K_HOLE.get()) || is(K_SYNTHETIC_HOLE.get()) {
        // `(.( $stx ))
        let info = quote_info(m);
        return Ok(slean_init::core_data::init::prelude::syntax_node3(
            info.clone(),
            K_INACCESSIBLE.get().clone(),
            atom_of(&info, ".("),
            stx,
            atom_of(&info, ")"),
        ));
    }
    if is(K_TYPE_ASCRIPTION.get()) {
        let t = collect(m, arg(&stx, 1))?;
        return Ok(set_arg(stx, 1, t));
    }
    if is(K_EXPLICIT_UNIV.get()) {
        return process_ctor(m, arg(&stx, 0));
    }
    if is(K_EXPLICIT.get()) {
        return process_ctor(m, stx);
    }
    if is(K_NAMED_PATTERN.get()) {
        let id = arg(&stx, 0);
        process_var(m, id.clone())?;
        let h = if is_none(&arg(&stx, 2)) {
            // `(h)
            let info = quote_info(m);
            quote_ident(
                m,
                info,
                "h",
                N_H.get(),
                lean_types::ListApi::from_vec(Vec::new()),
            )
        } else {
            arg(&arg(&stx, 2), 0)
        };
        let pat = collect(m, arg(&stx, 3))?;
        process_var(m, h.clone())?;
        // ``(_root_.namedPattern $id $pat $h)
        use lean_types::init::prelude::PreresolvedApi;
        let info = quote_info(m);
        let pre = lean_types::init::prelude::Preresolved::decl(
            N_NAMED_PATTERN.get().clone(),
            lean_types::ListApi::from_vec(Vec::new()),
        );
        let f = quote_ident(
            m,
            info.clone(),
            "_root_.namedPattern",
            N_ROOT_NAMED_PATTERN.get(),
            lean_types::ListApi::from_vec(vec![pre]),
        );
        let args = slean_init::core_data::init::prelude::syntax_node3(
            info.clone(),
            K_NULL.get().clone(),
            id,
            pat,
            h,
        );
        return Ok(slean_init::core_data::init::prelude::syntax_node2(
            info,
            K_APP.get().clone(),
            f,
            args,
        ));
    }
    if is(K_BINOP.get()) {
        let f = crate::elab::term::term_elab_m::resolve_id_q(
            m.inner_mut(),
            arg(&stx, 1),
            LString::new("pattern"),
            false,
        )?;
        let f_name = match f.get().map(|e| e.view()) {
            Some(ExprView::Const { decl_name, .. }) => decl_name.clone(),
            _ => return throw_ctor_expected_t(m, LOption::none()),
        };
        let env = {
            use crate::core::rt::CoreOps;
            m.inner().inner().inner().env()
        };
        if !crate::meta_match::match_::match_pattern_attr::exports::has_match_pattern_attribute(
            env, f_name,
        ) {
            return throw_ctor_expected_t(m, LOption::none());
        }
        let lhs = collect(m, arg(&stx, 2))?;
        let rhs = collect(m, arg(&stx, 3))?;
        return Ok(set_arg(set_arg(stx, 2, lhs), 3, rhs));
    }
    if is(K_UNOP.get()) {
        let a = collect(m, arg(&stx, 2))?;
        return Ok(set_arg(stx, 2, a));
    }
    if is(K_INACCESSIBLE.get())
        || is(K_STR.get())
        || is(K_NUM.get())
        || is(K_SCIENTIFIC.get())
        || is(K_CHAR.get())
        || is(K_QUOTED_NAME.get())
        || is(K_DOUBLE_QUOTED_NAME.get())
    {
        return Ok(stx);
    }
    if is(K_CHOICE.get()) {
        return collect_choice(m, stx);
    }
    collect_struct_inst(m, stx)
}

/// `collect` on a `choice` node: the `structInst` alternative when there is one, else every
/// alternative, which must bind the same pattern variables.
fn collect_choice(m: &mut M<'_>, stx: Syntax) -> R<Syntax> {
    let args: Vec<Syntax> = args(&stx).iter().cloned().collect();
    if let Some(idx) = args.iter().position(|a| is_of_kind(a, K_STRUCT_INST.get())) {
        use lean_types::lean::elab::info_tree::types::{
            ChoiceResolutionInfo, ChoiceResolutionInfoApi,
        };
        let s2 = stx.clone();
        m.state().update(|s| {
            let crs = s
                .choice_resolutions()
                .clone()
                .push(ChoiceResolutionInfo::mk(s2, Nat::from_u64(idx as u64)));
            s.with_choice_resolutions(crs)
        });

        // version-diff 4.35..4.36 (V4_36): before v4.36 the `choice` node keeps only its
        // `structInst` alternative, collected as the one alternative of a `choice` node.
        return collect(m, args[idx].clone());
    }
    let state_saved = m.get_state();
    let first = args.first().cloned().unwrap_or_else(Syntax::missing);
    let arg0 = collect(m, first)?;
    let state_new = m.get_state();
    let mut args_new = vec![arg0];
    for a in args.iter().skip(1) {
        let ss = state_saved.clone();
        m.state().update(|_| ss);
        args_new.push(collect(m, a.clone())?);
        let cur = m.get_state();
        if !same_patterns_variables(nat(state_saved.vars().len()), &state_new, &cur) {
            let msg = text(
                "Invalid pattern: Overloaded notation is only allowed when all alternatives have the same set of pattern variables",
            );
            return throw_error(m, msg);
        }
    }
    let sn = state_new.clone();
    m.state().update(|_| sn);
    Ok(node_of(
        lean_types::init::prelude::SourceInfo::none(),
        K_CHOICE.get(),
        args_new,
    ))
}

/// `collect` on `{ $[$srcs?,* with]? $fields,* $[..]? $[: $ty?]? }`: each field's value collected.
fn collect_struct_inst(m: &mut M<'_>, stx: Syntax) -> R<Syntax> {
    if !is_of_kind(&stx, K_STRUCT_INST.get()) {
        return throw_invalid_pattern_t(m);
    }
    let srcs_opt = arg(&stx, 1);
    let srcs: Option<LArray<Syntax>> = if is_none(&srcs_opt) {
        None
    } else if is_node_of_null(&srcs_opt, 2) {
        Some(args(&arg(&srcs_opt, 0)))
    } else {
        return throw_invalid_pattern_t(m);
    };
    let fields_stx = arg(&stx, 2);
    if !is_of_kind(&fields_stx, K_STRUCT_INST_FIELDS.get()) {
        return throw_invalid_pattern_t(m);
    }
    let ell_stx = arg(&stx, 3);
    if !is_of_kind(&ell_stx, K_OPT_ELLIPSIS.get()) {
        return throw_invalid_pattern_t(m);
    }
    let fields = arg(&fields_stx, 0);
    let ell_opt = arg(&ell_stx, 0);
    let ell: Option<Syntax> = if is_none(&ell_opt) {
        None
    } else if is_node_of_null(&ell_opt, 1) {
        Some(arg(&ell_opt, 0))
    } else {
        return throw_invalid_pattern_t(m);
    };
    let ty_opt = arg(&stx, 4);
    let ty: Option<Syntax> = if is_none(&ty_opt) {
        None
    } else if is_node_of_null(&ty_opt, 2) {
        Some(arg(&ty_opt, 1))
    } else {
        return throw_invalid_pattern_t(m);
    };
    if let Some(srcs) = &srcs {
        let elems: Vec<Syntax> = srcs.iter().step_by(2).cloned().collect();
        let r = node_of(
            lean_types::init::prelude::SourceInfo::none(),
            K_NULL.get(),
            elems,
        );
        let msg = text("Invalid struct instance pattern: `with` is not allowed in patterns");
        throw_error_at::<_, ()>(m, &r, msg)?;
    }
    let mut new_fields = Vec::new();
    for field in args(&fields).iter().step_by(2) {
        new_fields.push(collect_struct_inst_field(m, field.clone())?);
    }
    // `({ $[$srcs?,* with]? $fields,* $[..%$ell?]? $[: $ty?]? })
    let info = quote_info(m);
    let srcs_node = match srcs {
        Some(srcs) => node_of(
            info.clone(),
            K_NULL.get(),
            vec![
                node_of(info.clone(), K_NULL.get(), srcs.iter().cloned().collect()),
                atom_of(&info, "with"),
            ],
        ),
        None => node_of(info.clone(), K_NULL.get(), Vec::new()),
    };
    let sep = Syntax::atom(
        lean_types::init::prelude::SourceInfo::none(),
        LString::new(","),
    );
    let fields_sep =
        slean_init::core_data::init::meta::defs::mk_sep_array(&LArray::from_vec(new_fields), sep);
    let fields_node = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        K_STRUCT_INST_FIELDS.get().clone(),
        node_of(
            info.clone(),
            K_NULL.get(),
            fields_sep.iter().cloned().collect(),
        ),
    );
    let ell_args = match ell {
        Some(e) => vec![Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(&e, true),
            LString::new(".."),
        )],
        None => Vec::new(),
    };
    let ell_node = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        K_OPT_ELLIPSIS.get().clone(),
        node_of(info.clone(), K_NULL.get(), ell_args),
    );
    let ty_args = match ty {
        Some(t) => vec![atom_of(&info, ":"), t],
        None => Vec::new(),
    };
    let ty_node = node_of(info.clone(), K_NULL.get(), ty_args);
    Ok(slean_init::core_data::init::prelude::syntax_node6(
        info.clone(),
        K_STRUCT_INST.get().clone(),
        atom_of(&info, "{"),
        srcs_node,
        fields_node,
        ell_node,
        ty_node,
        atom_of(&info, "}"),
    ))
}

/// One `$lval:structInstLVal := $val` field of a structure instance pattern, its value collected.
fn collect_struct_inst_field(m: &mut M<'_>, field: Syntax) -> R<Syntax> {
    if !is_of_kind(&field, K_STRUCT_INST_FIELD.get()) {
        return throw_invalid_pattern_t(m);
    }
    let lval = arg(&field, 0);
    if !is_of_kind(&lval, K_STRUCT_INST_LVAL.get()) {
        return throw_invalid_pattern_t(m);
    }
    let rest = arg(&field, 1);
    if !is_node_of_null(&rest, 3)
        || !is_node_of_null(&arg(&rest, 0), 0)
        || !is_node_of_null(&arg(&rest, 1), 0)
    {
        return throw_invalid_pattern_t(m);
    }
    let def = arg(&rest, 2);
    if !is_of_kind(&def, K_STRUCT_INST_FIELD_DEF.get()) || !is_node_of_null(&arg(&def, 1), 0) {
        return throw_invalid_pattern_t(m);
    }
    let new_val = collect(m, arg(&def, 2))?;
    // `(Parser.Term.structInstField| $lval:structInstLVal := $newVal)
    let info = quote_info(m);
    let empty = node_of(info.clone(), K_NULL.get(), Vec::new());
    let def = slean_init::core_data::init::prelude::syntax_node3(
        info.clone(),
        K_STRUCT_INST_FIELD_DEF.get().clone(),
        atom_of(&info, ":="),
        empty.clone(),
        new_val,
    );
    let rest = slean_init::core_data::init::prelude::syntax_node3(
        info.clone(),
        K_NULL.get().clone(),
        empty.clone(),
        empty,
        def,
    );
    Ok(slean_init::core_data::init::prelude::syntax_node2(
        info,
        K_STRUCT_INST_FIELD.get().clone(),
        lval,
        rest,
    ))
}

/// `collect.processCtorApp stx`: an application; with a `.c` head, its arguments collected as
/// written, else completed against the constructor's parameters.
fn process_ctor_app(m: &mut M<'_>, stx: Syntax) -> R<Syntax> {
    let r = crate::elab::arg::expand_app(m.inner_mut().inner_mut(), &stx)?;
    let (f, rest) = (r.fst().clone(), r.snd().clone());
    let (named_args, rest) = (rest.fst().clone(), rest.snd().clone());
    let (args, ellipsis) = (rest.fst().clone(), rest.snd().get());
    if !name_eq(&kind(&f), K_DOT_IDENT.get()) {
        return process_ctor_app_core(m, f, named_args, args, ellipsis);
    }
    let decl =
        "_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.collect.processCtorApp";
    let mut named_new: Vec<Syntax> = Vec::with_capacity(named_args.len());
    for na in named_args.iter() {
        match na.val().view() {
            ArgView::Stx { val } => {
                let (rf, a) = (na.r#ref().clone(), val.clone());
                // `withRef ref do `(namedArgument| ($(ref[1]) := $(← collect arg)))`
                let rr = replace_ref(&rf, &cur_ref(m));
                let ctx = {
                    lean_types::lean::core_m::ContextApi::with_ref(
                        m.inner().inner().inner().ctx().clone(),
                        rr,
                    )
                };
                let s = with_core_ctx(m, &ctx, |m| {
                    let v = collect(m, a)?;
                    let info = quote_info(m);
                    Ok(slean_init::core_data::init::prelude::syntax_node5(
                        info.clone(),
                        K_NAMED_ARGUMENT.get().clone(),
                        atom_of(&info, "("),
                        arg(&rf, 1),
                        atom_of(&info, ":="),
                        v,
                        atom_of(&info, ")"),
                    ))
                })?;
                named_new.push(s);
            }
            _ => {
                let msg = unreachable_msg("Lean.Elab.PatternVar", decl, 332, 15);
                named_new.push(panic_meta_msg(msg)?);
            }
        }
    }
    let mut args_new: Vec<Syntax> = Vec::with_capacity(args.len() + 1);
    for a in args.iter() {
        match a.view() {
            ArgView::Stx { val } => args_new.push(collect(m, val.clone())?),
            _ => {
                let msg = unreachable_msg("Lean.Elab.PatternVar", decl, 333, 74);
                args_new.push(panic_meta_msg(msg)?);
            }
        }
    }
    if ellipsis {
        let atom = Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(&stx, false),
            LString::new(".."),
        );
        args_new.push(node_of(
            lean_types::init::prelude::SourceInfo::none(),
            K_ELLIPSIS.get(),
            vec![atom],
        ));
    }
    let all: Vec<Syntax> = named_new.into_iter().chain(args_new).collect();
    let r = slean_init::core_data::init::meta::defs::syntax_mk_app(
        TSyntax::mk(f),
        LArray::from_vec(all).into_obj(),
    );
    Ok(r.raw().clone())
}

/// `collect.processExplicitArg accessible ctx`: the next positional argument, or a hole after
/// `..`.
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.collect.processExplicitArg", monad = CollectPatternVarsM, boxed)]
pub fn process_explicit_arg(m: &mut M<'_>, accessible: bool, ctx: Context) -> R<Context> {
    use lean_types::ListApi;
    let args: Vec<Arg> = ctx.args().iter().cloned().collect();
    match args.split_first() {
        None => {
            if ctx.ellipsis() {
                let hole = quote_hole(m);
                push_new_arg(m, accessible, ctx, Arg::stx(hole))
            } else {
                throw_wrong_arg_count(m, ctx, false).map(Context::from_obj)
            }
        }
        Some((a, rest)) => {
            let ctx = ctx.with_args(List::from_vec(rest.to_vec()));
            push_new_arg(m, accessible, ctx, a.clone())
        }
    }
}

/// `collect.processImplicitArg accessible ctx`: a hole, unless the application is explicit.
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.collect.processImplicitArg", monad = CollectPatternVarsM, boxed)]
pub fn process_implicit_arg(m: &mut M<'_>, accessible: bool, ctx: Context) -> R<Context> {
    if ctx.explicit() {
        process_explicit_arg(m, accessible, ctx)
    } else {
        let hole = quote_hole(m);
        push_new_arg(m, accessible, ctx, Arg::stx(hole))
    }
}

/// `finalize ctx`: `@f args…` once every argument was used.
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.finalize", monad = CollectPatternVarsM, boxed)]
pub fn finalize(m: &mut M<'_>, ctx: Context) -> R<Syntax> {
    if !ctx.args().iter().next().is_none() {
        return throw_wrong_arg_count(m, ctx, true).map(Syntax::from_obj);
    }
    if !ctx.named_args().is_empty() {
        return throw_invalid_named_args_t(m.inner_mut().inner_mut(), ctx);
    }
    // `(@$(ctx.funId):ident)
    let info = quote_info(m);
    let f = slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        K_EXPLICIT.get().clone(),
        atom_of(&info, "@"),
        ctx.fun_id().raw().clone(),
    );
    let new_args: Vec<Syntax> = ctx.new_args().iter().map(|a| a.raw().clone()).collect();
    let r = slean_init::core_data::init::meta::defs::syntax_mk_app(
        TSyntax::mk(f),
        LArray::from_vec(new_args).into_obj(),
    );
    Ok(r.raw().clone())
}

/// `throwCtorExpected ident`: the pattern head is neither a constructor nor a `[match_pattern]`
/// constant; with an identifier, the public constructors and `[match_pattern]` constants it is a
/// suffix of are suggested.
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.throwCtorExpected", erased = [0], monad = CollectPatternVarsM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn throw_ctor_expected(m: &mut M<'_>, ident: LOption<Syntax>) -> R<lean_obj::Obj> {
    throw_ctor_expected_t(m, ident)
}

pub(crate) fn throw_ctor_expected_t<T>(m: &mut M<'_>, ident: LOption<Syntax>) -> R<T> {
    // v4.37's `Environment.constants` is a `ConstMap`, whose imported constants (prefix tries)
    // the ports only look up: held there, Lean's compiled `throwCtorExpected` reports.
    {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        use lean_types::lean::const_map::ConstMapApi;
        use lean_types::lean::meta::hint::{DiffGranularity, Suggestion, SuggestionApi};
        use lean_types::lean::meta::try_this::{
            Suggestion as TrySuggestion, SuggestionApi as TrySuggestionApi,
        };
        use lean_types::lean::meta::try_this::{SuggestionText, SuggestionTextApi};
        use slean_rt::containers::hash_map::HashMapExt;
        use slean_rt::containers::phash_map::PersistentHashMapExt;
        let message = || {
            crate::data::vocab::message::message_of_format(Format::text(LString::new(
                "Invalid pattern: Expected a constructor or constant marked with `[match_pattern]`",
            )))
        };
        let Some(id_stx) = ident.get().cloned() else {
            return throw_error(m, message());
        };
        let name = slean_init::core_data::init::prelude::syntax_get_id(&id_stx);
        if lean_types::externs::init::prelude::name_beq(&name, &Name::anonymous()) {
            return throw_error(m, message());
        }
        let env = m.inner().inner().inner().with_state(|s| s.env().clone());
        let consts = crate::env::environment::constants(env.clone());
        let mut candidates: Vec<Name> = Vec::new();
        let mut visit = |c: &Name| {
            if crate::core::private_name::is_private_name(c) {
                return;
            }
            if !crate::data::data::name::is_suffix_of(&name, c) {
                return;
            }
            if crate::env::environment::is_constructor(env.clone(), c.clone())
            || crate::meta_match::match_::match_pattern_attr::exports::has_match_pattern_attribute(
                env.clone(),
                c.clone(),
            )
        {
            candidates.push(c.clone());
        }
        };
        slean_rt::containers::const_trie::fold(consts.map1().as_obj(), (), |(), c, _| visit(c));
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            Name,
            lean_types::lean::declaration::ConstantInfo,
        >::from_obj(consts.map2().clone())
        .foldl((), |(), c, _| visit(c));
        if candidates.is_empty() {
            return throw_error(m, message());
        }
        // `qsort Name.lt` (the names are distinct, so any sort gives the same order).
        candidates.sort_by(|a, b| match crate::data::data::name::cmp(a, b) as u8 {
            0 => std::cmp::Ordering::Less,
            1 => std::cmp::Ordering::Equal,
            _ => std::cmp::Ordering::Greater,
        });
        let one_of_these = if candidates.len() == 1 {
            crate::m!("`", candidates[0].clone(), "`")
        } else {
            text("one of these")
        };
        let suggestions: Vec<Suggestion> = candidates
            .iter()
            .map(|c| {
                // kept in the suggestion, run when a client asks: no capture (spec 003 FR13)
                let title =
                    lean_obj::closure::Closure::from_fn_with(Vec::new(), 1, |_caps, args| {
                        let s = LString::from_obj(args.into_iter().next().expect("a suggestion"));
                        LString::new(&format!("Change to {}", s.as_str())).into_obj()
                    });
                let s = TrySuggestion::mk(
                    SuggestionText::tsyntax(
                        name_of("ident"),
                        slean_init::core_data::init::meta::defs::mk_ident(c.clone()),
                    ),
                    LOption::none(),
                    LOption::none(),
                    LOption::none(),
                    LOption::some(crate::m!(
                        "`",
                        crate::data::vocab::message_format::of_const_name_port(c.clone(), false),
                        "`"
                    )),
                    LOption::some(title.into_obj()),
                );
                Suggestion::mk(s, LOption::none(), LOption::none(), DiffGranularity::Auto)
            })
            .collect();
        let hint = crate::meta::hint::exports::message_data_hint(
            m.inner_mut().inner_mut().inner_mut(),
            crate::m!("Using ", one_of_these, " would be valid:"),
            &LArray::from_vec(suggestions),
            LOption::some(id_stx),
            LOption::none(),
            false,
        )?;
        throw_error(m, cat(message(), hint))
    }
}

/// `throwInvalidPattern`.
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.throwInvalidPattern", erased = [0], monad = CollectPatternVarsM, boxed, red_arg(x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn throw_invalid_pattern(m: &mut M<'_>) -> R<lean_obj::Obj> {
    throw_invalid_pattern_t(m)
}

pub(crate) fn throw_invalid_pattern_t<T>(m: &mut M<'_>) -> R<T> {
    throw_error(m, text("Invalid pattern"))
}

/// `throwInvalidNamedArgs ctx h`: named arguments that match no parameter, with the unused
/// parameter names suggested for the first one.
#[lean_obj::lean_export("_private.Lean.Elab.PatternVar.0.Lean.Elab.Term.CollectPatternVars.throwInvalidNamedArgs", erased = [0, 2], boxed, red_arg(x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn throw_invalid_named_args(
    m: &mut lean_types::monad::MetaM<'_>,
    ctx: Context,
) -> R<lean_obj::Obj> {
    throw_invalid_named_args_t(m, ctx)
}

pub(crate) fn throw_invalid_named_args_t<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    ctx: Context,
) -> R<T> {
    use lean_types::init::prelude::SourceInfoView;
    use lean_types::lean::message::MessageData;
    use lean_types::lean::meta::hint::{DiffGranularity, Suggestion, SuggestionApi};
    use lean_types::lean::meta::try_this::{
        Suggestion as TrySuggestion, SuggestionApi as TrySuggestionApi,
    };
    use lean_types::lean::meta::try_this::{SuggestionText, SuggestionTextApi};
    use slean_rt::containers::hash_set::HashSetExt;
    let names: Vec<MessageData> = ctx
        .named_args()
        .iter()
        .map(|narg| crate::m!("`", narg.name().clone(), "`"))
        .collect();
    let name_str = if names.len() == 1 { "name" } else { "names" };
    let valid_names: Vec<Name> = ctx
        .param_decls()
        .iter()
        .filter(|d| !slean_init::core_data::init::prelude::name_has_macro_scopes(d.fst()))
        .map(|d| d.fst().clone())
        .collect();
    let first = ctx.named_args().get(0).cloned().expect("a named argument");
    let replacement_span = arg(first.r#ref(), 1);
    let unused: Vec<Name> = valid_names
        .into_iter()
        .filter(|n| !ctx.used_names().contains(n))
        .collect();
    let hint = if matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(&replacement_span).view(),
        SourceInfoView::Original { .. }
    ) {
        let suggestions: Vec<Suggestion> = unused
            .iter()
            .map(|valid_name| {
                let first_name = slean_init::core_data::init::data::to_string::name::name_to_string(
                    first.name().clone(),
                    true,
                );
                // kept in the suggestion, run when a client asks: the name is a capture (spec 003 FR13)
                let title = lean_obj::closure::Closure::from_fn_with(
                    vec![first_name.into_obj()],
                    1,
                    |caps, args| {
                        let first_name = LString::cast_ref(&caps[0]);
                        let s = LString::from_obj(args.into_iter().next().expect("a suggestion"));
                        LString::new(&format!(
                            "Change argument name `{}` to `{}`",
                            first_name.as_str(),
                            s.as_str()
                        ))
                        .into_obj()
                    },
                );
                let vn = slean_init::core_data::init::data::to_string::name::name_to_string(
                    valid_name.clone(),
                    true,
                );
                let s = TrySuggestion::mk(
                    SuggestionText::string(vn.clone()),
                    LOption::some(LString::new(&format!("`{}`: ", vn.as_str()))),
                    LOption::none(),
                    LOption::none(),
                    LOption::none(),
                    LOption::some(title.into_obj()),
                );
                Suggestion::mk(
                    s,
                    LOption::some(replacement_span.clone()),
                    LOption::none(),
                    DiffGranularity::Auto,
                )
            })
            .collect();
        let hint_msg = crate::m!(
            "Replace `",
            first.name().clone(),
            "` with one of the following parameter names:"
        );
        crate::meta::hint::exports::message_data_hint(
            m.inner_mut(),
            hint_msg,
            &LArray::from_vec(suggestions),
            LOption::none(),
            LOption::none(),
            true,
        )?
    } else {
        let msgs: Vec<MessageData> = unused
            .iter()
            .map(|n| crate::m!("`", n.clone(), "`"))
            .collect();
        let valid_names_msg =
            crate::data::vocab::message::message_or_list(lean_types::ListApi::from_vec(msgs));
        crate::data::vocab::message::message_hint_prime(crate::m!(
            "Perhaps you meant one of the following parameter names: ",
            valid_names_msg
        ))
    };
    let msg = crate::m!(
        "Invalid argument ",
        text(name_str),
        " ",
        crate::data::vocab::message::message_and_list(lean_types::ListApi::from_vec(names)),
        " for function `",
        crate::data::vocab::message_format::of_syntax(ctx.fun_id().raw().clone()),
        "`"
    );
    throw_error(m, cat(msg, hint))
}
