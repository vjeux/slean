//! Port of Lean v4.36.0's `src/Lean/Elab/PatternVar.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): collecting the pattern variables of `match` alternatives. Stay compiled: the definitions
//! that build syntax with quotations (`collect`, `finalize`, `processCtorApp`,
//! `processExplicitArg`, `processImplicitArg`), and the hint-building errors `throwCtorExpected`
//! and `throwInvalidNamedArgs`, which the ported code calls.

use crate::util::*;
use lean_calls::lean::elab::pattern_var as compiled;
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
    use lean_containers::tree_set::TreeSetExt;
    State::mk(
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        LArray::new(),
        LArray::new(),
    )
}

/// `isDone ctx`: every parameter was processed.
pub fn is_done(ctx: &Context) -> bool {
    ctx.param_decl_idx()
        .ge(&Nat::from_u64(ctx.param_decls().len() as u64))
}

/// `getNextParam ctx`: the next parameter, and the context past it.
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
    let mut msg = slean_core::m!(
        "Invalid pattern: ",
        text(discrepancy_kind),
        " arguments to `",
        lean_calls::lean::message::of_syntax(ctx.fun_id().raw().clone()),
        "`; expected ",
        num_expected_args,
        " ",
        text(arg_kind),
        text(arg_word)
    );
    if !too_many {
        msg = cat(
            msg,
            lean_calls::lean::message::hint_prime(text(
                "To ignore all remaining arguments, use the ellipsis notation `..`",
            )),
        );
    }
    throw_error(m, msg)
}

/// `throwWrongArgCount.checkNamedArgs`: the named arguments that match none of the remaining
/// parameters are reported (`throwInvalidNamedArgs`).
pub fn check_named_args(m: &mut M<'_>, ctx: Context) -> R<lean_obj::Obj> {
    use lean_containers::hash_set::HashSetExt;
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
        return compiled::throw_invalid_named_args(m.inner_mut().inner_mut(), ctx);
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
pub fn process_var(m: &mut M<'_>, id_stx: Syntax) -> R<Syntax> {
    use lean_containers::tree_set::TreeSetExt;
    if !is_ident(&id_stx) {
        let msg = cat(
            text("Invalid pattern variable: Identifier expected, but found"),
            lean_calls::lean::message::indent_d(lean_calls::lean::message::of_syntax(
                id_stx.clone(),
            )),
        );
        return throw_error_at(m, &id_stx, msg);
    }
    let id = get_id(&id_stx);
    if !lean_calls::lean::data::name::is_atomic(&lean_calls::init::prelude::erase_macro_scopes(&id))
    {
        let msg = slean_core::m!(
            "Invalid pattern variable: Variable name must be atomic, but `",
            id,
            "` has multiple components"
        );
        return throw_error(m, msg);
    }
    let qc = lean_containers::name::quick_cmp;
    if m.with_state(|s| s.found().contains(qc, &id)) {
        let msg = slean_core::m!(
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
pub fn same_patterns_variables(starting_at: Nat, s1: &State, s2: &State) -> bool {
    let (v1, v2) = (s1.vars(), s2.vars());
    if v1.len() != v2.len() {
        return false;
    }
    let start = nat_usize(&starting_at);
    (start..v1.len()).all(|i| {
        lean_calls::init::meta::defs::struct_eq(
            v1.get(i).expect("in bounds"),
            v2.get(i).expect("in bounds"),
        )
    })
}

/// `collect.processCtor stx`: a constructor (or `[match_pattern]` function) without arguments.
pub fn process_ctor(m: &mut M<'_>, stx: Syntax) -> R<Syntax> {
    process_ctor_app_core(m, stx, LArray::new(), LArray::new(), false)
}

/// `collect.processId stx`: an identifier is a constructor-like constant or a pattern variable.
pub fn process_id(m: &mut M<'_>, stx: Syntax) -> R<Syntax> {
    let f = lean_calls::lean::elab::term::term_elab_m::resolve_id_q(
        m.inner_mut(),
        stx.clone(),
        LString::new("pattern"),
        false,
    )?;
    let Some(f) = f.get().cloned() else {
        return process_var(m, stx);
    };
    match f.view() {
        ExprView::Const { decl_name, .. } => {
            let env = m.inner().inner().inner().with_state(|s| s.env().clone());
            let info = lean_calls::lean::environment::environment_find_q_(
                env.clone(),
                decl_name.clone(),
                false,
            );
            match info.get().map(|i| i.view()) {
                Some(ConstantInfoView::CtorInfo { .. }) => process_ctor(m, stx),
                Some(_) => {
                    if lean_calls::lean::meta::r#match::match_pattern_attr::has_match_pattern_attribute(
                        env,
                        decl_name.clone(),
                    ) {
                        process_ctor(m, stx)
                    } else {
                        process_var(m, stx)
                    }
                }
                None => compiled::throw_ctor_expected(m, LOption::some(stx)),
            }
        }
        _ => process_var(m, stx),
    }
}

/// `collect.pushNewArg accessible ctx arg`: the argument, collected when accessible.
pub fn push_new_arg(m: &mut M<'_>, accessible: bool, ctx: Context, arg: Arg) -> R<Context> {
    match arg.view() {
        ArgView::Stx { val } => {
            let stx = if accessible {
                compiled::collect(m, val.clone())?
            } else {
                val.clone()
            };
            let new_args = ctx.new_args().clone().push(TSyntax::mk(stx));
            Ok(ctx.with_new_args(new_args))
        }
        _ => {
            let msg = unreachable_msg(
                "Lean.Elab.PatternVar",
                "Lean.Elab.Term.CollectPatternVars.collect.pushNewArg",
                364,
                11,
            );
            Ok(panic_with(msg, ctx))
        }
    }
}

/// `collect.processCtorAppContext ctx`: the arguments for the remaining parameters, from the named
/// arguments, the positional ones or holes.
pub fn process_ctor_app_context(m: &mut M<'_>, ctx: Context) -> R<Syntax> {
    use lean_containers::hash_set::HashSetExt;
    let mut ctx = ctx;
    loop {
        if is_done(&ctx) {
            return compiled::finalize(m, ctx);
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
                        compiled::process_implicit_arg(m, accessible, ctx)?
                    }
                    _ => compiled::process_explicit_arg(m, accessible, ctx)?,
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
            lean_calls::lean::message::indent_d(lean_calls::lean::message::of_syntax(f)),
        );
        return throw_error(m, msg);
    };
    let r = lean_calls::lean::elab::term::term_elab_m::resolve_id_q(
        m.inner_mut(),
        f_id.clone(),
        LString::new("pattern"),
        true,
    )?;
    let f_name = match r.get().map(|e| e.view()) {
        Some(ExprView::Const { decl_name, .. }) => decl_name.clone(),
        _ => return compiled::throw_ctor_expected(m, LOption::some(f_id)),
    };
    let f_info = lean_calls::lean::meta::basic::get_const_info_at_mk_const_with_fresh_mvar_levels(
        m.inner_mut().inner_mut(),
        f_name.clone(),
    )?;
    let ty = lean_calls::lean::declaration::r_type(&f_info);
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
            lean_containers::hash_set::HashSetExt::empty(),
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
            if lean_calls::lean::meta::r#match::match_pattern_attr::has_match_pattern_attribute(
                env, f_name,
            ) {
                let ctx = mk(LOption::none());
                process_ctor_app_context(m, ctx)
            } else {
                compiled::throw_ctor_expected(m, LOption::some(f_id))
            }
        }
    }
}

/// `forallTelescopeReducing fInfo.type fun xs _ => xs.mapM fun x => do let d ← getFVarLocalDecl x;
/// return (d.userName, d.binderInfo)`.
fn param_decls_of(m: &mut TermM<'_>, ty: Expr) -> R<LArray<Prod<Name, Boxed<BinderInfo>>>> {
    let xs = crate::term::forall_telescope_reducing_fvars(m.inner_mut(), ty)?;
    let mut out = Vec::with_capacity(xs.1.len());
    for x in xs.1.iter() {
        let d: LocalDecl = crate::term::get_fvar_local_decl_in(&xs.0, x);
        let n = lean_calls::lean::local_context::user_name(&d);
        let bi = BinderInfo::from_repr(lean_calls::lean::local_context::binder_info(&d));
        out.push(Prod::new(n, Boxed::new(bi)));
    }
    Ok(LArray::from_vec(out))
}

/// `CollectPatternVars.main alt`: the alternative with its patterns' variables collected.
pub fn main(m: &mut M<'_>, k: &List<Name>, alt: MatchAltView) -> R<MatchAltView> {
    let _ = k;
    let mut patterns = Vec::with_capacity(alt.patterns().len());
    for p in alt.patterns().iter() {
        trace(m, ELAB_MATCH.get(), || {
            cat(
                text("collecting variables at pattern: "),
                lean_calls::lean::message::of_syntax(p.clone()),
            )
        })?;
        patterns.push(compiled::collect(m, p.clone())?);
    }
    Ok(alt.with_patterns(LArray::from_vec(patterns)))
}

/// `collectPatternVars alt`: the alternative's pattern variables and the updated alternative; the
/// `choice` nodes the collector resolved are recorded in the info tree.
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
        slean_elab::info_tree::main::push_info_leaf(
            m,
            Info::of_choice_resolution_info(info.clone()),
        );
    }
    Ok(Prod::new(s.vars().clone(), alt))
}

/// `getPatternVars patternStx`: the pattern variables of a pattern (after expanding its macros).
pub fn get_pattern_vars(m: &mut TermM<'_>, pattern_stx: Syntax) -> R<LArray<Syntax>> {
    let pattern_stx = crate::term::expand_macros(m, pattern_stx)?;
    let (r, s) = lean_obj::monad::StateLayer::run(empty_state(), m.reborrow(), |sm| {
        compiled::collect(&mut sm.reborrow(), pattern_stx)
    });
    r?;
    Ok(s.vars().clone())
}

/// `getPatternsVars patterns`: the pattern variables of several patterns.
pub fn get_patterns_vars(m: &mut TermM<'_>, patterns: &LArray<Syntax>) -> R<LArray<Syntax>> {
    let (r, s) = lean_obj::monad::StateLayer::run(empty_state(), m.reborrow(), |sm| {
        let sm = &mut sm.reborrow();
        for pattern in patterns.iter() {
            let p = crate::term::expand_macros(sm.inner_mut(), pattern.clone())?;
            compiled::collect(sm, p)?;
        }
        Ok::<(), lean_types::lean::exception::Exception>(())
    });
    r?;
    Ok(s.vars().clone())
}

/// `getPatternVarNames pvars`.
pub fn get_pattern_var_names(pvars: LArray<Syntax>) -> LArray<Name> {
    LArray::from_vec(pvars.iter().map(get_id).collect())
}
