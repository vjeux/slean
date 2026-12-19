//! `Lean.Meta.Match.Basic` (`Lean/Meta/Match/Basic.lean`): the match compiler's patterns,
//! alternatives, counterexamples and problems, and `toPattern`.

use crate::core::rt::message::{indent_d, indent_expr, of_expr, of_format, of_name, of_str};
use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps};
use crate::meta_match::match_::named_patterns::{is_named_pattern_q, mk_named_pattern};
use crate::meta_match::match_::value::is_match_value;
use crate::meta_match::util::*;
use lean_obj::{LArray, LString};
use lean_types::List;
use lean_types::lean::declaration::{ConstantInfoView, ConstantValApi, ConstructorValApi};
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::LocalDecl;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::r#match::basic::{
    Alt, AltApi, AltLHS, AltLHSApi, Example, ExampleApi, ExampleView, Pattern, PatternApi,
    PatternView, Problem, ProblemApi,
};
use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
use lean_types::prelude::*;

crate::closed! {
    MessageData,
    MSG_SPACE = of_str(" "),
    MSG_COMMA = of_str(", "),
    MSG_HASH = of_str("#"),
    MSG_UNDERSCORE = of_str("_"),
    MSG_LINE = of_format(lean_types::init::data::format::basic::Format::line()),
}

fn compose(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

// ----- Pattern -----

/// `Pattern.toMessageData p`.
pub fn pattern_to_message_data(p: &Pattern) -> MessageData {
    match p.view() {
        PatternView::Inaccessible { e } => m!(".(", e, ")"),
        PatternView::Var { fvar_id } => of_expr(&mk_fvar(fvar_id)),
        PatternView::Ctor {
            ctor_name, fields, ..
        } => {
            if fields.is_nil() {
                of_name(ctor_name)
            } else {
                let pats = fields.iter().fold(format_nil(), |msg, pat| {
                    compose(
                        compose(msg, MSG_SPACE.get().clone()),
                        pattern_to_message_data(pat),
                    )
                });
                m!("(", ctor_name, pats, ")")
            }
        }
        PatternView::Val { e } => of_expr(e),
        PatternView::ArrayLit { xs, .. } => {
            let msgs = xs.iter().map(pattern_to_message_data).collect();
            m!("#[", join_sep(msgs, MSG_COMMA.get().clone()), "]")
        }
        PatternView::As { var_id, p, .. } => m!(mk_fvar(var_id), "@", pattern_to_message_data(p)),
        _ => unreachable!(),
    }
}

/// `p.toExpr annotate`.
pub fn pattern_to_expr(m: &mut MetaM<'_>, p: &Pattern, annotate: bool) -> R<Expr> {
    match p.view() {
        PatternView::Inaccessible { e } => {
            if annotate {
                Ok(crate::data::vocab::expr3::mk_inaccessible(e.clone()))
            } else {
                Ok(e.clone())
            }
        }
        PatternView::Var { fvar_id } => Ok(mk_fvar(fvar_id)),
        PatternView::Val { e } => Ok(e.clone()),
        PatternView::As { var_id, p, h_id } => {
            if annotate {
                let p = pattern_to_expr(m, p, annotate)?;
                mk_named_pattern(m, mk_fvar(var_id), mk_fvar(h_id), p)
            } else {
                pattern_to_expr(m, p, annotate)
            }
        }
        PatternView::ArrayLit { r#type, xs } => {
            let mut es = Vec::new();
            for x in xs.iter() {
                es.push(pattern_to_expr(m, x, annotate)?);
            }
            crate::meta::app_builder::exports::mk_array_lit(m, r#type.clone(), list(es))
        }
        PatternView::Ctor {
            ctor_name,
            us,
            params,
            fields,
        } => {
            let mut args: Vec<Expr> = params.iter().cloned().collect();
            for f in fields.iter() {
                args.push(pattern_to_expr(m, f, annotate)?);
            }
            Ok(mk_app_n(mk_const(ctor_name.clone(), us.clone()), &args))
        }
        _ => unreachable!(),
    }
}

fn map_patterns(ps: &List<Pattern>, f: impl Fn(&Pattern) -> Pattern) -> List<Pattern> {
    list(ps.iter().map(f).collect())
}

/// `p.applyFVarSubst s`.
pub fn pattern_apply_fvar_subst(s: &FVarSubst, p: &Pattern) -> Pattern {
    match p.view() {
        PatternView::Inaccessible { e } => Pattern::inaccessible(subst_apply(s, e)),
        PatternView::Ctor {
            ctor_name,
            us,
            params,
            fields,
        } => Pattern::ctor(
            ctor_name.clone(),
            us.clone(),
            list(params.iter().map(|e| subst_apply(s, e)).collect()),
            map_patterns(fields, |f| pattern_apply_fvar_subst(s, f)),
        ),
        PatternView::Val { e } => Pattern::val(subst_apply(s, e)),
        PatternView::ArrayLit { r#type, xs } => Pattern::array_lit(
            subst_apply(s, r#type),
            map_patterns(xs, |x| pattern_apply_fvar_subst(s, x)),
        ),
        PatternView::Var { fvar_id } => match subst_find(s, fvar_id) {
            Some(e) => Pattern::inaccessible(e),
            None => Pattern::var(fvar_id.clone()),
        },
        PatternView::As { var_id, p, h_id } => match subst_find(s, var_id) {
            None => Pattern::r#as(var_id.clone(), pattern_apply_fvar_subst(s, p), h_id.clone()),
            Some(_) => pattern_apply_fvar_subst(s, p),
        },
        _ => unreachable!(),
    }
}

/// `p.replaceFVarId fvarId v`.
pub fn pattern_replace_fvar_id(id: &FVarId, v: &Expr, p: &Pattern) -> Pattern {
    let s = subst_insert(subst_empty(), id.clone(), v.clone());
    pattern_apply_fvar_subst(&s, p)
}

/// `p.hasExprMVar`.
pub fn pattern_has_expr_mvar(p: &Pattern) -> bool {
    match p.view() {
        PatternView::Inaccessible { e } => has_expr_mvar(e),
        PatternView::Ctor { params, fields, .. } => {
            params.iter().any(has_expr_mvar) || fields.iter().any(pattern_has_expr_mvar)
        }
        PatternView::Val { e } => has_expr_mvar(e),
        PatternView::As { p, .. } => pattern_has_expr_mvar(p),
        PatternView::ArrayLit { r#type, xs } => {
            has_expr_mvar(r#type) || xs.iter().any(pattern_has_expr_mvar)
        }
        _ => false,
    }
}

/// `instantiatePatternMVars p`.
pub fn instantiate_pattern_mvars(m: &mut MetaM<'_>, p: &Pattern) -> R<Pattern> {
    Ok(match p.view() {
        PatternView::Inaccessible { e } => Pattern::inaccessible(instantiate_mvars(m, e.clone())),
        PatternView::Val { e } => Pattern::val(instantiate_mvars(m, e.clone())),
        PatternView::Ctor {
            ctor_name,
            us,
            params,
            fields,
        } => {
            let ps: Vec<Expr> = params
                .iter()
                .map(|e| instantiate_mvars(m, e.clone()))
                .collect();
            let mut fs = Vec::new();
            for f in fields.iter() {
                fs.push(instantiate_pattern_mvars(m, f)?);
            }
            Pattern::ctor(ctor_name.clone(), us.clone(), list(ps), list(fs))
        }
        PatternView::As { var_id, p, h_id } => Pattern::r#as(
            var_id.clone(),
            instantiate_pattern_mvars(m, p)?,
            h_id.clone(),
        ),
        PatternView::ArrayLit { r#type, xs } => {
            let t = instantiate_mvars(m, r#type.clone());
            let mut ys = Vec::new();
            for x in xs.iter() {
                ys.push(instantiate_pattern_mvars(m, x)?);
            }
            Pattern::array_lit(t, list(ys))
        }
        _ => p.clone(),
    })
}

// ----- AltLHS -----

/// `instantiateAltLHSMVars altLHS`.
pub fn instantiate_alt_lhs_mvars(m: &mut MetaM<'_>, lhs: &AltLHS) -> R<AltLHS> {
    let decls: Vec<LocalDecl> = lhs
        .fvar_decls()
        .iter()
        .map(|d| instantiate_local_decl_mvars(m, d))
        .collect();
    let mut pats = Vec::new();
    for p in lhs.patterns().iter() {
        pats.push(instantiate_pattern_mvars(m, p)?);
    }
    Ok(lhs
        .clone()
        .with_fvar_decls(list(decls))
        .with_patterns(list(pats)))
}

// ----- Alt -----

/// `alt.toMessageData`.
pub fn alt_to_message_data(m: &mut MetaM<'_>, alt: &Alt) -> R<MessageData> {
    let decls = vec_of(alt.fvar_decls());
    m.with_existing_local_decls(&decls, |m| {
        let mut msg = if decls.is_empty() {
            m!("")
        } else {
            let ds = decls
                .iter()
                .map(|d| m!(local_decl_to_expr(d), ":(", d.type_(), ")"))
                .collect();
            compose(of_list(ds), m!("\n"))
        };
        let pats = of_list(alt.patterns().iter().map(pattern_to_message_data).collect());
        msg = compose(msg, m!("|- ", pats, " => ", alt.rhs()));
        for c in alt.cnstrs().iter() {
            msg = m!(msg, "\n  | ", c.fst(), " ≋ ", c.snd());
        }
        add_message_context(m, msg)
    })
}

/// `alt.applyFVarSubst s`.
pub fn alt_apply_fvar_subst(s: &FVarSubst, alt: Alt) -> Alt {
    let patterns = map_patterns(alt.patterns(), |p| pattern_apply_fvar_subst(s, p));
    let fvar_decls = list(
        alt.fvar_decls()
            .iter()
            .map(|d| local_decl_apply_fvar_subst(s, d))
            .collect(),
    );
    let rhs = expr_apply_fvar_subst(s, alt.rhs());
    let cnstrs = list(
        alt.cnstrs()
            .iter()
            .map(|c| {
                pair(
                    expr_apply_fvar_subst(s, c.fst()),
                    expr_apply_fvar_subst(s, c.snd()),
                )
            })
            .collect(),
    );
    alt.with_patterns(patterns)
        .with_fvar_decls(fvar_decls)
        .with_rhs(rhs)
        .with_cnstrs(cnstrs)
}

/// `alt.replaceFVarId fvarId v`.
pub fn alt_replace_fvar_id(id: &FVarId, v: &Expr, alt: Alt) -> Alt {
    let patterns = map_patterns(alt.patterns(), |p| pattern_replace_fvar_id(id, v, p));
    let rhs = replace_fvar_id(alt.rhs(), id, v);
    let fvar_decls = list(
        alt.fvar_decls()
            .iter()
            .filter(|d| d.fvar_id() != id)
            .map(|d| local_decl_replace_fvar_id(d, id, v))
            .collect(),
    );
    let cnstrs = list(
        alt.cnstrs()
            .iter()
            .map(|c| {
                pair(
                    replace_fvar_id(c.fst(), id, v),
                    replace_fvar_id(c.snd(), id, v),
                )
            })
            .collect(),
    );
    alt.with_patterns(patterns)
        .with_rhs(rhs)
        .with_fvar_decls(fvar_decls)
        .with_cnstrs(cnstrs)
}

/// `alt.isLocalDecl fvarId`: whether `fvarId` is one of the alternative's pattern variables.
pub fn alt_is_local_decl(id: &FVarId, alt: &Alt) -> bool {
    alt.fvar_decls().iter().any(|d| d.fvar_id() == id)
}

// ----- Example -----

/// `ex'.replaceFVarId fvarId ex`.
pub fn example_replace_fvar_id(id: &FVarId, ex: &Example, e: &Example) -> Example {
    match e.view() {
        ExampleView::Var { a0 } => {
            if a0 == id {
                ex.clone()
            } else {
                e.clone()
            }
        }
        ExampleView::Ctor { a0, a1 } => Example::ctor(
            a0.clone(),
            list(
                a1.iter()
                    .map(|x| example_replace_fvar_id(id, ex, x))
                    .collect(),
            ),
        ),
        ExampleView::ArrayLit { a0 } => Example::array_lit(list(
            a0.iter()
                .map(|x| example_replace_fvar_id(id, ex, x))
                .collect(),
        )),
        _ => e.clone(),
    }
}

/// `ex.applyFVarSubst s`.
pub fn example_apply_fvar_subst(s: &FVarSubst, e: &Example) -> Example {
    match e.view() {
        ExampleView::Var { a0 } => match subst_get(s, a0).view() {
            ExprView::Fvar { fvar_id } => Example::var(fvar_id.clone()),
            _ => Example::underscore(),
        },
        ExampleView::Ctor { a0, a1 } => Example::ctor(
            a0.clone(),
            list(a1.iter().map(|x| example_apply_fvar_subst(s, x)).collect()),
        ),
        ExampleView::ArrayLit { a0 } => Example::array_lit(list(
            a0.iter().map(|x| example_apply_fvar_subst(s, x)).collect(),
        )),
        _ => e.clone(),
    }
}

/// `ex.varsToUnderscore`.
pub fn example_vars_to_underscore(e: &Example) -> Example {
    match e.view() {
        ExampleView::Var { .. } => Example::underscore(),
        ExampleView::Ctor { a0, a1 } => Example::ctor(
            a0.clone(),
            list(a1.iter().map(example_vars_to_underscore).collect()),
        ),
        ExampleView::ArrayLit { a0 } => {
            Example::array_lit(list(a0.iter().map(example_vars_to_underscore).collect()))
        }
        _ => e.clone(),
    }
}

/// `ex.toMessageData`.
pub fn example_to_message_data(e: &Example) -> MessageData {
    match e.view() {
        ExampleView::Var { a0 } => of_expr(&mk_fvar(a0)),
        ExampleView::Ctor { a0, a1 } => {
            if a1.is_nil() {
                of_expr(&mk_const0(a0))
            } else {
                let exs = a1.iter().fold(format_nil(), |msg, pat| {
                    m!(msg, " ", example_to_message_data(pat))
                });
                m!("(", of_const_name(a0), exs, ")")
            }
        }
        ExampleView::ArrayLit { a0 } => compose(
            MSG_HASH.get().clone(),
            of_list(a0.iter().map(example_to_message_data).collect()),
        ),
        ExampleView::Val { a0 } => of_expr(a0),
        ExampleView::Underscore => MSG_UNDERSCORE.get().clone(),
        _ => unreachable!(),
    }
}

/// `examplesToMessageData cex`.
pub fn examples_to_message_data(cex: &List<Example>) -> MessageData {
    join_sep(
        cex.iter()
            .map(|e| example_to_message_data(&example_vars_to_underscore(e)))
            .collect(),
        MSG_COMMA.get().clone(),
    )
}

// ----- Problem -----

/// `withGoalOf p x`.
pub fn with_goal_of<T>(
    m: &mut MetaM<'_>,
    p: &Problem,
    x: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let id: MVarId = p.mvar_id().clone();
    m.with_mvar_context(&id, x)
}

/// `p.toMessageData`.
pub fn problem_to_message_data(m: &mut MetaM<'_>, p: &Problem) -> R<MessageData> {
    with_goal_of(m, p, |m| {
        let mut alts = Vec::new();
        for alt in p.alts().iter() {
            alts.push(alt_to_message_data(m, alt)?);
        }
        let mut vars = Vec::new();
        for x in p.vars().iter() {
            let x_type = infer_type(m, x)?;
            vars.push(m!(x, ":(", x_type, ")"));
        }
        Ok(m!(
            "remaining variables: ",
            of_list(vars),
            "\nalternatives:",
            indent_d(join_sep(alts, MSG_LINE.get().clone())),
            "\nexamples:",
            examples_to_message_data(p.examples()),
            "\n"
        ))
    })
}

/// `counterExampleToMessageData cex`.
pub fn counter_example_to_message_data(cex: &List<Example>) -> MessageData {
    examples_to_message_data(cex)
}

/// `counterExamplesToMessageData cexs`.
pub fn counter_examples_to_message_data(cexs: &LArray<List<Example>>) -> MessageData {
    join_sep(
        cexs.iter().map(counter_example_to_message_data).collect(),
        MSG_LINE.get().clone(),
    )
}

/// `toPattern e`: the pattern an expression occurring as an argument of a `match` motive
/// application denotes.
pub fn to_pattern(m: &mut MetaM<'_>, e: &Expr) -> R<Pattern> {
    if let Some(t) = crate::data::vocab::expr3::inaccessible_q(e).get() {
        return Ok(Pattern::inaccessible(t.clone()));
    }
    if let Some(p) = crate::data::util::recognizers::array_lit_q(e).get() {
        let alpha = p.fst().clone();
        let mut pats = Vec::new();
        for lit in p.snd().iter() {
            pats.push(to_pattern(m, lit)?);
        }
        return Ok(Pattern::array_lit(alpha, list(pats)));
    }
    if let Some(e) = is_named_pattern_q(e) {
        let p = to_pattern(m, &get_arg(&e, 2))?;
        return match (get_arg(&e, 1).view(), get_arg(&e, 3).view()) {
            (ExprView::Fvar { fvar_id: x }, ExprView::Fvar { fvar_id: h }) => {
                Ok(Pattern::r#as(x.clone(), p, h.clone()))
            }
            _ => throw_error(
                m,
                m!("Unexpected occurrence of auxiliary declaration 'namedPattern'"),
            ),
        };
    }
    if is_match_value(m, e)? {
        return Ok(Pattern::val(e.clone()));
    }
    if is_fvar(e) {
        return Ok(Pattern::var(fvar_id_of(e)));
    }
    let new_e = whnf(m, e)?;
    if new_e != *e {
        return to_pattern(m, &new_e);
    }
    // `matchConstCtor e.getAppFn failK k`.
    let ctor = match get_app_fn(e).view() {
        ExprView::Const { decl_name, us } => match env_find(m, decl_name) {
            Some(info) => match info.view() {
                ConstantInfoView::CtorInfo { val } => Some((val.clone(), us.clone())),
                _ => None,
            },
            None => None,
        },
        _ => None,
    };
    let Some((v, us)) = ctor else {
        return throw_error(m, m!("Unexpected pattern", indent_expr(e)));
    };
    let args = get_app_args(e);
    let num_params = small(v.num_params());
    if args.len() != num_params + small(v.num_fields()) {
        return throw_error(m, m!("Unexpected pattern", indent_expr(e)));
    }
    let params = args[..num_params].to_vec();
    let mut fields = Vec::new();
    for a in &args[num_params..] {
        fields.push(to_pattern(m, a)?);
    }
    Ok(Pattern::ctor(
        v.to_constant_val().name().clone(),
        us,
        list(params),
        list(fields),
    ))
}

/// `isCongrEqnReservedNameSuffix s`: whether `s` is of the form `congr_eq_<idx>`.
pub fn is_congr_eqn_reserved_name_suffix(s: &str) -> bool {
    match s.strip_prefix("congr_eq_") {
        // `String.Slice.isNat`: digits, `_` only between digits.
        Some(rest) => {
            let mut last_was_digit = false;
            for c in rest.chars() {
                if c == '_' {
                    if !last_was_digit {
                        return false;
                    }
                    last_was_digit = false;
                } else if c.is_ascii_digit() {
                    last_was_digit = true;
                } else {
                    return false;
                }
            }
            last_was_digit
        }
        None => false,
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Match.Pattern.toMessageData")]
    pub fn pattern_to_message_data(p: Pattern) -> MessageData {
        super::pattern_to_message_data(&p)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Pattern.toExpr", boxed)]
    pub fn pattern_to_expr(m: &mut MetaM<'_>, p: Pattern, annotate: bool) -> R<Expr> {
        super::pattern_to_expr(m, &p, annotate)
    }
    /// `Pattern.toExpr.visit annotate p` (private): the recursion of `Pattern.toExpr`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Basic.0.Lean.Meta.Match.Pattern.toExpr.visit",
        boxed
    )]
    pub fn pattern_to_expr_visit(m: &mut MetaM<'_>, annotate: bool, p: Pattern) -> R<Expr> {
        super::pattern_to_expr(m, &p, annotate)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Pattern.applyFVarSubst")]
    pub fn pattern_apply_fvar_subst(s: FVarSubst, p: Pattern) -> Pattern {
        super::pattern_apply_fvar_subst(&s, &p)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Pattern.replaceFVarId")]
    pub fn pattern_replace_fvar_id(id: FVarId, v: Expr, p: Pattern) -> Pattern {
        super::pattern_replace_fvar_id(&id, &v, &p)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Pattern.hasExprMVar", boxed)]
    pub fn pattern_has_expr_mvar(p: &Pattern) -> bool {
        super::pattern_has_expr_mvar(p)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.instantiatePatternMVars", boxed)]
    pub fn instantiate_pattern_mvars(m: &mut MetaM<'_>, p: Pattern) -> R<Pattern> {
        super::instantiate_pattern_mvars(m, &p)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.instantiateAltLHSMVars", boxed)]
    pub fn instantiate_alt_lhs_mvars(m: &mut MetaM<'_>, lhs: AltLHS) -> R<AltLHS> {
        super::instantiate_alt_lhs_mvars(m, &lhs)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Alt.toMessageData", boxed)]
    pub fn alt_to_message_data(m: &mut MetaM<'_>, alt: Alt) -> R<MessageData> {
        super::alt_to_message_data(m, &alt)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Alt.applyFVarSubst")]
    pub fn alt_apply_fvar_subst(s: FVarSubst, alt: Alt) -> Alt {
        super::alt_apply_fvar_subst(&s, alt)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Alt.replaceFVarId")]
    pub fn alt_replace_fvar_id(id: FVarId, v: Expr, alt: Alt) -> Alt {
        super::alt_replace_fvar_id(&id, &v, alt)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Alt.isLocalDecl", boxed)]
    pub fn alt_is_local_decl(id: &FVarId, alt: &Alt) -> bool {
        super::alt_is_local_decl(id, alt)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Example.replaceFVarId", boxed)]
    pub fn example_replace_fvar_id(id: &FVarId, ex: &Example, e: Example) -> Example {
        super::example_replace_fvar_id(id, ex, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Example.applyFVarSubst", boxed)]
    pub fn example_apply_fvar_subst(s: &FVarSubst, e: Example) -> Example {
        super::example_apply_fvar_subst(s, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Example.varsToUnderscore")]
    pub fn example_vars_to_underscore(e: Example) -> Example {
        super::example_vars_to_underscore(&e)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Example.toMessageData")]
    pub fn example_to_message_data(e: Example) -> MessageData {
        super::example_to_message_data(&e)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.examplesToMessageData")]
    pub fn examples_to_message_data(cex: List<Example>) -> MessageData {
        super::examples_to_message_data(&cex)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.Problem.toMessageData", boxed)]
    pub fn problem_to_message_data(m: &mut MetaM<'_>, p: Problem) -> R<MessageData> {
        super::problem_to_message_data(m, &p)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.counterExampleToMessageData")]
    pub fn counter_example_to_message_data(cex: List<Example>) -> MessageData {
        super::counter_example_to_message_data(&cex)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.counterExamplesToMessageData")]
    pub fn counter_examples_to_message_data(cexs: LArray<List<Example>>) -> MessageData {
        super::counter_examples_to_message_data(&cexs)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.toPattern", boxed)]
    pub fn to_pattern(m: &mut MetaM<'_>, e: Expr) -> R<Pattern> {
        super::to_pattern(m, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.isCongrEqnReservedNameSuffix", boxed)]
    pub fn is_congr_eqn_reserved_name_suffix(s: LString) -> bool {
        super::is_congr_eqn_reserved_name_suffix(s.as_str())
    }
}

/// The closed terms of `Lean.Meta.Match.Basic` (spec 002 FR16), each built once and shared.
pub mod consts {
    use lean_obj::{LString, LeanLazy};

    static SUFFIX_BASE: LeanLazy<LString> = LeanLazy::new(|| LString::new("congr_eq"));
    static SUFFIX_BASE_PREFIX: LeanLazy<LString> =
        LeanLazy::new(|| LString::new(&format!("{}_", SUFFIX_BASE.get().as_str())));
    static SUFFIX_1: LeanLazy<LString> =
        LeanLazy::new(|| LString::new(&format!("{}1", SUFFIX_BASE_PREFIX.get().as_str())));

    /// `congrEqnThmSuffixBase := "congr_eq"`.
    #[lean_obj::lean_export(
        "Lean.Meta.Match.congrEqnThmSuffixBase",
        module = "Lean.Meta.Match.Basic"
    )]
    pub fn congr_eqn_thm_suffix_base() -> LString {
        SUFFIX_BASE.get().clone()
    }

    /// `congrEqnThmSuffixBasePrefix := congrEqnThmSuffixBase ++ "_"`.
    #[lean_obj::lean_export(
        "Lean.Meta.Match.congrEqnThmSuffixBasePrefix",
        module = "Lean.Meta.Match.Basic"
    )]
    pub fn congr_eqn_thm_suffix_base_prefix() -> LString {
        SUFFIX_BASE_PREFIX.get().clone()
    }

    /// `congrEqn1ThmSuffix := congrEqnThmSuffixBasePrefix ++ "1"`.
    #[lean_obj::lean_export("Lean.Meta.Match.congrEqn1ThmSuffix", module = "Lean.Meta.Match.Basic")]
    pub fn congr_eqn1_thm_suffix() -> LString {
        SUFFIX_1.get().clone()
    }
}

/// The entries of `withGoalOf` (its continuation a compiled `MetaM` action).
pub mod goal_entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Match.withGoalOf", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_goal_of(m: &mut MetaM<'_>, p: Problem, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        let x: lean_obj::closure::Closure = lean_obj::Value::from_obj(x);
        super::with_goal_of(m, &p, |m| {
            x.call(m, Vec::new())
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }
}
