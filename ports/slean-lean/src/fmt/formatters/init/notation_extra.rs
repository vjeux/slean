//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/NotationExtra.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::{
    fmt_alts_tactic, fmt_binder, fmt_decl_with_decl_modifiers, fmt_declaration_signature,
};
use crate::fmt::formatters::lean::parser::term::fmt_set_notation_like;
use crate::fmt::formatters::prelude::*;
use lean_obj::LArray;
use lean_types::lean::fmt::fmt_m::attribute::{
    QuantifierBinders, QuantifierBindersApi as _, QuantifierComponents,
    QuantifierComponentsApi as _, QuantifierHeadComponents, QuantifierHeadComponentsApi as _,
};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use slean_rt::containers::hash_set::HashSetExt as _;

crate::static_name! {
    K_TERM_MATCHES = "Lean.term_Matches_|";
    K_UNBRACKETED_EXPLICIT_BINDERS = "Lean.unbracketedExplicitBinders";
    K_BRACKETED_EXPLICIT_BINDERS = "Lean.bracketedExplicitBinders";
    K_EXPLICIT_BINDERS = "Lean.explicitBinders";
    K_EXISTS = "term∃_,_";
    K_EXISTS_KEYWORD = "termExists_,_";
    K_SIGMA = "termΣ_,_";
    K_PSIGMA = "termΣ'_,_";
    K_TIMES = "term_×_";
    K_SIGMA_TIMES = "term_×__1";
    K_TIMES_PRIME = "term_×'_";
    K_PSIGMA_TIMES = "term_×'__1";
    K_SET_NOTATION = "term{_}";
    K_UNIF_CONSTRAINT = "Lean.unifConstraint";
    K_UNIF_HINT = "Lean.command__Unif_hint____Where_|_-⊢__";
    K_CLASS_ABBREV = "Lean.Parser.Command.classAbbrev";
    K_FUNEXT = "tacticFunext___";
    K_CDOT = "Lean.cdot";
    K_CDOT_TK = "Lean.cdotTk";
    K_SOLVE = "Lean.solveTactic";
    K_CALC_FIRST_STEP = "Lean.calcFirstStep";
    K_CALC_STEP = "Lean.calcStep";
    K_CALC_STEPS = "Lean.calcSteps";
    K_CALC = "Lean.calc";
    K_CALC_TACTIC = "Lean.calcTactic";
    K_CONV_CALC = "Lean.convCalc_";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_ATTR_KIND = "Lean.Parser.Term.attrKind";
    K_DECL_MODIFIERS = "Lean.Parser.Command.declModifiers";
    K_DECL_ID = "Lean.Parser.Command.declId";
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
    K_IDENT = "ident";
    K_GROUP = "group";
}

/// `Lean.Syntax.TSepArray.ofElemsAndSeps`: each element followed by its separator, or by an empty
/// null node when it has none.
fn of_elems_and_seps(elems: &[Syntax], seps: &[Option<Syntax>], _sep: &str) -> Vec<Syntax> {
    elems
        .iter()
        .zip(seps)
        .flat_map(|(elem, sep)| {
            let sep = sep.clone().unwrap_or_else(|| {
                slean_init::core_data::init::prelude::mk_null_node(LArray::new())
            });
            [elem.clone(), sep]
        })
        .collect()
}

/// `docs[i]!`: the element, or, out of bounds, the runtime's panic and the default `TaggedDoc`.
fn get_bang(docs: &[TaggedDoc], i: usize) -> TaggedDoc {
    docs.get(i).cloned().unwrap_or_else(|| {
        crate::compiler_ir::array_get_bang_out_of_bounds(
            <TaggedDoc as lean_types::derive::Inhabited>::default_value(),
        )
    })
}

/// `$[$elem:k $[,%$sepTk]?]*` at argument `i`: each element of kind `k` (unchecked if `None`)
/// and its optional separator.
fn elems_with_opt_seps(
    stx: &Syntax,
    i: usize,
    k: Option<&Name>,
) -> R<(Vec<Syntax>, Vec<Option<Syntax>>)> {
    let (mut elems, mut seps) = (Vec::new(), Vec::new());
    for g in args(&arg(stx, i)) {
        check(is_of_kind(&g, K_GROUP.get()))?;
        let elem = match k {
            Some(k) => arg_of(&g, 0, k)?,
            None => arg(&g, 0),
        };
        elems.push(elem);
        seps.push(opt_of(&g, 1, None)?);
    }
    Ok((elems, seps))
}

#[lean_obj::builtin_fmt(
    "Lean.term_Matches_|",
    decl = "Lean.Fmt.fmtTermMatches",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:31"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTermMatches", boxed)]
pub fn fmt_term_matches(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TERM_MATCHES.get()))?;
        let lhs = fmt(m, arg(&stx, 0))?;
        let matches_tk = fmt(m, arg(&stx, 1))?;
        let pats = fmt_tsep_array(m, &args(&arg(&stx, 2)))?;
        let pats = pats.elems_and_seps;
        if pats.len() == 1 {
            return Ok(l::keyword_separated(
                lhs,
                matches_tk,
                pats[0].clone(),
                l::KeywordSeparatedFormat::default(),
            ));
        }
        let primary_pat = p::nested(get_bang(&pats, 0));
        let secondary_pats = fmt_secondary_pats(pats.get(1..).unwrap_or_default());
        let matches_block = p::maybe_flattened(p::one_of(&[
            p::combine(vec![
                p::Component::with_sep_after(Some(matches_tk.clone()), p::Sep::plain(p::space())),
                p::Component::with_sep_after(
                    Some(p::flattened(primary_pat.clone())),
                    p::Sep::wrapped(p::nl(), p::nested),
                ),
                p::Component::some(secondary_pats.clone()),
            ]),
            p::combine(vec![
                p::Component::with_sep_after(Some(matches_tk), p::Sep::wrapped(p::nl(), p::nested)),
                p::Component::with_sep_after(Some(primary_pat), p::Sep::plain(p::nl())),
                p::Component::some(secondary_pats),
            ]),
        ]));
        Ok(l::spaced_atomic(&[p::hard_nested(lhs), matches_block]))
    })
}

/// `fmtTermMatches.fmtSecondaryPats`: each `| pat` on a line of its own.
fn fmt_secondary_pats(secondary_pats: &[TaggedDoc]) -> TaggedDoc {
    let mut lines = Vec::new();
    let mut i = 0;
    while i < secondary_pats.len() {
        let sep = get_bang(secondary_pats, i);
        let pat = get_bang(secondary_pats, i + 1);
        lines.push(p::nested(l::soft_spaced_atomic(&[sep, pat])));
        i += 2;
    }
    p::combine(
        lines
            .into_iter()
            .map(|line| p::Component::with_sep_after(Some(line), p::Sep::plain(p::nl())))
            .collect(),
    )
}

#[lean_obj::builtin_fmt(
    "Lean.unbracketedExplicitBinders",
    decl = "Lean.Fmt.fmtUnbracketedExplicitBinders",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:70"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUnbracketedExplicitBinders", boxed)]
pub fn fmt_unbracketed_explicit_binders(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UNBRACKETED_EXPLICIT_BINDERS.get()))?;
        let (type_ascription_tk, type_) = match opt_group(&stx, 1, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        fmt_binder(
            m,
            &[],
            &args(&arg(&stx, 0)),
            &[],
            type_ascription_tk,
            type_,
            None,
            &[],
            l::SignatureKind::Local {
                respect_pseudo_alignment: false,
            },
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.bracketedExplicitBinders",
    decl = "Lean.Fmt.fmtBracketedExplicitBinders",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:76"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBracketedExplicitBinders", boxed)]
pub fn fmt_bracketed_explicit_binders(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BRACKETED_EXPLICIT_BINDERS.get()))?;
        fmt_binder(
            m,
            &[arg(&stx, 0)],
            &args(&arg(&stx, 1)),
            &[],
            Some(arg(&stx, 2)),
            Some(arg(&stx, 3)),
            None,
            &[arg(&stx, 4)],
            l::SignatureKind::Local {
                respect_pseudo_alignment: false,
            },
        )
    })
}

/// `explicitBindersToGroup`: the binders of an `explicitBinders` node, as one binder group.
pub fn explicit_binders_to_group(bs: Syntax) -> Vec<Syntax> {
    if !is_of_kind(&bs, K_EXPLICIT_BINDERS.get()) {
        return Vec::new();
    }
    let b = arg(&bs, 0);
    if is_of_kind(&b, K_UNBRACKETED_EXPLICIT_BINDERS.get()) {
        return vec![b];
    }
    let bs = args(&b);
    if bs
        .iter()
        .all(|b| is_of_kind(b, K_BRACKETED_EXPLICIT_BINDERS.get()))
    {
        bs
    } else {
        Vec::new()
    }
}

/// `quantifier%$tk $bs:explicitBinders ,%$commaTk $body:term` of kind `kind`: its components, the
/// binders one group (`fmtExists` and its siblings here and in `Std.Internal.Order.Basic`).
pub(crate) fn explicit_binders_quantifier(
    stx: &Syntax,
    kind: &Name,
) -> lean_types::Option<QuantifierComponents> {
    use lean_types::OptionApi as _;
    let bs = arg(stx, 1);
    if !is_of_kind(stx, kind) || !is_of_kind(&bs, K_EXPLICIT_BINDERS.get()) {
        return lean_types::Option::none();
    }
    let group = LArray::from_vec(explicit_binders_to_group(bs));
    let binders = QuantifierBinders::binders(LArray::from_vec(vec![LArray::from_vec(vec![group])]));
    let head = QuantifierHeadComponents::mk(
        arg(stx, 0),
        binders,
        lean_types::Option::none(),
        lean_types::Option::none(),
        arg(stx, 2),
    );
    lean_types::Option::some(QuantifierComponents::mk(head, arg(stx, 3)))
}

#[lean_obj::builtin_quantifier_fmt(
    "term∃_,_",
    decl = "Lean.Fmt.fmtExists",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:88"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExists", boxed)]
pub fn fmt_exists(stx: Syntax) -> lean_types::Option<QuantifierComponents> {
    explicit_binders_quantifier(&stx, K_EXISTS.get())
}

#[lean_obj::builtin_quantifier_fmt(
    "termExists_,_",
    decl = "Lean.Fmt.fmtExistsKeyword",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:101"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExistsKeyword", boxed)]
pub fn fmt_exists_keyword(stx: Syntax) -> lean_types::Option<QuantifierComponents> {
    explicit_binders_quantifier(&stx, K_EXISTS_KEYWORD.get())
}

#[lean_obj::builtin_quantifier_fmt(
    "termΣ_,_",
    decl = "Lean.Fmt.fmtSigma",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:114"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSigma", boxed)]
pub fn fmt_sigma(stx: Syntax) -> lean_types::Option<QuantifierComponents> {
    explicit_binders_quantifier(&stx, K_SIGMA.get())
}

#[lean_obj::builtin_quantifier_fmt(
    "termΣ'_,_",
    decl = "Lean.Fmt.fmtPSigma",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:127"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPSigma", boxed)]
pub fn fmt_p_sigma(stx: Syntax) -> lean_types::Option<QuantifierComponents> {
    explicit_binders_quantifier(&stx, K_PSIGMA.get())
}

/// A dense `Fmt.InfixOperation` of `precs` whose chains continue with the operator `kind`.
fn chain_extending_infix(precs: (u64, u64, u64), kind: &Name) -> InfixOperation {
    let kinds = <HashSet<Name>>::empty().insert(kind.clone());
    infix_operation(false, Some(precs)).with_extended_chain_kinds(kinds)
}

#[lean_obj::builtin_infix_fmt(
    "term_×_",
    decl = "Lean.Fmt.fmtTimes",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:140"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTimes", module = "Lean.Fmt.Formatters.Init.NotationExtra")]
pub fn fmt_times() -> InfixOperation {
    chain_extending_infix((35, 36, 35), K_SIGMA_TIMES.get())
}

#[lean_obj::builtin_infix_fmt(
    "term_×__1",
    decl = "Lean.Fmt.fmtSigmaTimes",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:147"
)]
#[lean_obj::lean_export(
    "Lean.Fmt.fmtSigmaTimes",
    module = "Lean.Fmt.Formatters.Init.NotationExtra"
)]
pub fn fmt_sigma_times() -> InfixOperation {
    chain_extending_infix((35, 0, 35), K_TIMES.get())
}

#[lean_obj::builtin_infix_fmt(
    "term_×'_",
    decl = "Lean.Fmt.fmtTimes'",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:154"
)]
#[lean_obj::lean_export(
    "Lean.Fmt.fmtTimes'",
    module = "Lean.Fmt.Formatters.Init.NotationExtra"
)]
pub fn fmt_times_prime() -> InfixOperation {
    chain_extending_infix((35, 36, 35), K_PSIGMA_TIMES.get())
}

#[lean_obj::builtin_infix_fmt(
    "term_×'__1",
    decl = "Lean.Fmt.fmtPSigmaTimes",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:161"
)]
#[lean_obj::lean_export(
    "Lean.Fmt.fmtPSigmaTimes",
    module = "Lean.Fmt.Formatters.Init.NotationExtra"
)]
pub fn fmt_p_sigma_times() -> InfixOperation {
    chain_extending_infix((35, 0, 35), K_TIMES_PRIME.get())
}

#[lean_obj::builtin_fmt(
    "term{_}",
    decl = "Lean.Fmt.fmtSetNotation",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:168"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSetNotation", boxed)]
pub fn fmt_set_notation(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SET_NOTATION.get()))?;
        fmt_set_notation_like(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2))
    })
}

#[lean_obj::builtin_infix_fmt(
    "Lean.unifConstraint",
    decl = "Lean.Fmt.fmtUnifConstraint",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:173"
)]
#[lean_obj::lean_export(
    "Lean.Fmt.fmtUnifConstraint",
    module = "Lean.Fmt.Formatters.Init.NotationExtra"
)]
pub fn fmt_unif_constraint() -> InfixOperation {
    infix_operation(true, Some((0, 0, 0)))
}

#[lean_obj::builtin_fmt(
    "Lean.command__Unif_hint____Where_|_-⊢__",
    decl = "Lean.Fmt.fmtUnifHint",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:179"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUnifHint", boxed)]
pub fn fmt_unif_hint(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UNIF_HINT.get()))?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let attr_kind = arg_of(&stx, 1, K_ATTR_KIND.get())?;
        let decl_id = opt_of(&stx, 3, Some(K_IDENT.get()))?;
        let (constraints, comma_tks) = elems_with_opt_seps(&stx, 6, Some(K_UNIF_CONSTRAINT.get()))?;
        let rhs = arg_of(&stx, 8, K_UNIF_CONSTRAINT.get())?;
        let doc_comment = fmt_opt(m, doc_comment)?;
        let signature = fmt_declaration_signature(
            m,
            &[attr_kind, arg(&stx, 2)],
            None,
            decl_id,
            &args(&arg(&stx, 4)),
            None,
            None,
        )?;
        let where_tk = fmt(m, arg(&stx, 5))?;
        let constraints = of_elems_and_seps(&constraints, &comma_tks, ",");
        let constraints = fmt_tsep_array(m, &constraints)?;
        let vdash = fmt_atomic(m, arg(&stx, 7))?;
        let rhs = fmt(m, rhs)?;
        let constraints = l::sep_lines(",", constraints, false);
        let body = l::horizontal_or_vertical(&[constraints, vdash, rhs], true);
        let main_decl = l::where_declaration(signature, where_tk, body);
        Ok(l::lines(&[doc_comment, main_decl]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.classAbbrev",
    decl = "Lean.Fmt.fmtClassAbbrev",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:200"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtClassAbbrev", boxed)]
pub fn fmt_class_abbrev(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CLASS_ABBREV.get()))?;
        let mods = arg_of(&stx, 0, K_DECL_MODIFIERS.get())?;
        let decl_id = arg_of(&stx, 3, K_DECL_ID.get())?;
        let (type_ascription_tk, type_) = match opt_group(&stx, 5, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        let (parents, comma_tks) = elems_with_opt_seps(&stx, 7, None)?;
        let signature = fmt_declaration_signature(
            m,
            &[arg(&stx, 1), arg(&stx, 2)],
            None,
            Some(decl_id),
            &args(&arg(&stx, 4)),
            type_ascription_tk,
            type_,
        )?;
        let colon_eq_tk = fmt(m, arg(&stx, 6))?;
        let parents = of_elems_and_seps(&parents, &comma_tks, ",");
        let parents = fmt_tsep_array(m, &parents)?;
        let parents = l::sep_fill(",", parents);
        let decl = l::assignment_declaration(signature, colon_eq_tk, parents, false);
        fmt_decl_with_decl_modifiers(m, mods, decl)
    })
}

#[lean_obj::builtin_fmt(
    "tacticFunext___",
    decl = "Lean.Fmt.fmtFunext",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:216"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtFunext", boxed)]
pub fn fmt_funext(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FUNEXT.get()))?;
        let funext_tk = fmt(m, arg(&stx, 0))?;
        let args_ = fmt_array(m, &args(&arg(&stx, 1)))?;
        let mut terms = vec![funext_tk];
        terms.extend(args_);
        let format = l::PseudoApplicationFormat {
            parenthesize: true,
            ..Default::default()
        };
        Ok(l::pseudo_application(&terms, format))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.cdot",
    decl = "Lean.Fmt.fmtCdotTactic",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:224"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCdotTactic", boxed)]
pub fn fmt_cdot_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CDOT.get()))?;
        // `·` is a `cdotTk` node, which also matches the ASCII `.` spelling.
        let cdot = arg_of(&stx, 0, K_CDOT_TK.get())?;
        let tactic_seq = arg_of(&stx, 1, K_TACTIC_SEQ.get())?;
        let cdot_tk = fmt(m, arg(&cdot, 0))?;
        // `tacticSeqIndentGt` formats with its own `withPosition`, so the first tactic stays on the
        // `·` line and subsequent tactics align below it.
        let tactic_seq = fmt(m, tactic_seq)?;
        Ok(p::pseudo_aligned(
            p::nested(l::soft_spaced_atomic(&[cdot_tk, tactic_seq])),
            false,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.solveTactic",
    decl = "Lean.Fmt.fmtSolve",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:235"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSolve", boxed)]
pub fn fmt_solve(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SOLVE.get()))?;
        let (mut bar_tks, mut tactic_seqs) = (Vec::new(), Vec::new());
        for alt in args(&arg(&stx, 1)) {
            check(is_of_kind(&alt, K_GROUP.get()))?;
            bar_tks.push(arg(&alt, 0));
            tactic_seqs.push(arg_of(&alt, 1, K_TACTIC_SEQ.get())?);
        }
        fmt_alts_tactic(m, arg(&stx, 0), &bar_tks, &tactic_seqs)
    })
}

/// `fmtCalcStepLike`: `pred := proof`, a short proof after the relation when it fits.
pub fn fmt_calc_step_like(
    m: &mut FmtM<'_>,
    pred: Syntax,
    colon_eq_tk: Option<Syntax>,
    proof: Option<Syntax>,
) -> R<TaggedDoc> {
    let colon_eq_tk = fmt_opt(m, colon_eq_tk)?;
    let proof = fmt_opt(m, proof)?;
    if p::is_always_empty(&colon_eq_tk) || p::is_always_empty(&proof) {
        return fmt(m, pred);
    }
    if args(&pred).len() != 3 {
        let pred = fmt(m, pred)?;
        return Ok(l::assignment_declaration(pred, colon_eq_tk, proof, false));
    }
    let lhs = fmt(m, arg(&pred, 0))?;
    let op = fmt(m, arg(&pred, 1))?;
    let rhs = fmt(m, arg(&pred, 2))?;
    let aligned_operators = l::InfixOperatorFormat::Sparse {
        hard_nested_first_operand: true,
        trailing_operator: false,
        spacing: true,
        aligned_operators: true,
        separate_final_operand: false,
    };
    let short_proof_pred = l::infix_operator(
        &[lhs.clone(), op.clone(), p::flattened(rhs.clone())],
        aligned_operators,
    );
    let short_proof_variant = p::combine(vec![
        p::Component::with_sep_after(Some(short_proof_pred), p::Sep::plain(p::space())),
        p::Component::with_sep_after(Some(colon_eq_tk.clone()), p::Sep::plain(p::space())),
        p::Component::some(p::flattened(proof.clone())),
    ]);
    let long_proof_pred = l::infix_operator(&[lhs, op, rhs], l::InfixOperatorFormat::sparse());
    let long_proof_variant = l::assignment_declaration(long_proof_pred, colon_eq_tk, proof, false);
    Ok(p::fallback_on_overflow(
        short_proof_variant,
        long_proof_variant,
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.calcFirstStep",
    decl = "Lean.Fmt.fmtCalcFirstStep",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:268"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCalcFirstStep", boxed)]
pub fn fmt_calc_first_step(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CALC_FIRST_STEP.get()))?;
        let (colon_eq_tk, proof) = match opt_group(&stx, 1, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        fmt_calc_step_like(m, arg(&stx, 0), colon_eq_tk, proof)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.calcStep",
    decl = "Lean.Fmt.fmtCalcStep",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:274"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCalcStep", boxed)]
pub fn fmt_calc_step(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CALC_STEP.get()))?;
        fmt_calc_step_like(m, arg(&stx, 0), Some(arg(&stx, 1)), Some(arg(&stx, 2)))
    })
}

/// `fmtCalcSteps`: the first step, then the others.
pub fn fmt_calc_steps(m: &mut FmtM<'_>, calc_steps: Syntax) -> R<Vec<TaggedDoc>> {
    let first_step = fmt(m, p::get_stx_arg_bang(&calc_steps, 0)?)?;
    let other_steps = fmt_array(m, &args(&p::get_stx_arg_bang(&calc_steps, 1)?))?;
    let mut steps = vec![first_step];
    steps.extend(other_steps);
    Ok(steps)
}

/// `fmtCalc`: `calc` followed by its steps, aligned.
pub fn fmt_calc(m: &mut FmtM<'_>, calc_tk: Syntax, calc_steps: Syntax) -> R<TaggedDoc> {
    let calc_tk = fmt(m, calc_tk)?;
    let calc_steps = fmt_calc_steps(m, calc_steps)?;
    Ok(l::keyword_prefixed_seq(
        calc_tk,
        p::with_position(l::lines(&calc_steps)),
        l::KeywordPrefixedSeqFormat::NonSticky,
    ))
}

/// `calc%$calcTk $steps:calcSteps`, after its kind check.
fn calc_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let steps = arg_of(stx, 1, K_CALC_STEPS.get())?;
    fmt_calc(m, arg(stx, 0), steps)
}

#[lean_obj::builtin_fmt(
    "Lean.calc",
    decl = "Lean.Fmt.fmtCalcTerm",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:290"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCalcTerm", boxed)]
pub fn fmt_calc_term(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CALC.get()))?;
        calc_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.calcTactic",
    decl = "Lean.Fmt.fmtCalcTactic",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:295"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCalcTactic", boxed)]
pub fn fmt_calc_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CALC_TACTIC.get()))?;
        calc_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.convCalc_",
    decl = "Lean.Fmt.fmtConvCalc",
    lean_src = "Lean/Fmt/Formatters/Init/NotationExtra.lean:300"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConvCalc", boxed)]
pub fn fmt_conv_calc(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONV_CALC.get()))?;
        calc_like(m, &stx)
    })
}
