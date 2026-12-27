//! Port of Lean v4.37.0's `src/Lean/Elab/BindersUtil.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): `expandOptType`, `getMatchAltsNumPatterns`, `expandMatchAlt`. The quotation-built
//! macros (`shouldExpandMatchAlt`, `expandMatchAlts?`, `clearInMatchAlt`, `clearInMatch`) stay
//! compiled.

use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{Syntax, SyntaxApi, SyntaxView, TSyntax, TSyntaxApi};

/// `stx[i]`.
pub(super) fn arg(stx: &Syntax, i: u64) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i))
}

/// `Syntax.setArg stx i arg`: a node with its `i`th argument replaced (anything else unchanged).
fn set_arg(stx: &Syntax, i: usize, a: Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Node { info, kind, args } if i < args.len() => {
            Syntax::node(info.clone(), kind.clone(), args.clone().set(i, a))
        }
        _ => stx.clone(),
    }
}

/// `expandOptType ref optType`: the type of an `optType` (`(" : " term)?`), or a hole at `ref`.
#[lean_obj::lean_export("Lean.Elab.Term.expandOptType", boxed)]
pub fn expand_opt_type(r#ref: &Syntax, opt_type: &Syntax) -> Syntax {
    if slean_init::core_data::init::meta::defs::syntax_is_none(opt_type) {
        slean_init::core_data::init::meta::defs::mk_hole(r#ref, false)
            .raw()
            .clone()
    } else {
        arg(&arg(opt_type, 0), 1)
    }
}

/// `getMatchAltsNumPatterns matchAlts`: the number of patterns of the first alternative.
#[lean_obj::lean_export("Lean.Elab.Term.getMatchAltsNumPatterns", boxed)]
pub fn get_match_alts_num_patterns(match_alts: &Syntax) -> Nat {
    let alt0 = arg(&arg(match_alts, 0), 0);
    let pats =
        slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(&arg(&alt0, 1), 0));
    Nat::from_u64(pats.len() as u64)
}

/// `expandMatchAlt stx`: `| 0 | 1 => rhs` as `| 0 => rhs` and `| 1 => rhs`.
#[lean_obj::lean_export("Lean.Elab.Term.expandMatchAlt")]
pub fn expand_match_alt(stx: TSyntax) -> LArray<TSyntax> {
    let patss = slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(stx.raw(), 1));
    if patss.len() <= 1 {
        return LArray::from_vec(vec![stx]);
    }
    LArray::from_vec(
        patss
            .iter()
            .map(|pats| {
                let alt = set_arg(
                    stx.raw(),
                    1,
                    slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
                        pats.clone(),
                    ])),
                );
                TSyntax::mk(alt)
            })
            .collect(),
    )
}

/// `shouldExpandMatchAlt alt`: whether the alternative `| p₁ | p₂ … => rhs` has several pattern
/// sequences.
#[lean_obj::lean_export("Lean.Elab.Term.shouldExpandMatchAlt", boxed)]
pub fn should_expand_match_alt(stx: TSyntax) -> bool {
    let raw = stx.raw();
    if !crate::elab::quot::is_of_kind(
        raw,
        &crate::elab::quot::name(&["Lean", "Parser", "Term", "matchAlt"]),
    ) {
        return false;
    }
    slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(raw, 1)).len() > 1
}

/// `expandMatchAlts?.expand alts` (private in Lean): the alternatives with each multi-pattern one
/// split (`expandMatchAlt`), or `none` when none needs it.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BindersUtil.0.Lean.Elab.Term.expandMatchAlts?.expand",
    boxed
)]
pub fn expand_match_alts_q_expand(
    alts: &LArray<TSyntax>,
    _ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::Option<LArray<TSyntax>>,
> {
    use lean_types::OptionApi as _;
    use lean_types::init::prelude::ResultApi as _;
    if !alts.iter().any(|a| should_expand_match_alt(a.clone())) {
        return lean_types::init::prelude::Result::ok(lean_types::Option::none(), st);
    }
    let mut out: Vec<TSyntax> = Vec::new();
    for a in alts.iter() {
        out.extend(expand_match_alt(a.clone()).iter().cloned());
    }
    lean_types::init::prelude::Result::ok(lean_types::Option::some(LArray::from_vec(out)), st)
}

/// `clearInMatchAlt alt vars`: the alternative's right-hand side wrapped in `clear% v;` for each
/// of `vars` (built unhygienically, without source info).
#[lean_obj::lean_export("Lean.Elab.Term.clearInMatchAlt", boxed)]
pub fn clear_in_match_alt(stx: TSyntax, vars: &LArray<TSyntax>) -> TSyntax {
    let raw = stx.raw().clone();
    let SyntaxView::Node { args, .. } = raw.view() else {
        return stx;
    };
    if args.len() <= 3 {
        return stx;
    }
    // `Unhygienic.run`: the reference is `Syntax.missing`.
    let info =
        slean_init::core_data::init::prelude::source_info_from_ref(&Syntax::missing(), false);
    let kind = crate::elab::quot::name(&["Lean", "Parser", "Term", "clear"]);
    let mut rhs = args
        .get(3)
        .cloned()
        .expect("an alternative's right-hand side");
    for v in vars.iter() {
        rhs = Syntax::node(
            info.clone(),
            kind.clone(),
            LArray::from_vec(vec![
                Syntax::atom(info.clone(), lean_obj::LString::new("clear%")),
                v.raw().clone(),
                Syntax::atom(info.clone(), lean_obj::LString::new(";")),
                rhs,
            ]),
        );
    }
    TSyntax::mk(set_arg(&raw, 3, rhs))
}

/// `clearInMatch stx vars`: the `match` with `clear% v;` for each of `vars` in front of every
/// alternative's right-hand side (rebuilt as Lean's quotation does: atoms and nodes take the
/// macro reference's synthetic info).
#[lean_obj::lean_export("Lean.Elab.Term.clearInMatch", boxed)]
pub fn clear_in_match(
    stx: Syntax,
    vars: &LArray<TSyntax>,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use lean_types::init::prelude::ResultApi as _;
    let ok = |s: Syntax, st| lean_types::init::prelude::Result::ok(s, st);
    if vars.is_empty() {
        return ok(stx, st);
    }
    let q = |xs: &[&str]| crate::elab::quot::name(xs);
    let kind: &[&str] = &["Lean", "Parser", "Term", "match"];
    if !crate::elab::quot::is_of_kind(&stx, &q(kind)) {
        return ok(stx, st);
    }
    let Some(gen_q) = opt_arg(&stx, 1) else {
        return ok(stx, st);
    };
    let Some(motive) = opt_arg(&stx, 2) else {
        return ok(stx, st);
    };
    let alts_stx = arg(&stx, 5);
    if !crate::elab::quot::is_of_kind(&alts_stx, &q(&["Lean", "Parser", "Term", "matchAlts"])) {
        return ok(stx, st);
    }
    let alts: Vec<Syntax> =
        slean_init::core_data::init::prelude::syntax_get_args(&arg(&alts_stx, 0))
            .iter()
            .map(|a| {
                clear_in_match_alt(TSyntax::mk(a.clone()), vars)
                    .raw()
                    .clone()
            })
            .collect();
    let discrs = slean_init::core_data::init::prelude::syntax_get_args(&arg(&stx, 3));
    ok(
        build_match(ctx, kind, None, gen_q, motive, &discrs, alts),
        st,
    )
}

/// `$[$x]?` at argument `i`: `Some(None)` for an empty null node, `Some(Some(x))` for a null node
/// of one argument, `None` when the quotation pattern does not match.
fn opt_arg(stx: &Syntax, i: u64) -> Option<Option<Syntax>> {
    let a = arg(stx, i);
    if slean_init::core_data::init::meta::defs::syntax_is_none(&a) {
        Some(None)
    } else if slean_init::core_data::init::prelude::syntax_matches_null(
        a.clone(),
        &Nat::from_u64(1),
    ) {
        Some(Some(arg(&a, 0)))
    } else {
        None
    }
}

/// `match $[$dep]? $[$gen]? $[$motive]? $discrs,* with $alts:matchAlt*` as its quotation builds
/// it (`dep` only for the `doElem` form), every atom and node with the macro reference's info.
fn build_match(
    ctx: &lean_types::init::prelude::Context,
    kind: &[&str],
    dep: Option<Option<Syntax>>,
    gen_q: Option<Syntax>,
    motive: Option<Syntax>,
    discrs: &LArray<Syntax>,
    alts: Vec<Syntax>,
) -> Syntax {
    use lean_types::init::prelude::ContextApi as _;
    let q = |xs: &[&str]| crate::elab::quot::name(xs);
    let info = slean_init::core_data::init::prelude::source_info_from_ref(ctx.r#ref(), false);
    let null = q(&["null"]);
    let node = |kind: &lean_types::init::prelude::Name, args: Vec<Syntax>| {
        Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
    };
    let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
    let mut args = vec![atom("match")];
    if let Some(dep) = dep {
        args.push(node(&null, dep.into_iter().collect()));
    }
    args.push(node(&null, gen_q.into_iter().collect()));
    args.push(node(&null, motive.into_iter().collect()));
    args.push(node(&null, discrs.iter().cloned().collect()));
    args.push(atom("with"));
    args.push(node(
        &q(&["Lean", "Parser", "Term", "matchAlts"]),
        vec![node(&null, alts)],
    ));
    node(&q(kind), args)
}

/// `expandMatchAlts? stx`: a `match` term or `do` element whose multi-pattern alternatives are
/// split, or `none` when none needs it.
#[lean_obj::lean_export("Lean.Elab.Term.expandMatchAlts?", boxed)]
pub fn expand_match_alts_q(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::Option<Syntax>,
> {
    use lean_types::OptionApi as _;
    use lean_types::init::prelude::ResultApi as _;
    let none = |st| lean_types::init::prelude::Result::ok(lean_types::Option::none(), st);
    let q = |xs: &[&str]| crate::elab::quot::name(xs);
    let matchalts = q(&["Lean", "Parser", "Term", "matchAlts"]);
    let term_kind: &[&str] = &["Lean", "Parser", "Term", "match"];
    let do_kind: &[&str] = &["Lean", "Parser", "Term", "doMatch"];
    let (is_do, first) = if crate::elab::quot::is_of_kind(&stx, &q(term_kind)) {
        (false, 1)
    } else if crate::elab::quot::is_of_kind(&stx, &q(do_kind)) {
        (true, 2)
    } else {
        return none(st);
    };
    let dep = if is_do {
        match opt_arg(&stx, 1) {
            Some(d) => Some(d),
            None => return none(st),
        }
    } else {
        None
    };
    let Some(gen_q) = opt_arg(&stx, first) else {
        return none(st);
    };
    let Some(motive) = opt_arg(&stx, first + 1) else {
        return none(st);
    };
    let alts_stx = arg(&stx, first + 4);
    if !crate::elab::quot::is_of_kind(&alts_stx, &matchalts) {
        return none(st);
    }
    let alts: LArray<TSyntax> = LArray::from_vec(
        slean_init::core_data::init::prelude::syntax_get_args(&arg(&alts_stx, 0))
            .iter()
            .map(|a| TSyntax::mk(a.clone()))
            .collect(),
    );
    let r = expand_match_alts_q_expand(&alts, ctx, st);
    let (alts, st) = match r.view() {
        lean_types::init::prelude::ResultView::Ok { a0, a1 } => (a0.get().cloned(), a1.clone()),
        _ => unreachable!("expand does not fail"),
    };
    let Some(alts) = alts else { return none(st) };
    let discrs = slean_init::core_data::init::prelude::syntax_get_args(&arg(&stx, first + 2));
    let alts: Vec<Syntax> = alts.iter().map(|a| a.raw().clone()).collect();
    let r = build_match(
        ctx,
        if is_do { do_kind } else { term_kind },
        dep,
        gen_q,
        motive,
        &discrs,
        alts,
    );
    lean_types::init::prelude::Result::ok(lean_types::Option::some(r), st)
}
