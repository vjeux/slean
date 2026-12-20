//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/FmtM/CommonFormatters.lean`
//! (Copyright Lean FRO, Apache 2.0): shared formatter helpers used across all 166 leaf
//! `Lean.Fmt.Formatters.*` modules (`fmtAppLike`, `fmtSeq`, `fmtArrayLit`, `groupBinders`,
//! `fmtBinders`, `fmtBinder`, `fmtNamedArgumentTerm`, `fmtDeclWithModifiers`,
//! `fmtAssignmentDeclaration`, `fmtMatchDeclaration`, `fmtWhereDeclaration`,
//! `fmtInductiveLike`, `fmtStructureLike`, `fmtSimpLike`, `fmtRwLike`, etc.).

#![forbid(unsafe_code)]

use crate::fmt::attribute::propagates_rhs_stickiness;
use crate::fmt::basic::{
    TrailingGroup, fmt, fmt_array, fmt_opt, fmt_sep_array,
    fmt_trailing_with_retained_newlines_and_comments, fmt_tsep_array,
    fmt_tsep_array_trailing_groups,
};
use crate::fmt::error::{R, partial_formatter};
use crate::fmt::layouts::{
    self, ApplicationFormat, ArrayLitFormat, Block, BlocksFormat, BracketFormat,
    KeywordPrefixedSepFillFormat, KeywordPrefixedSeqFormat, PseudoApplicationFormat,
    SepArrayFormat, SignatureKind, TrailingSep,
};
use crate::fmt::primitives::{
    self as p, Component, Sep, SepArray, combine, empty, fallback_on_overflow, flattened,
    get_pseudo_aligned_q, get_pseudo_dedented_q, get_sticky_q, hard_nested, is_atomic,
    is_bracketed, join, mk_self_delimited, needs_app_brackets, nested, nl, one_of,
    propagate_stickyness, pseudo_aligned, space, sticky, with_position,
};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{
    Name, SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _, SyntaxView, TSyntax,
    TSyntaxApi as _,
};
use lean_types::lean::fmt::fmt_m::attribute::{FmtContextApi as _, TaggedDoc, TaggedDocApi as _};
use lean_types::lean::fmt::fmt_m::primitives::{
    PseudoDedentedApi as _, StickyApi as _, StickynessKind,
};
use lean_types::monad::FmtM;
use std::collections::{BTreeSet, HashMap};

crate::static_name! {
    N_NULL = "null";
    N_TERM_FUN = "Lean.Parser.Term.fun";
    N_TERM_PAREN = "Lean.Parser.Term.paren";
    N_TERM_NAMED_ARG = "Lean.Parser.Term.namedArgument";
    N_TERM_PROJ = "Lean.Parser.Term.proj";
    N_TERM_HOLE = "Lean.Parser.Term.hole";
    N_TERM_EXPLICIT_BINDER = "Lean.Parser.Term.explicitBinder";
    N_TERM_IMPLICIT_BINDER = "Lean.Parser.Term.implicitBinder";
    N_TERM_STRICT_IMPLICIT_BINDER = "Lean.Parser.Term.strictImplicitBinder";
    N_TERM_INST_BINDER = "Lean.Parser.Term.instBinder";
    N_TERM_BINDER_TACTIC = "Lean.Parser.Term.binderTactic";
    N_TERM_BINDER_DEFAULT = "Lean.Parser.Term.binderDefault";
    N_TERM_ATTRIBUTES = "Lean.Parser.Term.attributes";
    N_TERM_ATTR_INSTANCE = "Lean.Parser.Term.attrInstance";
    N_CMD_DECL_MODIFIERS = "Lean.Parser.Command.declModifiers";
    N_CMD_DOC_COMMENT = "Lean.Parser.Command.docComment";
    N_CMD_PROTECTED = "Lean.Parser.Command.protected";
    N_CMD_UNSAFE = "Lean.Parser.Command.unsafe";
    N_CMD_EXTENDS = "Lean.Parser.Command.extends";
    N_TACTIC_OPT_CONFIG = "Lean.Parser.Tactic.optConfig";
}

fn is_k(stx: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
}

fn get_args(stx: &Syntax) -> Vec<Syntax> {
    slean_init::core_data::init::prelude::syntax_get_args(stx)
        .iter()
        .cloned()
        .collect()
}

fn get_arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i as u64))
}

fn opt_arg(stx: &Syntax) -> Option<Syntax> {
    let args = get_args(stx);
    if args.is_empty() {
        None
    } else {
        Some(args[0].clone())
    }
}

/// `$[$x:k]?` at argument `i` of `stx` in a quotation pattern: an empty null node is `none`;
/// anything else must be a one-child null node whose child has kind `k`, when given.
fn quot_opt(stx: &Syntax, i: usize, kind: Option<&Name>) -> R<Option<Syntax>> {
    let n = get_arg(stx, i);
    if crate::elab::quot::is_none(&n) {
        return Ok(None);
    }
    if !crate::elab::quot::matches_null(&n, 1) {
        return Err(partial_formatter());
    }
    let x = get_arg(&n, 0);
    if kind.is_some_and(|k| !crate::elab::quot::is_of_kind(&x, k)) {
        return Err(partial_formatter());
    }
    Ok(Some(x))
}

fn mk_null_node(args: Vec<Syntax>) -> Syntax {
    Syntax::node(
        SourceInfo::none(),
        N_NULL.get().clone(),
        LArray::from_vec(args),
    )
}

// ---- Projection & Application helpers ----

pub fn fmt_proj_like(lhs: TaggedDoc, dot_tk: TaggedDoc, field: TaggedDoc) -> TaggedDoc {
    let is_lhs_aligned = layouts::is_aligned(lhs.doc());
    let lhs_pa = get_pseudo_aligned_q(&lhs);
    let mut doc = if is_atomic(&field) {
        let dot = dot_tk.clone();
        let fld = field.clone();
        propagate_stickyness(
            lhs,
            move |l| mk_self_delimited(layouts::atomic(&[l, dot.clone(), fld.clone()]), false),
            None,
        )
    } else {
        fallback_on_overflow(
            layouts::atomic(&[flattened(lhs.clone()), dot_tk.clone(), field.clone()]),
            one_of(&[
                layouts::atomic(&[lhs.clone(), dot_tk.clone(), flattened(field.clone())]),
                layouts::atomic(&[hard_nested(lhs), dot_tk, field]),
            ]),
        )
    };
    if is_lhs_aligned {
        doc = pseudo_aligned(doc, true);
    } else if let Some(must) = lhs_pa {
        doc = pseudo_aligned(doc, must);
    }
    doc
}

pub fn allow_app_arg_fill(stx: &Syntax) -> bool {
    if is_k(stx, N_TERM_FUN.get()) {
        return false;
    }
    if is_k(stx, N_TERM_PAREN.get()) {
        let inner = get_arg(stx, 1);
        if is_k(&inner, N_TERM_FUN.get()) {
            return false;
        }
    }
    if is_k(stx, N_TERM_NAMED_ARG.get()) {
        let val = get_arg(stx, 3);
        if is_k(&val, N_TERM_FUN.get()) {
            return false;
        }
    }
    true
}

pub fn is_app_args_sparse(args: &[Syntax]) -> bool {
    args.len() == 1 && is_k(&args[0], N_TERM_NAMED_ARG.get())
}

pub fn fmt_fixed_app_prime(
    m: &mut FmtM<'_>,
    f: TaggedDoc,
    args: &[Syntax],
    format: ApplicationFormat,
) -> R<(TaggedDoc, Vec<TaggedDoc>)> {
    let mut items: Vec<(TaggedDoc, bool)> = Vec::with_capacity(args.len());
    for a in args {
        items.push((fmt(m, a.clone())?, allow_app_arg_fill(a)));
    }
    if !items.is_empty() && items[..items.len() - 1].iter().all(|(_, allow)| *allow) {
        items.last_mut().unwrap().1 = true;
    }
    let mut full = Vec::with_capacity(items.len() + 1);
    full.push((f, true));
    full.extend(items.iter().cloned());
    let app = layouts::application_with_some_filled(&full, format);
    let arg_docs = items.into_iter().map(|(d, _)| d).collect();
    Ok((app, arg_docs))
}

pub fn fmt_fixed_app(
    m: &mut FmtM<'_>,
    f: TaggedDoc,
    args: &[Syntax],
    format: ApplicationFormat,
) -> R<TaggedDoc> {
    Ok(fmt_fixed_app_prime(m, f, args, format)?.0)
}

fn match_proj(stx: &Syntax) -> Option<(Syntax, Syntax, Syntax)> {
    if is_k(stx, N_TERM_PROJ.get()) {
        let a = get_args(stx);
        if a.len() == 3 {
            return Some((a[0].clone(), a[1].clone(), a[2].clone()));
        }
    }
    None
}

pub fn fmt_app_like(m: &mut FmtM<'_>, terms: &[Syntax]) -> R<TaggedDoc> {
    if terms.is_empty() {
        return Ok(empty());
    }
    let f_stx = &terms[0];
    let args = &terms[1..];
    if let Some((lhs_stx, dot_stx, field_stx)) = match_proj(f_stx) {
        let lhs = fmt(m, lhs_stx)?;
        let dot_tk = fmt(m, dot_stx)?;
        let field = fmt(m, field_stx)?;
        let (app, _) = fmt_fixed_app_prime(
            m,
            field,
            args,
            ApplicationFormat {
                sparse: is_bracketed(&lhs) || is_app_args_sparse(args),
                ..ApplicationFormat::default()
            },
        )?;
        Ok(fmt_proj_like(lhs, dot_tk, app))
    } else {
        let f = fmt(m, f_stx.clone())?;
        let (app, args_docs) = fmt_fixed_app_prime(
            m,
            f,
            args,
            ApplicationFormat {
                sparse: is_app_args_sparse(args),
                ..ApplicationFormat::default()
            },
        )?;
        if args_docs.len() == 1 {
            if let Some(sa) = get_sticky_q(&args_docs[0]) {
                let env = m.ctx().env().clone();
                if propagates_rhs_stickiness(env, TSyntax::mk(f_stx.clone())) {
                    return Ok(sticky(app.clone(), app, sa.kind()));
                }
            }
        }
        Ok(app)
    }
}

pub fn fmt_app_like_prime(m: &mut FmtM<'_>, terms: &[Syntax]) -> R<TaggedDoc> {
    if terms.is_empty() {
        return Ok(empty());
    }
    let f_stx = &terms[0];
    let args = &terms[1..];
    let (f, format) = if let Some((lhs_stx, dot_stx, field_stx)) = match_proj(f_stx) {
        let lhs = fmt(m, lhs_stx)?;
        let dot_tk = fmt(m, dot_stx)?;
        let field = fmt(m, field_stx)?;
        let format = ApplicationFormat {
            sparse: is_bracketed(&lhs) || is_app_args_sparse(args),
            ..ApplicationFormat::default()
        };
        (fmt_proj_like(lhs, dot_tk, field), format)
    } else {
        (
            fmt(m, f_stx.clone())?,
            ApplicationFormat {
                sparse: is_app_args_sparse(args),
                ..ApplicationFormat::default()
            },
        )
    };
    let (app, args_docs) = fmt_fixed_app_prime(m, f, args, format)?;
    if args_docs.len() == 1 {
        if let Some(sa) = get_sticky_q(&args_docs[0]) {
            let env = m.ctx().env().clone();
            if propagates_rhs_stickiness(env, TSyntax::mk(f_stx.clone())) {
                return Ok(sticky(app.clone(), app, sa.kind()));
            }
        }
    }
    Ok(app)
}

// ---- ArrayLit & Sequence ----

pub fn fmt_array_lit(
    m: &mut FmtM<'_>,
    lb_tk: Syntax,
    elems_and_seps: &[Syntax],
    rb_tk: Syntax,
) -> R<TaggedDoc> {
    let lb = fmt(m, lb_tk)?;
    let groups = fmt_tsep_array_trailing_groups(m, elems_and_seps)?;
    let rb = fmt(m, rb_tk)?;
    let single_elem = match groups.as_slice() {
        [TrailingGroup::Group(sa)]
            if sa.elems_and_seps.len() == 1 || sa.elems_and_seps.len() == 2 =>
        {
            Some(sa.elems_and_seps[0].clone())
        }
        _ => None,
    };
    if let Some(elem) = single_elem {
        if !needs_app_brackets(&elem) {
            return Ok(layouts::bracketed(
                lb,
                elem,
                rb,
                BracketFormat::Dense {
                    spacing: false,
                    always_propagate_stickiness: false,
                },
            ));
        }
    }
    let last_i = groups.len().saturating_sub(1);
    let docs: Vec<TaggedDoc> = groups
        .into_iter()
        .enumerate()
        .map(|(i, g)| match g {
            TrailingGroup::Group(sa) => {
                let ts = if i == last_i {
                    TrailingSep::ExcludeTrailingSep
                } else {
                    TrailingSep::RetainTrailingSep
                };
                layouts::sep_array(
                    ",",
                    sa,
                    &SepArrayFormat::FillUsingSpacedSep {
                        after_elem: None,
                        trailing_sep: ts,
                    },
                )
            }
            TrailingGroup::Trailing(t) => t,
        })
        .collect();
    Ok(layouts::bracketed(
        lb,
        join(&docs),
        rb,
        BracketFormat::Sparse {
            sep: p::brk(),
            unindented_rb: true,
            stickyness_kind: StickynessKind::Coequal,
        },
    ))
}

/// `Lean.Fmt.fmtSeq` (`sep`, `elems_and_seps`, `nested_kind_q`).
pub fn fmt_seq(
    m: &mut FmtM<'_>,
    sep: &str,
    elems_and_seps: &[Syntax],
    nested_kind_q: Option<Name>,
) -> R<TaggedDoc> {
    if let Some(ref nk) = nested_kind_q {
        let num_elems = (elems_and_seps.len() + 1) / 2;
        if num_elems == 1 && !elems_and_seps.is_empty() && is_k(&elems_and_seps[0], nk) {
            return fmt(m, elems_and_seps[0].clone());
        }
    }
    let mut groups = fmt_tsep_array_trailing_groups(m, elems_and_seps)?;
    // applyPseudoDedented
    for g in groups.iter_mut().rev() {
        if let TrailingGroup::Group(sa) = g {
            let n = sa.elems_and_seps.len();
            if n == 0 {
                continue;
            }
            let j = if n % 2 == 0 { n - 2 } else { n - 1 };
            if let Some(pd) = get_pseudo_dedented_q(&sa.elems_and_seps[j]) {
                sa.elems_and_seps[j] = pd.dedented_variant().clone();
            }
            break;
        }
    }
    let multi_docs: Vec<TaggedDoc> = groups
        .iter()
        .map(|g| match g {
            TrailingGroup::Group(sa) => layouts::sep_lines(sep, sa.clone(), false),
            TrailingGroup::Trailing(t) => t.clone(),
        })
        .collect();
    let mut r = join(&multi_docs);
    if groups.len() == 1 {
        if let TrailingGroup::Group(sa) = &groups[0] {
            let single = flattened(layouts::sep_array(
                sep,
                sa.clone(),
                &SepArrayFormat::JoinUsingSep {
                    after_elem: None,
                    after_sep: Some(space()),
                    trailing_sep: TrailingSep::ExcludeTrailingSep,
                },
            ));
            r = one_of(&[single, r]);
        }
    }
    Ok(with_position(r))
}

// ---- Binder grouping (`groupBinders` + `fmtBinders` + `fmtBinder`) ----

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum BinderKind {
    Explicit,
    Implicit,
    Instance,
}

fn classify_binder(b: &Syntax) -> BinderKind {
    let c = |ids: &[Syntax], k: BinderKind| {
        if ids.iter().all(|id| is_k(id, N_TERM_HOLE.get())) {
            BinderKind::Instance
        } else {
            k
        }
    };
    if is_k(b, N_TERM_EXPLICIT_BINDER.get()) {
        c(&get_args(&get_arg(b, 1)), BinderKind::Explicit)
    } else if is_k(b, N_TERM_IMPLICIT_BINDER.get()) {
        c(&get_args(&get_arg(b, 1)), BinderKind::Implicit)
    } else if is_k(b, N_TERM_STRICT_IMPLICIT_BINDER.get()) {
        // strictImplicitBinder: arg 1 is ids (after open bracket token)
        c(&get_args(&get_arg(b, 1)), BinderKind::Implicit)
    } else if is_k(b, N_TERM_INST_BINDER.get()) {
        BinderKind::Instance
    } else {
        c(&[b.clone()], BinderKind::Explicit)
    }
}

fn ident_id(stx: &Syntax) -> Option<Name> {
    match stx.view() {
        SyntaxView::Ident { val, .. } => Some(val.clone()),
        _ => None,
    }
}

/// The type of a binder's `binderType` node `$[: $type]?`: a null node, `":" type` or empty.
fn binder_type(stx: &Syntax) -> Option<Syntax> {
    get_args(stx).get(1).cloned()
}

fn split_binder(b: &Syntax) -> (Vec<Name>, Option<Syntax>, Option<Syntax>) {
    if let Some(id) = ident_id(b) {
        return (vec![id], None, None);
    }
    let id_names = |ids: Vec<Syntax>| -> Vec<Name> { ids.iter().filter_map(ident_id).collect() };
    if is_k(b, N_TERM_EXPLICIT_BINDER.get()) {
        // `(` ids* (":" term)? (binderTactic | binderDefault)? `)`
        let ids = id_names(get_args(&get_arg(b, 1)));
        let ty = binder_type(&get_arg(b, 2));
        let def = opt_arg(&get_arg(b, 3));
        (ids, ty, def)
    } else if is_k(b, N_TERM_IMPLICIT_BINDER.get()) || is_k(b, N_TERM_STRICT_IMPLICIT_BINDER.get())
    {
        let ids = id_names(get_args(&get_arg(b, 1)));
        let ty = binder_type(&get_arg(b, 2));
        (ids, ty, None)
    } else if is_k(b, N_TERM_INST_BINDER.get()) {
        // `[` (ident ":")? term `]`
        let id = opt_arg(&get_arg(b, 1)).and_then(|id| ident_id(&id));
        let ty = Some(get_arg(b, 2));
        (id.into_iter().collect(), ty, None)
    } else {
        (Vec::new(), None, None)
    }
}

fn references_var(var: &Name, stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Ident { val, .. } => crate::data::data::name::is_prefix_of(var, val),
        SyntaxView::Node { args, .. } => args.iter().any(|a| references_var(var, a)),
        _ => false,
    }
}

fn syntax_struct_key(stx: &Syntax) -> String {
    fn go(s: &Syntax, out: &mut String) {
        match s.view() {
            SyntaxView::Missing => out.push('M'),
            SyntaxView::Atom { val, .. } => {
                out.push('A');
                out.push_str(&val.as_str().len().to_string());
                out.push(':');
                out.push_str(val.as_str());
            }
            SyntaxView::Ident { val, .. } => {
                out.push('I');
                let ns = slean_init::core_data::init::data::to_string::name::name_to_string(
                    val.clone(),
                    true,
                );
                out.push_str(&ns.as_str().len().to_string());
                out.push(':');
                out.push_str(ns.as_str());
            }
            SyntaxView::Node { kind, args, .. } => {
                out.push('N');
                let ns = slean_init::core_data::init::data::to_string::name::name_to_string(
                    kind.clone(),
                    true,
                );
                out.push_str(ns.as_str());
                out.push('(');
                for a in args.iter() {
                    go(a, out);
                    out.push(',');
                }
                out.push(')');
            }
        }
    }
    let mut s = String::new();
    go(stx, &mut s);
    s
}

#[derive(Clone)]
struct BinderWithDeps {
    idx: usize,
    kind: BinderKind,
    binder: Syntax,
    type_key: Option<String>,
    has_default: bool,
    dependents: Vec<BTreeSet<usize>>,
}

#[derive(Clone, Default)]
struct PendingGroup {
    binders: Vec<BinderWithDeps>,
    kinds: BTreeSet<BinderKind>,
    dependents: BTreeSet<usize>,
    default_kinds: BTreeSet<bool>,
    types: BTreeSet<String>,
}

impl PendingGroup {
    fn init(b: BinderWithDeps) -> Self {
        let mut kinds = BTreeSet::new();
        kinds.insert(b.kind);
        let mut dependents = BTreeSet::new();
        for d in &b.dependents {
            dependents.extend(d.iter().copied());
        }
        let mut default_kinds = BTreeSet::new();
        default_kinds.insert(b.has_default);
        let mut types = BTreeSet::new();
        if let Some(ref tk) = b.type_key {
            types.insert(tk.clone());
        }
        Self {
            binders: vec![b],
            kinds,
            dependents,
            default_kinds,
            types,
        }
    }

    fn merge(&mut self, other: Self) {
        self.binders.extend(other.binders);
        self.kinds.extend(other.kinds);
        self.dependents.extend(other.dependents);
        self.default_kinds.extend(other.default_kinds);
        self.types.extend(other.types);
    }

    fn is_only_explicit(&self) -> bool {
        self.kinds.len() == 1 && self.kinds.contains(&BinderKind::Explicit)
    }
}

pub fn group_binders(binders: &[Syntax]) -> Vec<Vec<Vec<Syntax>>> {
    if binders.is_empty() {
        return Vec::new();
    }
    let splits: Vec<_> = binders.iter().map(split_binder).collect();
    let bwd: Vec<BinderWithDeps> = (0..binders.len())
        .map(|i| {
            let (ref bvs, ref ty, ref def) = splits[i];
            let mut deps = Vec::with_capacity(bvs.len());
            for bv in bvs {
                let mut set = BTreeSet::new();
                for j in (i + 1)..binders.len() {
                    if let Some(ref body) = splits[j].1 {
                        if references_var(bv, body) {
                            set.insert(j);
                        }
                    }
                }
                deps.push(set);
            }
            BinderWithDeps {
                idx: i,
                kind: classify_binder(&binders[i]),
                binder: binders[i].clone(),
                type_key: ty.as_ref().map(syntax_struct_key),
                has_default: def.is_some(),
                dependents: deps,
            }
        })
        .collect();

    // computeKindRuns
    let mut runs: Vec<Vec<PendingGroup>> = Vec::new();
    let mut cur_run = vec![PendingGroup::init(bwd[0].clone())];
    for b in bwd.into_iter().skip(1) {
        let prev_k = cur_run.last().unwrap().binders.last().unwrap().kind;
        let same = matches!(
            (prev_k, b.kind),
            (BinderKind::Implicit, _)
                | (
                    BinderKind::Explicit,
                    BinderKind::Explicit | BinderKind::Instance
                )
                | (BinderKind::Instance, BinderKind::Instance)
        );
        if same {
            cur_run.push(PendingGroup::init(b));
        } else {
            runs.push(cur_run);
            cur_run = vec![PendingGroup::init(b)];
        }
    }
    runs.push(cur_run);

    let merge_adjacent = |groups: Vec<PendingGroup>,
                          pred: &dyn Fn(&PendingGroup, &PendingGroup) -> bool|
     -> Vec<PendingGroup> {
        let mut it = groups.into_iter();
        let Some(mut active) = it.next() else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for g in it {
            if pred(&active, &g) {
                active.merge(g);
            } else {
                out.push(active);
                active = g;
            }
        }
        out.push(active);
        out
    };

    let group_dep_chain = |groups: Vec<PendingGroup>| -> Vec<PendingGroup> {
        let mut chains = merge_adjacent(groups, &|act, g| {
            g.binders.iter().any(|b| act.dependents.contains(&b.idx))
        });
        chains.reverse();
        let mut it = chains.into_iter();
        let Some(mut active) = it.next() else {
            return Vec::new();
        };
        let mut anchor: Vec<PendingGroup> = Vec::new();
        let mut out = Vec::new();
        for c in it {
            if c.binders.len() == 1 && active.binders.iter().any(|b| c.dependents.contains(&b.idx))
            {
                anchor.push(c);
            } else {
                let mut m = PendingGroup::default();
                for a in anchor.drain(..).rev() {
                    m.merge(a);
                }
                m.merge(active);
                out.push(m);
                active = c;
            }
        }
        let mut m = PendingGroup::default();
        for a in anchor.into_iter().rev() {
            m.merge(a);
        }
        m.merge(active);
        out.push(m);
        out.reverse();
        out
    };

    runs = runs
        .into_iter()
        .map(|run| {
            let g = merge_adjacent(run, &|a, b| {
                !a.kinds.contains(&BinderKind::Explicit) && !b.kinds.contains(&BinderKind::Explicit)
            });
            let g = group_dep_chain(g);
            let g = merge_adjacent(g, &|a, b| {
                a.is_only_explicit()
                    && b.is_only_explicit()
                    && a.types.is_empty()
                    && b.types.is_empty()
                    && a.default_kinds == b.default_kinds
            });
            merge_adjacent(g, &|a, b| {
                a.is_only_explicit()
                    && b.is_only_explicit()
                    && a.types.len() == 1
                    && a.types == b.types
                    && a.default_kinds == b.default_kinds
            })
        })
        .collect();

    let mut prev_n = 0usize;
    loop {
        let cur_n: usize = runs.iter().map(|r| r.len()).sum();
        if cur_n == prev_n {
            break;
        }
        prev_n = cur_n;
        let mut binder_to_group: HashMap<usize, usize> = HashMap::new();
        let mut gidx = 0usize;
        for run in &runs {
            for g in run {
                for b in &g.binders {
                    binder_to_group.insert(b.idx, gidx);
                }
                gidx += 1;
            }
        }
        let gdeps = |g: &PendingGroup| -> BTreeSet<usize> {
            g.dependents
                .iter()
                .filter_map(|idx| binder_to_group.get(idx).copied())
                .collect()
        };
        runs = runs
            .into_iter()
            .map(|groups| {
                let mut out = Vec::new();
                let mut active: Option<PendingGroup> = None;
                for g in groups {
                    let per_var: Vec<BTreeSet<usize>> = g
                        .binders
                        .iter()
                        .flat_map(|b| {
                            b.dependents.iter().map(|ds| {
                                ds.iter()
                                    .filter_map(|i| binder_to_group.get(i).copied())
                                    .collect()
                            })
                        })
                        .collect();
                    let same_gdeps = per_var
                        .first()
                        .is_none_or(|f| per_var.iter().all(|x| x == f));
                    match active.take() {
                        None => {
                            if same_gdeps && g.is_only_explicit() {
                                active = Some(g);
                            } else {
                                out.push(g);
                            }
                        }
                        Some(mut act) => {
                            if same_gdeps && g.is_only_explicit() {
                                if gdeps(&g) == gdeps(&act) && g.default_kinds == act.default_kinds
                                {
                                    act.merge(g);
                                    active = Some(act);
                                } else {
                                    out.push(act);
                                    active = Some(g);
                                }
                            } else {
                                out.push(act);
                                out.push(g);
                            }
                        }
                    }
                }
                if let Some(act) = active {
                    out.push(act);
                }
                merge_adjacent(out, &|a, g| {
                    g.binders.iter().all(|b| {
                        a.binders
                            .iter()
                            .any(|ab| ab.dependents.iter().any(|ds| ds.contains(&b.idx)))
                    }) && a.binders.iter().all(|ab| {
                        ab.dependents
                            .iter()
                            .all(|ds| g.binders.iter().any(|gb| ds.contains(&gb.idx)))
                    })
                })
            })
            .collect();
    }

    // divideIntoSubgroups
    let mut result = Vec::new();
    for run in runs {
        for g in run {
            let bs = g.binders;
            let mut divided: Vec<Vec<BinderWithDeps>> = Vec::new();
            let mut cur = vec![bs[0].clone()];
            for b in bs.into_iter().skip(1) {
                let prev = cur.last().unwrap();
                let same = match (prev.kind, b.kind) {
                    (BinderKind::Implicit, BinderKind::Implicit)
                    | (BinderKind::Instance, BinderKind::Instance) => true,
                    (BinderKind::Explicit, BinderKind::Explicit) => {
                        prev.has_default == b.has_default
                    }
                    _ => false,
                };
                if same {
                    cur.push(b);
                } else {
                    divided.push(cur);
                    cur = vec![b];
                }
            }
            divided.push(cur);
            if divided.len() == 1 {
                let grp = divided.pop().unwrap();
                let n = grp.len();
                let mut i = 0usize;
                while i < n {
                    let b = &grp[i];
                    if grp[..i]
                        .iter()
                        .any(|p| p.dependents.iter().any(|ds| ds.contains(&b.idx)))
                    {
                        break;
                    }
                    i += 1;
                }
                if i <= 1 {
                    i = 0;
                }
                let mut j: isize = (n as isize) - 1;
                while j >= i as isize {
                    let b = &grp[j as usize];
                    if grp[(j as usize + 1)..]
                        .iter()
                        .any(|p| b.dependents.iter().any(|ds| ds.contains(&p.idx)))
                    {
                        break;
                    }
                    j -= 1;
                }
                if j >= (n as isize) - 2 {
                    j = (n as isize) - 1;
                }
                let mut split = Vec::new();
                if i > 0 {
                    split.push(grp[..i].to_vec());
                }
                let mid_end = (j + 1).max(i as isize) as usize;
                if mid_end > i {
                    split.push(grp[i..mid_end].to_vec());
                }
                if mid_end < n {
                    split.push(grp[mid_end..].to_vec());
                }
                divided = split;
            }
            result.push(
                divided
                    .into_iter()
                    .map(|sub| sub.into_iter().map(|b| b.binder).collect())
                    .collect(),
            );
        }
    }
    result
}

pub fn fmt_binders(m: &mut FmtM<'_>, binders: &[Syntax]) -> R<Vec<Vec<Vec<TaggedDoc>>>> {
    let groups = group_binders(binders);
    let mut out = Vec::with_capacity(groups.len());
    for g in groups {
        let mut og = Vec::with_capacity(g.len());
        for sg in g {
            og.push(fmt_array(m, &sg)?);
        }
        out.push(og);
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
pub fn fmt_binder(
    m: &mut FmtM<'_>,
    lb_tks: &[Syntax],
    lhses: &[Syntax],
    sub_binders: &[Syntax],
    type_ascription_tk_q: Option<Syntax>,
    type_q: Option<Syntax>,
    tactic_or_default_q: Option<Syntax>,
    rb_tks: &[Syntax],
    kind: SignatureKind,
) -> R<TaggedDoc> {
    let lbs = fmt_array(m, lb_tks)?;
    let ls = fmt_array(m, lhses)?;
    let sbg = fmt_binders(m, sub_binders)?;
    let ta = fmt_opt(m, type_ascription_tk_q)?;
    let ty = fmt_opt(m, type_q)?;
    let (ceq, def) = match tactic_or_default_q {
        None => (empty(), empty()),
        Some(tod) => {
            if is_k(&tod, N_TERM_BINDER_TACTIC.get()) {
                let c = fmt(m, get_arg(&tod, 0))?;
                let by = fmt(m, get_arg(&tod, 1))?;
                let seq = fmt(m, get_arg(&tod, 2))?;
                (
                    c,
                    layouts::keyword_prefixed_seq(by, seq, KeywordPrefixedSeqFormat::Sticky),
                )
            } else if is_k(&tod, N_TERM_BINDER_DEFAULT.get()) {
                let c = fmt(m, get_arg(&tod, 0))?;
                let t = fmt(m, get_arg(&tod, 1))?;
                (c, t)
            } else {
                return Err(partial_formatter());
            }
        }
    };
    let rbs = fmt_array(m, rb_tks)?;
    Ok(layouts::binder(
        &lbs, &ls, &sbg, ta, ty, ceq, def, &rbs, kind,
    ))
}

pub fn fmt_local_signature(
    m: &mut FmtM<'_>,
    lval: Syntax,
    binders: &[Syntax],
    type_ascription_tk_q: Option<Syntax>,
    type_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let lv = fmt(m, lval)?;
    let bg = fmt_binders(m, binders)?;
    let ta = fmt_opt(m, type_ascription_tk_q)?;
    let ty = fmt_opt(m, type_q)?;
    Ok(layouts::local_signature(&[lv], &bg, ta, ty))
}

pub fn fmt_global_signature(
    m: &mut FmtM<'_>,
    lval: Syntax,
    binders: &[Syntax],
    type_ascription_tk_q: Option<Syntax>,
    type_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let lv = fmt(m, lval)?;
    let bg = fmt_binders(m, binders)?;
    let ta = fmt_opt(m, type_ascription_tk_q)?;
    let ty = fmt_opt(m, type_q)?;
    Ok(layouts::global_signature(&[lv], &bg, ta, ty))
}

pub fn fmt_named_argument_term(
    m: &mut FmtM<'_>,
    lb_tk: Syntax,
    lhs: Syntax,
    colon_eq_tk: Syntax,
    body: Syntax,
    rb_tk: Syntax,
) -> R<TaggedDoc> {
    let lb = fmt(m, lb_tk)?;
    let l = fmt(m, lhs)?;
    let ceq = fmt(m, colon_eq_tk)?;
    let b = fmt(m, body)?;
    let rb = fmt(m, rb_tk)?;
    Ok(layouts::binder(
        &[lb],
        &[l],
        &[],
        empty(),
        empty(),
        ceq,
        b,
        &[rb],
        SignatureKind::Local {
            respect_pseudo_alignment: true,
        },
    ))
}

pub fn fmt_named_argument_term_q(
    m: &mut FmtM<'_>,
    lb_tk: Option<Syntax>,
    lhs: Option<Syntax>,
    colon_eq_tk: Option<Syntax>,
    body: Option<Syntax>,
    rb_tk: Option<Syntax>,
) -> R<TaggedDoc> {
    match (lb_tk, lhs, colon_eq_tk, body, rb_tk) {
        (Some(lb), Some(l), Some(c), Some(b), Some(rb)) => {
            fmt_named_argument_term(m, lb, l, c, b, rb)
        }
        _ => Ok(empty()),
    }
}

pub fn fmt_named_argument_term_opt(
    m: &mut FmtM<'_>,
    lb_tk: Option<Syntax>,
    lhs: Option<Syntax>,
    colon_eq_tk: Option<Syntax>,
    body: Option<Syntax>,
    rb_tk: Option<Syntax>,
) -> R<TaggedDoc> {
    fmt_named_argument_term_q(m, lb_tk, lhs, colon_eq_tk, body, rb_tk)
}

pub fn join_alt_pats(initial_alt_tk: TaggedDoc, patss: SepArray) -> Vec<TaggedDoc> {
    let mut r = vec![initial_alt_tk];
    for (i, item) in patss.elems_and_seps.into_iter().enumerate() {
        if i % 2 == 0 {
            let last = r.last_mut().unwrap();
            let prev = std::mem::replace(last, empty());
            *last = nested(layouts::spaced_atomic(&[prev, item]));
        } else {
            r.push(item);
        }
    }
    r
}

pub fn fmt_term_instruction(
    m: &mut FmtM<'_>,
    instruction: TaggedDoc,
    instruction_components: &[Syntax],
    semicolon_tk_q: Option<Syntax>,
    body: Syntax,
) -> R<TaggedDoc> {
    let mut comps = instruction_components.to_vec();
    if let Some(ref sc) = semicolon_tk_q {
        comps.push(sc.clone());
    }
    let anchor = mk_null_node(comps);
    let tr = fmt_trailing_with_retained_newlines_and_comments(m, &anchor, false)?;
    let sc = fmt_opt(m, semicolon_tk_q)?;
    let b = fmt(m, body)?;
    if !p::is_always_empty(&tr) {
        return Ok(with_position(layouts::retained_whitespace(&[
            instruction,
            tr,
            b,
        ])));
    }
    let single = flattened(combine(vec![
        Component::some(instruction.clone()),
        Component::some(sc),
        Component::with_sep_before(Some(b.clone()), Sep::plain(space())),
    ]));
    let multi = layouts::lines(&[instruction, b]);
    Ok(with_position(one_of(&[single, multi])))
}

fn count_leaves(stx: &Syntax, limit: usize) -> usize {
    match stx.view() {
        SyntaxView::Atom { .. } | SyntaxView::Ident { .. } => 1,
        SyntaxView::Node { args, .. } => {
            let mut n = 0;
            for a in args.iter() {
                n += count_leaves(a, limit);
                if n > limit {
                    return n;
                }
            }
            n
        }
        SyntaxView::Missing => 0,
    }
}

pub fn is_attributes_simple_q(stx: &Syntax) -> Option<bool> {
    if !is_k(stx, N_TERM_ATTRIBUTES.get()) {
        return None;
    }
    let elems = get_args(&get_arg(stx, 1));
    for (i, inst) in elems.iter().enumerate() {
        if i % 2 != 0 {
            continue;
        }
        if !is_k(inst, N_TERM_ATTR_INSTANCE.get()) {
            return None;
        }
        let attr = get_arg(inst, 1);
        if count_leaves(&attr, 1) > 1 {
            return Some(false);
        }
    }
    Some(true)
}

pub fn fmt_decl_with_attributes(
    m: &mut FmtM<'_>,
    attributes_q: Option<Syntax>,
    decl: TaggedDoc,
    compact: bool,
) -> R<TaggedDoc> {
    let attrs = fmt_opt(m, attributes_q)?;
    if compact {
        Ok(layouts::soft_spaced_atomic(&[attrs, decl]))
    } else {
        Ok(layouts::lines(&[attrs, decl]))
    }
}

pub fn fmt_decl_with_modifiers(
    m: &mut FmtM<'_>,
    doc_comment_q: Option<Syntax>,
    attributes_q: Option<Syntax>,
    mods: &[Option<Syntax>],
    decl: TaggedDoc,
) -> R<TaggedDoc> {
    let dc = fmt_opt(m, doc_comment_q)?;
    let present: Vec<Syntax> = mods.iter().filter_map(|x| x.clone()).collect();
    let mods_doc = layouts::spaced_atomic(&fmt_array(m, &present)?);
    let full = layouts::spaced_atomic(&[mods_doc, decl]);
    let with_attrs = fmt_decl_with_attributes(m, attributes_q, full, false)?;
    Ok(layouts::lines(&[dc, with_attrs]))
}

pub fn fmt_decl_with_decl_modifiers(
    m: &mut FmtM<'_>,
    decl_modifiers: Syntax,
    decl: TaggedDoc,
) -> R<TaggedDoc> {
    if !is_k(&decl_modifiers, N_CMD_DECL_MODIFIERS.get()) {
        return Err(partial_formatter());
    }
    // The quotation's checks, as compiled: each `$[$x:k]?` is an empty null node or a one-child
    // null node whose child has kind `k`; `visibility` is a category and the two untyped
    // antiquotations check no kind. All checks run before any formatting.
    let part = quot_opt(&decl_modifiers, 6, None)?;
    let uns = quot_opt(&decl_modifiers, 5, Some(N_CMD_UNSAFE.get()))?;
    let meta_nc = quot_opt(&decl_modifiers, 4, None)?;
    let prot = quot_opt(&decl_modifiers, 3, Some(N_CMD_PROTECTED.get()))?;
    let vis = quot_opt(&decl_modifiers, 2, None)?;
    let attrs = quot_opt(&decl_modifiers, 1, Some(N_TERM_ATTRIBUTES.get()))?;
    let dc = quot_opt(&decl_modifiers, 0, Some(N_CMD_DOC_COMMENT.get()))?;
    fmt_decl_with_modifiers(m, dc, attrs, &[vis, prot, meta_nc, uns, part], decl)
}

pub fn fmt_declaration_signature(
    m: &mut FmtM<'_>,
    decl_tks: &[Syntax],
    named_prio_q: Option<Syntax>,
    decl_id_q: Option<Syntax>,
    binders: &[Syntax],
    type_ascription_tk_q: Option<Syntax>,
    type_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let dtks = layouts::spaced_atomic(&fmt_array(m, decl_tks)?);
    let np = fmt_opt(m, named_prio_q)?;
    let lhs = layouts::pseudo_application(&[dtks, np], PseudoApplicationFormat::default());
    let did = fmt_opt(m, decl_id_q)?;
    let bg = fmt_binders(m, binders)?;
    let ta = fmt_opt(m, type_ascription_tk_q)?;
    let ty = fmt_opt(m, type_q)?;
    Ok(layouts::global_signature(&[lhs, did], &bg, ta, ty))
}

#[allow(clippy::too_many_arguments)]
pub fn fmt_assignment_declaration(
    m: &mut FmtM<'_>,
    decl_tk: Syntax,
    named_prio_q: Option<Syntax>,
    decl_id_q: Option<Syntax>,
    binders: &[Syntax],
    type_ascription_tk_q: Option<Syntax>,
    type_q: Option<Syntax>,
    colon_eq_tk_q: Option<Syntax>,
    decl_body: Syntax,
    termination_suffix_q: Option<Syntax>,
    where_decls_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let sig = fmt_declaration_signature(
        m,
        &[decl_tk],
        named_prio_q,
        decl_id_q,
        binders,
        type_ascription_tk_q,
        type_q,
    )?;
    let ceq = fmt_opt(m, colon_eq_tk_q)?;
    let body_doc = fmt(m, decl_body.clone())?;
    let main_decl = layouts::assignment_declaration(sig, ceq, body_doc, false);
    let main_tr = fmt_trailing_with_retained_newlines_and_comments(m, &decl_body, true)?;
    let term_tr = match &termination_suffix_q {
        Some(ts) => fmt_trailing_with_retained_newlines_and_comments(m, ts, true)?,
        None => empty(),
    };
    let term_doc = fmt_opt(m, termination_suffix_q)?;
    let where_doc = fmt_opt(m, where_decls_q)?;
    Ok(layouts::retained_whitespace(&[
        main_decl, main_tr, term_doc, term_tr, where_doc,
    ]))
}

#[allow(clippy::too_many_arguments)]
pub fn fmt_match_declaration(
    m: &mut FmtM<'_>,
    decl_tk: Syntax,
    named_prio_q: Option<Syntax>,
    decl_id_q: Option<Syntax>,
    binders: &[Syntax],
    type_ascription_tk_q: Option<Syntax>,
    type_q: Option<Syntax>,
    match_alts: Syntax,
    termination_suffix_q: Option<Syntax>,
    where_decls_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let sig = fmt_declaration_signature(
        m,
        &[decl_tk],
        named_prio_q,
        decl_id_q,
        binders,
        type_ascription_tk_q,
        type_q,
    )?;
    let ma_doc = fmt(m, match_alts.clone())?;
    let main_decl = layouts::match_declaration(sig, ma_doc);
    let main_tr = fmt_trailing_with_retained_newlines_and_comments(m, &match_alts, true)?;
    let term_tr = match &termination_suffix_q {
        Some(ts) => fmt_trailing_with_retained_newlines_and_comments(m, ts, true)?,
        None => empty(),
    };
    let term_doc = fmt_opt(m, termination_suffix_q)?;
    let where_doc = fmt_opt(m, where_decls_q)?;
    Ok(layouts::retained_whitespace(&[
        main_decl, main_tr, term_doc, term_tr, where_doc,
    ]))
}

#[allow(clippy::too_many_arguments)]
pub fn fmt_where_declaration(
    m: &mut FmtM<'_>,
    decl_tk: Syntax,
    named_prio_q: Option<Syntax>,
    decl_id_q: Option<Syntax>,
    binders: &[Syntax],
    type_ascription_tk_q: Option<Syntax>,
    type_q: Option<Syntax>,
    where_tk: Syntax,
    fields: &[Syntax],
    where_decls_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let sig = fmt_declaration_signature(
        m,
        &[decl_tk],
        named_prio_q,
        decl_id_q,
        binders,
        type_ascription_tk_q,
        type_q,
    )?;
    let wh = fmt(m, where_tk.clone())?;
    let fdoc = fmt_tsep_array(m, fields)?;
    let mut anchor = vec![where_tk];
    anchor.extend_from_slice(fields);
    let main_tr = fmt_trailing_with_retained_newlines_and_comments(m, &mk_null_node(anchor), true)?;
    let wd = fmt_opt(m, where_decls_q)?;
    let flines = layouts::sep_lines(";", fdoc, false);
    let main_decl = layouts::where_declaration(sig, wh, flines);
    Ok(layouts::retained_whitespace(&[main_decl, main_tr, wd]))
}

#[allow(clippy::too_many_arguments)]
pub fn fmt_inductive_like(
    m: &mut FmtM<'_>,
    tks: &[Syntax],
    decl_id: Syntax,
    binders: &[Syntax],
    type_ascription_tk_q: Option<Syntax>,
    type_q: Option<Syntax>,
    sep_tk_q: Option<Syntax>,
    ctors: &[Syntax],
    computed_fields_q: Option<Syntax>,
    opt_deriving: Syntax,
    monotonicity_by_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let sig = fmt_declaration_signature(
        m,
        tks,
        None,
        Some(decl_id.clone()),
        binders,
        type_ascription_tk_q.clone(),
        type_q.clone(),
    )?;
    let sep = fmt_opt(m, sep_tk_q.clone())?;
    let cdocs = layouts::lines(&fmt_array(m, ctors)?);
    let main_decl = layouts::where_declaration(sig, sep, cdocs);
    let od = fmt(m, opt_deriving.clone())?;
    let mono = fmt_opt(m, monotonicity_by_q)?;
    match computed_fields_q {
        None => Ok(layouts::lines(&[main_decl, od, mono])),
        Some(cf) => {
            let mut anchor = tks.to_vec();
            anchor.push(decl_id);
            anchor.extend_from_slice(binders);
            if let Some(ta) = type_ascription_tk_q {
                anchor.push(ta);
            }
            if let Some(ty) = type_q {
                anchor.push(ty);
            }
            if let Some(st) = sep_tk_q {
                anchor.push(st);
            }
            anchor.extend_from_slice(ctors);
            let main_tr =
                fmt_trailing_with_retained_newlines_and_comments(m, &mk_null_node(anchor), true)?;
            let cf_doc = fmt(m, cf.clone())?;
            let cf_tr = fmt_trailing_with_retained_newlines_and_comments(m, &cf, true)?;
            let od_tr = fmt_trailing_with_retained_newlines_and_comments(m, &opt_deriving, true)?;
            Ok(layouts::retained_whitespace(&[
                main_decl, main_tr, cf_doc, cf_tr, od, od_tr, mono,
            ]))
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub fn fmt_structure_like(
    m: &mut FmtM<'_>,
    tk: Syntax,
    decl_id: Syntax,
    binders: &[Syntax],
    type_ascription_tk_q: Option<Syntax>,
    type_q: Option<Syntax>,
    extends_q: Option<Syntax>,
    sep_tk_q: Option<Syntax>,
    struct_ctor_q: Option<Syntax>,
    struct_fields_q: Option<&[Syntax]>,
    opt_deriving: Syntax,
) -> R<TaggedDoc> {
    let sig = fmt_declaration_signature(
        m,
        &[tk],
        None,
        Some(decl_id),
        binders,
        type_ascription_tk_q,
        type_q,
    )?;
    let (ext_tk, parents) = match extends_q {
        None => (empty(), SepArray::new(Vec::new())),
        Some(ext) => {
            if !is_k(&ext, N_CMD_EXTENDS.get()) {
                return Err(partial_formatter());
            }
            let etk = fmt(m, get_arg(&ext, 0))?;
            let ps = fmt_sep_array(m, &get_args(&get_arg(&ext, 1)))?;
            (etk, ps)
        }
    };
    let sep = fmt_opt(m, sep_tk_q)?;
    let sctor = fmt_opt(m, struct_ctor_q)?;
    let sfields = match struct_fields_q {
        Some(fs) => fmt_array(m, fs)?,
        None => Vec::new(),
    };
    let od = fmt(m, opt_deriving)?;
    let ext_doc = layouts::keyword_prefixed_sep_fill(
        ext_tk,
        ",",
        parents,
        KeywordPrefixedSepFillFormat::NonSticky,
    );
    let ext_sig = layouts::blocks(
        &[
            Block {
                block: sig,
                hard_nested_if_first: false,
            },
            Block::from(ext_doc),
        ],
        BlocksFormat::default(),
    );
    let body = layouts::lines(&[sctor, layouts::lines(&sfields)]);
    let main_decl = layouts::where_declaration(ext_sig, sep, body);
    Ok(layouts::lines(&[main_decl, od]))
}

pub fn fmt_alts_tactic(
    m: &mut FmtM<'_>,
    kw_tk: Syntax,
    bar_tks: &[Syntax],
    cases: &[Syntax],
) -> R<TaggedDoc> {
    let kw = fmt(m, kw_tk)?;
    let mut cs = Vec::with_capacity(bar_tks.len().min(cases.len()));
    for (bt, tac) in bar_tks.iter().zip(cases.iter()) {
        let b = fmt(m, bt.clone())?;
        let t = fmt(m, tac.clone())?;
        cs.push(Component::with_sep_after(
            Some(nested(layouts::soft_spaced_atomic(&[b, t]))),
            Sep::plain(nl()),
        ));
    }
    let cases_doc = with_position(combine(cs));
    Ok(layouts::horizontal_or_vertical(&[kw, cases_doc], true))
}

pub fn tactic_opt_config_items(stx: &Syntax) -> R<Vec<Syntax>> {
    if !is_k(stx, N_TACTIC_OPT_CONFIG.get()) {
        return Err(partial_formatter());
    }
    Ok(get_args(&get_arg(stx, 0)))
}

#[allow(clippy::too_many_arguments)]
pub fn fmt_simp_like_with_generic_config(
    m: &mut FmtM<'_>,
    lhs: &[Syntax],
    cfg_items: &[Syntax],
    disch_q: Option<Syntax>,
    only_q: Option<Syntax>,
    lb_tk_q: Option<Syntax>,
    args_q: Option<Vec<Syntax>>,
    rb_tk_q: Option<Syntax>,
    suffix_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let lhs_doc = layouts::spaced_atomic(&fmt_array(m, lhs)?);
    let mut simp_parts = vec![lhs_doc];
    simp_parts.extend(fmt_array(m, cfg_items)?);
    simp_parts.push(fmt_opt(m, disch_q)?);
    let simp = layouts::pseudo_application(&simp_parts, PseudoApplicationFormat::default());
    let only = fmt_opt(m, only_q)?;
    let lb = fmt_opt(m, lb_tk_q)?;
    let args = fmt_sep_array(m, args_q.as_deref().unwrap_or(&[]))?;
    let rb = fmt_opt(m, rb_tk_q)?;
    let suffix = fmt_opt(m, suffix_q)?;
    let args_doc =
        layouts::keyword_prefixed_collection(only, lb, ",", args, rb, ArrayLitFormat::default());
    Ok(layouts::blocks(
        &[
            Block::from(simp),
            Block::from(args_doc),
            Block::from(suffix),
        ],
        BlocksFormat::default(),
    ))
}

#[allow(clippy::too_many_arguments)]
pub fn fmt_simp_like(
    m: &mut FmtM<'_>,
    lhs: &[Syntax],
    cfg: Syntax,
    disch_q: Option<Syntax>,
    only_q: Option<Syntax>,
    lb_tk_q: Option<Syntax>,
    args_q: Option<Vec<Syntax>>,
    rb_tk_q: Option<Syntax>,
    suffix_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let cfg_items = tactic_opt_config_items(&cfg)?;
    fmt_simp_like_with_generic_config(
        m, lhs, &cfg_items, disch_q, only_q, lb_tk_q, args_q, rb_tk_q, suffix_q,
    )
}

pub fn fmt_rw_like(
    m: &mut FmtM<'_>,
    rw_tk: Syntax,
    cfg_q: Option<Syntax>,
    rules: Syntax,
    loc_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let cfg_items = match cfg_q {
        Some(ref c) => tactic_opt_config_items(c)?,
        None => Vec::new(),
    };
    let mut parts = vec![fmt(m, rw_tk)?];
    parts.extend(fmt_array(m, &cfg_items)?);
    let rw = layouts::pseudo_application(&parts, PseudoApplicationFormat::default());
    let rules_doc = fmt(m, rules)?;
    let loc = fmt_opt(m, loc_q)?;
    Ok(layouts::blocks(
        &[Block::from(rw), Block::from(rules_doc), Block::from(loc)],
        BlocksFormat::default(),
    ))
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_allowappargfill_closed_0 "Lean.Fmt.allowAppArgFill._closed_0" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_allowappargfill_closed_1 "Lean.Fmt.allowAppArgFill._closed_1" = {
        let x_1 = s("Parser");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_allowappargfill_closed_10 "Lean.Fmt.allowAppArgFill._closed_10" = {
        let x_1 = c_l_lean_fmt_allowappargfill_closed_9();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_allowappargfill_closed_2 "Lean.Fmt.allowAppArgFill._closed_2" = {
        let x_1 = s("Term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_allowappargfill_closed_9 "Lean.Fmt.allowAppArgFill._closed_9" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.binderKinds", module = "Lean.Fmt.FmtM.CommonFormatters")] pub c_l_lean_fmt_binderkinds "Lean.Fmt.binderKinds" = {
        let x_1 = c_l_lean_fmt_binderkinds_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_binderkinds_closed_0 "Lean.Fmt.binderKinds._closed_0" = {
        let x_1 = s("hole");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_binderkinds_closed_1 "Lean.Fmt.binderKinds._closed_1" = {
        let x_1 = c_l_lean_fmt_binderkinds_closed_0();
        let x_2 = c_l_lean_fmt_allowappargfill_closed_2();
        let x_3 = c_l_lean_fmt_allowappargfill_closed_1();
        let x_4 = c_l_lean_fmt_allowappargfill_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_binderkinds_closed_2 "Lean.Fmt.binderKinds._closed_2" = {
        let x_1 = s("bracketedBinder");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_binderkinds_closed_3 "Lean.Fmt.binderKinds._closed_3" = {
        let x_1 = c_l_lean_fmt_binderkinds_closed_2();
        let x_2 = c_l_lean_fmt_allowappargfill_closed_2();
        let x_3 = c_l_lean_fmt_allowappargfill_closed_1();
        let x_4 = c_l_lean_fmt_allowappargfill_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_binderkinds_closed_4 "Lean.Fmt.binderKinds._closed_4" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_fmt_binderkinds_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_binderkinds_closed_5 "Lean.Fmt.binderKinds._closed_5" = {
        let x_1 = c_l_lean_fmt_binderkinds_closed_4();
        let x_2 = c_l_lean_fmt_binderkinds_closed_1();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_binderkinds_closed_6 "Lean.Fmt.binderKinds._closed_6" = {
        let x_1 = c_l_lean_fmt_binderkinds_closed_5();
        let x_2 = c_l_lean_fmt_allowappargfill_closed_10();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedBinderWithDependents.default", module = "Lean.Fmt.FmtM.CommonFormatters")] pub c_l_lean_fmt_instinhabitedbinderwithdependents_default "Lean.Fmt.instInhabitedBinderWithDependents.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedbinderwithdependents_default_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedbinderwithdependents_default_closed_0 "Lean.Fmt.instInhabitedBinderWithDependents.default._closed_0" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedbinderwithdependents_default_closed_1 "Lean.Fmt.instInhabitedBinderWithDependents.default._closed_1" = {
        let x_1 = c_l_lean_fmt_instinhabitedbinderwithdependents_default_closed_0();
        let x_2 = boxed(0);
        let x_3 = boxed(0);
        let x_4 = 0u8;
        let x_5 = boxed(0);
        let x_6 = ctor(0, [x_5.clone(), x_3.clone(), x_2.clone(), x_2.clone(), x_1.clone()], 1).u8(0, x_4).finish();
        x_6
    } }
}
