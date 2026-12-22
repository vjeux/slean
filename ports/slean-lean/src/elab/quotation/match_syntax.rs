//! Port of Lean v4.35.0's `src/Lean/Elab/Quotation.lean` (Copyright (c) 2019 Microsoft
//! Corporation, Sebastian Ullrich, Apache 2.0), its `match` half: syntax quotations as patterns
//! (`getHeadInfo`, `deduplicate`, `compileStxMatch`, `match_syntax.expand`).
//!
//! A pattern's head information (`HeadInfo`: the check it induces, how it fares under another
//! pattern's check, the code running the check) is a Rust value here: its two functions are Rust
//! closures, called only by `compileStxMatch`. The quotations of the implementation are built as
//! the compiled ones build them ([`super::elab`]'s quotation context).

#![forbid(unsafe_code)]

use std::rc::Rc;

use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::prelude::{Name, NameView, SourceInfo, Syntax, SyntaxView, TSyntax};
use lean_types::lean::elab::quotation::{HeadCheck, HeadCheckApi as _, HeadCheckView};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, Prod};

use super::elab::{Alt, quot_of, unhygienic_quot};
use crate::elab::quot::{Quot, arg, args, name, num_args};

type R<T> = Result<T, Exception>;

fn s(text: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(text))
}

pub(crate) fn tsyntax(stx: Syntax) -> TSyntax {
    TSyntax::from_obj(stx.into_obj())
}

pub(crate) fn raw(t: &TSyntax) -> Syntax {
    Syntax::from_obj(t.as_obj().clone())
}

pub(crate) fn term_kind(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

pub(crate) fn decl(parts: &[&str]) -> lean_types::init::prelude::Preresolved {
    use lean_types::init::prelude::PreresolvedApi as _;
    lean_types::init::prelude::Preresolved::decl(name(parts), List::nil())
}

pub(crate) fn namespace(parts: &[&str]) -> lean_types::init::prelude::Preresolved {
    use lean_types::init::prelude::PreresolvedApi as _;
    lean_types::init::prelude::Preresolved::namespace(name(parts))
}

/// The namespaces open at this half's quotations (their `hygieneInfo` preresolved names):
/// `Quotation.lean`'s, with the `open HeadCheck` and `open MatchResult` above them, innermost
/// first.
const OPEN: &[&[&str]] = &[
    &["Lean", "Elab", "Term", "Quotation"],
    &["Lean", "Elab", "Term", "Quotation", "MatchResult"],
    &["Lean", "Elab", "Term", "Quotation", "HeadCheck"],
    &["Lean", "TSyntax", "Compat"],
    &["Lean", "Meta"],
    &["Lean", "Syntax"],
    &["Lean", "Parser", "Term"],
];

fn app(q: &Quot, f: Syntax, xs: Vec<Syntax>) -> Syntax {
    q.node(term_kind("app"), vec![f, q.null(xs)])
}

fn ident_pre(q: &Quot, raw_name: &str, pre: Vec<lean_types::init::prelude::Preresolved>) -> Syntax {
    let val = slean_init::core_data::init::meta::defs::string_to_name(LString::new(raw_name));
    q.ident_pre(raw_name, val, pre)
}

/// `have x := v; body` quoted.
fn quoted_have(q: &Quot, x: Syntax, v: Syntax, body: Syntax) -> Syntax {
    q.node(
        term_kind("have"),
        vec![
            q.atom("have"),
            q.node(term_kind("letConfig"), vec![q.null(Vec::new())]),
            q.node(
                term_kind("letDecl"),
                vec![q.node(
                    term_kind("letIdDecl"),
                    vec![
                        q.node(term_kind("letId"), vec![x]),
                        q.null(Vec::new()),
                        q.null(Vec::new()),
                        q.atom(":="),
                        v,
                    ],
                )],
            ),
            q.atom(";"),
            body,
        ],
    )
}

fn discr(q: &Quot) -> Syntax {
    q.ident("__discr")
}

fn explicit(q: &Quot, raw_name: &str, pre: Vec<lean_types::init::prelude::Preresolved>) -> Syntax {
    q.node(
        term_kind("explicit"),
        vec![q.atom("@"), ident_pre(q, raw_name, pre)],
    )
}

fn quote_nat(n: usize) -> Syntax {
    crate::elab::quot::quote_nat(&Nat::from_u64(n as u64))
}

fn quote_names(ks: &[Name]) -> Syntax {
    super::elab::quote_name_list_pub(List::from_vec(ks.to_vec()))
}

/// `Unhygienic.run `(`($(arg)))`: a quotation pattern of `arg`.
fn unhygienic_quot_pat(arg: Syntax) -> TSyntax {
    let q = unhygienic_quot();
    tsyntax(q.node(term_kind("quot"), vec![q.atom("`("), arg, q.atom(")")]))
}

/// `Unhygienic.run `(_)`.
fn unhygienic_hole() -> TSyntax {
    let q = unhygienic_quot();
    tsyntax(q.node(term_kind("hole"), vec![q.atom("_")]))
}

/// An alternative's right-hand side rewritten in `TermElabM`.
type RhsFn = Rc<dyn Fn(&mut TermM<'_>, Syntax) -> R<Syntax>>;
/// An alternative rewritten in `TermElabM` (a covered pattern's transformation).
type AltFn = Rc<dyn Fn(&mut TermM<'_>, Alt) -> R<Alt>>;

/// `MatchResult`.
#[derive(Clone)]
pub enum MatchResult {
    /// `covered f exhaustive`.
    Covered(AltFn, bool),
    /// `uncovered`.
    Uncovered,
    /// `undecided`.
    Undecided,
}

impl MatchResult {
    /// `repr` (`instReprMatchResult`): what the `Elab.match_syntax.onMatch` trace shows.
    fn repr(&self) -> MessageData {
        match self {
            MatchResult::Covered(_, e) => s(if *e {
                "covered _ true"
            } else {
                "covered _ false"
            }),
            MatchResult::Uncovered => s("uncovered"),
            MatchResult::Undecided => s("undecided"),
        }
    }
}

/// The `yes` continuation of a head check: the code for the new discriminants.
type Yes<'f> = &'f dyn Fn(&mut TermM<'_>, Vec<Syntax>) -> R<Syntax>;
/// The `no` continuation of a head check.
type No<'f> = &'f dyn Fn(&mut TermM<'_>) -> R<Syntax>;

/// `HeadInfo`: the check a pattern induces, how a pattern fares under a check, and the code
/// running the check on `__discr`.
#[derive(Clone)]
pub struct HeadInfo {
    pub check: HeadCheck,
    pub on_match: Rc<dyn Fn(&HeadCheck) -> MatchResult>,
    #[allow(clippy::type_complexity)]
    pub do_match: Rc<dyn Fn(&mut TermM<'_>, Yes<'_>, No<'_>) -> R<Syntax>>,
}

fn pure_rhs() -> RhsFn {
    Rc::new(|_, stx| Ok(stx))
}

/// `adaptRhs fn alt`.
fn adapt_rhs(m: &mut TermM<'_>, f: &RhsFn, alt: Alt) -> R<Alt> {
    let rhs = f(m, raw(alt.snd()))?;
    Ok(Prod::new(alt.fst().clone(), tsyntax(rhs)))
}

/// `unconditionally rhsFn`.
fn unconditionally(rhs_fn: RhsFn) -> HeadInfo {
    HeadInfo {
        check: HeadCheck::unconditional(),
        do_match: Rc::new(|m, yes, _no| yes(m, Vec::new())),
        on_match: Rc::new(move |taken| {
            let taken2 = taken.clone();
            let f = rhs_fn.clone();
            let exh = matches!(taken.view(), HeadCheckView::Unconditional);
            MatchResult::Covered(
                Rc::new(move |m, alt| {
                    let alt = super::elab::no_op_match_adapt_pats(&taken2, alt);
                    adapt_rhs(m, &f, alt)
                }),
                exh,
            )
        }),
    }
}

fn shape(ks: &[Name], arity: Option<usize>) -> HeadCheck {
    HeadCheck::shape(
        List::from_vec(ks.to_vec()),
        match arity {
            Some(n) => lean_types::Option::some(Nat::from_u64(n as u64)),
            None => lean_types::Option::none(),
        },
    )
}

fn struct_eq(a: &Syntax, b: &Syntax) -> bool {
    slean_init::core_data::init::meta::defs::syntax_struct_eq(a, b)
}

/// The simple name of a splice kind (`optional`, `many`, `sepBy`), if it is one.
fn simple_name(n: &lean_types::Option<Name>) -> Option<String> {
    n.get().and_then(|n| match n.view() {
        NameView::Str { pre, str: s } if *pre == Name::anonymous() => Some(s.as_str().to_string()),
        _ => None,
    })
}

/// `getHeadInfo alt` (private): the head information of the first pattern of `alt`.
pub fn get_head_info(m: &mut TermM<'_>, alt: &Alt) -> R<HeadInfo> {
    let pat = raw(&super::elab::list_head_bang(
        &lean_types::init::prelude::Inhabited::mk(tsyntax(Syntax::missing())),
        alt.fst(),
    ));
    if crate::data::vocab::syntax::is_quot(&pat) {
        let quoted = crate::data::vocab::syntax::get_quot_content(pat.clone());
        if let Some(p) = crate::data::vocab::syntax::antiquot_kind_q(&quoted).get() {
            if let Some(n) = super::util::get_antiquot_kind_spec_q(&quoted).get() {
                super::elab::try_add_syntax_node_kind_info(m, n.clone(), p.fst().clone())?;
            }
        }
        if slean_init::core_data::init::meta::defs::syntax_is_atom(&quoted)
            || crate::elab::quot::is_of_kind(&quoted, &name(&["patternIgnore"]))
        {
            return Ok(unconditionally(pure_rhs()));
        }
        if crate::data::vocab::syntax::is_token_antiquot(quoted.clone()) {
            let t = crate::data::vocab::syntax::get_antiquot_term(&quoted);
            return Ok(unconditionally(Rc::new(move |m, rhs| {
                let q = quot_of(m);
                Ok(quoted_have(&q, t.clone(), discr(&q), rhs))
            })));
        }
        let canonical = crate::data::vocab::syntax::get_canonical_antiquot(quoted.clone());
        if crate::data::vocab::syntax::is_antiquots(quoted.clone())
            && !crate::data::vocab::syntax::is_escaped_antiquot(&canonical)
        {
            let kinds = crate::data::vocab::syntax::antiquot_kinds(quoted.clone());
            let ks: Vec<Name> = kinds.iter().map(|p| p.fst().clone()).collect();
            let pseudo_all = kinds.iter().all(|p| p.snd().get());
            let anti = crate::data::vocab::syntax::get_antiquot_term(&canonical);
            let rhs_fn: RhsFn = if crate::elab::quot::is_of_kind(&anti, &term_kind("hole")) {
                pure_rhs()
            } else if matches!(anti.view(), SyntaxView::Ident { .. }) {
                let (id, ks2) = (anti.clone(), ks.clone());
                Rc::new(move |m, stx| {
                    let q = quot_of(m);
                    let mk = explicit(
                        &q,
                        "TSyntax.mk",
                        vec![
                            decl(&["Lean", "TSyntax", "mk"]),
                            namespace(&["Lean", "TSyntax", "mk"]),
                        ],
                    );
                    let v = app(&q, mk, vec![quote_names(&ks2), discr(&q)]);
                    Ok(quoted_have(&q, id.clone(), v, stx))
                })
            } else {
                let anti = anti.clone();
                Rc::new(move |m, _| {
                    crate::elab::port_util::throw_error_at(
                        m,
                        &anti,
                        s("unsupported antiquotation kind in pattern"),
                    )
                })
            };
            if crate::elab::quot::is_none(&arg(&canonical, 3)) || pseudo_all {
                return Ok(unconditionally(rhs_fn));
            }
            let ks_on = ks.clone();
            let ks_do = ks.clone();
            return Ok(HeadInfo {
                check: shape(&ks, None),
                on_match: Rc::new(move |taken| match taken.view() {
                    HeadCheckView::Shape { k: ks2, arity } => {
                        let ks2: Vec<Name> = ks2.iter().cloned().collect();
                        if ks2 == ks_on {
                            let taken2 = taken.clone();
                            let f = rhs_fn.clone();
                            MatchResult::Covered(
                                Rc::new(move |m, alt| {
                                    let alt = super::elab::no_op_match_adapt_pats(&taken2, alt);
                                    adapt_rhs(m, &f, alt)
                                }),
                                arity.get().is_none(),
                            )
                        } else {
                            MatchResult::Uncovered
                        }
                    }
                    _ => MatchResult::Undecided,
                }),
                do_match: Rc::new(move |m, yes, no| {
                    let q = quot_of(m);
                    let mut cond = ident_pre(&q, "false", vec![decl(&["Bool", "false"])]);
                    for k in &ks_do {
                        let q = quot_of(m);
                        let is_of = app(
                            &q,
                            ident_pre(
                                &q,
                                "Syntax.isOfKind",
                                vec![decl(&["Lean", "Syntax", "isOfKind"])],
                            ),
                            vec![discr(&q), crate::elab::quot::quote_name(k)],
                        );
                        cond = app(
                            &q,
                            ident_pre(&q, "or", vec![decl(&["Bool", "or"])]),
                            vec![cond, q.paren(OPEN, is_of)],
                        );
                    }
                    let y = yes(m, Vec::new())?;
                    let n = no(m)?;
                    let q = quot_of(m);
                    Ok(app(
                        &q,
                        ident_pre(&q, "cond", vec![decl(&["cond"]), namespace(&["cond"])]),
                        vec![cond, y, n],
                    ))
                }),
            });
        }
        if crate::data::vocab::syntax::is_antiquot_suffix_splice(&quoted) {
            return crate::elab::port_util::throw_error_at(
                m,
                &quoted,
                s("unexpected antiquotation splice"),
            );
        }
        if crate::data::vocab::syntax::is_antiquot_splice(&quoted) {
            return crate::elab::port_util::throw_error_at(
                m,
                &quoted,
                s("unexpected antiquotation splice"),
            );
        }
        let qargs = args(&quoted);
        if qargs.len() == 1 && crate::data::vocab::syntax::is_antiquot_suffix_splice(&qargs[0]) {
            let splice = qargs[0].clone();
            let inner = crate::data::vocab::syntax::get_antiquot_suffix_splice_inner(&splice);
            let ks: Vec<Name> = crate::data::vocab::syntax::antiquot_kinds(inner.clone())
                .iter()
                .map(|p| p.fst().clone())
                .collect();
            let anti = crate::data::vocab::syntax::get_antiquot_term(
                &crate::data::vocab::syntax::get_canonical_antiquot(inner),
            );
            let rhs_fn: RhsFn = if crate::elab::quot::is_of_kind(&anti, &term_kind("hole")) {
                pure_rhs()
            } else if matches!(anti.view(), SyntaxView::Ident { .. }) {
                let (id, quoted2) = (anti.clone(), quoted.clone());
                Rc::new(move |m, rhs| {
                    let kind = crate::data::vocab::syntax::antiquot_suffix_splice_q(&splice);
                    let q = quot_of(m);
                    let paren_app = |f: &str, pre: Vec<lean_types::init::prelude::Preresolved>| {
                        q.paren(OPEN, app(&q, ident_pre(&q, f, pre), vec![discr(&q)]))
                    };
                    let v = match simple_name(&kind).as_deref() {
                        Some("optional") => {
                            let mk = explicit(
                                &q,
                                "TSyntax.mk",
                                vec![
                                    decl(&["Lean", "TSyntax", "mk"]),
                                    namespace(&["Lean", "TSyntax", "mk"]),
                                ],
                            );
                            app(
                                &q,
                                ident_pre(&q, "Option.map", vec![decl(&["Option", "map"])]),
                                vec![
                                    q.paren(OPEN, app(&q, mk, vec![quote_names(&ks)])),
                                    paren_app(
                                        "Syntax.getOptional?",
                                        vec![decl(&["Lean", "Syntax", "getOptional?"])],
                                    ),
                                ],
                            )
                        }
                        Some("many") => {
                            let mk = explicit(
                                &q,
                                "TSyntaxArray.mk",
                                vec![decl(&["Lean", "TSyntaxArray", "mk"])],
                            );
                            app(
                                &q,
                                mk,
                                vec![
                                    quote_names(&ks),
                                    paren_app(
                                        "Syntax.getArgs",
                                        vec![decl(&["Lean", "Syntax", "getArgs"])],
                                    ),
                                ],
                            )
                        }
                        Some("sepBy") => {
                            let mk = explicit(
                                &q,
                                "TSepArray.mk",
                                vec![
                                    decl(&["Lean", "Syntax", "TSepArray", "mk"]),
                                    namespace(&["Lean", "Syntax", "TSepArray", "mk"]),
                                ],
                            );
                            let sep = Syntax::from_obj(
                                slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
                                    super::elab::get_sep_from_splice(&splice),
                                    SourceInfo::none(),
                                )
                                .into_obj(),
                            );
                            app(
                                &q,
                                mk,
                                vec![
                                    quote_names(&ks),
                                    sep,
                                    paren_app(
                                        "Syntax.getArgs",
                                        vec![decl(&["Lean", "Syntax", "getArgs"])],
                                    ),
                                ],
                            )
                        }
                        _ => {
                            let k = kind.get().cloned().unwrap_or_else(Name::anonymous);
                            let msg = MessageData::compose(
                                MessageData::compose(
                                    s("invalid antiquotation suffix splice kind `"),
                                    crate::data::vocab::message::message_of_name(k),
                                ),
                                s("`"),
                            );
                            return crate::elab::port_util::throw_error_at(m, &quoted2, msg);
                        }
                    };
                    Ok(quoted_have(&q, id.clone(), v, rhs))
                })
            } else {
                let anti = anti.clone();
                Rc::new(move |m, _| {
                    crate::elab::port_util::throw_error_at(
                        m,
                        &anti,
                        s("unsupported antiquotation kind in pattern"),
                    )
                })
            };
            return Ok(unconditionally(rhs_fn));
        }
        if qargs.len() == 1 && crate::data::vocab::syntax::is_antiquot_splice(&qargs[0]) {
            return Ok(splice_head_info(pat.clone(), qargs[0].clone()));
        }
        if let Some(idx) = qargs.iter().position(|a| {
            crate::data::vocab::syntax::is_antiquot_suffix_splice(a)
                || crate::data::vocab::syntax::is_antiquot_splice(a)
        }) {
            return Ok(slice_head_info(&quoted, idx));
        }
        return Ok(shape_head_info(m, &quoted));
    }
    if crate::elab::quot::is_of_kind(&pat, &term_kind("hole")) {
        return Ok(unconditionally(pure_rhs()));
    }
    if crate::elab::quot::is_of_kind(&pat, &name(&["ident"])) {
        let id = pat.clone();
        return Ok(unconditionally(Rc::new(move |m, rhs| {
            let q = quot_of(m);
            Ok(quoted_have(&q, id.clone(), discr(&q), rhs))
        })));
    }
    if crate::elab::quot::is_of_kind(&pat, &term_kind("namedPattern"))
        && crate::elab::quot::is_of_kind(&arg(&pat, 0), &name(&["ident"]))
        && crate::elab::quot::matches_null(&arg(&pat, 2), 0)
    {
        let id = arg(&pat, 0);
        let inner_pat = arg(&pat, 3);
        let rest: Vec<TSyntax> = alt.fst().iter().skip(1).cloned().collect();
        let mut pats = vec![tsyntax(inner_pat)];
        pats.extend(rest);
        let info = get_head_info(m, &Prod::new(List::from_vec(pats), alt.snd().clone()))?;
        let inner_on_match = info.on_match.clone();
        return Ok(HeadInfo {
            on_match: Rc::new(move |taken| match inner_on_match(taken) {
                MatchResult::Covered(f, exh) => {
                    let id = id.clone();
                    MatchResult::Covered(
                        Rc::new(move |m, alt| {
                            let alt = f(m, alt)?;
                            let id = id.clone();
                            let rhs_fn: RhsFn = Rc::new(move |m, rhs| {
                                let q = quot_of(m);
                                Ok(quoted_have(&q, id.clone(), discr(&q), rhs))
                            });
                            adapt_rhs(m, &rhs_fn, alt)
                        }),
                        exh,
                    )
                }
                r => r,
            }),
            ..info
        });
    }
    let msg = MessageData::compose(
        s("match (syntax) : unexpected pattern kind "),
        crate::data::vocab::message_format::of_syntax(pat.clone()),
    );
    crate::elab::port_util::throw_error_at(m, &pat, msg)
}

/// The head information of `` `($[…]*) `` (a splice as the only argument).
fn splice_head_info(pat: Syntax, splice: Syntax) -> HeadInfo {
    let pat_on = pat.clone();
    HeadInfo {
        check: HeadCheck::other(pat),
        on_match: Rc::new(move |taken| match taken.view() {
            HeadCheckView::Other { pat: p2 } if struct_eq(p2, &pat_on) => {
                MatchResult::Covered(Rc::new(|_, alt| Ok(alt)), true)
            }
            _ => MatchResult::Undecided,
        }),
        do_match: Rc::new(move |m, yes, no| {
            let k = crate::data::vocab::syntax::antiquot_splice_kind_q(&splice);
            let contents: Vec<Syntax> =
                crate::data::vocab::syntax::get_antiquot_splice_contents(&splice)
                    .iter()
                    .cloned()
                    .collect();
            let ids: Vec<Syntax> = super::util::get_antiquotation_ids(m, splice.clone())?
                .iter()
                .map(raw)
                .collect();
            let y = yes(m, Vec::new())?;
            let n = no(m)?;
            let kind = simple_name(&k);
            if kind.as_deref() == Some("optional") {
                let none = {
                    let q = quot_of(m);
                    ident_pre(&q, "none", vec![decl(&["Option", "none"])])
                };
                let nones: Vec<Syntax> = ids.iter().map(|_| none.clone()).collect();
                let q = quot_of(m);
                let unit = || {
                    q.node(
                        term_kind("tuple"),
                        vec![
                            q.node(
                                term_kind("hygienicLParen"),
                                vec![
                                    q.atom("("),
                                    q.node(name(&["hygieneInfo"]), vec![q.hygiene_ident(OPEN)]),
                                ],
                            ),
                            q.null(Vec::new()),
                            q.atom(")"),
                        ],
                    )
                };
                let yes_id = || q.ident("yes");
                let mut binders = vec![q.node(term_kind("hole"), vec![q.atom("_")])];
                binders.extend(ids.iter().cloned());
                let let_decl = q.node(
                    term_kind("letDecl"),
                    vec![q.node(
                        term_kind("letIdDecl"),
                        vec![
                            q.node(term_kind("letId"), vec![yes_id()]),
                            q.null(binders),
                            q.null(Vec::new()),
                            q.atom(":="),
                            y,
                        ],
                    )],
                );
                let mut none_args = vec![unit()];
                none_args.extend(nones);
                let then_ = app(&q, yes_id(), none_args);
                let mut some_args = vec![unit()];
                some_args.extend(ids.iter().map(|id| {
                    q.paren(
                        OPEN,
                        app(
                            &q,
                            ident_pre(&q, "some", vec![decl(&["Option", "some"])]),
                            vec![id.clone()],
                        ),
                    )
                }));
                let null_contents = Syntax::node(
                    SourceInfo::none(),
                    crate::elab::quot::null_kind(),
                    LArray::from_vec(contents),
                );
                let quot_pat = q.node(
                    term_kind("quot"),
                    vec![q.atom("`("), null_contents, q.atom(")")],
                );
                let match_ = quoted_match(
                    &q,
                    vec![discr(&q)],
                    vec![
                        (vec![quot_pat], app(&q, yes_id(), some_args)),
                        (vec![q.node(term_kind("hole"), vec![q.atom("_")])], n),
                    ],
                );
                let ite = q.node(
                    name(&["termIfThenElse"]),
                    vec![
                        q.atom("if"),
                        ident_pre(&q, "__discr.isNone", Vec::new()),
                        q.atom("then"),
                        then_,
                        q.atom("else"),
                        match_,
                    ],
                );
                return Ok(q.node(
                    term_kind("let_delayed"),
                    vec![q.atom("let_delayed"), let_decl, q.atom(";"), ite],
                ));
            }
            let mut discrs = {
                let q = quot_of(m);
                app(
                    &q,
                    ident_pre(
                        &q,
                        "Syntax.getArgs",
                        vec![decl(&["Lean", "Syntax", "getArgs"])],
                    ),
                    vec![discr(&q)],
                )
            };
            if kind.as_deref() == Some("sepBy") {
                let q = quot_of(m);
                discrs = app(
                    &q,
                    ident_pre(
                        &q,
                        "Array.getSepElems",
                        vec![decl(&["Array", "getSepElems"])],
                    ),
                    vec![discrs],
                );
            }
            let tuple = super::elab::mk_tuple(m, &ids);
            let mut y = y;
            let res_id = if ids.len() == 1 {
                ids[0].clone()
            } else {
                for id in &ids {
                    let q = quot_of(m);
                    let map = app(
                        &q,
                        ident_pre(&q, "tuples.map", Vec::new()),
                        vec![q.paren(OPEN, quoted_fun1(&q, tuple.clone(), id.clone()))],
                    );
                    y = quoted_have(&q, id.clone(), map, y);
                }
                let q = quot_of(m);
                q.ident("tuples")
            };
            let contents = if contents.len() == 1 {
                contents[0].clone()
            } else {
                Syntax::node(
                    SourceInfo::none(),
                    crate::elab::quot::null_kind(),
                    LArray::from_vec(contents),
                )
            };
            let q = quot_of(m);
            let quot_pat = q.node(term_kind("quot"), vec![q.atom("`("), contents, q.atom(")")]);
            let no_err = |t: Syntax| {
                q.node(
                    term_kind("noErrorIfUnused"),
                    vec![q.atom("no_error_if_unused%"), t],
                )
            };
            let some_tuple = app(
                &q,
                ident_pre(&q, "some", vec![decl(&["Option", "some"])]),
                vec![tuple.clone()],
            );
            let none = || ident_pre(&q, "none", vec![decl(&["Option", "none"])]);
            let fun_alts = q.node(
                term_kind("matchAlts"),
                vec![q.null(vec![
                    match_alt(&q, vec![quot_pat], no_err(some_tuple)),
                    match_alt(
                        &q,
                        vec![q.node(term_kind("hole"), vec![q.atom("_")])],
                        no_err(none()),
                    ),
                ])],
            );
            let mapm = app(
                &q,
                q.node(
                    term_kind("proj"),
                    vec![discrs, q.atom("."), q.ident("mapM")],
                ),
                vec![q.node(term_kind("fun"), vec![q.atom("fun"), fun_alts])],
            );
            let some_res = app(
                &q,
                ident_pre(&q, "some", vec![decl(&["Option", "some"])]),
                vec![res_id],
            );
            Ok(quoted_match(
                &q,
                vec![q.paren(OPEN, mapm)],
                vec![(vec![some_res], y), (vec![none()], n)],
            ))
        }),
    }
}

/// The head information of a pattern with a splice among other arguments (at `idx`): `slice`.
fn slice_head_info(quoted: &Syntax, idx: usize) -> HeadInfo {
    let n_args = num_args(quoted);
    let num_suffix = n_args - 1 - idx;
    let quoted_on = quoted.clone();
    HeadInfo {
        check: HeadCheck::slice(Nat::from_u64(idx as u64), Nat::from_u64(num_suffix as u64)),
        on_match: Rc::new(move |taken| match taken.view() {
            HeadCheckView::Slice {
                num_prefix,
                num_suffix: s2,
            } => {
                if *num_prefix == Nat::from_u64(idx as u64)
                    && *s2 == Nat::from_u64(num_suffix as u64)
                {
                    let arg_pats: Vec<TSyntax> = args(&quoted_on)
                        .into_iter()
                        .enumerate()
                        .map(|(i, a)| {
                            let a = if i == idx {
                                Syntax::node(
                                    SourceInfo::none(),
                                    crate::elab::quot::null_kind(),
                                    LArray::from_vec(vec![a]),
                                )
                            } else {
                                a
                            };
                            unhygienic_quot_pat(a)
                        })
                        .collect();
                    MatchResult::Covered(
                        Rc::new(move |_, alt: Alt| {
                            let mut pats = arg_pats.clone();
                            pats.extend(alt.fst().iter().cloned());
                            Ok(Prod::new(List::from_vec(pats), alt.snd().clone()))
                        }),
                        true,
                    )
                } else {
                    MatchResult::Uncovered
                }
            }
            _ => MatchResult::Undecided,
        }),
        do_match: Rc::new(move |m, yes, no| {
            let mut prefix = Vec::new();
            for i in 0..idx {
                let q = quot_of(m);
                prefix.push(app(
                    &q,
                    ident_pre(
                        &q,
                        "Syntax.getArg",
                        vec![decl(&["Lean", "Syntax", "getArg"])],
                    ),
                    vec![discr(&q), quote_nat(i)],
                ));
            }
            let slice = {
                let q = quot_of(m);
                let sub = q.paren(
                    OPEN,
                    app(
                        &q,
                        ident_pre(
                            &q,
                            "Nat.sub",
                            vec![decl(&["Nat", "sub"]), namespace(&["Nat", "sub"])],
                        ),
                        vec![
                            ident_pre(&q, "__discr.getNumArgs", Vec::new()),
                            quote_nat(num_suffix),
                        ],
                    ),
                );
                let extract = q.paren(
                    OPEN,
                    app(
                        &q,
                        ident_pre(&q, "__discr.getArgs.extract", Vec::new()),
                        vec![quote_nat(idx), sub],
                    ),
                );
                app(
                    &q,
                    ident_pre(&q, "mkNullNode", vec![decl(&["Lean", "mkNullNode"])]),
                    vec![extract],
                )
            };
            let mut suffix = Vec::new();
            for i in 0..num_suffix {
                let q = quot_of(m);
                let sub = q.paren(
                    OPEN,
                    app(
                        &q,
                        ident_pre(
                            &q,
                            "Nat.sub",
                            vec![decl(&["Nat", "sub"]), namespace(&["Nat", "sub"])],
                        ),
                        vec![
                            ident_pre(&q, "__discr.getNumArgs", Vec::new()),
                            quote_nat(num_suffix - i),
                        ],
                    ),
                );
                suffix.push(app(
                    &q,
                    ident_pre(
                        &q,
                        "Syntax.getArg",
                        vec![decl(&["Lean", "Syntax", "getArg"])],
                    ),
                    vec![discr(&q), sub],
                ));
            }
            let mut new_discrs = prefix;
            new_discrs.push(slice);
            new_discrs.extend(suffix);
            let y = yes(m, new_discrs)?;
            let n = no(m)?;
            let q = quot_of(m);
            let ge = q.paren(
                OPEN,
                app(
                    &q,
                    ident_pre(&q, "GE.ge", vec![decl(&["GE", "ge"])]),
                    vec![
                        ident_pre(&q, "__discr.getNumArgs", Vec::new()),
                        quote_nat(n_args - 1),
                    ],
                ),
            );
            Ok(app(
                &q,
                ident_pre(&q, "ite", vec![decl(&["ite"])]),
                vec![ge, y, n],
            ))
        }),
    }
}

/// The head information of a pattern matching a node's kind and arity (or an identifier or
/// literal exactly).
fn shape_head_info(_m: &mut TermM<'_>, quoted: &Syntax) -> HeadInfo {
    let quoted = crate::data::vocab::syntax::unescape_antiquot(quoted.clone());
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(quoted.clone());
    let lit = crate::data::vocab::syntax::is_lit_kind(&kind);
    let arg_pats: Vec<TSyntax> = args(&quoted).into_iter().map(unhygienic_quot_pat).collect();
    let is_ident = matches!(quoted.view(), SyntaxView::Ident { .. });
    let check = if is_ident || lit {
        HeadCheck::other(quoted.clone())
    } else {
        shape(std::slice::from_ref(&kind), Some(arg_pats.len()))
    };
    let (quoted_on, kind_on, arg_pats_on) = (quoted.clone(), kind.clone(), arg_pats.clone());
    let n = arg_pats.len();
    HeadInfo {
        check,
        on_match: Rc::new(move |taken| match taken.view() {
            HeadCheckView::Other { pat: stx2 } => {
                if is_ident || lit {
                    if struct_eq(&quoted_on, stx2) {
                        MatchResult::Covered(Rc::new(|_, alt| Ok(alt)), true)
                    } else {
                        MatchResult::Uncovered
                    }
                } else {
                    MatchResult::Undecided
                }
            }
            HeadCheckView::Shape { k: ks, arity } => {
                let ks: Vec<Name> = ks.iter().cloned().collect();
                if ks == vec![kind_on.clone()] && arity.get() == Some(&Nat::from_u64(n as u64)) {
                    let arg_pats = arg_pats_on.clone();
                    MatchResult::Covered(
                        Rc::new(move |_, alt: Alt| {
                            let mut pats = arg_pats.clone();
                            pats.extend(alt.fst().iter().cloned());
                            Ok(Prod::new(List::from_vec(pats), alt.snd().clone()))
                        }),
                        true,
                    )
                } else {
                    MatchResult::Uncovered
                }
            }
            _ => MatchResult::Undecided,
        }),
        do_match: Rc::new(move |m, yes, no| {
            let (cond, new_discrs) = if lit {
                let q = quot_of(m);
                let val = slean_init::core_data::init::meta::defs::syntax_is_lit_q(&kind, &quoted);
                let val = val.get().cloned().unwrap_or_else(|| {
                    lean_types::externs::init::prelude::panic_core(
                        &lean_types::init::prelude::Inhabited::mk(LString::new("")),
                        LString::new(
                            "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
                        ),
                    )
                });
                let lit_q = Syntax::from_obj(
                    slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
                        val,
                        SourceInfo::none(),
                    )
                    .into_obj(),
                );
                let cond = app(
                    &q,
                    ident_pre(
                        &q,
                        "Syntax.matchesLit",
                        vec![
                            decl(&["Lean", "Syntax", "matchesLit"]),
                            namespace(&["Lean", "Syntax", "matchesLit"]),
                        ],
                    ),
                    vec![discr(&q), crate::elab::quot::quote_name(&kind), lit_q],
                );
                (cond, Vec::new())
            } else {
                let q = quot_of(m);
                let cond = if kind == crate::elab::quot::null_kind() {
                    app(
                        &q,
                        ident_pre(
                            &q,
                            "Syntax.matchesNull",
                            vec![decl(&["Lean", "Syntax", "matchesNull"])],
                        ),
                        vec![discr(&q), quote_nat(n)],
                    )
                } else if kind == name(&["ident"]) {
                    app(
                        &q,
                        ident_pre(
                            &q,
                            "Syntax.matchesIdent",
                            vec![decl(&["Lean", "Syntax", "matchesIdent"])],
                        ),
                        vec![
                            discr(&q),
                            crate::elab::quot::quote_name(
                                &slean_init::core_data::init::prelude::syntax_get_id(&quoted),
                            ),
                        ],
                    )
                } else {
                    app(
                        &q,
                        ident_pre(
                            &q,
                            "Syntax.isOfKind",
                            vec![decl(&["Lean", "Syntax", "isOfKind"])],
                        ),
                        vec![discr(&q), crate::elab::quot::quote_name(&kind)],
                    )
                };
                let mut ds = Vec::new();
                for i in 0..n {
                    let q = quot_of(m);
                    ds.push(app(
                        &q,
                        ident_pre(
                            &q,
                            "Syntax.getArg",
                            vec![decl(&["Lean", "Syntax", "getArg"])],
                        ),
                        vec![discr(&q), quote_nat(i)],
                    ));
                }
                (cond, ds)
            };
            let y = yes(m, new_discrs)?;
            let no_ = no(m)?;
            let q = quot_of(m);
            let eq = q.paren(
                OPEN,
                app(
                    &q,
                    ident_pre(&q, "Eq", vec![decl(&["Eq"]), namespace(&["Eq"])]),
                    vec![cond, ident_pre(&q, "true", vec![decl(&["Bool", "true"])])],
                ),
            );
            Ok(app(
                &q,
                ident_pre(&q, "ite", vec![decl(&["ite"])]),
                vec![eq, y, no_],
            ))
        }),
    }
}

/// `fun x => body` quoted.
pub(crate) fn quoted_fun1(q: &Quot, x: Syntax, body: Syntax) -> Syntax {
    q.node(
        term_kind("fun"),
        vec![
            q.atom("fun"),
            q.node(
                term_kind("basicFun"),
                vec![q.null(vec![x]), q.null(Vec::new()), q.atom("=>"), body],
            ),
        ],
    )
}

/// `mkAtom ","`.
pub(crate) fn comma() -> Syntax {
    Syntax::atom(SourceInfo::none(), LString::new(","))
}

pub(crate) fn sep_array(xs: Vec<Syntax>, sep: Syntax) -> Vec<Syntax> {
    let mut out = Vec::new();
    for (i, x) in xs.into_iter().enumerate() {
        if i > 0 {
            out.push(sep.clone());
        }
        out.push(x);
    }
    out
}

/// `| p₁, p₂, … => rhs` quoted.
fn match_alt(q: &Quot, pats: Vec<Syntax>, rhs: Syntax) -> Syntax {
    q.node(
        term_kind("matchAlt"),
        vec![
            q.atom("|"),
            q.null(vec![q.null(sep_array(pats, comma()))]),
            q.atom("=>"),
            rhs,
        ],
    )
}

/// `match d₁, d₂, … with alts` quoted.
fn quoted_match(q: &Quot, discrs: Vec<Syntax>, alts: Vec<(Vec<Syntax>, Syntax)>) -> Syntax {
    let discrs: Vec<Syntax> = discrs
        .into_iter()
        .map(|d| q.node(term_kind("matchDiscr"), vec![q.null(Vec::new()), d]))
        .collect();
    let alts: Vec<Syntax> = alts.into_iter().map(|(p, r)| match_alt(q, p, r)).collect();
    q.node(
        term_kind("match"),
        vec![
            q.atom("match"),
            q.null(Vec::new()),
            q.null(Vec::new()),
            q.null(sep_array(discrs, comma())),
            q.atom("with"),
            q.node(term_kind("matchAlts"), vec![q.null(alts)]),
        ],
    )
}

/// `deduplicate floatedLetDecls alt` (private): the right-hand side bound to a fresh
/// `let_delayed rhs` (its pattern variables as parameters) unless it already is such a call.
pub fn deduplicate(m: &mut TermM<'_>, floated: &mut Vec<Syntax>, alt: Alt) -> R<Alt> {
    let rhs = raw(alt.snd());
    if crate::elab::quot::is_of_kind(&rhs, &term_kind("app"))
        && crate::elab::quot::is_of_kind(&arg(&rhs, 0), &name(&["ident"]))
        && args(&arg(&rhs, 1))
            .iter()
            .all(|a| crate::elab::quot::is_of_kind(a, &name(&["ident"])))
    {
        return Ok(alt);
    }
    crate::elab::term::term_elab_m::with_fresh_macro_scope_r(m, |m| {
        let pats = LArray::from_vec(alt.fst().iter().map(raw).collect());
        let vars = super::util::get_patterns_vars(m, &pats)?;
        let q = quot_of(m);
        let (rhs2, d) = if vars.is_empty() {
            let call = app(
                &q,
                q.ident("rhs"),
                vec![ident_pre(&q, "Unit.unit", vec![decl(&["Unit", "unit"])])],
            );
            let d = let_decl(&q, vec![q.node(term_kind("hole"), vec![q.atom("_")])], rhs);
            (call, d)
        } else {
            let vs: Vec<Syntax> = vars.iter().cloned().collect();
            let call = app(&q, q.ident("rhs"), vs.clone());
            let d = let_decl(&q, vs, rhs);
            (call, d)
        };
        floated.push(d);
        Ok(Prod::new(alt.fst().clone(), tsyntax(rhs2)))
    })
}

/// `letDecl| rhs binders := v` quoted.
fn let_decl(q: &Quot, binders: Vec<Syntax>, v: Syntax) -> Syntax {
    q.node(
        term_kind("letDecl"),
        vec![q.node(
            term_kind("letIdDecl"),
            vec![
                q.node(term_kind("letId"), vec![q.ident("rhs")]),
                q.null(binders),
                q.null(Vec::new()),
                q.atom(":="),
                v,
            ],
        )],
    )
}

fn alt_msg(alt: &Alt) -> MessageData {
    let pats: Vec<MessageData> = alt
        .fst()
        .iter()
        .map(|p| crate::data::vocab::message_format::of_syntax(raw(p)))
        .collect();
    let pats = super::elab::message_of_list(List::from_vec(pats));
    crate::data::vocab::message::message_paren(MessageData::compose(
        MessageData::compose(
            MessageData::compose(pats, s(",")),
            crate::data::vocab::message::message_of_format({
                use lean_types::init::data::format::basic::{Format, FormatApi as _};
                Format::line()
            }),
        ),
        crate::data::vocab::message_format::of_syntax(raw(alt.snd())),
    ))
}

/// `compileStxMatch discrs alts` (private): the decision tree of the alternatives' patterns over
/// the discriminants.
pub fn compile_stx_match(m: &mut TermM<'_>, discrs: &[Syntax], alts: &[Alt]) -> R<Syntax> {
    crate::core::rt::trace::trace(m, &name(&["Elab", "match_syntax"]), || {
        let ds: Vec<MessageData> = discrs
            .iter()
            .map(|d| crate::data::vocab::message_format::of_syntax(d.clone()))
            .collect();
        let as_: Vec<MessageData> = alts.iter().map(alt_msg).collect();
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    s("match "),
                    super::elab::message_of_list(List::from_vec(ds)),
                ),
                s(" with "),
            ),
            super::elab::message_of_list(List::from_vec(as_)),
        )
    })?;
    let Some((discr0, rest_discrs)) = discrs.split_first() else {
        if let Some(alt) = alts.first()
            && alt.fst().iter().next().is_none()
        {
            return Ok(raw(alt.snd()));
        }
        if alts.is_empty() {
            super::elab::log_error(m, s("non-exhaustive 'match' (syntax)"))?;
            return Ok(Syntax::missing());
        }
        return super::elab::panic_term_syntax(
            m,
            super::elab::panic_message_pub(
                "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.compileStxMatch",
                597,
                12,
                "unreachable code has been reached",
            ),
        );
    };
    let Some((alt0, rest_alts)) = alts.split_first() else {
        super::elab::log_error(m, s("non-exhaustive 'match' (syntax)"))?;
        return Ok(Syntax::missing());
    };
    let info = get_head_info(m, alt0)?;
    let mut results = vec![((info.on_match)(&info.check), alt0.clone())];
    for alt in rest_alts {
        let i2 = get_head_info(m, alt)?;
        results.push(((i2.on_match)(&info.check), alt.clone()));
    }
    let mut yes_alts: Vec<Alt> = Vec::new();
    let mut undecided_alts: Vec<Alt> = Vec::new();
    let mut non_exhaustive_alts: Vec<Alt> = Vec::new();
    let mut floated: Vec<Syntax> = Vec::new();
    for (x, alt) in results {
        let mut alt = alt;
        crate::core::rt::trace::trace(m, &name(&["Elab", "match_syntax", "onMatch"]), || {
            MessageData::compose(MessageData::compose(alt_msg(&alt), s(" ~> ")), x.repr())
        })?;
        match x {
            MatchResult::Covered(f, exh) => {
                if undecided_alts.is_empty() {
                    let tail: Vec<TSyntax> = alt.fst().iter().skip(1).cloned().collect();
                    let a = f(m, Prod::new(List::from_vec(tail), alt.snd().clone()))?;
                    yes_alts.push(a);
                    if !exh {
                        non_exhaustive_alts.push(alt);
                    }
                } else {
                    alt = deduplicate(m, &mut floated, alt)?;
                    undecided_alts.push(alt.clone());
                    non_exhaustive_alts.push(alt);
                }
            }
            MatchResult::Undecided => {
                alt = deduplicate(m, &mut floated, alt)?;
                undecided_alts.push(alt.clone());
                non_exhaustive_alts.push(alt);
            }
            MatchResult::Uncovered => non_exhaustive_alts.push(alt),
        }
    }
    let rest: Vec<Syntax> = rest_discrs.to_vec();
    let all_discrs: Vec<Syntax> = discrs.to_vec();
    let yes = |m: &mut TermM<'_>, new_discrs: Vec<Syntax>| -> R<Syntax> {
        let mut yes_alts = yes_alts.clone();
        if !undecided_alts.is_empty() {
            let mut vars = Vec::new();
            for _ in &rest {
                vars.push(crate::elab::term::term_elab_m::with_fresh_macro_scope_r(
                    m,
                    |m| quot_of(m).ident("__discr"),
                ));
            }
            let mut pats: Vec<TSyntax> = (0..new_discrs.len()).map(|_| unhygienic_hole()).collect();
            pats.extend(vars.iter().cloned().map(tsyntax));
            let q = quot_of(m);
            let alts: Vec<Syntax> = undecided_alts
                .iter()
                .map(|alt| {
                    let ps: Vec<Syntax> = alt.fst().iter().map(raw).collect();
                    match_alt(
                        &q,
                        ps,
                        q.node(
                            term_kind("noErrorIfUnused"),
                            vec![q.atom("no_error_if_unused%"), raw(alt.snd())],
                        ),
                    )
                })
                .collect();
            let mut ds = vec![
                q.node(term_kind("matchDiscr"), vec![q.null(Vec::new()), discr(&q)]),
                q.atom(","),
            ];
            ds.extend(sep_array(
                vars.iter()
                    .map(|v| q.node(term_kind("matchDiscr"), vec![q.null(Vec::new()), v.clone()]))
                    .collect(),
                comma(),
            ));
            let rhs = q.node(
                term_kind("match"),
                vec![
                    q.atom("match"),
                    q.null(Vec::new()),
                    q.null(Vec::new()),
                    q.null(ds),
                    q.atom("with"),
                    q.node(term_kind("matchAlts"), vec![q.null(alts)]),
                ],
            );
            yes_alts.push(Prod::new(List::from_vec(pats), tsyntax(rhs)));
        }
        let mut ds = new_discrs;
        ds.extend(rest.iter().cloned());
        crate::elab::term::term_elab_m::with_fresh_macro_scope_r(m, |m| {
            compile_stx_match(m, &ds, &yes_alts)
        })
    };
    let no = |m: &mut TermM<'_>| -> R<Syntax> {
        crate::elab::term::term_elab_m::with_fresh_macro_scope_r(m, |m| {
            compile_stx_match(m, &all_discrs, &non_exhaustive_alts)
        })
    };
    let mut stx = (info.do_match)(m, &yes, &no)?;
    for d in &floated {
        let q = quot_of(m);
        stx = q.node(
            term_kind("let_delayed"),
            vec![q.atom("let_delayed"), d.clone(), q.atom(";"), stx],
        );
    }
    let q = quot_of(m);
    Ok(quoted_have(&q, discr(&q), discr0.clone(), stx))
}

/// `match_syntax.expand stx`: a `match` with quotation patterns as the decision tree over the
/// discriminants (an error at every alternative it never reaches), else unsupported.
pub fn match_syntax_expand(m: &mut TermM<'_>, stx: &Syntax) -> R<Syntax> {
    // `(match $[$discrs:term],* with $[|%$alt $[$patss],* => $rhss]*)`
    if !crate::elab::quot::is_of_kind(stx, &term_kind("match"))
        || !crate::elab::quot::matches_null(&arg(stx, 1), 0)
        || !crate::elab::quot::matches_null(&arg(stx, 2), 0)
    {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let discr_nodes = slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(stx, 3));
    let mut discrs = Vec::new();
    for d in discr_nodes.iter() {
        if !crate::elab::quot::is_of_kind(d, &term_kind("matchDiscr"))
            || !crate::elab::quot::matches_null(&arg(d, 0), 0)
        {
            return Err(crate::elab::exception::unsupported_syntax_exception());
        }
        discrs.push(arg(d, 1));
    }
    let alts_node = arg(stx, 5);
    if !crate::elab::quot::is_of_kind(&alts_node, &term_kind("matchAlts")) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let mut alt_toks = Vec::new();
    let mut patss: Vec<Vec<Syntax>> = Vec::new();
    let mut rhss = Vec::new();
    for a in args(&arg(&alts_node, 0)) {
        if !crate::elab::quot::is_of_kind(&a, &term_kind("matchAlt")) {
            return Err(crate::elab::exception::unsupported_syntax_exception());
        }
        let pats_outer = arg(&a, 1);
        if !crate::elab::quot::matches_null(&pats_outer, 1) {
            return Err(crate::elab::exception::unsupported_syntax_exception());
        }
        alt_toks.push(arg(&a, 0));
        patss.push(
            slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(&pats_outer, 0))
                .iter()
                .cloned()
                .collect(),
        );
        rhss.push(arg(&a, 3));
    }
    let is_quot_pat = |p: &Syntax| {
        if crate::elab::quot::is_of_kind(p, &term_kind("namedPattern"))
            && crate::elab::quot::matches_null(&arg(p, 2), 0)
        {
            crate::data::vocab::syntax::is_quot(&arg(p, 3))
        } else {
            crate::data::vocab::syntax::is_quot(p)
        }
    };
    if !patss.iter().any(|ps| ps.iter().any(is_quot_pat)) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let marked = super::elab::mark_rhss(
        m,
        &LArray::from_vec(rhss.into_iter().map(tsyntax).collect()),
    )?;
    let alt_idx_map = marked.fst().clone();
    let ignore_if_unused = marked.snd().fst().clone();
    let rhss: Vec<TSyntax> = marked.snd().snd().iter().cloned().collect();
    for ps in &patss {
        for p in ps {
            if crate::data::vocab::syntax::is_quot(p) {
                super::elab::get_quot_kind(m, p)?;
            }
        }
    }
    let alts: Vec<Alt> = patss
        .into_iter()
        .zip(rhss)
        .map(|(ps, r)| Prod::new(List::from_vec(ps.into_iter().map(tsyntax).collect()), r))
        .collect();
    let out = compile_stx_match(m, &discrs, &alts)?;
    let out = super::elab::check_unused_alts(
        m,
        out,
        &LArray::from_vec(alt_toks),
        &alt_idx_map,
        &ignore_if_unused,
    )?;
    crate::core::rt::trace::trace(m, &name(&["Elab", "match_syntax", "result"]), || {
        crate::data::vocab::message_format::of_syntax(out.clone())
    })?;
    Ok(out)
}

/// Port entries of the `match` half.
pub mod entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.match_syntax.expand", boxed)]
    pub fn match_syntax_expand(m: &mut TermM<'_>, stx: Syntax) -> R<Syntax> {
        super::match_syntax_expand(m, &stx)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.compileStxMatch",
        boxed
    )]
    pub fn compile_stx_match(
        m: &mut TermM<'_>,
        discrs: List<TSyntax>,
        alts: List<Alt>,
    ) -> R<Syntax> {
        let discrs: Vec<Syntax> = discrs.iter().map(raw).collect();
        let alts: Vec<Alt> = alts.iter().cloned().collect();
        super::compile_stx_match(m, &discrs, &alts)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.deduplicate",
        boxed
    )]
    pub fn deduplicate(
        m: &mut TermM<'_>,
        floated: LArray<Syntax>,
        alt: Alt,
    ) -> R<Prod<LArray<Syntax>, Alt>> {
        let mut fl: Vec<Syntax> = floated.iter().cloned().collect();
        let alt = super::deduplicate(m, &mut fl, alt)?;
        Ok(Prod::new(LArray::from_vec(fl), alt))
    }
}
