//! Port of Lean v4.37.0's `src/Lean/Elab/ElabRules.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: `elab_rules`, which becomes an `aux_def` of the category's
//! elaborator type (`elabElabRulesAux`) after its alternatives are grouped by kind.

#![forbid(unsafe_code)]

use super::macro_rules::attributes;
use super::macro_rules::match_alt_parts;
use crate::elab::macro_arg_util::command_quot;
<<<<<<< branch
use crate::elab::quot::{Quot, arg, args, is_none, is_of_kind, matches_null, name};
use crate::elab::syntax::{expand_no_kind_macro_rules_aux, throw_error_at_cmd};
||||||| base
use crate::elab::quot::{Quot, arg, args, is_none, is_of_kind, matches_null, name, set_arg};
use crate::elab::syntax::{check_rule_kind, expand_no_kind_macro_rules_aux, throw_error_at_cmd};
=======
use crate::elab::quot::{Quot, arg, args, is_none, is_of_kind, matches_null, name, set_arg};
use crate::elab::syntax::{check_rule_kind, expand_no_kind_macro_rules_aux};
>>>>>>> main
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, Syntax, SyntaxApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `elabSyntax stx` (CommandElabM): the new node kind.
    fn elab_syntax(m: &mut CommandM<'_>, stx: Syntax) -> Result<Name, Exception> = "l_Lean_Elab_Command_elabSyntax"(stx, m..2);
    /// `evalOptPrio prio?`, as a MacroM closure.
    pap fn eval_opt_prio_pap(prio: Obj) -> lean_obj::closure::Closure = "l_Lean_evalOptPrio___boxed" / 3;
}

fn term(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

fn cmd(k: &str) -> Name {
    name(&["Lean", "Parser", "Command", k])
}

fn unsupported<T>() -> R<T> {
    Err(crate::elab::exception::unsupported_syntax_exception())
}

fn msg(parts: Vec<MessageData>) -> MessageData {
    parts.into_iter().reduce(MessageData::compose).unwrap()
}

fn s(t: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
}

/// `throwError msg` at `CommandElabM`.
fn throw_error<T>(m: &mut CommandM<'_>, mm: MessageData) -> R<T> {
    crate::elab::log::throw_error(m, mm)
}

fn opt(q: &Quot, x: Option<Syntax>) -> Syntax {
    q.null(x.into_iter().collect())
}

<<<<<<< branch
/// The alternatives of kind `k`, choice patterns narrowed to it (`elabElabRulesAux`'s
/// `alts.mapM (checkRuleAltKind "elab_rules" k)`).
||||||| base
/// `(matchAltExpr| | $pats,* => $rhs)`: the comma-separated patterns and the right-hand side.
fn match_alt_parts(alt: &Syntax) -> Option<(Syntax, Syntax)> {
    let a1 = arg(alt, 1);
    if is_of_kind(alt, &term("matchAlt")) && matches_null(&a1, 1) {
        Some((arg(&a1, 0), arg(alt, 3)))
    } else {
        None
    }
}

/// The alternatives of kind `k`, choice patterns narrowed to it (`elabElabRulesAux`'s `mapM`).
=======
/// The alternatives of kind `k`, choice patterns narrowed to it (`elabElabRulesAux`'s `mapM`).
>>>>>>> main
fn check_alts(m: &mut CommandM<'_>, k: &Name, alts: &[Syntax]) -> R<Vec<Syntax>> {
    let mut out = Vec::with_capacity(alts.len());
    for alt in alts {
<<<<<<< branch
        out.push(crate::elab::syntax::check_rule_alt_kind(
            m,
            "elab_rules",
            k,
            alt,
        )?);
||||||| base
        let Some((pats, rhs)) = match_alt_parts(alt) else {
            return unsupported();
        };
        let pats_v = args(&pats);
        let pat = pats_v.first().cloned().unwrap_or_else(Syntax::missing);
        if !crate::data::vocab::syntax::is_quot(&pat) {
            return unsupported();
        }
        let quoted = crate::data::vocab::syntax::get_quot_content(pat.clone());
        let k2 = slean_init::core_data::init::prelude::syntax_get_kind(quoted.clone());
        if check_rule_kind(&k2, k) {
            out.push(alt.clone());
        } else if k2 == name(&["choice"]) {
            let found = args(&quoted).into_iter().find(|qa| {
                check_rule_kind(
                    &slean_init::core_data::init::prelude::syntax_get_kind(qa.clone()),
                    k,
                )
            });
            match found {
                None => {
                    let mm = msg(vec![
                        s("invalid elab_rules alternative, expected syntax node kind `"),
                        crate::data::vocab::message::message_of_name(k.clone()),
                        s("`"),
                    ]);
                    return throw_error_at_cmd(m, alt, mm);
                }
                Some(qd) => {
                    let pat = set_arg(pat, 1, qd);
                    let mut ps = pats_v.clone();
                    if !ps.is_empty() {
                        ps[0] = pat;
                    }
                    let q = command_quot(m);
                    out.push(q.node(
                        term("matchAlt"),
                        vec![q.atom("|"), q.null(vec![q.null(ps)]), q.atom("=>"), rhs],
                    ));
                }
            }
        } else {
            let mm = msg(vec![
                s("invalid elab_rules alternative, unexpected syntax node kind `"),
                crate::data::vocab::message::message_of_name(k2),
                s("`"),
            ]);
            return throw_error_at_cmd(m, alt, mm);
        }
=======
        let Some((pats, rhs)) = match_alt_parts(alt) else {
            return unsupported();
        };
        let pats_v = args(&pats);
        let pat = pats_v.first().cloned().unwrap_or_else(Syntax::missing);
        if !crate::data::vocab::syntax::is_quot(&pat) {
            return unsupported();
        }
        let quoted = crate::data::vocab::syntax::get_quot_content(pat.clone());
        let k2 = slean_init::core_data::init::prelude::syntax_get_kind(quoted.clone());
        if check_rule_kind(&k2, k) {
            out.push(alt.clone());
        } else if k2 == name(&["choice"]) {
            let found = args(&quoted).into_iter().find(|qa| {
                check_rule_kind(
                    &slean_init::core_data::init::prelude::syntax_get_kind(qa.clone()),
                    k,
                )
            });
            match found {
                None => {
                    let mm = msg(vec![
                        s("invalid elab_rules alternative, expected syntax node kind `"),
                        crate::data::vocab::message::message_of_name(k.clone()),
                        s("`"),
                    ]);
                    return crate::elab::log::throw_error_at(m, alt, mm);
                }
                Some(qd) => {
                    let pat = set_arg(pat, 1, qd);
                    let mut ps = pats_v.clone();
                    if !ps.is_empty() {
                        ps[0] = pat;
                    }
                    let q = command_quot(m);
                    out.push(q.node(
                        term("matchAlt"),
                        vec![q.atom("|"), q.null(vec![q.null(ps)]), q.atom("=>"), rhs],
                    ));
                }
            }
        } else {
            let mm = msg(vec![
                s("invalid elab_rules alternative, unexpected syntax node kind `"),
                crate::data::vocab::message::message_of_name(k2),
                s("`"),
            ]);
            return crate::elab::log::throw_error_at(m, alt, mm);
        }
>>>>>>> main
    }
    Ok(out)
}

/// `match stx with $alts:matchAlt* | _ => no_error_if_unused% throwUnsupportedSyntax`'s
/// alternatives: the checked ones and the catch-all.
fn alts_with_catch_all(q: &Quot, alts: Vec<Syntax>) -> Syntax {
    let unsupported_id = q.global(
        "throwUnsupportedSyntax",
        name(&["Lean", "Elab", "throwUnsupportedSyntax"]),
    );
    let catch_all = q.node(
        term("matchAlt"),
        vec![
            q.atom("|"),
            q.null(vec![q.null(vec![q.node(term("hole"), vec![q.atom("_")])])]),
            q.atom("=>"),
            q.node(
                term("noErrorIfUnused"),
                vec![q.atom("no_error_if_unused%"), unsupported_id],
            ),
        ],
    );
    let mut all = alts;
    all.push(catch_all);
    q.node(term("matchAlts"), vec![q.null(all)])
}

/// `fun $binders* => $body`.
fn basic_fun(q: &Quot, binders: Vec<Syntax>, body: Syntax) -> Syntax {
    q.node(
        term("fun"),
        vec![
            q.atom("fun"),
            q.node(
                term("basicFun"),
                vec![q.null(binders), q.null(vec![]), q.atom("=>"), body],
            ),
        ],
    )
}

/// `match stx with $alts`.
fn match_stx(q: &Quot, alts: Syntax) -> Syntax {
    q.node(
        term("match"),
        vec![
            q.atom("match"),
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![q.node(
                term("matchDiscr"),
                vec![q.null(vec![]), q.ident("stx")],
            )]),
            q.atom("with"),
            alts,
        ],
    )
}

/// The elaborator types of `aux_def elabRules`: `Lean.Elab.<ns>.<ty>` as quoted.
fn elab_type(q: &Quot, ns: &str, ty: &str) -> Syntax {
    let raw = format!("Lean.Elab.{ns}.{ty}");
    let n = name(&["Lean", "Elab", ns, ty]);
    q.ident_pre(&raw, n.clone(), vec![Preresolved::decl(n, List::nil())])
}

/// `elabElabRulesAux doc? attrs? attrKind k cat? expty? alts`: the `aux_def elabRules` of the
/// category's elaborator over the alternatives (of kind `k`, choice patterns narrowed to it).
#[allow(clippy::too_many_arguments)]
pub fn elab_elab_rules_aux(
    m: &mut CommandM<'_>,
    doc: Option<Syntax>,
    attrs: Option<Vec<Syntax>>,
    attr_kind: &Syntax,
    k: &Name,
    cat: Option<Syntax>,
    expty: Option<Syntax>,
    alts: &[Syntax],
) -> R<Syntax> {
    let alts = check_alts(m, k, alts)?;
    let cat_name = match (&cat, &expty) {
        (Some(c), _) => crate::elab::quot::get_id(c),
        (None, Some(_)) => name(&["term"]),
        (None, None) => {
            return throw_error(
                m,
                s("invalid elab_rules command, specify category using `elab_rules : <cat> ...`"),
            );
        }
    };
    // `mkAttrs kind`: the given attributes, then `$attrKind:attrKind $(mkIdent kind) k`.
    let mk_attrs = |m: &mut CommandM<'_>, kind: &[&str]| -> Vec<Syntax> {
        use lean_types::lean::elab::command::ContextApi as _;
        let r = m.ctx().r#ref().clone();
        let k_id = slean_init::core_data::init::meta::defs::mk_ident_from(&r, k.clone(), false)
            .raw()
            .clone();
        let q = command_quot(m);
        let attr = q.node(
            term("attrInstance"),
            vec![
                attr_kind.clone(),
                q.node(
                    name(&["Lean", "Parser", "Attr", "simple"]),
                    vec![
                        slean_init::core_data::init::meta::defs::mk_ident(name(kind))
                            .raw()
                            .clone(),
                        q.null(vec![k_id]),
                    ],
                ),
            ],
        );
        let mut list: Vec<Syntax> = match &attrs {
            Some(a) => a.iter().cloned().step_by(2).collect(),
            None => Vec::new(),
        };
        list.push(attr);
        list
    };
    let vis = crate::elab::command::visibility_of_attr_kind(
        lean_types::init::prelude::TSyntax::from_obj(attr_kind.clone().into_obj()),
    );
    let aux_def = |q: &Quot, attrs: Vec<Syntax>, ty: Syntax, fun: Syntax| -> Syntax {
        q.node(
            name(&["Lean", "Elab", "Command", "aux_def"]),
            vec![
                opt(q, doc.clone()),
                q.null(vec![attributes(q, attrs)]),
                vis.raw().clone(),
                q.atom("aux_def"),
                q.null(vec![
                    q.ident("elabRules"),
                    slean_init::core_data::init::meta::defs::mk_ident(k.clone())
                        .raw()
                        .clone(),
                ]),
                q.atom(":"),
                ty,
                q.atom(":="),
                fun,
            ],
        )
    };
    let is = |c: &str| cat_name == name(&[c]);
    if let Some(exp_id) = &expty {
        if is("term") {
            let attrs = mk_attrs(m, &["term_elab"]);
            let q = command_quot(m);
            let inner = basic_fun(
                &q,
                vec![exp_id.clone()],
                match_stx(&q, alts_with_catch_all(&q, alts)),
            );
            let with_expected = q.global(
                "Lean.Elab.Term.withExpectedType",
                name(&["Lean", "Elab", "Term", "withExpectedType"]),
            );
            let body = q.node(
                term("app"),
                vec![with_expected, q.null(vec![q.ident("expectedType?"), inner])],
            );
            let fun = basic_fun(&q, vec![q.ident("stx"), q.ident("expectedType?")], body);
            return Ok(aux_def(&q, attrs, elab_type(&q, "Term", "TermElab"), fun));
        }
        if is("doElem") {
            let attrs = mk_attrs(m, &["doElem_elab"]);
            let q = command_quot(m);
            let fun = basic_fun(
                &q,
                vec![q.ident("stx"), exp_id.clone()],
                match_stx(&q, alts_with_catch_all(&q, alts)),
            );
            return Ok(aux_def(&q, attrs, elab_type(&q, "Do", "DoElab"), fun));
        }
        let mm = msg(vec![
            s("syntax category `"),
            crate::data::vocab::message::message_of_name(cat_name),
            s("` does not support expected type specification"),
        ]);
        return crate::elab::log::throw_error_at(m, exp_id, mm);
    }
    if is("term") {
        let attrs = mk_attrs(m, &["term_elab"]);
        let q = command_quot(m);
        let hole = q.node(term("hole"), vec![q.atom("_")]);
        let fun = basic_fun(
            &q,
            vec![q.ident("stx"), hole],
            match_stx(&q, alts_with_catch_all(&q, alts)),
        );
        return Ok(aux_def(&q, attrs, elab_type(&q, "Term", "TermElab"), fun));
    }
    if is("command") {
        let attrs = mk_attrs(m, &["command_elab"]);
        let q = command_quot(m);
        let fun = q.node(
            term("fun"),
            vec![q.atom("fun"), alts_with_catch_all(&q, alts)],
        );
        return Ok(aux_def(
            &q,
            attrs,
            elab_type(&q, "Command", "CommandElab"),
            fun,
        ));
    }
    if is("tactic") || is("conv") {
        let attrs = mk_attrs(m, &["tactic"]);
        let q = command_quot(m);
        let fun = q.node(
            term("fun"),
            vec![q.atom("fun"), alts_with_catch_all(&q, alts)],
        );
        return Ok(aux_def(&q, attrs, elab_type(&q, "Tactic", "Tactic"), fun));
    }
    if is("doElem") {
        let attrs = mk_attrs(m, &["doElem_elab"]);
        let q = command_quot(m);
        let fun = basic_fun(
            &q,
            vec![q.ident("stx"), q.ident("cont")],
            match_stx(&q, alts_with_catch_all(&q, alts)),
        );
        return Ok(aux_def(&q, attrs, elab_type(&q, "Do", "DoElab"), fun));
    }
    throw_error(
        m,
        msg(vec![
            s("unsupported syntax category `"),
            crate::data::vocab::message::message_of_name(cat_name),
            s("`"),
        ]),
    )
}

/// `$[$x]?` of a node of kind `k`: `Some(None)` for an empty optional, `None` if it does not
/// match.
fn opt_of_kind(stx: &Syntax, k: &Name) -> Option<Option<Syntax>> {
    if is_none(stx) {
        Some(None)
    } else if matches_null(stx, 1) && is_of_kind(&arg(stx, 0), k) {
        Some(Some(arg(stx, 0)))
    } else {
        None
    }
}

/// `$[$tk $x:ident]?` (`: $cat` or `<= $expty`): `Some(None)` for an empty optional.
fn opt_ident(stx: &Syntax) -> Option<Option<Syntax>> {
    if is_none(stx) {
        Some(None)
    } else if matches_null(stx, 2) && is_of_kind(&arg(stx, 1), &name(&["ident"])) {
        Some(Some(arg(stx, 1)))
    } else {
        None
    }
}

/// The parts of an `elab_rules` command: `(doc?, attrs? (elements and separators), attrKind,
/// kind option node, cat?, expty?, alts)`.
type Parts = (
    Option<Syntax>,
    Option<Vec<Syntax>>,
    Syntax,
    Syntax,
    Option<Syntax>,
    Option<Syntax>,
    Vec<Syntax>,
);

fn parts(stx: &Syntax) -> Option<Parts> {
    if !is_of_kind(stx, &cmd("elab_rules")) {
        return None;
    }
    let doc = opt_of_kind(&arg(stx, 0), &cmd("docComment"))?;
    let attrs = opt_of_kind(&arg(stx, 1), &term("attributes"))?.map(|a| args(&arg(&a, 1)));
    let attr_kind = arg(stx, 2);
    if !is_of_kind(&attr_kind, &term("attrKind")) {
        return None;
    }
    let kind_opt = arg(stx, 4);
    let cat = opt_ident(&arg(stx, 5))?;
    let expty = opt_ident(&arg(stx, 6))?;
    let alts_node = arg(stx, 7);
    if !is_of_kind(&alts_node, &term("matchAlts")) {
        return None;
    }
    let alts = args(&arg(&alts_node, 0));
    Some((doc, attrs, attr_kind, kind_opt, cat, expty, alts))
}

/// `elabElabRules`' expander: an `elab_rules` command without a kind as one command per kind
/// (`expandNoKindMacroRulesAux`), one with a kind as its `aux_def`; with the rules' syntax kind
/// when it is known.
pub fn expand_elab_rules(m: &mut CommandM<'_>, stx: &Syntax) -> R<(Option<Name>, Syntax)> {
    let Some((doc, attrs, attr_kind, kind_opt, cat, expty, alts)) = parts(stx) else {
        return unsupported();
    };
    if matches_null(&kind_opt, 0) {
        let mut mk_cmd =
            |m: &mut CommandM<'_>, kind: Option<Name>, alts: Vec<Syntax>| -> R<Syntax> {
                let q = command_quot(m);
                let kind_part = match kind {
                    Some(k) => q.null(vec![
                        q.atom("("),
                        q.atom("kind"),
                        q.atom(":="),
                        slean_init::core_data::init::meta::defs::mk_ident(k)
                            .raw()
                            .clone(),
                        q.atom(")"),
                    ]),
                    None => q.null(vec![]),
                };
                let attrs_part = match &attrs {
                    Some(a) => q.null(vec![q.node(
                        term("attributes"),
                        vec![q.atom("@["), q.null(a.clone()), q.atom("]")],
                    )]),
                    None => q.null(vec![]),
                };
                let cat_part = match &cat {
                    Some(c) => q.null(vec![q.atom(":"), c.clone()]),
                    None => q.null(vec![]),
                };
                let expty_part = match &expty {
                    Some(e) => q.null(vec![q.atom("<="), e.clone()]),
                    None => q.null(vec![]),
                };
                Ok(q.node(
                    cmd("elab_rules"),
                    vec![
                        opt(&q, doc.clone()),
                        attrs_part,
                        attr_kind.clone(),
                        q.atom("elab_rules"),
                        kind_part,
                        cat_part,
                        expty_part,
                        q.node(term("matchAlts"), vec![q.null(alts)]),
                    ],
                ))
            };
        return expand_no_kind_macro_rules_aux(m, &alts, "elab_rules", &mut mk_cmd)
            .map(|c| (None, c));
    }
    // `(kind := $kind)`
    if !(matches_null(&kind_opt, 5) && is_of_kind(&arg(&kind_opt, 3), &name(&["ident"]))) {
        return unsupported();
    }
    let kind = arg(&kind_opt, 3);
    let k = crate::elab::syntax::resolve_syntax_kind(m, &crate::elab::quot::get_id(&kind))?;
    let c = elab_elab_rules_aux(m, doc, attrs, &attr_kind, &k, cat, expty, &alts)?;
    Ok((Some(k), c))
}

/// Port entries of `elab_rules`.
pub mod entries {
    use super::*;

    /// `elabElabRulesAux`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Elab.Command.elabElabRulesAux", boxed)]
    pub fn elab_elab_rules_aux(
        m: &mut CommandM<'_>,
        doc: lean_types::Option<lean_types::init::prelude::TSyntax>,
        attrs: &lean_types::Option<lean_types::init::prelude::TSepArray>,
        attr_kind: lean_types::init::prelude::TSyntax,
        k: Name,
        cat: &lean_types::Option<lean_types::init::prelude::TSyntax>,
        expty: lean_types::Option<lean_types::init::prelude::TSyntax>,
        alts: LArray<lean_types::init::prelude::TSyntax>,
    ) -> R<Syntax> {
        use lean_types::init::prelude::TSepArrayApi as _;
        let doc = doc.get().map(|d| d.raw().clone());
        let attrs = attrs
            .get()
            .map(|a| a.elems_and_seps().iter().cloned().collect());
        let cat = cat.get().map(|c| c.raw().clone());
        let expty = expty.get().map(|e| e.raw().clone());
        let alts: Vec<Syntax> = alts.iter().map(|a| a.raw().clone()).collect();
        super::elab_elab_rules_aux(m, doc, attrs, attr_kind.raw(), &k, cat, expty, &alts)
    }

    /// `elabElabRules._lam_2` (the expander; its first argument is the `$[…]?` default).
    #[lean_obj::lean_export(
        "Lean.Elab.Command.elabElabRules._lam_2",
        via = "Lean.Elab.Command.CommandElabM",
        boxed
    )]
    pub fn lam_2(m: &mut CommandM<'_>, _default: Obj, stx: Obj) -> R<Obj> {
        let (k_q, c) = super::expand_elab_rules(m, &Syntax::from_obj(stx))?;
        Ok(lean_types::Prod::new(lean_types::Option::from_option(k_q), c).into_obj())
    }

    /// `elabElabRules._lam_0`: the `$[…]?` default, `#[]`.
    #[lean_obj::lean_export("Lean.Elab.Command.elabElabRules._lam_0", boxed)]
    pub fn lam_0(_x: &Obj) -> LArray<Obj> {
        LArray::new()
    }

    /// `elabElabRules stx`: `adaptRulesExpander` over the expander.
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.elab_rules",
        decl = "Lean.Elab.Command.elabElabRules",
        lean_src = "Lean/Elab/ElabRules.lean:74",
        range = "74:37-81:32",
        selection = "74:41-74:54"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabElabRules", boxed)]
    pub fn elab_elab_rules(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        crate::elab::syntax::adapt_rules_expander(m, |m, stx| super::expand_elab_rules(m, stx), stx)
    }
}

/// `elabElab stx`: `syntax …` for the elaborator's arguments (its kind from `elabSyntax`), then
/// the `elab_rules` elaborating the pattern with the right-hand side.
pub fn elab_elab(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    if !is_of_kind(stx, &cmd("elab")) {
        return unsupported();
    }
    let Some(doc) = opt_of_kind(&arg(stx, 0), &cmd("docComment")) else {
        return unsupported();
    };
    let Some(attrs) = opt_of_kind(&arg(stx, 1), &term("attributes")) else {
        return unsupported();
    };
    let attrs: Option<Vec<Syntax>> = attrs.map(|a| args(&arg(&a, 1)));
    let attr_kind = arg(stx, 2);
    if !is_of_kind(&attr_kind, &term("attrKind")) {
        return unsupported();
    }
    let tk = arg(stx, 3);
    let Some(prec) = opt_of_kind(&arg(stx, 4), &name(&["Lean", "Parser", "precedence"])) else {
        return unsupported();
    };
    let prec = prec.map(|p| arg(&p, 1));
    let Some(name_q) = opt_of_kind(&arg(stx, 5), &cmd("namedName")) else {
        return unsupported();
    };
    let name_q = name_q.map(|n| arg(&n, 3));
    let Some(prio_q) = opt_of_kind(&arg(stx, 6), &cmd("namedPrio")) else {
        return unsupported();
    };
    let prio_q = prio_q.map(|n| arg(&n, 3));
    let margs = args(&arg(stx, 7));
    let tail = arg(stx, 8);
    let cat = arg(&tail, 1);
    if !is_of_kind(&tail, &cmd("elabTail")) || !is_of_kind(&cat, &name(&["ident"])) {
        return unsupported();
    }
    let Some(expected_type) = opt_ident(&arg(&tail, 2)) else {
        return unsupported();
    };
    let rhs = arg(&tail, 4);
    let prio_obj = lean_types::Option::from_option(
        prio_q.map(|p| lean_types::init::prelude::TSyntax::from_obj(p.into_obj())),
    )
    .into_obj();
    let prio = lean_obj::Nat::from_obj(crate::elab::macro_arg_util::imports::lift_macro_m(
        m,
        eval_opt_prio_pap(prio_obj).into_obj(),
    )?);
    let mut stx_parts = Vec::new();
    let mut pat_args = Vec::new();
    for a in &margs {
        let (s, p) = crate::elab::macro_arg_util::expand_macro_arg(m, a.clone())?;
        stx_parts.push(s);
        pat_args.push(p);
    }
    let q = command_quot(m);
    let attrs_part = match &attrs {
        Some(a) => q.null(vec![q.node(
            term("attributes"),
            vec![q.atom("@["), q.null(a.clone()), q.atom("]")],
        )]),
        None => q.null(vec![]),
    };
    // `syntax%$tk`: the keyword carries `tk`'s (canonical) position.
    let syntax_kw = Syntax::atom(
        slean_init::core_data::init::prelude::source_info_from_ref(&tk, true),
        LString::new("syntax"),
    );
    let syntax_cmd = q.node(
        cmd("syntax"),
        vec![
            opt(&q, doc.clone()),
            attrs_part,
            attr_kind.clone(),
            syntax_kw,
            opt(
                &q,
                prec.map(|p| {
                    q.node(
                        name(&["Lean", "Parser", "precedence"]),
                        vec![q.atom(":"), p],
                    )
                }),
            ),
            opt(
                &q,
                name_q.map(|n| {
                    q.node(
                        cmd("namedName"),
                        vec![q.atom("("), q.atom("name"), q.atom(":="), n, q.atom(")")],
                    )
                }),
            ),
            q.null(vec![q.node(
                cmd("namedPrio"),
                vec![
                    q.atom("("),
                    q.atom("priority"),
                    q.atom(":="),
                    crate::elab::quot::quote_nat(&prio),
                    q.atom(")"),
                ],
            )]),
            q.null(stx_parts),
            q.atom(":"),
            cat.clone(),
        ],
    );
    let kind = elab_syntax(m, syntax_cmd)?;
    let pat = slean_init::core_data::init::prelude::mk_node(kind, LArray::from_vec(pat_args))
        .raw()
        .clone();
    let q = command_quot(m);
    let quot = q.node(term("quot"), vec![q.atom("`("), pat, q.atom(")")]);
    let alt = q.node(
        term("matchAlt"),
        vec![
            q.atom("|"),
            q.null(vec![q.null(vec![quot])]),
            q.atom("=>"),
            rhs,
        ],
    );
    let rules = q.node(
        cmd("elab_rules"),
        vec![
            opt(&q, doc),
            q.null(vec![]),
            q.node(term("attrKind"), vec![q.null(vec![])]),
            q.atom("elab_rules"),
            q.null(vec![]),
            q.null(vec![q.atom(":"), cat]),
            q.null(
                expected_type
                    .map(|e| vec![q.atom("<="), e])
                    .unwrap_or_default(),
            ),
            q.node(term("matchAlts"), vec![q.null(vec![alt])]),
        ],
    );
    crate::elab::command::elab_command(m, rules)?;
    Ok(())
}

/// Port entry of `elabElab`.
pub mod elab_entries {
    use super::*;

    /// `elabElab` (a `CommandElab`).
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.elab",
        decl = "Lean.Elab.Command.elabElab",
        lean_src = "Lean/Elab/ElabRules.lean:84",
        range = "84:0-100:31",
        selection = "84:4-84:12"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabElab", boxed)]
    pub fn elab_elab(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::elab_elab(m, &stx)
    }
}
