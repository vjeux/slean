//! Port of Lean v4.37.0's `src/Lean/Elab/MacroRules.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: `macro_rules`, which becomes an `aux_def` of a `Macro`
//! (`elabMacroRulesAux`) after its alternatives are grouped by kind.

#![forbid(unsafe_code)]

use crate::elab::macro_arg_util::command_quot;
<<<<<<< branch
use crate::elab::quot::{Quot, arg, args, is_none, is_of_kind, matches_null, name};
use crate::elab::syntax::expand_no_kind_macro_rules_aux;
use lean_obj::{LArray, LString, Obj};
||||||| base
use crate::elab::quot::{Quot, arg, args, is_none, is_of_kind, matches_null, name, set_arg};
use crate::elab::syntax::{check_rule_kind, expand_no_kind_macro_rules_aux, throw_error_at_cmd};
use lean_obj::{LArray, LString, Obj, Value};
=======
use crate::elab::quot::{Quot, arg, args, is_none, is_of_kind, matches_null, name, set_arg};
use crate::elab::syntax::{check_rule_kind, expand_no_kind_macro_rules_aux};
use lean_obj::{LArray, LString, Obj, Value};
>>>>>>> main
use lean_types::List;
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn term(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

fn cmd(k: &str) -> Name {
    name(&["Lean", "Parser", "Command", k])
}

fn unsupported<T>() -> R<T> {
    Err(crate::elab::exception::unsupported_syntax_exception())
}

/// `withRef ref x` at `CommandElabM`.
pub fn cmd_with_ref<T>(
    m: &mut CommandM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut CommandM<'_>) -> T,
) -> T {
    use lean_types::lean::elab::command::ContextApi as _;
    let ctx = m.ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, ctx.r#ref());
    let ctx = ctx.with_ref(new_ref);
    m.with_ctx(&ctx, f)
}

/// `withExporting (isExporting := b) x` at `CommandElabM`.
pub fn cmd_with_exporting<T>(
    m: &mut CommandM<'_>,
    b: bool,
    f: impl FnOnce(&mut CommandM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let env = m.with_state(|s| s.env().clone());
    let old = env.is_exporting();
    if !crate::env::environment::header(&env).is_module() || old == b {
        return f(m);
    }
    m.state().update(|s| {
        let e = crate::env::environment::set_exporting(s.env().clone(), b);
        s.with_env(e)
    });
    lean_obj::except::try_finally(m, f, |m| {
        m.state().update(|s| {
            let e = crate::env::environment::set_exporting(s.env().clone(), old);
            s.with_env(e)
        });
        Ok(())
    })
}

/// `[.decl n [], .namespace n]`: what a quotation recorded for an identifier naming both a
/// declaration and a namespace.
fn decl_and_ns(n: Name) -> Vec<Preresolved> {
    vec![
        Preresolved::decl(n.clone(), List::nil()),
        Preresolved::namespace(n),
    ]
}

/// `@[$attrs,*]` for an array of attribute instances: `mkAtom ","` separators.
pub(crate) fn attributes(q: &Quot, attrs: Vec<Syntax>) -> Syntax {
    let mut items = Vec::new();
    for (i, a) in attrs.into_iter().enumerate() {
        if i > 0 {
            items.push(slean_init::core_data::init::prelude::mk_atom(LString::new(
                ",",
            )));
        }
        items.push(a);
    }
    q.node(
        term("attributes"),
        vec![q.atom("@["), q.null(items), q.atom("]")],
    )
}

fn opt(q: &Quot, x: Option<Syntax>) -> Syntax {
    q.null(x.into_iter().collect())
}

/// `(matchAltExpr| | $pats,* => $rhs)`: the comma-separated patterns and the right-hand side.
pub(crate) fn match_alt_parts(alt: &Syntax) -> Option<(Syntax, Syntax)> {
    let a1 = arg(alt, 1);
    if is_of_kind(alt, &term("matchAlt")) && matches_null(&a1, 1) {
        Some((arg(&a1, 0), arg(alt, 3)))
    } else {
        None
    }
}

/// `mkMacroRulesFun cmdName k alts`: a `Macro` running the right-hand side of the first
/// alternative whose pattern matches (`Macro.Exception.unsupportedSyntax` when none does), the
/// patterns checked to be quotations of syntax of kind `k` (`checkRuleAltKind`, naming the
/// command `cmdName` in errors).
pub fn mk_macro_rules_fun(
    m: &mut CommandM<'_>,
    cmd_name: &str,
    k: &Name,
    alts: &[Syntax],
) -> R<Syntax> {
    let mut alts2 = Vec::with_capacity(alts.len());
    for alt in alts {
<<<<<<< branch
        alts2.push(crate::elab::syntax::check_rule_alt_kind(
            m, cmd_name, k, alt,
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
            alts2.push(alt.clone());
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
                        s("invalid macro_rules alternative, expected syntax node kind `"),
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
                    alts2.push(q.node(
                        term("matchAlt"),
                        vec![q.atom("|"), q.null(vec![q.null(ps)]), q.atom("=>"), rhs],
                    ));
                }
            }
        } else {
            let mm = msg(vec![
                s("invalid macro_rules alternative, unexpected syntax node kind `"),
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
            alts2.push(alt.clone());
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
                        s("invalid macro_rules alternative, expected syntax node kind `"),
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
                    alts2.push(q.node(
                        term("matchAlt"),
                        vec![q.atom("|"), q.null(vec![q.null(ps)]), q.atom("=>"), rhs],
                    ));
                }
            }
        } else {
            let mm = msg(vec![
                s("invalid macro_rules alternative, unexpected syntax node kind `"),
                crate::data::vocab::message::message_of_name(k2),
                s("`"),
            ]);
            return crate::elab::log::throw_error_at(m, alt, mm);
        }
>>>>>>> main
    }
    // `(fun $alts:matchAlt* | _ => no_error_if_unused% throw Lean.Macro.Exception.unsupportedSyntax)`
    let q = command_quot(m);
    let unsupported_id = {
        let n = name(&["Lean", "Macro", "Exception", "unsupportedSyntax"]);
        q.ident_pre(
            "Lean.Macro.Exception.unsupportedSyntax",
            n.clone(),
            decl_and_ns(n),
        )
    };
    let throw_id = q.ident_pre(
        "throw",
        name(&["throw"]),
        vec![Preresolved::decl(
            name(&["MonadExcept", "throw"]),
            List::nil(),
        )],
    );
    let catch_all = q.node(
        term("matchAlt"),
        vec![
            q.atom("|"),
            q.null(vec![q.null(vec![q.node(term("hole"), vec![q.atom("_")])])]),
            q.atom("=>"),
            q.node(
                term("noErrorIfUnused"),
                vec![
                    q.atom("no_error_if_unused%"),
                    q.node(term("app"), vec![throw_id, q.null(vec![unsupported_id])]),
                ],
            ),
        ],
    );
    let mut all_alts = alts2;
    all_alts.push(catch_all);
    Ok(q.node(
        term("fun"),
        vec![
            q.atom("fun"),
            q.node(term("matchAlts"), vec![q.null(all_alts)]),
        ],
    ))
}

/// `elabMacroRulesAux doc? attrs? attrKind tk k alts`: the `aux_def macroRules` of a `Macro`
/// over the alternatives (`mkMacroRulesFun`).
pub fn elab_macro_rules_aux(
    m: &mut CommandM<'_>,
    doc: Option<Syntax>,
    attrs: Option<Vec<Syntax>>,
    attr_kind: &Syntax,
    tk: &Syntax,
    k: &Name,
    alts: &[Syntax],
) -> R<Syntax> {
    let body = mk_macro_rules_fun(m, "macro_rules", k, alts)?;
    let q = command_quot(m);
    let attr = q.node(
        term("attrInstance"),
        vec![
            attr_kind.clone(),
            q.node(
                name(&["Lean", "Parser", "Attr", "macro"]),
                vec![
                    q.atom("macro"),
                    slean_init::core_data::init::meta::defs::mk_ident(k.clone())
                        .raw()
                        .clone(),
                ],
            ),
        ],
    );
    let mut attr_list: Vec<Syntax> = match attrs {
        Some(a) => a.into_iter().step_by(2).collect(),
        None => Vec::new(),
    };
    attr_list.push(attr);
    let vis = crate::elab::command::visibility_of_attr_kind(
        lean_types::init::prelude::TSyntax::from_obj(attr_kind.clone().into_obj()),
    );
    let q = command_quot(m);
    let id = slean_init::core_data::init::meta::defs::mk_ident_from(tk, k.clone(), true)
        .raw()
        .clone();
    let macro_ty = q.ident_pre(
        "Macro",
        name(&["Macro"]),
        decl_and_ns(name(&["Lean", "Macro"])),
    );
    Ok(q.node(
        name(&["Lean", "Elab", "Command", "aux_def"]),
        vec![
            opt(&q, doc),
            q.null(vec![attributes(&q, attr_list)]),
            vis.raw().clone(),
            q.atom("aux_def"),
            q.null(vec![q.ident("macroRules"), id]),
            q.atom(":"),
            macro_ty,
            q.atom(":="),
            body,
        ],
    ))
}

/// The prefix `$[$doc?:docComment]? $[@[$attrs?,*]]? $attrKind:attrKind macro_rules` of a
/// `macro_rules` command: `(doc?, attrs? (elements and separators), attrKind, tk)`.
fn header(stx: &Syntax) -> Option<(Option<Syntax>, Option<Vec<Syntax>>, Syntax, Syntax)> {
    if !is_of_kind(stx, &cmd("macro_rules")) {
        return None;
    }
    let d = arg(stx, 0);
    let doc = if is_none(&d) {
        None
    } else if matches_null(&d, 1) && is_of_kind(&arg(&d, 0), &cmd("docComment")) {
        Some(arg(&d, 0))
    } else {
        return None;
    };
    let a = arg(stx, 1);
    let attrs = if is_none(&a) {
        None
    } else if matches_null(&a, 1) && is_of_kind(&arg(&a, 0), &term("attributes")) {
        Some(args(&arg(&arg(&a, 0), 1)))
    } else {
        return None;
    };
    let ak = arg(stx, 2);
    if !is_of_kind(&ak, &term("attrKind")) {
        return None;
    }
    Some((doc, attrs, ak, arg(stx, 3)))
}

/// `elabMacroRules`' expander (`elabMacroRules._lam_1`): a `macro_rules` command as `aux_def`
/// commands, with the rules' syntax kind when it is known.
pub fn expand_macro_rules(m: &mut CommandM<'_>, stx: &Syntax) -> R<(Option<Name>, Syntax)> {
    let Some((doc, attrs, attr_kind, tk)) = header(stx) else {
        return unsupported();
    };
    let kind_opt = arg(stx, 4);
    let alts_node = arg(stx, 5);
    if !is_of_kind(&alts_node, &term("matchAlts")) {
        return unsupported();
    }
    let alts = args(&arg(&alts_node, 0));
    if matches_null(&kind_opt, 0) {
        let r = slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
            tk.clone(),
            slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(alts.clone())),
        ]));
        return cmd_with_ref(m, &r, |m| {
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
                    Ok(q.node(
                        cmd("macro_rules"),
                        vec![
                            opt(&q, doc.clone()),
                            attrs_part,
                            attr_kind.clone(),
                            q.atom("macro_rules"),
                            kind_part,
                            q.node(term("matchAlts"), vec![q.null(alts)]),
                        ],
                    ))
                };
            expand_no_kind_macro_rules_aux(m, &alts, "macro_rules", &mut mk_cmd).map(|c| (None, c))
        });
    }
    let kind_ok = matches_null(&kind_opt, 5) && is_of_kind(&arg(&kind_opt, 3), &name(&["ident"]));
    if !kind_ok {
        return unsupported();
    }
    let kind = arg(&kind_opt, 3);
    // `(kind := $kind) | $x:ident => $rhs`
    let one = arg(&alts_node, 0);
    if matches_null(&one, 1) {
        let alt = arg(&one, 0);
        if let Some((pats, rhs)) = match_alt_parts(&alt) {
            if matches_null(&pats, 1) && is_of_kind(&arg(&pats, 0), &name(&["ident"])) {
                let x = arg(&pats, 0);
                let r = slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
                    tk.clone(),
                    rhs.clone(),
                ]));
                return cmd_with_ref(m, &r, |m| {
                    let q = command_quot(m);
                    let attr = q.node(
                        term("attrInstance"),
                        vec![
                            attr_kind.clone(),
                            q.node(
                                name(&["Lean", "Parser", "Attr", "macro"]),
                                vec![q.atom("macro"), kind.clone()],
                            ),
                        ],
                    );
                    let mut attr_list: Vec<Syntax> = match &attrs {
                        Some(a) => a.iter().cloned().step_by(2).collect(),
                        None => Vec::new(),
                    };
                    attr_list.push(attr);
                    let vis = crate::elab::command::visibility_of_attr_kind(
                        lean_types::init::prelude::TSyntax::from_obj(attr_kind.clone().into_obj()),
                    );
                    let q = command_quot(m);
                    let kind_id = crate::elab::quot::get_id(&kind);
                    let id =
                        slean_init::core_data::init::meta::defs::mk_ident_from(&tk, kind_id, true)
                            .raw()
                            .clone();
                    let macro_ty = q.ident_pre(
                        "Macro",
                        name(&["Macro"]),
                        decl_and_ns(name(&["Lean", "Macro"])),
                    );
                    let fun = q.node(
                        term("fun"),
                        vec![
                            q.atom("fun"),
                            q.node(
                                term("basicFun"),
                                vec![
                                    q.null(vec![x.clone()]),
                                    q.null(vec![]),
                                    q.atom("=>"),
                                    rhs.clone(),
                                ],
                            ),
                        ],
                    );
                    // An invalid kind is reported by the `macro` attribute
                    let k_q = lean_obj::except::try_catch(
                        m,
                        |m| {
                            crate::elab::syntax::resolve_syntax_kind(
                                m,
                                &crate::elab::quot::get_id(&kind),
                            )
                            .map(Some)
                        },
                        |_, _| Ok(None),
                    )?;
                    Ok((
                        k_q,
                        q.node(
                            name(&["Lean", "Elab", "Command", "aux_def"]),
                            vec![
                                opt(&q, doc.clone()),
                                q.null(vec![attributes(&q, attr_list)]),
                                vis.raw().clone(),
                                q.atom("aux_def"),
                                q.null(vec![id, kind.clone()]),
                                q.atom(":"),
                                macro_ty,
                                q.atom(":="),
                                fun,
                            ],
                        ),
                    ))
                });
            }
        }
    }
    // `(kind := $kind) $alts:matchAlt*`
    let local = crate::elab::syntax::is_local_attr_kind(&attr_kind);
    cmd_with_exporting(m, !local, |m| {
        let r = slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
            tk.clone(),
            slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(alts.clone())),
        ]));
        cmd_with_ref(m, &r, |m| {
            let k = crate::elab::syntax::resolve_syntax_kind(m, &crate::elab::quot::get_id(&kind))?;
            let c =
                elab_macro_rules_aux(m, doc.clone(), attrs.clone(), &attr_kind, &tk, &k, &alts)?;
            Ok((Some(k), c))
        })
    })
}

/// Port entries of `macro_rules`.
pub mod entries {
    use super::*;

    /// `elabMacroRulesAux`.
    #[lean_obj::lean_export("Lean.Elab.Command.elabMacroRulesAux", boxed)]
    pub fn elab_macro_rules_aux(
        m: &mut CommandM<'_>,
        doc: lean_types::Option<lean_types::init::prelude::TSyntax>,
        attrs: &lean_types::Option<lean_types::init::prelude::TSepArray>,
        attr_kind: lean_types::init::prelude::TSyntax,
        tk: &Syntax,
        k: Name,
        alts: LArray<lean_types::init::prelude::TSyntax>,
    ) -> R<Syntax> {
        use lean_types::init::prelude::TSepArrayApi as _;
        let doc = doc.get().map(|d| d.raw().clone());
        let attrs = attrs
            .get()
            .map(|a| a.elems_and_seps().iter().cloned().collect());
        let alts: Vec<Syntax> = alts.iter().map(|a| a.raw().clone()).collect();
        super::elab_macro_rules_aux(m, doc, attrs, attr_kind.raw(), tk, &k, &alts)
    }
    /// `elabMacroRules._lam_1` (the expander).
    #[lean_obj::lean_export(
        "Lean.Elab.Command.elabMacroRules._lam_1",
        via = "Lean.Elab.Command.CommandElabM",
        boxed
    )]
    pub fn lam_1(m: &mut CommandM<'_>, stx: Obj) -> R<Obj> {
        let (k_q, c) = super::expand_macro_rules(m, &Syntax::from_obj(stx))?;
        Ok(lean_types::Prod::new(lean_types::Option::from_option(k_q), c).into_obj())
    }
    /// `mkMacroRulesFun cmdName k alts`.
    #[lean_obj::lean_export("Lean.Elab.Command.mkMacroRulesFun", boxed)]
    pub fn mk_macro_rules_fun(
        m: &mut CommandM<'_>,
        cmd_name: LString,
        k: Name,
        alts: LArray<lean_types::init::prelude::TSyntax>,
    ) -> R<lean_types::init::prelude::TSyntax> {
        let alts: Vec<Syntax> = alts.iter().map(|a| a.raw().clone()).collect();
        super::mk_macro_rules_fun(m, cmd_name.as_str(), &k, &alts)
            .map(|s| lean_types::init::prelude::TSyntax::from_obj(s.into_obj()))
    }

    /// `elabMacroRules` (`adaptRulesExpander` over the expander): the expansion elaborated as a
    /// command, recorded as a macro expansion (without deprecation checks for a deprecated kind).
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.macro_rules",
        decl = "Lean.Elab.Command.elabMacroRules",
        lean_src = "Lean/Elab/MacroRules.lean:50",
        range = "50:38-68:32",
        selection = "50:42-50:56"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabMacroRules", boxed)]
    pub fn elab_macro_rules(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        crate::elab::syntax::adapt_rules_expander(
            m,
            |m, stx| super::expand_macro_rules(m, stx),
            stx,
        )
    }
}
