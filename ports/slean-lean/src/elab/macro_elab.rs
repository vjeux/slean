//! Port of Lean v4.36.0's `src/Lean/Elab/Macro.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API: the `macro` command, elaborated as its `syntax` declaration and
//! its `macro_rules`.

#![forbid(unsafe_code)]

use crate::elab::macro_arg_util::{command_quot, expand_macro_arg, imports as mau};
use crate::elab::macro_rules::cmd_with_ref;
use crate::elab::quot::{
    Quot, arg, args, is_none, is_of_kind, matches_null, name, quote_name, quote_nat,
};
use lean_obj::{LArray, Obj, Value};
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

lean_obj::import! {
    /// `elabSyntax stx` (CommandElabM): the new node kind.
    fn elab_syntax(m: &mut CommandM<'_>, stx: Syntax) -> Result<Name, Exception> = "l_Lean_Elab_Command_elabSyntax"(stx, m..2);
    /// `evalOptPrio prio?`, as a MacroM closure.
    pap fn eval_opt_prio_pap(prio: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_evalOptPrio___boxed" / 3;
}

/// The namespaces open at `Lean/Elab/Macro.lean`'s quotations (their `hygieneInfo`).
const OPENS: &[&[&str]] = &[
    &["Lean", "Elab", "Command"],
    &["Lean", "Parser", "Command"],
    &["Lean", "Parser", "Term"],
    &["Lean", "Syntax"],
];

/// `$[x]?`-style optional splice of a node of kind `k`: `Some(None)` for an empty node.
fn opt_node(stx: &Syntax, k: &Name) -> Option<Option<Syntax>> {
    if is_none(stx) {
        return Some(None);
    }
    if matches_null(stx, 1) && is_of_kind(&arg(stx, 0), k) {
        return Some(Some(arg(stx, 0)));
    }
    None
}

/// `elabMacro stx`: `syntax …` for the macro's arguments (its kind from `elabSyntax`), then the
/// `macro_rules` rewriting the pattern to the right-hand side.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.macro",
    decl = "Lean.Elab.Command.elabMacro",
    lean_src = "Lean/Elab/Macro.lean:18",
    range = "14:50-44:31",
    selection = "14:54-14:63"
)]
pub fn elab_macro(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    if !is_of_kind(stx, &cmd("macro")) {
        return unsupported();
    }
    let Some(doc) = opt_node(&arg(stx, 0), &cmd("docComment")) else {
        return unsupported();
    };
    let Some(attrs) = opt_node(&arg(stx, 1), &term("attributes")) else {
        return unsupported();
    };
    let attrs: Option<Vec<Syntax>> = attrs.map(|a| args(&arg(&a, 1)));
    let attr_kind = arg(stx, 2);
    if !is_of_kind(&attr_kind, &term("attrKind")) {
        return unsupported();
    }
    let tk = arg(stx, 3);
    let Some(prec) = opt_node(&arg(stx, 4), &name(&["Lean", "Parser", "precedence"])) else {
        return unsupported();
    };
    let prec = prec.map(|p| arg(&p, 1));
    let Some(name_q) = opt_node(&arg(stx, 5), &cmd("namedName")) else {
        return unsupported();
    };
    let name_q = name_q.map(|n| arg(&n, 3));
    let Some(prio_q) = opt_node(&arg(stx, 6), &cmd("namedPrio")) else {
        return unsupported();
    };
    let prio_q = prio_q.map(|n| arg(&n, 3));
    let margs = args(&arg(stx, 7));
    let tail = arg(stx, 8);
    let cat = arg(&tail, 1);
    if !is_of_kind(&tail, &cmd("macroTail")) || !is_of_kind(&cat, &name(&["ident"])) {
        return unsupported();
    }
    let rhs = arg(&tail, 3);
    let r = slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
        tk.clone(),
        rhs.clone(),
    ]));
    cmd_with_ref(m, &r, |m| {
        let prio_obj = lean_types::Option::from_option(
            prio_q
                .clone()
                .map(|p| lean_types::init::prelude::TSyntax::from_obj(p.into_obj())),
        )
        .into_obj();
        let prio = lean_obj::Nat::from_obj(mau::lift_macro_m(
            m,
            eval_opt_prio_pap(prio_obj).into_obj(),
        )?);
        let mut stx_parts = Vec::new();
        let mut pat_args = Vec::new();
        for a in &margs {
            let (s, p) = expand_macro_arg(m, a.clone())?;
            stx_parts.push(s);
            pat_args.push(p);
        }
        let q = command_quot(m);
        let opt = |x: Option<Syntax>| q.null(x.into_iter().collect());
        let attrs_part = match &attrs {
            Some(a) => q.null(vec![q.node(
                term("attributes"),
                vec![q.atom("@["), q.null(a.clone()), q.atom("]")],
            )]),
            None => q.null(vec![]),
        };
        let syntax_cmd = q.node(
            cmd("syntax"),
            vec![
                opt(doc.clone()),
                attrs_part,
                attr_kind.clone(),
                q.atom("syntax"),
                opt(prec.clone().map(|p| {
                    q.node(
                        name(&["Lean", "Parser", "precedence"]),
                        vec![q.atom(":"), p],
                    )
                })),
                opt(name_q.clone().map(|n| {
                    q.node(
                        cmd("namedName"),
                        vec![q.atom("("), q.atom("name"), q.atom(":="), n, q.atom(")")],
                    )
                })),
                q.null(vec![q.node(
                    cmd("namedPrio"),
                    vec![
                        q.atom("("),
                        q.atom("priority"),
                        q.atom(":="),
                        quote_nat(&prio),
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
        // elide `scoped` for `macro_rules`
        let o = arg(&attr_kind, 0);
        let rules_kind = if is_of_kind(&attr_kind, &term("attrKind"))
            && matches_null(&o, 1)
            && is_of_kind(&arg(&o, 0), &term("scoped"))
        {
            let q = command_quot(m);
            q.node(term("attrKind"), vec![q.null(vec![])])
        } else {
            attr_kind.clone()
        };
        let q = command_quot(m);
        let quot = |q: &Quot, t: Syntax| q.node(term("quot"), vec![q.atom("`("), t, q.atom(")")]);
        let new_rhs = if args(&rhs).len() == 1 {
            let body = arg(&rhs, 0);
            let catn = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &crate::elab::quot::get_id(&cat),
            );
            let raw_id = q.ident_pre(
                "TSyntax.raw",
                name(&["TSyntax", "raw"]),
                vec![Preresolved::decl(
                    name(&["Lean", "TSyntax", "raw"]),
                    List::nil(),
                )],
            );
            let explicit = q.node(term("explicit"), vec![q.atom("@"), raw_id]);
            let inner = q.node(term("app"), vec![explicit, q.null(vec![quote_name(&catn)])]);
            let map_id = q.ident_pre(
                "Functor.map",
                name(&["Functor", "map"]),
                vec![Preresolved::decl(name(&["Functor", "map"]), List::nil())],
            );
            q.node(
                term("app"),
                vec![map_id, q.null(vec![q.paren(OPENS, inner), body])],
            )
        } else {
            quot(&q, arg(&rhs, 1))
        };
        let alt = q.node(
            term("matchAlt"),
            vec![
                q.atom("|"),
                q.null(vec![q.null(vec![quot(&q, pat)])]),
                q.atom("=>"),
                new_rhs,
            ],
        );
        let rules = q.node(
            cmd("macro_rules"),
            vec![
                opt(doc.clone()),
                q.null(vec![]),
                rules_kind,
                q.atom("macro_rules"),
                q.null(vec![]),
                q.node(term("matchAlts"), vec![q.null(vec![alt])]),
            ],
        );
        crate::elab::command::elab_command(m, rules)?;
        Ok(())
    })
}

/// Port entry of `elabMacro`.
pub mod entries {
    use super::*;

    /// `elabMacro` (a `CommandElab`).
    #[lean_obj::lean_export("Lean.Elab.Command.elabMacro", boxed)]
    pub fn elab_macro(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::elab_macro(m, &stx)
    }
    #[allow(dead_code)]
    fn _o(o: Obj) -> Obj {
        o
    }
}
