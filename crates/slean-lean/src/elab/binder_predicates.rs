//! Port of Lean v4.36.0's `src/Lean/Elab/BinderPredicates.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the `binder_predicate` command's missing-docs handler. Its command
//! elaborator stays compiled.

use lean_obj::{LString, LeanLazy};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;

static K_LOCAL: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::options::name_of(&["Lean", "Parser", "Term", "local"]));

/// `checkBinderPredicate stx` (the `binder_predicate` missing-docs handler): a global binder
/// predicate without a doc comment is linted at its pattern, or at its `(name := …)`.
#[lean_obj::builtin_registrar(
    "Lean.Linter.MissingDocs.addBuiltinHandler",
    names = "Lean.Parser.Command.binderPredicate",
    arity = "4",
    wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
    wrap_arity = "6",
    decl = "Lean.Elab.Command.checkBinderPredicate",
    lean_src = "Lean/Elab/BinderPredicates.lean:36"
)]
#[lean_obj::lean_export("Lean.Elab.Command.checkBinderPredicate", boxed)]
pub fn check_binder_predicate(m: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
    use crate::elab::quot::arg;
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(arg(&arg(&arg(stx, 2), 0), 0));
    if !slean_init::core_data::init::meta::defs::syntax_is_none(&arg(stx, 0))
        || lean_types::externs::init::prelude::name_beq(&kind, K_LOCAL.get())
    {
        return Ok(());
    }
    let msg = LString::new("binder predicate");
    let name = arg(stx, 4);
    if slean_init::core_data::init::meta::defs::syntax_is_none(&name) {
        crate::elab::linter::missing_docs::entries::lint(m, arg(stx, 3), msg)?;
    } else {
        crate::elab::linter::missing_docs::entries::lint_named(m, arg(&arg(&name, 0), 3), msg)?;
    }
    Ok(())
}

lean_obj::import! {
    /// `elabSyntax stx` (CommandElabM): the new node kind.
    fn elab_syntax(m: &mut CommandM<'_>, stx: Syntax) -> Result<Name, Exception> = "l_Lean_Elab_Command_elabSyntax"(stx, m..2);
    /// `evalOptPrio prio?`, as a MacroM closure.
    pap fn eval_opt_prio_pap(prio: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_evalOptPrio___boxed" / 3;
}

fn kind(parts: &[&str]) -> Name {
    crate::elab::quot::name(parts)
}

/// `$[x]?` matched against an optional node: `Some(None)` when empty, `Some(Some(x))` for one
/// node of kind `k`, `None` otherwise.
fn opt_node(stx: &Syntax, k: &Name) -> Option<Option<Syntax>> {
    use crate::elab::quot::{arg, is_none, is_of_kind, matches_null};
    if is_none(stx) {
        return Some(None);
    }
    if matches_null(stx, 1) && is_of_kind(&arg(stx, 0), k) {
        return Some(Some(arg(stx, 0)));
    }
    None
}

/// `elabBinderPred stx` (the `binder_predicate` command): a `syntax … : binderPred` declaration
/// for the predicate's arguments (its kind from `elabSyntax`), then the `macro_rules` rewriting
/// `satisfies_binder_pred% $x <pattern>` to the right-hand side.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.binderPredicate",
    decl = "Lean.Elab.Command.elabBinderPred",
    lean_src = "Lean/Elab/BinderPredicates.lean:14",
    range = "14:40-33:31",
    selection = "14:44-14:58"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabBinderPred", boxed)]
pub fn elab_binder_pred(m: &mut CommandM<'_>, stx: Syntax) -> Result<(), Exception> {
    use lean_types::prelude::*;
    let stx = &stx;
    use crate::elab::quot::{arg, args, is_of_kind, matches_null, quote_nat};
    use lean_obj::{LArray, Value as _};
    let cmd = |k: &str| kind(&["Lean", "Parser", "Command", k]);
    let term = |k: &str| kind(&["Lean", "Parser", "Term", k]);
    let unsupported = || Err(crate::elab::exception::unsupported_syntax_exception());
    if !is_of_kind(stx, &cmd("binderPredicate")) {
        return unsupported();
    }
    let Some(doc) = opt_node(&arg(stx, 0), &cmd("docComment")) else {
        return unsupported();
    };
    let Some(attrs) = opt_node(&arg(stx, 1), &term("attributes")) else {
        return unsupported();
    };
    let attrs: Option<Vec<Syntax>> = attrs.map(|a| args(&arg(&a, 1)));
    let ak = arg(stx, 2);
    if !matches_null(&ak, 1) || !is_of_kind(&arg(&ak, 0), &term("attrKind")) {
        return unsupported();
    }
    let attr_kind = arg(&ak, 0);
    let tk = arg(stx, 3);
    let Some(name_q) = opt_node(&arg(stx, 4), &cmd("namedName")) else {
        return unsupported();
    };
    let name_q = name_q.map(|n| arg(&n, 3));
    let Some(prio_q) = opt_node(&arg(stx, 5), &cmd("namedPrio")) else {
        return unsupported();
    };
    let prio_q = prio_q.map(|n| arg(&n, 3));
    let x = arg(stx, 6);
    let margs = args(&arg(stx, 7));
    let rhs = arg(stx, 9);
    // let prio ← liftMacroM do evalOptPrio prio?
    let prio_obj = lean_types::Option::from_option(
        prio_q.map(|p| lean_types::init::prelude::TSyntax::from_obj(p.into_obj())),
    )
    .into_obj();
    let prio = lean_obj::Nat::from_obj(crate::elab::macro_arg_util::imports::lift_macro_m(
        m,
        eval_opt_prio_pap(prio_obj).into_obj(),
    )?);
    // let (stxParts, patArgs) := (← args.mapM expandMacroArg).unzip
    let mut stx_parts = Vec::with_capacity(margs.len());
    let mut pat_args = Vec::with_capacity(margs.len());
    for a in margs {
        let (s, p) = crate::elab::macro_arg_util::expand_macro_arg(m, a)?;
        stx_parts.push(s);
        pat_args.push(p);
    }
    // `syntax%$tk` / `macro_rules%$tk`: the keyword atoms carry `tk`'s canonical position.
    let tk_info = slean_init::core_data::init::prelude::source_info_from_ref(&tk, true);
    let q = crate::elab::macro_arg_util::command_quot(m);
    let opt = |q: &crate::elab::quot::Quot, x: Option<Syntax>| q.null(x.into_iter().collect());
    let attrs_part = match attrs {
        Some(a) => q.null(vec![q.node(
            term("attributes"),
            vec![q.atom("@["), q.null(a), q.atom("]")],
        )]),
        None => q.null(vec![]),
    };
    let named_name = opt(
        &q,
        name_q.map(|n| {
            q.node(
                cmd("namedName"),
                vec![q.atom("("), q.atom("name"), q.atom(":="), n, q.atom(")")],
            )
        }),
    );
    let named_prio = q.null(vec![q.node(
        cmd("namedPrio"),
        vec![
            q.atom("("),
            q.atom("priority"),
            q.atom(":="),
            quote_nat(&prio),
            q.atom(")"),
        ],
    )]);
    let binder_pred = q.ident_pre(
        "binderPred",
        kind(&["binderPred"]),
        vec![<lean_types::init::prelude::Preresolved as lean_types::init::prelude::PreresolvedApi>::namespace(
            kind(&["Lean", "binderPred"]),
        )],
    );
    let syntax_cmd = q.node(
        cmd("syntax"),
        vec![
            opt(&q, doc.clone()),
            attrs_part,
            attr_kind,
            Syntax::atom(tk_info.clone(), LString::new("syntax")),
            q.null(vec![]),
            named_name,
            named_prio,
            q.null(stx_parts),
            q.atom(":"),
            binder_pred,
        ],
    );
    let node_kind = elab_syntax(m, syntax_cmd)?;
    // let pat : TSyntax `binderPred := ⟨(mkNode kind patArgs).1⟩
    let pat = Syntax::node(
        lean_types::init::prelude::SourceInfo::none(),
        node_kind,
        LArray::from_vec(pat_args),
    );
    let q = crate::elab::macro_arg_util::command_quot(m);
    let antiquot = q.node(
        kind(&["term", "pseudo", "antiquot"]),
        vec![
            q.atom("$"),
            q.null(vec![]),
            q.node(
                kind(&["antiquotNestedExpr"]),
                vec![q.atom("("), x, q.atom(")")],
            ),
            q.node(kind(&["antiquotName"]), vec![q.atom(":"), q.atom("term")]),
        ],
    );
    let satisfies = q.node(
        kind(&["Lean", "termSatisfies_binder_pred%__"]),
        vec![q.atom("satisfies_binder_pred%"), antiquot, pat],
    );
    let quot = q.node(term("quot"), vec![q.atom("`("), satisfies, q.atom(")")]);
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
        cmd("macro_rules"),
        vec![
            opt(&q, doc),
            q.null(vec![]),
            q.node(term("attrKind"), vec![q.null(vec![])]),
            Syntax::atom(tk_info, LString::new("macro_rules")),
            q.null(vec![]),
            q.node(term("matchAlts"), vec![q.null(vec![alt])]),
        ],
    );
    crate::elab::command::elab_command(m, rules)?;
    Ok(())
}
