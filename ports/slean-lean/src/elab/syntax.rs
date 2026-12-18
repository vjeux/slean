//! Port of Lean v4.37.0's `src/Lean/Elab/Syntax.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API: the helpers of the `syntax` command family (precedences, string
//! patterns, rule kinds, node names from parser syntax).

#![forbid(unsafe_code)]

use crate::elab::macro_m::{MResult, MacroM};
use crate::elab::quot::{arg, args, is_none, is_of_kind, matches_null, name, num_args};
use lean_obj::{LString, Nat, Value};
use lean_types::init::prelude::{
    Context, Exception as MacroException, Name, NameApi, NameView, Result as EResult, State,
    Syntax, SyntaxView,
};
use lean_types::prelude::*;

/// `expandOptPrecedence stx`: the precedence of an optional `:prec`.
pub fn expand_opt_precedence(m: &mut MacroM, stx: &Syntax) -> MResult<Option<Nat>> {
    if is_none(stx) {
        return Ok(None);
    }
    let p = arg(&arg(stx, 0), 1);
    m.call(|c, s| slean_init::core_data::init::meta::defs::eval_prec(p, c, s))
        .map(Some)
}

/// `strLitToPattern stx`: a string literal's atom (at the literal), for a pattern.
pub fn str_lit_to_pattern(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    match slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(stx).get() {
        Some(s) => Ok(slean_init::core_data::init::prelude::mk_atom_from(
            stx,
            s.clone(),
            false,
        )),
        None => m.throw_unsupported(),
    }
}

/// `checkRuleKind actual expected`.
pub fn check_rule_kind(actual: &Name, expected: &Name) -> bool {
    // version-diff 4.34..4.35 (V4_35): v4.35 only renames the first parameter.
    *actual == *expected || *actual == Name::str(expected.clone(), LString::new("antiquot"))
}

/// `isLocalAttrKind attrKind`: `local`.
pub fn is_local_attr_kind(attr_kind: &Syntax) -> bool {
    let o = arg(attr_kind, 0);
    is_of_kind(attr_kind, &name(&["Lean", "Parser", "Term", "attrKind"]))
        && matches_null(&o, 1)
        && is_of_kind(&arg(&o, 0), &name(&["Lean", "Parser", "Term", "local"]))
}

/// `isAtomLikeSyntax stx` (private): starts and ends with an atom.
pub fn is_atom_like_syntax(stx: &Syntax) -> bool {
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if kind == crate::elab::quot::null_kind() {
        let n = num_args(stx);
        return is_atom_like_syntax(&arg(stx, 0))
            && is_atom_like_syntax(&arg(stx, n.wrapping_sub(1)));
    }
    if kind == name(&["choice"]) {
        return is_atom_like_syntax(&arg(stx, 0));
    }
    if kind == name(&["Lean", "Parser", "Syntax", "paren"]) {
        return is_atom_like_syntax(&arg(stx, 1));
    }
    kind == name(&["Lean", "Parser", "Syntax", "atom"])
}

/// `mkNameFromParserSyntax.visit stx acc`: the string literals capitalized (whitespace as `_`),
/// each category as `_`.
fn name_visit(stx: &Syntax, mut acc: String) -> String {
    if let Some(val) = slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(stx).get() {
        let mapped: String = val
            .as_str()
            .trim_matches(is_whitespace)
            .chars()
            .map(|c| if is_whitespace(c) { '_' } else { c })
            .collect();
        acc.push_str(&capitalize(&mapped));
        return acc;
    }
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => {
            if *kind == name(&["Lean", "Parser", "Syntax", "cat"]) {
                acc.push('_');
                acc
            } else if *kind == name(&["Lean", "Parser", "Syntax", "unicodeAtom"]) && args.len() > 1
            {
                name_visit(args.iter().nth(1).unwrap(), acc)
            } else {
                args.iter().fold(acc, |acc, a| name_visit(a, acc))
            }
        }
        _ => acc,
    }
}

/// `Char.isWhitespace`: space, tab, carriage return, newline.
fn is_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// `String.capitalize`: the first character upper-cased (`Char.toUpper`, ASCII only).
fn capitalize(s: &str) -> String {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) => {
            let u = if c.is_ascii_lowercase() {
                c.to_ascii_uppercase()
            } else {
                c
            };
            std::iter::once(u).chain(cs).collect()
        }
        None => String::new(),
    }
}

/// `mkNameFromParserSyntax catName stx` (private): an unused simple name from the category and
/// the parser's tokens, e.g. `term_+_`.
pub fn mk_name_from_parser_syntax(m: &mut MacroM, cat_name: &Name, stx: &Syntax) -> MResult<Name> {
    let body = name_visit(stx, String::new());
    let full = match cat_name.view() {
        NameView::Str { str, .. } => format!("{}{}", str.as_str(), body),
        _ => body,
    };
    let base = Name::str(Name::anonymous(), LString::new(&full));
    m.call(|c, s| crate::elab::util::mk_unused_base_name(base, c, s))
}

/// Port entries of the `syntax` helpers.
pub mod entries {
    use super::*;

    /// `Term.expandOptPrecedence`.
    #[lean_obj::lean_export("Lean.Elab.Term.expandOptPrecedence", boxed)]
    pub fn expand_opt_precedence(
        stx: &Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, lean_types::Option<Nat>> {
        let mut m = MacroM::new(ctx, st);
        let r = super::expand_opt_precedence(&mut m, stx).map(lean_types::Option::from_option);
        m.finish(r)
    }
    /// `strLitToPattern`.
    #[lean_obj::lean_export("Lean.Elab.Command.strLitToPattern", boxed, red_arg(x0 borrowed, x2), red_arg_boxed)]
    pub fn str_lit_to_pattern(
        stx: &Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::str_lit_to_pattern(&mut m, stx);
        m.finish(r)
    }
    /// `checkRuleKind`.
    #[lean_obj::lean_export("Lean.Elab.Command.checkRuleKind", boxed)]
    pub fn check_rule_kind(actual: &Name, expected: Name) -> bool {
        super::check_rule_kind(actual, &expected)
    }
    /// `isLocalAttrKind`.
    #[lean_obj::lean_export("Lean.Elab.Command.isLocalAttrKind", boxed)]
    pub fn is_local_attr_kind(attr_kind: Syntax) -> bool {
        super::is_local_attr_kind(&attr_kind)
    }
    /// `isAtomLikeSyntax` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Syntax.0.Lean.Elab.Command.isAtomLikeSyntax",
        boxed
    )]
    pub fn is_atom_like_syntax(stx: Syntax) -> bool {
        super::is_atom_like_syntax(&stx)
    }
    /// `mkNameFromParserSyntax` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Syntax.0.Lean.Elab.Command.mkNameFromParserSyntax",
        boxed
    )]
    pub fn mk_name_from_parser_syntax(
        cat_name: Name,
        stx: &Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Name> {
        let mut m = MacroM::new(ctx, st);
        let r = super::mk_name_from_parser_syntax(&mut m, &cat_name, stx);
        m.finish(r)
    }
}

// ---------------------------------------------------------------------------------------------
// Rule kinds (Syntax.lean: inferMacroRulesAltKind, expandNoKindMacroRulesAux)

use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;

/// `addMessageContextPartial msg` at `CommandElabM`: the environment (not recording
/// dependencies) and the current scope's options, empty metavariable and local contexts.
pub(crate) fn command_add_message_context(
    m: &mut CommandM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Result<lean_types::lean::message::MessageData, Exception> {
    use lean_types::lean::elab::command::StateApi;
    use lean_types::lean::elab::command::scope::ScopeApi;
    let env = m.with_state(|s| s.env().clone());
    let env = crate::env::environment::set_recording_deps(env, false);
    let opts = crate::elab::command::get_scope(m)?.opts().clone();
    Ok(lean_types::lean::message::MessageData::with_context(
        lean_types::lean::message::MessageDataContext::mk(
            env,
            crate::core::rt::imports::metavar_context_default(),
            crate::core::rt::imports::local_context_empty(),
            opts,
        ),
        msg,
    ))
}

/// `throwError msg` at `CommandElabM`: at the current reference.
pub fn throw_error_cmd<T>(
    m: &mut CommandM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Result<T, Exception> {
    let r = crate::elab::command::get_ref(m)?;
    let msg = command_add_message_context(m, msg)?;
    Err(Exception::error(r, msg))
}

/// `addTrace cls msg` at `CommandElabM`: the message with its context at the current reference,
/// pushed on the command state's traces (not collapsed, no result or times; Lean source:
/// src/Lean/Util/Trace.lean). Added by elab-decl for MutualInductive's port.
pub fn add_trace_cmd(
    m: &mut CommandM<'_>,
    cls: &Name,
    msg: lean_types::lean::message::MessageData,
) -> Result<(), Exception> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::message::{
        MessageData, MessageDataApi as _, TraceData, TraceDataApi as _,
    };
    use lean_types::lean::util::trace::{TraceElem, TraceElemApi as _, TraceStateApi as _};
    let r = crate::elab::command::get_ref(m)?;
    let msg = command_add_message_context(m, msg)?;
    let data = TraceData::mk(
        cls.clone(),
        lean_types::Option::none(),
        0.0,
        0.0,
        false,
        lean_obj::LString::new(""),
    );
    let elem = TraceElem::mk(r, MessageData::trace(data, msg, lean_obj::LArray::new()));
    m.state().update(|s| {
        let ts = s.trace_state().clone();
        let traces = crate::core::rt::imports::persistent_array_push(ts.traces().clone(), elem);
        s.with_trace_state(ts.with_traces(traces))
    });
    Ok(())
}

/// `throwErrorAt ref msg` at `CommandElabM`: `withRef ref (throwError msg)`.
pub fn throw_error_at_cmd<T>(
    m: &mut CommandM<'_>,
    r#ref: &Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Result<T, Exception> {
    let old = crate::elab::command::get_ref(m)?;
    let r = slean_init::core_data::init::prelude::replace_ref(r#ref, &old);
    let msg = command_add_message_context(m, msg)?;
    Err(Exception::error(r, msg))
}

/// `inferMacroRulesAltKind alt`: the kind of the alternative's quoted pattern.
pub fn infer_macro_rules_alt_kind(alt: &Syntax) -> Result<Name, Exception> {
    let pats = arg(alt, 1);
    let ok = is_of_kind(alt, &name(&["Lean", "Parser", "Term", "matchAlt"]))
        && matches_null(&pats, 1)
        && matches_null(&arg(&pats, 0), 1);
    if !ok {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let pat = arg(&arg(&pats, 0), 0);
    if !crate::data::vocab::syntax::is_quot(&pat) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let quoted = crate::data::vocab::syntax::get_quot_content(pat.clone());
    Ok(slean_init::core_data::init::prelude::syntax_get_kind(
        quoted,
    ))
}

/// `expandNoKindMacroRulesAux alts cmdName mkCmd`: the alternatives of the first one's kind in
/// `mkCmd (some k)`, the rest in `mkCmd none` after it.
pub fn expand_no_kind_macro_rules_aux(
    m: &mut CommandM<'_>,
    alts: &[Syntax],
    cmd_name: &str,
    mk_cmd: &mut dyn FnMut(
        &mut CommandM<'_>,
        Option<Name>,
        Vec<Syntax>,
    ) -> Result<Syntax, Exception>,
) -> Result<Syntax, Exception> {
    let first = alts.first().cloned().unwrap_or_else(Syntax::missing);
    let mut k = infer_macro_rules_alt_kind(&first)?;
    if let NameView::Str { pre, str } = k.view() {
        if str.as_str() == "antiquot" {
            k = pre.clone();
        }
    }
    if k == name(&["choice"]) {
        let s = |t: &str| {
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
        };
        let msg = [
            s("invalid "),
            s(cmd_name),
            s(" alternative, multiple interpretations for pattern (solution: specify node kind using `"),
            s(cmd_name),
            s(" (kind := ...) ...`)"),
        ]
        .into_iter()
        .reduce(lean_types::lean::message::MessageData::compose)
        .unwrap();
        return throw_error_at_cmd(m, &first, msg);
    }
    let mut alts_k = Vec::new();
    for alt in alts {
        if check_rule_kind(&infer_macro_rules_alt_kind(alt)?, &k) {
            alts_k.push(alt.clone());
        }
    }
    let mut alts_not_k = Vec::new();
    for alt in alts {
        if !check_rule_kind(&infer_macro_rules_alt_kind(alt)?, &k) {
            alts_not_k.push(alt.clone());
        }
    }
    if alts_not_k.is_empty() {
        return mk_cmd(m, Some(k), alts_k);
    }
    let c1 = mk_cmd(m, Some(k), alts_k)?;
    let c2 = mk_cmd(m, None, alts_not_k)?;
    let q = crate::elab::macro_arg_util::command_quot(m);
    Ok(q.null(vec![c1, c2]))
}

/// `checkSyntaxNodeKind k` (`Elab/Util.lean`): `k` when the parser knows it, else (outside an
/// exported scope, for a public `k`) its private form when the parser knows that. `None` is the
/// original's `throwError "failed"`, which every caller here catches.
fn check_syntax_node_kind(
    env: &lean_types::lean::environment::LeanEnvironment,
    k: &Name,
) -> Option<Name> {
    use lean_types::lean::environment::LeanEnvironmentApi;
    let valid = |k: &Name| {
        crate::parser::safe::extension::wrap_entries::is_valid_syntax_node_kind(
            env.clone(),
            k.clone(),
        )
    };
    if valid(k) {
        return Some(k.clone());
    }
    if !env.is_exporting() && !crate::core::private_name::is_private_name(k) {
        // `mkPrivateName env k`
        let k = crate::core::private_name::mk_private_name_core(
            crate::env::environment::main_module(env),
            crate::core::private_name::private_to_user_name(k.clone()),
        );
        if valid(&k) {
            return Some(k);
        }
    }
    None
}

/// `checkSyntaxNodeKindAtNamespaces k ns`: `k` under `ns` and each enclosing namespace, then at the
/// root; `None` on a numeric namespace component (the original's `throwError "failed"`).
fn check_syntax_node_kind_at_namespaces(
    env: &lean_types::lean::environment::LeanEnvironment,
    k: &Name,
    ns: &Name,
) -> Option<Name> {
    match ns.view() {
        NameView::Str { pre, .. } => check_syntax_node_kind(
            env,
            &slean_init::core_data::init::prelude::name_append(ns.clone(), k.clone()),
        )
        .or_else(|| check_syntax_node_kind_at_namespaces(env, k, pre)),
        NameView::Anonymous => check_syntax_node_kind(env, k),
        _ => None,
    }
}

/// `resolveSyntaxKind k`: `k` checked at the current namespaces, else an error.
pub fn resolve_syntax_kind(m: &mut CommandM<'_>, k: &Name) -> Result<Name, Exception> {
    use lean_types::lean::elab::command::StateApi;
    use lean_types::lean::elab::command::scope::ScopeApi;
    let env = m.with_state(|s| s.env().clone());
    let ns = crate::elab::command::get_scope(m)?.curr_namespace().clone();
    match check_syntax_node_kind_at_namespaces(&env, k, &ns) {
        Some(k) => Ok(k),
        None => throw_error_cmd(
            m,
            crate::m!(
                "invalid syntax node kind `",
                crate::data::vocab::message::message_of_name(k.clone()),
                "`"
            ),
        ),
    }
}

/// `checkRuleAltKind cmdName k alt`: `alt` when its quotation pattern matches syntax of kind `k`;
/// an ambiguous pattern narrowed to its interpretation of kind `k`; else an error naming the
/// command `cmdName` (or an unsupported-syntax signal for a non-quotation pattern).
pub fn check_rule_alt_kind(
    m: &mut CommandM<'_>,
    cmd_name: &str,
    k: &Name,
    alt: &Syntax,
) -> Result<Syntax, Exception> {
    // `(matchAltExpr| | $pats,* => $rhs)`
    let a1 = arg(alt, 1);
    if !(is_of_kind(alt, &name(&["Lean", "Parser", "Term", "matchAlt"])) && matches_null(&a1, 1)) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let (pats, rhs) = (arg(&a1, 0), arg(alt, 3));
    let pats_v = args(&pats);
    let pat = pats_v.first().cloned().unwrap_or_else(Syntax::missing);
    if !crate::data::vocab::syntax::is_quot(&pat) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let quoted = crate::data::vocab::syntax::get_quot_content(pat.clone());
    let k2 = slean_init::core_data::init::prelude::syntax_get_kind(quoted.clone());
    if check_rule_kind(&k2, k) {
        return Ok(alt.clone());
    }
    if k2 == name(&["choice"]) {
        let found = args(&quoted).into_iter().find(|qa| {
            check_rule_kind(
                &slean_init::core_data::init::prelude::syntax_get_kind(qa.clone()),
                k,
            )
        });
        return match found {
            None => {
                let msg = md_cat(vec![
                    md("invalid "),
                    md(cmd_name),
                    md(" alternative, expected syntax node kind `"),
                    crate::data::vocab::message::message_of_name(k.clone()),
                    md("`"),
                ]);
                throw_error_at_cmd(m, alt, msg)
            }
            Some(quoted) => {
                let pat = crate::elab::quot::set_arg(pat, 1, quoted);
                let mut ps = pats_v.clone();
                if !ps.is_empty() {
                    ps[0] = pat;
                }
                let q = crate::elab::macro_arg_util::command_quot(m);
                Ok(q.node(
                    name(&["Lean", "Parser", "Term", "matchAlt"]),
                    vec![q.atom("|"), q.null(vec![q.null(ps)]), q.atom("=>"), rhs],
                ))
            }
        };
    }
    let msg = md_cat(vec![
        md("invalid "),
        md(cmd_name),
        md(" alternative, unexpected syntax node kind `"),
        crate::data::vocab::message::message_of_name(k2),
        md("`"),
    ]);
    throw_error_at_cmd(m, alt, msg)
}

/// `adaptRulesExpander exp stx`: like `adaptExpander`, for commands that define rules for a syntax
/// kind (`macro_rules`, `elab_rules`): `exp` also returns that kind, if known. The expansion is
/// elaborated as a command, recorded as a macro expansion; for a deprecated kind it does not
/// report deprecated constants and syntax (they go away along with the rules).
pub fn adapt_rules_expander(
    m: &mut CommandM<'_>,
    exp: impl FnOnce(&mut CommandM<'_>, &Syntax) -> Result<(Option<Name>, Syntax), Exception>,
    stx: Syntax,
) -> Result<(), Exception> {
    let (k_q, stx2) = exp(m, &stx)?;
    let elab_expansion =
        move |m: &mut CommandM<'_>| -> Result<(), Exception> {
            let k = lean_obj::closure::Closure::from_monadic_fn_with::<
                lean_types::monad::CommandFamily,
            >(vec![stx2.clone().into_obj()], 0, |m, caps, _| {
                crate::elab::command::elab_command(m, Syntax::from_obj(caps[0].clone()))
                    .map(|()| lean_obj::Obj::boxed(0))
                    .map_err(|e| e.into_obj())
            });
            crate::elab::command::with_macro_expansion(m, stx, stx2, k.into_obj())?;
            Ok(())
        };
    let env = cmd_env(m);
    if !k_q
        .as_ref()
        .is_some_and(|k| crate::elab::deprecated_syntax::is_deprecated_syntax(env, k))
    {
        return elab_expansion(m);
    }
    crate::elab::command::without_check_deprecated(m, elab_expansion)
}

/// Port entries of the rule-kind helpers.
pub mod kind_entries {
    use super::*;
    use lean_obj::{LArray, Obj, Value};

    /// `inferMacroRulesAltKind`.
    #[lean_obj::lean_export(
        "Lean.Elab.Command.inferMacroRulesAltKind",
        boxed,
        red_arg(x0, void),
        red_arg_boxed
    )]
    pub fn infer_macro_rules_alt_kind(
        _m: &mut CommandM<'_>,
        alt: lean_types::init::prelude::TSyntax,
    ) -> Result<Name, Exception> {
        super::infer_macro_rules_alt_kind(alt.raw())
    }
    /// `expandNoKindMacroRulesAux`.
    #[lean_obj::lean_export("Lean.Elab.Command.expandNoKindMacroRulesAux", boxed)]
    pub fn expand_no_kind_macro_rules_aux(
        m: &mut CommandM<'_>,
        alts: &LArray<lean_types::init::prelude::TSyntax>,
        cmd_name: LString,
        mk_cmd: Obj,
    ) -> Result<lean_types::init::prelude::TSyntax, Exception> {
        let v: Vec<Syntax> = alts.iter().map(|a| a.raw().clone()).collect();
        let mut f = |m: &mut CommandM<'_>,
                     k: Option<Name>,
                     alts: Vec<Syntax>|
         -> Result<Syntax, Exception> {
            let a: Vec<Obj> = vec![
                lean_types::Option::from_option(k).into_obj(),
                LArray::from_vec(alts).into_obj(),
            ];
            lean_obj::closure::Closure::from_obj(mk_cmd.clone())
                .call(m, a)
                .map(Syntax::from_obj)
                .map_err(Exception::from_obj)
        };
        super::expand_no_kind_macro_rules_aux(m, &v, cmd_name.as_str(), &mut f)
            .map(|s| lean_types::init::prelude::TSyntax::from_obj(s.into_obj()))
    }
    /// `checkRuleAltKind cmdName k alt`.
    #[lean_obj::lean_export("Lean.Elab.Command.checkRuleAltKind", boxed)]
    pub fn check_rule_alt_kind(
        m: &mut CommandM<'_>,
        cmd_name: LString,
        k: Name,
        alt: lean_types::init::prelude::TSyntax,
    ) -> Result<lean_types::init::prelude::TSyntax, Exception> {
        super::check_rule_alt_kind(m, cmd_name.as_str(), &k, alt.raw())
            .map(|s| lean_types::init::prelude::TSyntax::from_obj(s.into_obj()))
    }
    /// `adaptRulesExpander exp stx` (a `CommandElab` once `exp` is given).
    #[lean_obj::lean_export("Lean.Elab.Command.adaptRulesExpander", boxed)]
    pub fn adapt_rules_expander(
        m: &mut CommandM<'_>,
        exp: Obj,
        stx: Syntax,
    ) -> Result<(), Exception> {
        super::adapt_rules_expander(
            m,
            |m, stx| {
                use lean_types::ProdApi as _;
                let r = lean_obj::closure::Closure::from_obj(exp)
                    .call(m, vec![stx.clone().into_obj()])
                    .map_err(Exception::from_obj)?;
                let p = lean_types::Prod::<lean_types::Option<Name>, Syntax>::from_obj(r);
                Ok((p.fst().get().cloned(), p.snd().clone()))
            },
            stx,
        )
    }
    /// `getSyntaxDeprecation? attrs` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Syntax.0.Lean.Elab.Command.getSyntaxDeprecation?",
        boxed
    )]
    pub fn get_syntax_deprecation_q(
        m: &mut CommandM<'_>,
        attrs: &LArray<lean_types::init::prelude::TSyntax>,
    ) -> Result<
        lean_types::Option<
            lean_types::Prod<lean_types::Option<LString>, lean_types::Option<LString>>,
        >,
        Exception,
    > {
        let v: Vec<Syntax> = attrs.iter().map(|a| a.raw().clone()).collect();
        Ok(lean_types::Option::from_option(
            super::get_syntax_deprecation_q(m, &v)?.map(|(t, s)| {
                lean_types::Prod::new(
                    lean_types::Option::from_option(t),
                    lean_types::Option::from_option(s),
                )
            }),
        ))
    }
}

// ---------------------------------------------------------------------------------------------
// Parser descriptions (Syntax.lean: mkParserSeq, ensureUnaryOutput, addCategoryInfo,
// addAliasInfo, checkLeftRec, elabParserName?, elabParserName, toParserDescr and its `process*`)

use crate::elab::quot::Quot;
use lean_types::init::prelude::{Preresolved, PreresolvedApi, SyntaxApi};
use lean_types::monad::TermM;

mod pd_imports {
    lean_obj::import! {
        /// `expandOptPrecedence stx`, as a MacroM closure.
        pub pap fn expand_opt_precedence_pap(stx: lean_types::init::prelude::Syntax) -> lean_obj::closure::Closure = "l_Lean_Elab_Term_expandOptPrecedence___boxed" / 3;
    }

    type R = Result<lean_obj::Obj, lean_types::lean::exception::Exception>;

    /// `liftMacroM x` at `TermElabM` (`toParserDescr.process`'s specialization).
    pub fn lift_macro_m(m: &mut lean_types::monad::TermM<'_>, x: lean_obj::Obj) -> R {
        crate::elab::util::lift_macro_m(m, &x)
    }

    /// `throwErrorAt ref msg` at `TermElabM` (`elabParserName?`'s specialization).
    pub fn throw_error_at(
        m: &mut lean_types::monad::TermM<'_>,
        r#ref: lean_types::init::prelude::Syntax,
        msg: lean_types::lean::message::MessageData,
    ) -> R {
        crate::elab::term::term_elab_m::with_ref(m, &r#ref, |m| {
            crate::elab::term::term_elab_m::throw_error(m, msg)
        })
    }

    /// `throwError msg` at `TermElabM` (`elabParserName?`'s specialization).
    pub fn throw_error(
        m: &mut lean_types::monad::TermM<'_>,
        msg: lean_types::lean::message::MessageData,
    ) -> R {
        crate::elab::term::term_elab_m::throw_error(m, msg)
    }
}

fn throw_at_term<T>(
    m: &mut TermM<'_>,
    r: &Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Result<T, Exception> {
    pd_imports::throw_error_at(m, r.clone(), msg)?;
    unreachable!("throwErrorAt returned")
}

fn md(t: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
}

fn md_cat(
    parts: Vec<lean_types::lean::message::MessageData>,
) -> lean_types::lean::message::MessageData {
    parts
        .into_iter()
        .reduce(lean_types::lean::message::MessageData::compose)
        .unwrap()
}

/// The quotation context of `TermElabM` (Core's reference, quotation context and macro scope).
pub fn term_quot(m: &TermM<'_>) -> Quot {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ctx = m.inner().inner().ctx();
    let cold = ctx.to_cold();
    Quot::new(
        ctx.r#ref(),
        cold.quot_context().clone(),
        cold.curr_macro_scope().clone(),
    )
}

/// The namespaces open at `toParserDescr`'s quotations (their `hygieneInfo`).
const TERM_OPENS: &[&[&str]] = &[&["Lean", "Elab", "Term"], &["Lean", "TSyntax", "Compat"]];

/// A quotation identifier `ParserDescr.<c>`: the constructor, also a namespace.
fn pd_ident(q: &Quot, c: &str) -> Syntax {
    let n = name(&["Lean", "ParserDescr", c]);
    q.ident_pre(
        &format!("ParserDescr.{c}"),
        name(&["ParserDescr", c]),
        vec![
            Preresolved::decl(n.clone(), lean_types::List::nil()),
            Preresolved::namespace(n),
        ],
    )
}

fn term_k(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

fn app(q: &Quot, f: Syntax, xs: Vec<Syntax>) -> Syntax {
    q.node(term_k("app"), vec![f, q.null(xs)])
}

/// `quote (s : String)`.
fn quote_str(s: &LString) -> Syntax {
    slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
        s.clone(),
        lean_types::init::prelude::SourceInfo::none(),
    )
    .raw()
    .clone()
}

/// `quote (b : Bool)` (`mkCIdent`).
fn quote_bool(b: bool) -> Syntax {
    slean_init::core_data::init::meta::defs::mk_c_ident(name(&[
        "Bool",
        if b { "true" } else { "false" },
    ]))
    .raw()
    .clone()
}

/// The quotation identifier `false`.
fn false_ident(q: &Quot) -> Syntax {
    q.ident_pre(
        "false",
        name(&["false"]),
        vec![Preresolved::decl(
            name(&["Bool", "false"]),
            lean_types::List::nil(),
        )],
    )
}

/// `(with_annotate_term $ref @ParserDescr.<c>)`.
fn annotated(q: &Quot, r: Syntax, c: &str) -> Syntax {
    let ex = q.node(term_k("explicit"), vec![q.atom("@"), pd_ident(q, c)]);
    let wa = q.node(
        name(&["Lean", "withAnnotateTerm"]),
        vec![q.atom("with_annotate_term"), r, ex],
    );
    q.paren(TERM_OPENS, wa)
}

/// `mkParserSeq ds` (private): the descriptions joined with `andthen`, their stack sizes summed.
pub fn mk_parser_seq(
    m: &mut TermM<'_>,
    ds: Vec<(Syntax, Nat)>,
) -> Result<(Syntax, Nat), Exception> {
    if ds.is_empty() {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let mut it = ds.into_iter();
    let (mut r, sz0) = it.next().unwrap();
    let mut sum = sz0.to_small().unwrap_or(0);
    for (d, sz) in it {
        let q = term_quot(m);
        let andthen = q.node(
            term_k("quotedName"),
            vec![q.node(name(&["name"]), vec![q.atom("`andthen")])],
        );
        r = app(&q, pd_ident(&q, "binary"), vec![andthen, r, d]);
        sum += sz.to_small().unwrap_or(0);
    }
    Ok((r, Nat::small(sum)))
}

/// `ensureUnaryOutput (stx, stackSz)`: `ParserDescr.unary `group stx` unless the stack size is 1.
pub fn ensure_unary_output(x: (Syntax, Nat)) -> Syntax {
    let (stx, sz) = x;
    if sz.to_small() == Some(1) {
        return stx;
    }
    let q = Quot {
        info: lean_types::init::prelude::SourceInfo::none(),
        main_module: name(&["UnhygienicMain"]),
        scp: slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
    };
    app(
        &q,
        pd_ident(&q, "unary"),
        vec![crate::elab::quot::quote_name(&name(&["group"])), stx],
    )
}

fn term_info_enabled(m: &TermM<'_>) -> bool {
    use crate::elab::info_tree::main::InfoTreeM as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    m.get_info_state().enabled()
}

fn term_env_contains(m: &TermM<'_>, n: &Name) -> bool {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.inner().inner().with_state(|s| s.env().clone());
    crate::env::environment::contains(env, n.clone(), true)
}

fn add_term_info_const(m: &mut TermM<'_>, r: &Syntax, n: &Name) -> Result<(), Exception> {
    use lean_types::lean::expr::{Expr, ExprApi as _};
    crate::elab::term::term_elab_m::add_term_info_prime(
        m,
        r.clone(),
        Expr::r#const(n.clone(), lean_types::List::nil()),
        lean_types::Option::none(),
        lean_types::Option::none(),
        Name::anonymous(),
        false,
        false,
    )
}

/// `addCategoryInfo ref catName`: term information for `Lean.Parser.Category.<catName>`.
pub fn add_category_info(m: &mut TermM<'_>, r: &Syntax, cat_name: &Name) -> Result<(), Exception> {
    let decl = slean_init::core_data::init::prelude::name_append_core(
        &name(&["Lean", "Parser", "Category"]),
        cat_name.clone(),
    );
    if term_env_contains(m, &decl) {
        add_term_info_const(m, r, &decl)?;
    }
    Ok(())
}

/// `addAliasInfo ref info`: term information for the alias' declaration.
pub fn add_alias_info(
    m: &mut TermM<'_>,
    r: &Syntax,
    info: &lean_types::lean::parser::extension::ParserAliasInfo,
) -> Result<(), Exception> {
    use lean_types::lean::parser::extension::ParserAliasInfoApi as _;
    if term_info_enabled(m) && term_env_contains(m, info.decl_name()) {
        add_term_info_const(m, r, info.decl_name())?;
    }
    Ok(())
}

/// `ToParserDescrContext`.
#[derive(Clone)]
pub struct PdCtx {
    pub cat_name: Name,
    pub first: bool,
    pub left_rec: bool,
    pub behavior: u8,
}

fn io_err<'a>(
    m: &'a TermM<'_>,
) -> impl Fn(lean_types::init::system::io_error::Error) -> Exception + 'a {
    move |e| {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        use lean_types::lean::core_m::ContextApi as _;
        let msg = crate::data::vocab::message::message_of_format(Format::text(
            slean_init::system::init::system::io_error::to_string(e),
        ));
        Exception::error(m.inner().inner().ctx().r#ref().clone(), msg)
    }
}

/// `checkLeftRec stx`: a leading occurrence of the category itself (a trailing parser).
pub fn check_left_rec(
    m: &mut TermM<'_>,
    ctx: &PdCtx,
    st: &mut Option<Nat>,
    stx: &Syntax,
) -> Result<bool, Exception> {
    if !(ctx.first
        && slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
            == name(&["Lean", "Parser", "Syntax", "cat"]))
    {
        return Ok(false);
    }
    let cat = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &crate::elab::quot::get_id(&arg(stx, 0)),
    );
    if cat != ctx.cat_name {
        return Ok(false);
    }
    add_category_info(m, stx, &cat)?;
    let p = pd_imports::lift_macro_m(
        m,
        pd_imports::expand_opt_precedence_pap(arg(stx, 1)).into_obj(),
    )?;
    let prec: lean_types::Option<Nat> = lean_types::Option::from_obj(p);
    if !ctx.left_rec {
        let msg = md_cat(vec![
            md("invalid occurrence of `"),
            crate::data::vocab::message::message_of_name(cat),
            md("`, parser algorithm does not allow this form of left recursion"),
        ]);
        return throw_at_term(m, &arg(stx, 3), msg);
    }
    mark_as_trailing_parser(st, prec.get().cloned().unwrap_or_else(|| Nat::small(0)));
    Ok(true)
}

/// `markAsTrailingParser lhsPrec` (private): `set (some lhsPrec)`.
fn mark_as_trailing_parser(st: &mut Option<Nat>, lhs_prec: Nat) {
    *st = Some(lhs_prec);
}

/// `withNestedParser`'s context (private): no left recursion, not first.
fn with_nested_parser(ctx: &PdCtx) -> PdCtx {
    PdCtx {
        left_rec: false,
        first: false,
        ..ctx.clone()
    }
}

/// `toParserDescr.process stx` (private).
pub fn pd_process(
    m: &mut TermM<'_>,
    ctx: &PdCtx,
    st: &mut Option<Nat>,
    stx: &Syntax,
) -> Result<(Syntax, Nat), Exception> {
    let stx = stx.clone();
    crate::elab::term::term_elab_m::with_ref(m, &stx.clone(), |m| {
        let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
        let sk = |k: &str| name(&["Lean", "Parser", "Syntax", k]);
        if kind == crate::elab::quot::null_kind() {
            pd_process_seq(m, ctx, st, &stx)
        } else if kind == name(&["choice"]) {
            pd_process(m, ctx, st, &arg(&stx, 0))
        } else if kind == sk("paren") {
            pd_process(m, ctx, st, &arg(&stx, 1))
        } else if kind == sk("cat") {
            pd_process_nullary_or_cat(m, ctx, st, &stx)
        } else if kind == sk("unary") {
            pd_process_alias(m, ctx, st, &arg(&stx, 0), &[arg(&stx, 2)])
        } else if kind == sk("binary") {
            pd_process_alias(m, ctx, st, &arg(&stx, 0), &[arg(&stx, 2), arg(&stx, 4)])
        } else if kind == sk("sepBy") {
            pd_process_sep_by(m, ctx, st, &stx, "sepBy")
        } else if kind == sk("sepBy1") {
            pd_process_sep_by(m, ctx, st, &stx, "sepBy1")
        } else if kind == sk("atom") {
            pd_process_atom(m, ctx, &stx)
        } else if kind == sk("nonReserved") {
            pd_process_non_reserved(m, &stx)
        } else if kind == sk("unicodeAtom") {
            pd_process_unicode(m, &stx)
        } else {
            match crate::elab::term::term_elab_m::expand_macro_reporting_deprecated_q(m, &stx)? {
                // `Term.withPushMacroExpansionStack stx stxNew <| process stxNew`
                Some((_, stx_new)) => {
                    use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi as _};
                    let tctx = m.ctx().clone();
                    let stack = lean_types::List::cons(
                        MacroStackElem::mk(stx.clone(), stx_new.clone()),
                        tctx.macro_stack().clone(),
                    );
                    let tctx = tctx.with_macro_stack(stack);
                    crate::meta::term::TermOps::with_term_ctx(m, &tctx, |m| {
                        pd_process(m, ctx, st, &stx_new)
                    })
                }
                None => {
                    let msg = md_cat(vec![
                        md("unexpected syntax kind of category `syntax`: "),
                        crate::data::vocab::message::message_of_name(kind),
                    ]);
                    throw_at_term(m, &stx, msg)
                }
            }
        }
    })
}

fn pd_process_seq(
    m: &mut TermM<'_>,
    ctx: &PdCtx,
    st: &mut Option<Nat>,
    stx: &Syntax,
) -> Result<(Syntax, Nat), Exception> {
    let a = args(stx);
    if check_left_rec(m, ctx, st, &arg(stx, 0))? {
        if a.len() == 1 {
            return throw_at_term(m, stx, md("invalid atomic left recursive syntax"));
        }
        let mut ds = Vec::new();
        for x in a.into_iter().skip(1) {
            ds.push(pd_process(m, &with_nested_parser(ctx), st, &x)?);
        }
        return mk_parser_seq(m, ds);
    }
    let mut ds = Vec::new();
    for (i, x) in a.into_iter().enumerate() {
        let c = PdCtx {
            first: ctx.first && i == 0,
            ..ctx.clone()
        };
        ds.push(pd_process(m, &c, st, &x)?);
    }
    mk_parser_seq(m, ds)
}

fn ensure_no_prec(m: &mut TermM<'_>, stx: &Syntax) -> Result<(), Exception> {
    if !is_none(&arg(stx, 1)) {
        return throw_at_term(m, &arg(stx, 1), md("unexpected precedence"));
    }
    Ok(())
}

fn pd_process_parser_category(
    m: &mut TermM<'_>,
    ctx: &PdCtx,
    stx: &Syntax,
) -> Result<(Syntax, Nat), Exception> {
    let cat = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &crate::elab::quot::get_id(&arg(stx, 0)),
    );
    if ctx.first && cat == ctx.cat_name {
        return throw_at_term(m, stx, md("invalid atomic left recursive syntax"));
    }
    let p = pd_imports::lift_macro_m(
        m,
        pd_imports::expand_opt_precedence_pap(arg(stx, 1)).into_obj(),
    )?;
    let prec: lean_types::Option<Nat> = lean_types::Option::from_obj(p);
    let prec = prec.get().cloned().unwrap_or_else(|| Nat::small(0));
    let q = term_quot(m);
    Ok((
        app(
            &q,
            pd_ident(&q, "cat"),
            vec![
                crate::elab::quot::quote_name(&cat),
                crate::elab::quot::quote_nat(&prec),
            ],
        ),
        Nat::small(1),
    ))
}

fn pd_process_alias(
    m: &mut TermM<'_>,
    ctx: &PdCtx,
    st: &mut Option<Nat>,
    id: &Syntax,
    a: &[Syntax],
) -> Result<(Syntax, Nat), Exception> {
    use lean_types::lean::parser::extension::ParserAliasInfoApi as _;
    let alias = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &crate::elab::quot::get_id(id),
    );
    let info = crate::parser::safe::extension::alias_entries::get_parser_alias_info(&alias)
        .map_err(io_err(m))?;
    add_alias_info(m, id, &info)?;
    let mut a2 = Vec::new();
    for x in a {
        a2.push(pd_process(m, &with_nested_parser(ctx), st, x)?);
    }
    if alias == name(&["orelse"]) {
        let mut out = Vec::new();
        for (x, x2) in a.iter().zip(a2.into_iter()) {
            let inner = args(x);
            if inner.len() != 1 {
                out.push(x2);
                continue;
            }
            let i0 = &inner[0];
            let sym = if is_of_kind(i0, &name(&["Lean", "Parser", "Syntax", "nonReserved"]))
                && is_of_kind(&arg(i0, 1), &name(&["str"]))
            {
                Some(arg(i0, 1))
            } else if is_of_kind(i0, &name(&["Lean", "Parser", "Syntax", "atom"]))
                && is_of_kind(&arg(i0, 0), &name(&["str"]))
            {
                Some(arg(i0, 0))
            } else {
                None
            };
            let Some(sym) = sym else {
                out.push(x2);
                continue;
            };
            let s = slean_init::core_data::init::meta::defs::tsyntax_get_string(
                &lean_types::init::prelude::TSyntax::from_obj(sym.into_obj()),
            );
            let q = term_quot(m);
            let tok = Name::str(name(&["token"]), s.clone());
            out.push((
                app(
                    &q,
                    pd_ident(&q, "nodeWithAntiquot"),
                    vec![quote_str(&s), crate::elab::quot::quote_name(&tok), x2.0],
                ),
                Nat::small(1),
            ));
        }
        a2 = out;
    }
    let (ps, stack_sz): (Vec<Syntax>, Nat) = match info.stack_sz_q().get() {
        Some(sz) => {
            if !info.auto_group_args() {
                (a2.into_iter().map(|p| p.0).collect(), sz.clone())
            } else {
                (
                    a2.into_iter().map(ensure_unary_output).collect(),
                    sz.clone(),
                )
            }
        }
        None => {
            let sum = a2.iter().map(|p| p.1.to_small().unwrap_or(0)).sum();
            (a2.into_iter().map(|p| p.0).collect(), Nat::small(sum))
        }
    };
    let stx = match ps.len() {
        0 => {
            crate::parser::safe::extension::alias_entries::ensure_constant_parser_alias(
                alias.clone(),
            )
            .map_err(io_err(m))?;
            let q = term_quot(m);
            app(
                &q,
                pd_ident(&q, "const"),
                vec![crate::elab::quot::quote_name(&alias)],
            )
        }
        1 => {
            crate::parser::safe::extension::alias_entries::ensure_unary_parser_alias(alias.clone())
                .map_err(io_err(m))?;
            let q = term_quot(m);
            app(
                &q,
                pd_ident(&q, "unary"),
                vec![crate::elab::quot::quote_name(&alias), ps[0].clone()],
            )
        }
        2 => {
            crate::parser::safe::extension::alias_entries::ensure_binary_parser_alias(
                alias.clone(),
            )
            .map_err(io_err(m))?;
            let q = term_quot(m);
            app(
                &q,
                pd_ident(&q, "binary"),
                vec![
                    crate::elab::quot::quote_name(&alias),
                    ps[0].clone(),
                    ps[1].clone(),
                ],
            )
        }
        _ => panic!("unreachable code has been reached"),
    };
    Ok((stx, stack_sz))
}

fn pd_process_nullary_or_cat(
    m: &mut TermM<'_>,
    ctx: &PdCtx,
    st: &mut Option<Nat>,
    stx: &Syntax,
) -> Result<(Syntax, Nat), Exception> {
    use lean_types::lean::parser::extension::{
        ParserAliasInfoApi as _, ParserResolution, ParserResolutionView as V,
    };
    let ident = arg(stx, 0);
    let id = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &crate::elab::quot::get_id(&ident),
    );
    let res: Option<ParserResolution> = elab_parser_name_q(m, &ident)?;
    match res.as_ref().map(|r| r.view()) {
        Some(V::Parser {
            decl,
            is_descr: true,
        }) => {
            ensure_no_prec(m, stx)?;
            Ok((
                slean_init::core_data::init::meta::defs::mk_ident_from(stx, decl.clone(), false)
                    .raw()
                    .clone(),
                Nat::small(1),
            ))
        }
        Some(V::Parser {
            decl,
            is_descr: false,
        }) => {
            let c = decl.clone();
            let info = crate::parser::safe::extension::alias_entries::get_parser_alias_info(&id)
                .map_err(io_err(m))?;
            if *info.decl_name() == c {
                ensure_no_prec(m, stx)?;
                return pd_process_alias(m, ctx, st, &ident, &[]);
            }
            ensure_no_prec(m, stx)?;
            let q = term_quot(m);
            Ok((
                app(
                    &q,
                    pd_ident(&q, "parser"),
                    vec![crate::elab::quot::quote_name(&c)],
                ),
                Nat::small(1),
            ))
        }
        Some(V::Category { .. }) => pd_process_parser_category(m, ctx, stx),
        Some(V::Alias { .. }) => {
            ensure_no_prec(m, stx)?;
            pd_process_alias(m, ctx, st, &ident, &[])
        }
        _ => {
            let msg = md_cat(vec![
                md("unknown parser declaration/category/alias `"),
                crate::data::vocab::message::message_of_name(id),
                md("`"),
            ]);
            pd_imports::throw_error(m, msg)?;
            unreachable!("throwError returned")
        }
    }
}

fn pd_process_sep_by(
    m: &mut TermM<'_>,
    ctx: &PdCtx,
    st: &mut Option<Nat>,
    stx: &Syntax,
    which: &str,
) -> Result<(Syntax, Nat), Exception> {
    let p = ensure_unary_output(pd_process(m, &with_nested_parser(ctx), st, &arg(stx, 1))?);
    let sep = arg(stx, 3);
    let psep = if is_none(&arg(stx, 4)) {
        let q = term_quot(m);
        app(&q, pd_ident(&q, "symbol"), vec![sep.clone()])
    } else {
        ensure_unary_output(pd_process(
            m,
            &with_nested_parser(ctx),
            st,
            &arg(&arg(stx, 4), 1),
        )?)
    };
    let allow = !is_none(&arg(stx, 5));
    let q = term_quot(m);
    Ok((
        app(
            &q,
            annotated(&q, arg(stx, 0), which),
            vec![p, sep, psep, quote_bool(allow)],
        ),
        Nat::small(1),
    ))
}

/// `toParserDescr.isValidAtom s`.
pub fn is_valid_atom(s: &str) -> bool {
    let s = s.trim_matches(is_whitespace);
    let mut cs = s.chars();
    let Some(front) = cs.next() else { return false };
    let second = s
        .as_bytes()
        .get(1)
        .and_then(|_| s.get(1..))
        .and_then(|t| t.chars().next());
    (front != '\'' || s.starts_with("''"))
        && front != '"'
        && front != '«'
        && !(front == '`'
            && (s.len() == 1
                || second.is_some_and(|c| {
                    slean_init::core_data::init::meta::defs::is_id_first(c) || c == '«'
                })))
        && !front.is_ascii_digit()
        && !s.chars().any(is_whitespace)
}

fn valid_atom(m: &mut TermM<'_>, stx: &Syntax) -> Result<LString, Exception> {
    let Some(atom) = slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(stx)
        .get()
        .cloned()
    else {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    };
    if !is_valid_atom(atom.as_str()) {
        return throw_at_term(m, stx, md("invalid atom"));
    }
    Ok(atom)
}

fn pd_process_atom(
    m: &mut TermM<'_>,
    ctx: &PdCtx,
    stx: &Syntax,
) -> Result<(Syntax, Nat), Exception> {
    let atom = valid_atom(m, &arg(stx, 0))?;
    let q = term_quot(m);
    if ctx.behavior != 0 && ctx.first {
        return Ok((
            app(
                &q,
                pd_ident(&q, "nonReservedSymbol"),
                vec![quote_str(&atom), false_ident(&q)],
            ),
            Nat::small(1),
        ));
    }
    Ok((
        app(&q, pd_ident(&q, "symbol"), vec![quote_str(&atom)]),
        Nat::small(1),
    ))
}

fn pd_process_non_reserved(m: &mut TermM<'_>, stx: &Syntax) -> Result<(Syntax, Nat), Exception> {
    let atom = valid_atom(m, &arg(stx, 1))?;
    let q = term_quot(m);
    Ok((
        app(
            &q,
            annotated(&q, arg(stx, 0), "nonReservedSymbol"),
            vec![quote_str(&atom), false_ident(&q)],
        ),
        Nat::small(1),
    ))
}

fn pd_process_unicode(m: &mut TermM<'_>, stx: &Syntax) -> Result<(Syntax, Nat), Exception> {
    let atom = valid_atom(m, &arg(stx, 1))?;
    let ascii = valid_atom(m, &arg(stx, 3))?;
    let preserve = !is_none(&arg(stx, 4));
    let q = term_quot(m);
    Ok((
        app(
            &q,
            annotated(&q, arg(stx, 0), "unicodeSymbol"),
            vec![quote_str(&atom), quote_str(&ascii), quote_bool(preserve)],
        ),
        Nat::small(1),
    ))
}

/// `fun _ => Term.toParserDescr stx catName`: the `runTermElabM` body of `elabSyntax` and
/// `elabSyntaxAbbrev`, as a `TermElabM` closure over the section variables it ignores.
fn to_parser_descr_closure(stx: Syntax, cat_name: Name) -> lean_obj::Obj {
    lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![stx.into_obj(), cat_name.into_obj()],
        1,
        |m, caps, _vars| {
            let stx = Syntax::from_obj(caps[0].clone());
            let cat_name = Name::from_obj(caps[1].clone());
            let (val, prec) = to_parser_descr(m, &stx, &cat_name).map_err(Value::into_obj)?;
            let prec = match prec {
                Some(p) => lean_types::Option::some(p),
                None => lean_types::Option::none(),
            };
            Ok(lean_types::Prod::<Syntax, lean_types::Option<Nat>>::new(val, prec).into_obj())
        },
    )
    .into_obj()
}

/// `toParserDescr stx catName`: the `ParserDescr` term of the parser syntax `stx`, and the
/// left-hand precedence when it is a trailing parser.
pub fn to_parser_descr(
    m: &mut TermM<'_>,
    stx: &Syntax,
    cat_name: &Name,
) -> Result<(Syntax, Option<Nat>), Exception> {
    {
        use lean_types::lean::core_m::StateApi as _;
        let env = m.inner().inner().with_state(|s| s.env().clone());
        let behavior =
            crate::parser::safe::entries2::leading_ident_behavior(env, &cat_name.clone()) as u8;
        let ctx = PdCtx {
            cat_name: cat_name.clone(),
            first: true,
            left_rec: true,
            behavior,
        };
        let mut st = None;
        let (new_stx, _) = pd_process(m, &ctx, &mut st, stx)?;
        Ok((new_stx, st))
    }
}

/// Port entries of the parser descriptions.
pub mod pd_entries {
    use super::*;
    use lean_types::Prod;
    type TS = lean_types::init::prelude::TSyntax;

    /// `Term.checkLeftRec stx` at `ToParserDescrM`: the context and the trailing-parser state read
    /// from the handle.
    #[lean_obj::lean_export("Lean.Elab.Term.checkLeftRec", boxed)]
    pub fn check_left_rec(
        m: &mut lean_types::monad::ToParserDescrM<'_>,
        stx: Syntax,
    ) -> Result<bool, Exception> {
        use lean_types::lean::elab::syntax::ToParserDescrContextApi as _;
        let c = m.ctx();
        let ctx = PdCtx {
            cat_name: c.cat_name().clone(),
            first: c.first(),
            left_rec: c.left_rec(),
            behavior: c.behavior() as u8,
        };
        let before: Option<Nat> = m.with_state(|s| s.get().cloned());
        let mut st = before.clone();
        let r = super::check_left_rec(m.inner_mut(), &ctx, &mut st, &stx)?;
        if st != before {
            m.state().set(lean_types::Option::from_option(st));
        }
        Ok(r)
    }

    /// `Term.toParserDescr`.
    #[lean_obj::lean_export("Lean.Elab.Term.toParserDescr", boxed)]
    pub fn to_parser_descr(
        m: &mut TermM<'_>,
        stx: Syntax,
        cat_name: Name,
    ) -> Result<Prod<TS, lean_types::Option<Nat>>, Exception> {
        let (s, p) = super::to_parser_descr(m, &stx, &cat_name)?;
        Ok(Prod::new(
            TS::from_obj(s.into_obj()),
            lean_types::Option::from_option(p),
        ))
    }
    /// `Term.ensureUnaryOutput`.
    #[lean_obj::lean_export("Lean.Elab.Term.ensureUnaryOutput")]
    pub fn ensure_unary_output(x: Prod<TS, Nat>) -> TS {
        TS::from_obj(
            super::ensure_unary_output((x.fst().raw().clone(), x.snd().clone())).into_obj(),
        )
    }
    /// `Term.addCategoryInfo`.
    #[lean_obj::lean_export("Lean.Elab.Term.addCategoryInfo", boxed)]
    pub fn add_category_info(
        m: &mut TermM<'_>,
        r: Syntax,
        cat_name: Name,
    ) -> Result<(), Exception> {
        super::add_category_info(m, &r, &cat_name)
    }
    /// `Term.addAliasInfo`.
    #[lean_obj::lean_export("Lean.Elab.Term.addAliasInfo", boxed)]
    pub fn add_alias_info(
        m: &mut TermM<'_>,
        r: Syntax,
        info: lean_types::lean::parser::extension::ParserAliasInfo,
    ) -> Result<(), Exception> {
        super::add_alias_info(m, &r, &info)
    }
}

// ---------------------------------------------------------------------------------------------
// The `syntax` command (Syntax.lean: elabSyntax, elabSyntaxAux)

pub(crate) mod es_imports {
    lean_obj::import! {
        /// `checkTraceOption.go inherited opts opt` (private).
        pub fn check_trace_option_go(inherited: &lean_obj::Obj, opts: &lean_types::lean::data::options::Options, opt: &lean_types::init::prelude::Name) -> bool =
            "l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go";
        /// `runTermElabM x` (CommandElabM).
        pub fn run_term_elab_m(m: &mut lean_types::monad::CommandM<'_>, x: lean_obj::Obj) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
            "l_Lean_Elab_Command_runTermElabM___redArg"(x, m..2);
        /// `withMacroExpansion before after x` (CommandElabM).
        pub fn with_macro_expansion(m: &mut lean_types::monad::CommandM<'_>, before: lean_types::init::prelude::Syntax, after: lean_types::init::prelude::Syntax, x: lean_obj::Obj) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
            "l_Lean_Elab_Command_withMacroExpansion___redArg"(before, after, x, m..2);
        /// `elabCommand stx`, as a CommandElabM closure.
        pub pap fn elab_command_pap(stx: lean_types::init::prelude::Syntax) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_elabCommand___boxed" / 4;
        /// `Term.addCategoryInfo ref catName`, as a TermElabM closure.
        pub pap fn add_category_info_pap(r: lean_types::init::prelude::Syntax, cat: lean_types::init::prelude::Name) -> lean_obj::closure::Closure = "l_Lean_Elab_Term_addCategoryInfo___boxed" / 9;
        /// `evalPrec stx`, as a MacroM closure.
        pub pap fn eval_prec_pap(stx: lean_types::init::prelude::Syntax) -> lean_obj::closure::Closure = "l_Lean_evalPrec___boxed" / 3;
        /// `evalOptPrio prio?`, as a MacroM closure.
        pub pap fn eval_opt_prio_pap(prio: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_evalOptPrio___boxed" / 3;
        /// `mkNameFromParserSyntax catName stx` (private), as a MacroM closure.
        pub pap fn mk_name_from_parser_syntax_pap(cat: lean_types::init::prelude::Name, stx: lean_types::init::prelude::Syntax) -> lean_obj::closure::Closure =
            "l___private_Lean_Elab_Syntax_0__Lean_Elab_Command_mkNameFromParserSyntax___boxed" / 4;
    }
    lean_obj::import! {
        /// `Name.appendIndexAfter n idx` (`@[export lean_name_append_index_after]`).
        pub fn name_append_index_after(n: lean_types::init::prelude::Name, idx: lean_obj::Nat) -> lean_types::init::prelude::Name = "lean_name_append_index_after";
        /// `Name.appendAfter n suffix` (`@[export lean_name_append_after]`).
        pub fn name_append_after(n: lean_types::init::prelude::Name, suffix: lean_obj::LString) -> lean_types::init::prelude::Name = "lean_name_append_after";
    }
    lean_obj::global! {
        /// `Lean.inheritedTraceOptions : IO.Ref (Std.HashSet Name)`.
        pub static INHERITED_TRACE_OPTIONS: lean_obj::Obj = "l_Lean_inheritedTraceOptions";
    }

    type R = Result<lean_obj::Obj, lean_types::lean::exception::Exception>;

    /// `liftMacroM x` at `CommandElabM` (`elabSyntax`'s specialization).
    pub fn lift_macro_m(m: &mut lean_types::monad::CommandM<'_>, x: lean_obj::Obj) -> R {
        crate::elab::util::lift_macro_m(m, &x)
    }

    /// `recordExtraModUseFromDecl declName isMeta` at `CommandElabM` (`elabSyntax`'s
    /// specialization): its environment and trace updates through `liftCoreM`.
    pub fn record_extra_mod_use_from_decl(
        m: &mut lean_types::monad::CommandM<'_>,
        decl: lean_types::init::prelude::Name,
        is_meta: bool,
    ) -> R {
        let act = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::CoreFamily>(
            0,
            move |cm, _| {
                crate::elab::error_explanation::core_record_extra_mod_use(
                    cm,
                    decl.clone(),
                    is_meta as u8,
                )
                .map_err(lean_types::lean::exception::Exception::into_obj)
            },
        );
        crate::elab::command::lift_core_m(m, lean_obj::Value::into_obj(act))
    }

    /// `addTrace cls msg` at `CommandElabM` (`elabSyntax`'s specialization).
    pub fn add_trace(
        m: &mut lean_types::monad::CommandM<'_>,
        cls: lean_types::init::prelude::Name,
        msg: lean_types::lean::message::MessageData,
    ) -> R {
        super::add_trace_cmd(m, &cls, msg)?;
        Ok(lean_obj::Obj::boxed(0))
    }
}

/// The namespaces open at `elabSyntax`'s quotations.
#[allow(dead_code)]
const CMD_OPENS: &[&[&str]] = &[
    &["Lean", "Elab", "Command"],
    &["Lean", "Parser", "Command"],
    &["Lean", "Parser", "Term"],
    &["Lean", "Syntax"],
];

fn cmd_k(k: &str) -> Name {
    name(&["Lean", "Parser", "Command", k])
}

/// The environment, at `CommandElabM`.
fn cmd_env(m: &CommandM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::lean::elab::command::StateApi as _;
    m.with_state(|s| s.env().clone())
}

/// `hasConst n` at `CommandElabM`, and under `withoutExporting`.
fn has_const_cmd(m: &CommandM<'_>, n: &Name, without_exporting: bool) -> bool {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let mut env = cmd_env(m);
    if without_exporting && crate::env::environment::header(&env).is_module() && env.is_exporting()
    {
        env = crate::env::environment::set_exporting(env, false);
    }
    crate::env::environment::contains(env, n.clone(), true)
}

fn curr_namespace(m: &mut CommandM<'_>) -> Result<Name, Exception> {
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    Ok(crate::elab::command::get_scope(m)?.curr_namespace().clone())
}

/// `trace cls fun _ => msg` at `CommandElabM`.
pub(crate) fn cmd_trace(
    m: &mut CommandM<'_>,
    cls: &Name,
    msg: impl FnOnce() -> lean_types::lean::message::MessageData,
) -> Result<(), Exception> {
    use lean_types::lean::data::options::OptionsApi as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let opts = crate::elab::command::get_scope(m)?.opts().clone();
    if !opts.has_trace() {
        return Ok(());
    }
    let r = lean_obj::monad::LeanRef::<lean_obj::Obj>::new(
        es_imports::INHERITED_TRACE_OPTIONS.get().clone(),
    )
    .expect("IO.Ref");
    let inherited = r.get();
    let opt =
        slean_init::core_data::init::prelude::name_append_core(&name(&["trace"]), cls.clone());
    if es_imports::check_trace_option_go(&inherited, &opts, &opt) {
        es_imports::add_trace(m, cls.clone(), msg())?;
    }
    Ok(())
}

/// The parts of a `syntax` command its pattern binds.
struct SyntaxCmd {
    doc: Option<Syntax>,
    attrs: Option<Vec<Syntax>>,
    attr_kind: Syntax,
    tk: Syntax,
    prec: Option<Syntax>,
    name: Option<Syntax>,
    prio: Option<Syntax>,
    ps: Vec<Syntax>,
    cat: Syntax,
}

fn opt_node(stx: &Syntax, k: &Name) -> Option<Option<Syntax>> {
    if is_none(stx) {
        return Some(None);
    }
    if matches_null(stx, 1) && is_of_kind(&arg(stx, 0), k) {
        return Some(Some(arg(stx, 0)));
    }
    None
}

fn match_syntax_cmd(stx: &Syntax) -> Option<SyntaxCmd> {
    if !is_of_kind(stx, &cmd_k("syntax")) {
        return None;
    }
    let doc = opt_node(&arg(stx, 0), &cmd_k("docComment"))?;
    let attrs = opt_node(&arg(stx, 1), &term_k("attributes"))?.map(|a| args(&arg(&a, 1)));
    let attr_kind = arg(stx, 2);
    if !is_of_kind(&attr_kind, &term_k("attrKind")) {
        return None;
    }
    let prec =
        opt_node(&arg(stx, 4), &name(&["Lean", "Parser", "precedence"]))?.map(|p| arg(&p, 1));
    let nm = opt_node(&arg(stx, 5), &cmd_k("namedName"))?.map(|n| arg(&n, 3));
    let prio = opt_node(&arg(stx, 6), &cmd_k("namedPrio"))?.map(|n| arg(&n, 3));
    let cat = arg(stx, 9);
    if !is_of_kind(&cat, &name(&["ident"])) {
        return None;
    }
    Some(SyntaxCmd {
        doc,
        attrs,
        attr_kind,
        tk: arg(stx, 3),
        prec,
        name: nm,
        prio,
        ps: args(&arg(stx, 7)),
        cat,
    })
}

/// `quote n` for a node kind (a name).
fn quote_kind(n: &Name) -> Syntax {
    crate::elab::quot::quote_name(n)
}

/// `getSyntaxDeprecation? attrs` (private): the deprecation message and `since` clause of the
/// `@[deprecated]` attribute in `attrs`, if any, which deprecates the syntax declared with them.
pub fn get_syntax_deprecation_q(
    m: &mut CommandM<'_>,
    attrs: &[Syntax],
) -> Result<Option<(Option<LString>, Option<LString>)>, Exception> {
    let get_string = |s: Syntax| {
        slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(&s)
            .get()
            .cloned()
            .unwrap_or_else(|| LString::new(""))
    };
    let deprecated = name(&["Lean", "deprecated"]);
    for attr in attrs {
        // `(attr| deprecated $[$id?]? $[$text?]? $[$_typeChanged?]? $[(since := $since?)]?)`
        let a = arg(attr, 1);
        if !is_of_kind(&a, &deprecated) {
            continue;
        }
        use crate::elab::linter::deprecated_attr_lams::opt_arg;
        let (Some(id_q), Some(text_q), Some(_), Some(since_q)) = (
            opt_arg(&a, 1, 1, 0),
            opt_arg(&a, 2, 1, 0),
            opt_arg(&a, 3, 1, 0),
            opt_arg(&a, 4, 5, 3),
        ) else {
            continue;
        };
        if let Some(id) = id_q {
            return throw_error_at_cmd(
                m,
                &id,
                md(
                    "`[deprecated]` on syntax cannot specify a replacement declaration; describe the replacement in the deprecation message instead",
                ),
            );
        }
        return Ok(Some((text_q.map(get_string), since_q.map(get_string))));
    }
    Ok(None)
}

/// `elabSyntax stx`: the parser declaration of a `syntax` command, elaborated (and the syntax
/// marked deprecated by a `@[deprecated]` attribute); its node kind.
pub fn elab_syntax(m: &mut CommandM<'_>, stx: &Syntax) -> Result<Name, Exception> {
    {
        let Some(sc) = match_syntax_cmd(stx) else {
            return Err(crate::elab::exception::unsupported_syntax_exception());
        };
        let attr_elems: Vec<Syntax> = sc
            .attrs
            .clone()
            .unwrap_or_default()
            .into_iter()
            .step_by(2)
            .collect();
        let deprecation_q = get_syntax_deprecation_q(m, &attr_elems)?;
        let local = is_local_attr_kind(&sc.attr_kind);
        crate::elab::macro_rules::cmd_with_exporting(m, !local, |m| {
            let cat_id = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &crate::elab::quot::get_id(&sc.cat),
            );
            let env = cmd_env(m);
            match crate::parser::safe::entries2::get_parser_category(env.clone(), &cat_id).get() {
                Some(cat) => {
                    use lean_types::lean::parser::basic::ParserCategoryApi as _;
                    let decl = cat.decl_name().clone();
                    if !has_const_cmd(m, &decl, false) && has_const_cmd(m, &decl, true) {
                        let msg = md_cat(vec![
                            md("unknown category `"),
                            crate::data::vocab::message::message_of_name(cat_id.clone()),
                            md("`, must be imported publicly"),
                        ]);
                        return throw_error_at_cmd(m, &sc.cat, msg);
                    }
                    es_imports::record_extra_mod_use_from_decl(m, decl, true)?;
                }
                None => {
                    let msg = md_cat(vec![
                        md("unknown category `"),
                        crate::data::vocab::message::message_of_name(cat_id.clone()),
                        md("`"),
                    ]);
                    return throw_error_at_cmd(m, &sc.cat, msg);
                }
            }
            crate::elab::macro_arg_util::imports::lift_term_elab_m(
                m,
                es_imports::add_category_info_pap(sc.cat.clone(), cat_id.clone()).into_obj(),
            )?;
            let syntax_parser = slean_init::core_data::init::prelude::mk_null_node(
                lean_obj::LArray::from_vec(sc.ps.clone()),
            );
            let max_prec = crate::lean_globals::lean::parser::types::MAX_PREC
                .get()
                .clone();
            let prec_default = if is_atom_like_syntax(&syntax_parser) {
                max_prec
            } else {
                crate::lean_globals::lean::parser::types::LEAD_PREC
                    .get()
                    .clone()
            };
            let prec = match &sc.prec {
                Some(p) => Nat::from_obj(es_imports::lift_macro_m(
                    m,
                    es_imports::eval_prec_pap(p.clone()).into_obj(),
                )?),
                None => prec_default,
            };
            let nm = match &sc.name {
                Some(n) => crate::elab::quot::get_id(n),
                None => {
                    let base = Name::from_obj(es_imports::lift_macro_m(
                        m,
                        es_imports::mk_name_from_parser_syntax_pap(
                            cat_id.clone(),
                            syntax_parser.clone(),
                        )
                        .into_obj(),
                    )?);
                    let mut n = base.clone();
                    let mut i = 1usize;
                    loop {
                        let ns = curr_namespace(m)?;
                        let full = slean_init::core_data::init::prelude::name_append(
                            ns.clone(),
                            n.clone(),
                        );
                        let taken = has_const_cmd(m, &full, false) || {
                            let p =
                                crate::core::modifiers::mk_private_name(&cmd_env(m), full.clone());
                            has_const_cmd(m, &p, true)
                        };
                        if !taken {
                            break;
                        }
                        n = es_imports::name_append_index_after(base.clone(), Nat::small(i));
                        i += 1;
                    }
                    n
                }
            };
            let prio_obj = lean_types::Option::from_option(
                sc.prio
                    .clone()
                    .map(|p| lean_types::init::prelude::TSyntax::from_obj(p.into_obj())),
            )
            .into_obj();
            let prio = Nat::from_obj(es_imports::lift_macro_m(
                m,
                es_imports::eval_opt_prio_pap(prio_obj).into_obj(),
            )?);
            let id_ref = sc.name.clone().unwrap_or_else(|| sc.tk.clone());
            let ns = curr_namespace(m)?;
            let mut kind =
                slean_init::core_data::init::prelude::name_append(ns.clone(), nm.clone());
            if local {
                kind = crate::core::modifiers::mk_private_name(&cmd_env(m), kind);
            }
            let cat_parser_id = slean_init::core_data::init::meta::defs::mk_ident_from(
                &id_ref,
                es_imports::name_append_after(cat_id.clone(), LString::new("_parser")),
                false,
            )
            .raw()
            .clone();
            let r = es_imports::run_term_elab_m(
                m,
                to_parser_descr_closure(syntax_parser, cat_id.clone()),
            )?;
            let pr: lean_types::Prod<Syntax, lean_types::Option<Nat>> =
                lean_types::Prod::from_obj(r);
            let (val, lhs_prec) = (pr.fst().clone(), pr.snd().get().cloned());
            let decl_name = sc.name.clone().unwrap_or_else(|| {
                slean_init::core_data::init::meta::defs::mk_ident_from(&id_ref, nm.clone(), true)
                    .raw()
                    .clone()
            });
            let q = crate::elab::macro_arg_util::command_quot(m);
            let attr_instance = q.node(
                term_k("attrInstance"),
                vec![
                    sc.attr_kind.clone(),
                    q.node(
                        name(&["Lean", "Parser", "Attr", "simple"]),
                        vec![
                            cat_parser_id,
                            q.null(vec![crate::elab::quot::quote_nat(&prio)]),
                        ],
                    ),
                ],
            );
            let mut attrs = sc.attrs.clone().unwrap_or_default();
            if !attrs.is_empty() {
                attrs.push(slean_init::core_data::init::prelude::mk_atom(LString::new(
                    ",",
                )));
            }
            attrs.push(attr_instance);
            let vis = crate::elab::command::visibility_of_attr_kind(
                lean_types::init::prelude::TSyntax::from_obj(sc.attr_kind.clone().into_obj()),
            )
            .raw()
            .clone();
            let q = crate::elab::macro_arg_util::command_quot(m);
            let decl_id = q.node(cmd_k("declId"), vec![decl_name, q.null(vec![])]);
            let (ty, body) = match &lhs_prec {
                Some(lp) => {
                    let ty = q.ident_pre(
                        "Lean.TrailingParserDescr",
                        name(&["Lean", "TrailingParserDescr"]),
                        vec![Preresolved::decl(
                            name(&["Lean", "TrailingParserDescr"]),
                            lean_types::List::nil(),
                        )],
                    );
                    let body = app(
                        &q,
                        pd_ident(&q, "trailingNode"),
                        vec![
                            quote_kind(&kind),
                            crate::elab::quot::quote_nat(&prec),
                            crate::elab::quot::quote_nat(lp),
                            val.clone(),
                        ],
                    );
                    (ty, body)
                }
                None => {
                    let n = name(&["Lean", "ParserDescr"]);
                    let ty = q.ident_pre(
                        "Lean.ParserDescr",
                        n.clone(),
                        vec![
                            Preresolved::decl(n.clone(), lean_types::List::nil()),
                            Preresolved::namespace(n),
                        ],
                    );
                    let body = app(
                        &q,
                        pd_ident(&q, "node"),
                        vec![
                            quote_kind(&kind),
                            crate::elab::quot::quote_nat(&prec),
                            val.clone(),
                        ],
                    );
                    (ty, body)
                }
            };
            let modifiers = q.node(
                cmd_k("declModifiers"),
                vec![
                    q.null(sc.doc.clone().into_iter().collect()),
                    q.null(vec![q.node(
                        term_k("attributes"),
                        vec![q.atom("@["), q.null(attrs), q.atom("]")],
                    )]),
                    q.null(vec![vis]),
                    q.null(vec![]),
                    q.null(vec![q.node(cmd_k("meta"), vec![q.atom("meta")])]),
                    q.null(vec![]),
                    q.null(vec![]),
                ],
            );
            let def = q.node(
                cmd_k("definition"),
                vec![
                    q.atom("def"),
                    decl_id,
                    q.node(
                        cmd_k("optDeclSig"),
                        vec![
                            q.null(vec![]),
                            q.null(vec![q.node(term_k("typeSpec"), vec![q.atom(":"), ty])]),
                        ],
                    ),
                    q.node(
                        cmd_k("declValSimple"),
                        vec![
                            q.atom(":="),
                            body,
                            q.node(
                                name(&["Lean", "Parser", "Termination", "suffix"]),
                                vec![q.null(vec![]), q.null(vec![])],
                            ),
                            q.null(vec![]),
                        ],
                    ),
                    q.null(vec![]),
                ],
            );
            let d = q.node(cmd_k("declaration"), vec![modifiers, def]);
            let d2 = d.clone();
            cmd_trace(m, &name(&["Elab"]), move || {
                crate::data::vocab::message_format::of_syntax(d2)
            })?;
            es_imports::with_macro_expansion(
                m,
                stx.clone(),
                d.clone(),
                es_imports::elab_command_pap(d).into_obj(),
            )?;
            if let Some((text_q, since_q)) = deprecation_q {
                use lean_types::lean::elab::deprecated_syntax::basic::{
                    SyntaxDeprecationEntry, SyntaxDeprecationEntryApi as _,
                };
                let entry = SyntaxDeprecationEntry::mk(
                    kind.clone(),
                    lean_types::Option::from_option(text_q),
                    lean_types::Option::from_option(since_q),
                );
                m.state().update(|s| {
                    use lean_types::lean::elab::command::StateApi as _;
                    let env = crate::elab::deprecated_syntax::add_deprecation_entry(
                        s.env().clone(),
                        entry,
                    );
                    s.with_env(env)
                });
            }
            Ok(kind)
        })
    }
}

/// Port entries of the `syntax` command.
pub mod es_entries {
    use super::*;

    /// `elabSyntax`.
    #[lean_obj::lean_export("Lean.Elab.Command.elabSyntax", boxed)]
    pub fn elab_syntax(m: &mut CommandM<'_>, stx: Syntax) -> Result<Name, Exception> {
        super::elab_syntax(m, &stx)
    }
}

/// Port entry of `elabSyntaxAux` (private): `discard <| elabSyntax stx`.
pub mod es_aux_entries {
    use super::*;

    /// `elabSyntaxAux` (a `CommandElab`).
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.syntax",
        decl = "_private.Lean.Elab.Syntax.0.Lean.Elab.Command.elabSyntaxAux",
        lean_src = "Lean/Elab/Syntax.lean:454"
    )]
    #[lean_obj::lean_export("_private.Lean.Elab.Syntax.0.Lean.Elab.Command.elabSyntaxAux", boxed)]
    pub fn elab_syntax_aux(m: &mut CommandM<'_>, stx: Syntax) -> Result<(), Exception> {
        super::elab_syntax(m, &stx).map(|_| ())
    }
}

// ---------------------------------------------------------------------------------------------
// Syntax categories (Syntax.lean: declareSyntaxCatQuotParser, elabDeclareSyntaxCat)

/// `(t)` in a `Lean/Elab/Syntax.lean` command quotation.
fn cmd_paren(q: &Quot, t: Syntax) -> Syntax {
    q.paren(CMD_OPENS, t)
}

/// A quotation identifier `Lean.ParserDescr.<c>` (written in full): the constructor, also a
/// namespace.
fn full_pd_ident(q: &Quot, c: &str) -> Syntax {
    let n = name(&["Lean", "ParserDescr", c]);
    q.ident_pre(
        &format!("Lean.ParserDescr.{c}"),
        n.clone(),
        vec![
            Preresolved::decl(n.clone(), lean_types::List::nil()),
            Preresolved::namespace(n),
        ],
    )
}

/// `` `n `` written in a quotation: a `quotedName` with the quotation's source information.
fn quoted_name_lit(q: &Quot, text: &str) -> Syntax {
    q.node(
        term_k("quotedName"),
        vec![q.node(name(&["name"]), vec![q.atom(text)])],
    )
}

/// The command declaration `[doc?] [@[attrs]] public meta def <declId> : <ty> := <body>`, as
/// this file's quotations build it.
fn meta_def(
    q: &Quot,
    doc: Option<Syntax>,
    attrs: Option<Syntax>,
    decl_id: Syntax,
    ty: Syntax,
    body: Syntax,
) -> Syntax {
    let modifiers = q.node(
        cmd_k("declModifiers"),
        vec![
            q.null(doc.into_iter().collect()),
            q.null(attrs.into_iter().collect()),
            q.null(vec![q.node(cmd_k("public"), vec![q.atom("public")])]),
            q.null(vec![]),
            q.null(vec![q.node(cmd_k("meta"), vec![q.atom("meta")])]),
            q.null(vec![]),
            q.null(vec![]),
        ],
    );
    let def = q.node(
        cmd_k("definition"),
        vec![
            q.atom("def"),
            decl_id,
            q.node(
                cmd_k("optDeclSig"),
                vec![
                    q.null(vec![]),
                    q.null(vec![q.node(term_k("typeSpec"), vec![q.atom(":"), ty])]),
                ],
            ),
            q.node(
                cmd_k("declValSimple"),
                vec![
                    q.atom(":="),
                    body,
                    q.node(
                        name(&["Lean", "Parser", "Termination", "suffix"]),
                        vec![q.null(vec![]), q.null(vec![])],
                    ),
                    q.null(vec![]),
                ],
            ),
            q.null(vec![]),
        ],
    );
    q.node(cmd_k("declaration"), vec![modifiers, def])
}

/// `ident` coerced to `declId` (an antiquotation of an identifier term): no source information.
fn coerced_decl_id(id: Syntax) -> Syntax {
    let none_null =
        slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::from_vec(vec![]));
    slean_init::core_data::init::prelude::mk_node(
        cmd_k("declId"),
        lean_obj::LArray::from_vec(vec![id, none_null]),
    )
    .raw()
    .clone()
}

/// `declareSyntaxCatQuotParser catName` (private): the `` `(cat| …) `` quotation parser of a
/// new syntax category.
pub fn declare_syntax_cat_quot_parser(
    m: &mut CommandM<'_>,
    cat_name: &Name,
) -> Result<(), Exception> {
    use lean_types::init::prelude::NameView;
    let NameView::Str { str: suffix, .. } = cat_name.view() else {
        return Ok(());
    };
    let quot_symbol = LString::new(&format!("`({}| ", suffix.as_str()));
    let nm = slean_init::core_data::init::prelude::name_append(cat_name.clone(), name(&["quot"]));
    let q = crate::elab::macro_arg_util::command_quot(m);
    let max_prec = crate::lean_globals::lean::parser::types::MAX_PREC
        .get()
        .clone();
    let andthen = || quoted_name_lit(&q, "`andthen");
    let symbol_quot = cmd_paren(
        &q,
        app(
            &q,
            full_pd_ident(&q, "symbol"),
            vec![quote_str(&quot_symbol)],
        ),
    );
    let cat = cmd_paren(
        &q,
        app(
            &q,
            full_pd_ident(&q, "cat"),
            vec![
                crate::elab::quot::quote_name(cat_name),
                q.node(name(&["num"]), vec![q.atom("0")]),
            ],
        ),
    );
    let close = cmd_paren(
        &q,
        app(
            &q,
            full_pd_ident(&q, "symbol"),
            vec![q.node(name(&["str"]), vec![q.atom("\")\"")])],
        ),
    );
    let inner_seq = cmd_paren(
        &q,
        app(&q, full_pd_ident(&q, "binary"), vec![andthen(), cat, close]),
    );
    let seq = cmd_paren(
        &q,
        app(
            &q,
            full_pd_ident(&q, "binary"),
            vec![andthen(), symbol_quot, inner_seq],
        ),
    );
    let node = cmd_paren(
        &q,
        app(
            &q,
            full_pd_ident(&q, "node"),
            vec![
                crate::elab::quot::quote_name(&nm),
                crate::elab::quot::quote_nat(&max_prec),
                seq,
            ],
        ),
    );
    let body = app(
        &q,
        full_pd_ident(&q, "node"),
        vec![
            quoted_name_lit(&q, "`Lean.Parser.Term.quot"),
            crate::elab::quot::quote_nat(&max_prec),
            node,
        ],
    );
    let attr = q.node(
        term_k("attributes"),
        vec![
            q.atom("@["),
            q.null(vec![q.node(
                term_k("attrInstance"),
                vec![
                    q.node(term_k("attrKind"), vec![q.null(vec![])]),
                    q.node(
                        name(&["Lean", "Parser", "Attr", "simple"]),
                        vec![q.ident("term_parser"), q.null(vec![])],
                    ),
                ],
            )]),
            q.atom("]"),
        ],
    );
    let n = name(&["Lean", "ParserDescr"]);
    let ty = q.ident_pre(
        "Lean.ParserDescr",
        n.clone(),
        vec![
            Preresolved::decl(n.clone(), lean_types::List::nil()),
            Preresolved::namespace(n),
        ],
    );
    let decl_id = coerced_decl_id(
        slean_init::core_data::init::meta::defs::mk_ident(nm)
            .raw()
            .clone(),
    );
    let cmd = meta_def(&q, None, Some(attr), decl_id, ty, body);
    crate::elab::command::elab_command(m, cmd)?;
    Ok(())
}

/// `elabDeclareSyntaxCat stx`: registers the category, declares its `Lean.Parser.Category`
/// constant and its quotation parser.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.syntaxCat",
    decl = "Lean.Elab.Command.elabDeclareSyntaxCat",
    lean_src = "Lean/Elab/Syntax.lean:307",
    range = "281:34-296:17",
    selection = "281:38-281:58"
)]
pub fn elab_declare_syntax_cat(m: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
    use lean_types::lean::elab::command::StateApi as _;
    let doc = crate::elab::quot::get_optional(&arg(stx, 0));
    let cat_name = crate::elab::quot::get_id(&arg(stx, 2));
    let behavior: u8 = if is_none(&arg(stx, 3)) {
        0
    } else if slean_init::core_data::init::prelude::syntax_get_kind(arg(&arg(stx, 3), 3))
        == cmd_k("catBehaviorBoth")
    {
        2
    } else {
        1
    };
    let attr_name = es_imports::name_append_after(cat_name.clone(), LString::new("_parser"));
    let cat_decl_name = slean_init::core_data::init::prelude::name_append(
        name(&["Lean", "Parser", "Category"]),
        cat_name.clone(),
    );
    let env = cmd_env(m);
    let r = crate::parser::safe::extension::token_entries::register_parser_category(
        env,
        attr_name,
        cat_name.clone(),
        lean_types::lean::parser::basic::LeadingIdentBehavior::from_repr(behavior),
        cat_decl_name.clone(),
    );
    let env = match r {
        Ok(e) => e,
        Err(e) => {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            use lean_types::lean::elab::command::ContextApi as _;
            let msg = crate::data::vocab::message::message_of_format(Format::text(
                slean_init::system::init::system::io_error::to_string(e),
            ));
            return Err(Exception::error(m.ctx().r#ref().clone(), msg));
        }
    };
    m.state().update(|s| s.with_env(env));
    let q = crate::elab::macro_arg_util::command_quot(m);
    let id = slean_init::core_data::init::meta::defs::mk_ident_from(
        &arg(stx, 2),
        slean_init::core_data::init::prelude::name_append(name(&["_root_"]), cat_decl_name),
        true,
    )
    .raw()
    .clone();
    let n = name(&["Lean", "Parser", "Category"]);
    let ty = q.ident_pre(
        "Lean.Parser.Category",
        n.clone(),
        vec![
            Preresolved::decl(n.clone(), lean_types::List::nil()),
            Preresolved::namespace(n),
        ],
    );
    let empty_struct = q.node(
        name(&["choice"]),
        vec![
            q.node(name(&["term{}"]), vec![q.atom("{"), q.atom("}")]),
            q.node(
                term_k("structInst"),
                vec![
                    q.atom("{"),
                    q.null(vec![]),
                    q.node(term_k("structInstFields"), vec![q.null(vec![])]),
                    q.node(term_k("optEllipsis"), vec![q.null(vec![])]),
                    q.null(vec![]),
                    q.atom("}"),
                ],
            ),
        ],
    );
    let cmd = meta_def(&q, doc, None, coerced_decl_id(id), ty, empty_struct);
    declare_syntax_cat_quot_parser(m, &cat_name)?;
    crate::elab::command::elab_command(m, cmd)?;
    Ok(())
}

/// Port entries of syntax categories.
pub mod cat_entries {
    use super::*;

    /// `declareSyntaxCatQuotParser` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Syntax.0.Lean.Elab.Command.declareSyntaxCatQuotParser",
        boxed
    )]
    pub fn declare_syntax_cat_quot_parser(
        m: &mut CommandM<'_>,
        cat_name: Name,
    ) -> Result<(), Exception> {
        super::declare_syntax_cat_quot_parser(m, &cat_name)
    }
    /// `elabDeclareSyntaxCat` (a `CommandElab`).
    #[lean_obj::lean_export("Lean.Elab.Command.elabDeclareSyntaxCat", boxed)]
    pub fn elab_declare_syntax_cat(m: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
        super::elab_declare_syntax_cat(m, stx)
    }
}

// ---------------------------------------------------------------------------------------------
// Syntax abbreviations (Syntax.lean: elabSyntaxAbbrev)

mod sa_imports {
    lean_obj::import! {
        /// `toString (n : Name)` (`Name.toString n (escape := true)`), as compiled code specializes it.
        pub fn name_to_string(n: lean_types::init::prelude::Name, escape: bool) -> lean_obj::LString =
            "l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0";
    }
}

/// `elabSyntaxAbbrev stx`: `syntax n := ps` as a `meta def n : Lean.ParserDescr` with
/// `ParserDescr.nodeWithAntiquot`.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.syntaxAbbrev",
    decl = "Lean.Elab.Command.elabSyntaxAbbrev",
    lean_src = "Lean/Elab/Syntax.lean:457",
    range = "403:39-409:49",
    selection = "403:43-403:59"
)]
pub fn elab_syntax_abbrev(m: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    if !is_of_kind(stx, &cmd_k("syntaxAbbrev")) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let Some(doc) = opt_node(&arg(stx, 0), &cmd_k("docComment")) else {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    };
    let v = arg(stx, 1);
    let vis = if is_none(&v) {
        None
    } else if matches_null(&v, 1) {
        Some(arg(&v, 0))
    } else {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    };
    let decl_name = arg(stx, 3);
    if !is_of_kind(&decl_name, &name(&["ident"])) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let ps = args(&arg(stx, 5));
    let sc = crate::elab::command::get_scope(m)?;
    let exporting = match &vis {
        None => sc.is_public(),
        Some(v) => is_of_kind(v, &cmd_k("public")),
    };
    crate::elab::macro_rules::cmd_with_exporting(m, exporting, |m| {
        let val_stx = Syntax::node(
            lean_types::init::prelude::SourceInfo::none(),
            slean_init::lean_globals::init::prelude::NULL_KIND
                .get()
                .clone(),
            lean_obj::LArray::from_vec(ps.clone()),
        );
        let r =
            es_imports::run_term_elab_m(m, to_parser_descr_closure(val_stx, Name::anonymous()))?;
        let pr: lean_types::Prod<Syntax, lean_types::Option<Nat>> = lean_types::Prod::from_obj(r);
        let val = pr.fst().clone();
        let id = crate::elab::quot::get_id(&decl_name);
        let ns = curr_namespace(m)?;
        let kind = slean_init::core_data::init::prelude::name_append(ns, id.clone());
        let q = crate::elab::macro_arg_util::command_quot(m);
        let modifiers = q.node(
            cmd_k("declModifiers"),
            vec![
                q.null(doc.clone().into_iter().collect()),
                q.null(vec![]),
                q.null(vis.clone().into_iter().collect()),
                q.null(vec![]),
                q.null(vec![q.node(cmd_k("meta"), vec![q.atom("meta")])]),
                q.null(vec![]),
                q.null(vec![]),
            ],
        );
        let n = name(&["Lean", "ParserDescr"]);
        let ty = q.ident_pre(
            "Lean.ParserDescr",
            n.clone(),
            vec![
                Preresolved::decl(n.clone(), lean_types::List::nil()),
                Preresolved::namespace(n),
            ],
        );
        let body = app(
            &q,
            pd_ident(&q, "nodeWithAntiquot"),
            vec![
                quote_str(&sa_imports::name_to_string(id, true)),
                crate::elab::quot::quote_name(&kind),
                val,
            ],
        );
        let def = q.node(
            cmd_k("definition"),
            vec![
                q.atom("def"),
                q.node(cmd_k("declId"), vec![decl_name.clone(), q.null(vec![])]),
                q.node(
                    cmd_k("optDeclSig"),
                    vec![
                        q.null(vec![]),
                        q.null(vec![q.node(term_k("typeSpec"), vec![q.atom(":"), ty])]),
                    ],
                ),
                q.node(
                    cmd_k("declValSimple"),
                    vec![
                        q.atom(":="),
                        body,
                        q.node(
                            name(&["Lean", "Parser", "Termination", "suffix"]),
                            vec![q.null(vec![]), q.null(vec![])],
                        ),
                        q.null(vec![]),
                    ],
                ),
                q.null(vec![]),
            ],
        );
        let stx2 = q.node(cmd_k("declaration"), vec![modifiers, def]);
        es_imports::with_macro_expansion(
            m,
            stx.clone(),
            stx2.clone(),
            es_imports::elab_command_pap(stx2).into_obj(),
        )?;
        Ok(())
    })
}

/// Port entry of `elabSyntaxAbbrev`.
pub mod sa_entries {
    use super::*;

    /// `elabSyntaxAbbrev` (a `CommandElab`).
    #[lean_obj::lean_export("Lean.Elab.Command.elabSyntaxAbbrev", boxed)]
    pub fn elab_syntax_abbrev(m: &mut CommandM<'_>, stx: Syntax) -> Result<(), Exception> {
        super::elab_syntax_abbrev(m, &stx)
    }
}

// ---------------------------------------------------------------------------------------------
// Parser names (Syntax.lean: elabParserName?, elabParserName)

mod pn_imports {
    lean_obj::import! {
        /// `Parser.resolveParserName id` (CoreM).
        pub fn resolve_parser_name(m: &mut lean_types::monad::CoreM<'_>, id: lean_types::init::prelude::Syntax) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
            "l_Lean_Parser_resolveParserName"(id, m..2);
        /// `getIRPhases env declName` (`IRPhases.runtime` is 0).
        pub fn get_ir_phases(env: lean_types::lean::environment::LeanEnvironment, n: lean_types::init::prelude::Name) -> u8 = "l_Lean_getIRPhases";
    }
}

/// `hasConst n` at `TermElabM`, and under `withoutExporting`.
fn has_const_term(m: &TermM<'_>, n: &Name, without_exporting: bool) -> bool {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let mut env = m.inner().inner().with_state(|s| s.env().clone());
    if without_exporting && crate::env::environment::header(&env).is_module() && env.is_exporting()
    {
        env = crate::env::environment::set_exporting(env, false);
    }
    crate::env::environment::contains(env, n.clone(), true)
}

/// `elabParserName? stx`: the parser, category or alias `stx` names, with its term information.
pub fn elab_parser_name_q(
    m: &mut TermM<'_>,
    stx: &Syntax,
) -> Result<Option<lean_types::lean::parser::extension::ParserResolution>, Exception> {
    {
        use lean_types::lean::core_m::StateApi as _;
        use lean_types::lean::parser::extension::{ParserResolution, ParserResolutionView as V};
        let r = pn_imports::resolve_parser_name(m.inner_mut().inner_mut(), stx.clone())?;
        let rs: Vec<ParserResolution> = lean_types::List::<ParserResolution>::from_obj(r)
            .iter()
            .cloned()
            .collect();
        match rs.as_slice() {
            [] => Ok(None),
            [n] => match n.view() {
                V::Category { cat: cat_id } => {
                    let cat_id = cat_id.clone();
                    let env = m.inner().inner().with_state(|s| s.env().clone());
                    if let Some(cat) =
                        crate::parser::safe::entries2::get_parser_category(env, &cat_id).get()
                    {
                        use lean_types::lean::parser::basic::ParserCategoryApi as _;
                        let decl = cat.decl_name().clone();
                        if !has_const_term(m, &decl, false) && has_const_term(m, &decl, true) {
                            let msg = md_cat(vec![
                                md("unknown category `"),
                                crate::data::vocab::message::message_of_name(cat_id.clone()),
                                md("`, must be imported publicly"),
                            ]);
                            pd_imports::throw_error(m, msg)?;
                            unreachable!("throwError returned");
                        }
                        crate::elab::term_ops::record_extra_mod_use_from_decl(
                            m,
                            decl.clone(),
                            true,
                        )?;
                    }
                    add_category_info(m, stx, &cat_id)?;
                    Ok(Some(n.clone()))
                }
                V::Parser { decl, .. } => {
                    let parser = decl.clone();
                    let env = m.inner().inner().with_state(|s| s.env().clone());
                    if pn_imports::get_ir_phases(env, parser.clone()) == 0 {
                        let msg = md_cat(vec![
                            md("Declaration `"),
                            crate::data::vocab::message_format::of_const_name_port(
                                parser.clone(),
                                false,
                            ),
                            md("` must be marked or imported as `meta` to be used as parser"),
                        ]);
                        pd_imports::throw_error(m, msg)?;
                        unreachable!("throwError returned");
                    }
                    crate::elab::term_ops::record_extra_mod_use_from_decl(m, parser.clone(), true)?;
                    add_term_info_const(m, stx, &parser)?;
                    crate::elab::term::term_elab_m::with_ref(m, stx, |m| {
                        use lean_types::lean::linter::deprecated::{
                            DeprecationHint, DeprecationHintApi as _,
                        };
                        crate::elab::term::term_elab_m::check_deprecated_core(
                            m,
                            parser.clone(),
                            DeprecationHint::ident(),
                        )
                    })?;
                    Ok(Some(n.clone()))
                }
                V::Alias { .. } => Ok(Some(n.clone())),
            },
            _ => {
                let msg = md_cat(vec![
                    md("ambiguous parser "),
                    crate::data::vocab::message_format::of_syntax(stx.clone()),
                ]);
                throw_at_term(m, stx, msg)
            }
        }
    }
}

/// `elabParserName stx`: `elabParserName?`, an error when nothing is found.
pub fn elab_parser_name(
    m: &mut TermM<'_>,
    stx: &Syntax,
) -> Result<lean_types::lean::parser::extension::ParserResolution, Exception> {
    match elab_parser_name_q(m, stx)? {
        Some(n) => Ok(n),
        None => {
            let msg = md_cat(vec![
                md("unknown parser "),
                crate::data::vocab::message_format::of_syntax(stx.clone()),
            ]);
            throw_at_term(m, stx, msg)
        }
    }
}

/// Port entries of parser names.
pub mod pn_entries {
    use super::*;
    use lean_types::lean::parser::extension::ParserResolution;

    /// `Term.elabParserName?`.
    #[lean_obj::lean_export("Lean.Elab.Term.elabParserName?", boxed)]
    pub fn elab_parser_name_q(
        m: &mut TermM<'_>,
        stx: lean_types::init::prelude::TSyntax,
    ) -> Result<lean_types::Option<ParserResolution>, Exception> {
        super::elab_parser_name_q(m, stx.raw()).map(lean_types::Option::from_option)
    }
    /// `Term.elabParserName`.
    #[lean_obj::lean_export("Lean.Elab.Term.elabParserName", boxed)]
    pub fn elab_parser_name(
        m: &mut TermM<'_>,
        stx: lean_types::init::prelude::TSyntax,
    ) -> Result<ParserResolution, Exception> {
        super::elab_parser_name(m, stx.raw())
    }
}

/// The export of `resolveSyntaxKind` (the name owned).
#[lean_obj::lean_export("Lean.Elab.Command.resolveSyntaxKind", boxed)]
pub fn entry_resolve_syntax_kind(m: &mut CommandM<'_>, k: Name) -> Result<Name, Exception> {
    resolve_syntax_kind(m, &k)
}
