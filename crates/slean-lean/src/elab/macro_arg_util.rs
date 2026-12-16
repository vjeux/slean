//! Port of Lean v4.36.0's `src/Lean/Elab/MacroArgUtil.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: `expandMacroArg`, which turns a `macro` argument into its
//! `syntax` item and its pattern element.

#![forbid(unsafe_code)]

use crate::elab::quot::{Quot, arg, args, is_none, is_of_kind, matches_ident, matches_null, name};
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

pub(crate) mod imports {
    lean_obj::import! {
        /// `liftTermElabM x`.
        pub fn lift_term_elab_m(m: &mut lean_types::monad::CommandM<'_>, x: lean_obj::Obj) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
            "l_Lean_Elab_Command_liftTermElabM___redArg"(x, m..2);
        /// `expandMacros stx p`, as a MacroM closure.
        pub pap fn expand_macros_pap(stx: lean_types::init::prelude::Syntax, p: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_expandMacros" / 4;
        /// `strLitToPattern stx`, as a MacroM closure.
        pub pap fn str_lit_to_pattern_pap(stx: lean_types::init::prelude::Syntax) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_strLitToPattern___boxed" / 3;
        /// `Term.elabParserName? stx`, as a TermElabM closure.
        pub pap fn elab_parser_name_q_pap(stx: lean_types::init::prelude::Syntax) -> lean_obj::closure::Closure = "l_Lean_Elab_Term_elabParserName_x3f___boxed" / 8;
    }

    /// `liftMacroM x` at `CommandElabM` (`mkSyntaxAndPat`'s specialization).
    pub fn lift_macro_m(
        m: &mut lean_types::monad::CommandM<'_>,
        x: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::elab::util::lift_macro_m(m, &x)
    }

    /// `throwError msg` at `CommandElabM` (`mkAntiquotNode`'s specialization).
    pub fn throw_error(
        m: &mut lean_types::monad::CommandM<'_>,
        msg: lean_types::lean::message::MessageData,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::elab::command::throw_error(m, msg)
    }
}

/// The quotation context of `CommandElabM`: its reference, quotation context (or main module) and
/// current macro scope.
pub fn command_quot(m: &CommandM<'_>) -> Quot {
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    let ctx = m.ctx();
    let qc = match ctx.quot_context_q().get() {
        Some(n) => n.clone(),
        None => m.with_state(|s| crate::env::environment::main_module(s.env())),
    };
    Quot::new(ctx.r#ref(), qc, ctx.curr_macro_scope().clone())
}

fn syntax_kind(k: &str) -> Name {
    name(&["Lean", "Parser", "Syntax", k])
}

slean_version::if_lt_4_37! {
fn unsupported<T>() -> R<T> {
    Err(crate::elab::exception::unsupported_syntax_exception())
}
}

/// `mkAntiquotNode kind term (isPseudoKind := pseudo)`.
fn antiquot(kind: Name, term: Syntax, pseudo: bool) -> Syntax {
    crate::data::vocab::syntax::mk_antiquot_node(
        kind,
        term,
        Nat::small(0),
        lean_types::Option::none(),
        pseudo,
    )
}

/// `mkAntiquotNode stx term` (`expandMacroArg.mkAntiquotNode`, private): the antiquotation of
/// `term` whose kind the parser syntax `stx` produces.
pub fn mk_antiquot_node(m: &mut CommandM<'_>, stx: &Syntax, term: &Syntax) -> R<Syntax> {
    let id = arg(stx, 0);
    let p = arg(stx, 1);
    let prec_ok = is_none(&p)
        || (matches_null(&p, 1)
            && is_of_kind(&arg(&p, 0), &name(&["Lean", "Parser", "precedence"])));
    if is_of_kind(stx, &syntax_kind("cat")) && is_of_kind(&id, &name(&["ident"])) && prec_ok {
        use lean_types::lean::parser::extension::ParserResolutionView as V;
        let r =
            imports::lift_term_elab_m(m, imports::elab_parser_name_q_pap(id.clone()).into_obj())?;
        let res: lean_types::Option<lean_types::lean::parser::extension::ParserResolution> =
            lean_types::Option::from_obj(r);
        match res.get().map(|r| r.view()) {
            Some(V::Parser { decl, .. }) => {
                let n = decl.clone();
                let kind = if n == name(&["Lean", "Parser", "ident"])
                    || n == name(&["Lean", "Parser", "Term", "ident"])
                {
                    name(&["ident"])
                } else if n == name(&["Lean", "Parser", "strLit"]) {
                    name(&["str"])
                } else {
                    n
                };
                return Ok(antiquot(kind, term.clone(), false));
            }
            Some(V::Category { cat }) => return Ok(antiquot(cat.clone(), term.clone(), true)),
            Some(V::Alias { .. }) => {
                let a = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                    &crate::elab::quot::get_id(&id),
                );
                let k = crate::parser::safe::extension::alias_entries::get_syntax_kind_of_parser_alias_q(&a)
                    .map_err(io_to_exception(m))?;
                return Ok(antiquot(
                    k.get().cloned().unwrap_or_else(Name::anonymous),
                    term.clone(),
                    false,
                ));
            }
            _ => {
                let msg = [
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "unknown parser declaration/category/alias `",
                    )),
                    crate::data::vocab::message_format::of_syntax(id.clone()),
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "`",
                    )),
                ]
                .into_iter()
                .reduce(lean_types::lean::message::MessageData::compose)
                .unwrap();
                imports::throw_error(m, msg)?;
                unreachable!("throwError returned");
            }
        }
    }
    if is_of_kind(stx, &syntax_kind("paren")) {
        // `v:(p1 ... pn)` where all but one `pi` produce no nodes: `v:pi`
        let mut non_nullary = Vec::new();
        for s in args(&arg(stx, 1)) {
            let sid = arg(&s, 0);
            let sp = arg(&s, 1);
            let is_cat_id = is_of_kind(&s, &syntax_kind("cat"))
                && is_of_kind(&sid, &name(&["ident"]))
                && (is_none(&sp)
                    || (matches_null(&sp, 1)
                        && is_of_kind(&arg(&sp, 0), &name(&["Lean", "Parser", "precedence"]))));
            let is_unary_id = is_of_kind(&s, &syntax_kind("unary"))
                && is_of_kind(&sid, &name(&["ident"]))
                && matches_null(&arg(&s, 2), 1);
            let keep = if is_cat_id || is_unary_id {
                use lean_types::lean::parser::extension::ParserAliasInfoApi as _;
                let info = crate::parser::safe::extension::alias_entries::get_parser_alias_info(
                    &crate::elab::quot::get_id(&sid),
                )
                .map_err(io_to_exception(m))?;
                info.stack_sz_q().get().map(|n| n.to_small()) != Some(Some(0))
            } else {
                true
            };
            if keep {
                non_nullary.push(s);
            }
        }
        if non_nullary.len() == 1 {
            return mk_antiquot_node(m, &non_nullary[0], term);
        }
    }
    Ok(antiquot(Name::anonymous(), term.clone(), true))
}

/// `liftIO`'s conversion of an I/O error at `CommandElabM`: `Exception.error ref (↑(toString e))`.
fn io_to_exception<'a>(
    m: &'a CommandM<'_>,
) -> impl Fn(lean_types::init::system::io_error::Error) -> Exception + 'a {
    move |e| {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        use lean_types::lean::elab::command::ContextApi as _;
        let msg = crate::data::vocab::message::message_of_format(Format::text(
            slean_init::system::init::system::io_error::to_string(e),
        ));
        Exception::error(m.ctx().r#ref().clone(), msg)
    }
}

/// `mkSplicePat kind stx id suffix` (private).
pub fn mk_splice_pat(
    m: &mut CommandM<'_>,
    kind: Name,
    stx: &Syntax,
    id: &Syntax,
    suffix: &str,
) -> R<Syntax> {
    let a = mk_antiquot_node(m, stx, id)?;
    let s =
        crate::data::vocab::syntax::mk_antiquot_suffix_splice_node(kind, a, LString::new(suffix));
    Ok(slean_init::core_data::init::prelude::mk_null_node(
        lean_obj::LArray::from_vec(vec![s]),
    ))
}

/// `stx`'s parser alias application `alias(inner)` with one argument: the argument.
fn unary_arg(stx: &Syntax, alias: &str) -> Option<Syntax> {
    let inner = arg(stx, 2);
    if is_of_kind(stx, &syntax_kind("unary"))
        && matches_ident(&arg(stx, 0), &name(&[alias]))
        && matches_null(&inner, 1)
    {
        Some(arg(&inner, 0))
    } else {
        None
    }
}

/// The parts of `sepBy(stx, sep $[, stxsep]? $[, allowTrailingSep]?)` (or `sepBy1`).
fn sep_by_parts(stx: &Syntax, kind: &str) -> Option<(Syntax, Syntax)> {
    if !is_of_kind(stx, &syntax_kind(kind)) {
        return None;
    }
    let p = arg(stx, 1);
    let sep = arg(stx, 3);
    let o1 = arg(stx, 4);
    let o2 = arg(stx, 5);
    let ok = matches_null(&p, 1)
        && is_of_kind(&sep, &name(&["str"]))
        && (is_none(&o1) || (matches_null(&o1, 2) && matches_null(&arg(&o1, 1), 1)))
        && (is_none(&o2) || matches_null(&o2, 2));
    if ok { Some((arg(&p, 0), sep)) } else { None }
}

/// `mkSyntaxAndPat id? id stx` (private): the `syntax` item and the pattern element of a macro
/// argument.
pub fn mk_syntax_and_pat(
    m: &mut CommandM<'_>,
    id_q: Option<&Syntax>,
    id: &Syntax,
    stx: &Syntax,
) -> R<(Syntax, Syntax)> {
    let str_k = name(&["str"]);
    let s = if is_of_kind(stx, &syntax_kind("atom")) && is_of_kind(&arg(stx, 0), &str_k) {
        Some(arg(stx, 0))
    } else if is_of_kind(stx, &syntax_kind("nonReserved")) && is_of_kind(&arg(stx, 1), &str_k) {
        Some(arg(stx, 1))
    } else {
        None
    };
    let pat = if let Some(s) = s {
        let p = imports::lift_macro_m(m, imports::str_lit_to_pattern_pap(s).into_obj())?;
        let mk = |t: &str| slean_init::core_data::init::prelude::mk_atom(LString::new(t));
        slean_init::core_data::init::prelude::mk_node(
            name(&["token_antiquot"]),
            lean_obj::LArray::from_vec(vec![Syntax::from_obj(p), mk("%"), mk("$"), id.clone()]),
        )
        .raw()
        .clone()
    } else if let Some(inner) = unary_arg(stx, "optional") {
        mk_splice_pat(m, name(&["optional"]), &inner, id, "?")?
    } else if let Some(inner) = unary_arg(stx, "many").or_else(|| unary_arg(stx, "many1")) {
        mk_splice_pat(m, name(&["many"]), &inner, id, "*")?
    } else if let Some((inner, sep)) =
        sep_by_parts(stx, "sepBy").or_else(|| sep_by_parts(stx, "sepBy1"))
    {
        let sep_s = slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(&sep)
            .get()
            .cloned()
            .unwrap_or_else(|| LString::new(""));
        let suffix = format!("{}*", sep_s.as_str());
        mk_splice_pat(m, name(&["sepBy"]), &inner, id, &suffix)?
    } else if unary_arg(stx, "interpolatedStr").is_some_and(|t| {
        is_of_kind(&t, &syntax_kind("cat"))
            && matches_ident(&arg(&t, 0), &name(&["term"]))
            && matches_null(&arg(&t, 1), 0)
    }) {
        antiquot(
            slean_init::lean_globals::init::prelude::INTERPOLATED_STR_KIND
                .get()
                .clone(),
            id.clone(),
            false,
        )
    } else if let Some(inner) = unary_arg(stx, "withPosition") {
        let (s2, pat) = mk_syntax_and_pat(m, id_q, id, &inner)?;
        let q = command_quot(m);
        let s3 = q.node(
            syntax_kind("unary"),
            vec![
                q.ident("withPosition"),
                q.atom("("),
                q.null(vec![s2]),
                q.atom(")"),
            ],
        );
        return Ok((s3, pat));
    } else {
        match id_q {
            Some(i) => mk_antiquot_node(m, stx, i)?,
            None => {
                let q = command_quot(m);
                let g = q.node(
                    syntax_kind("unary"),
                    vec![
                        q.ident("group"),
                        q.atom("("),
                        q.null(vec![stx.clone()]),
                        q.atom(")"),
                    ],
                );
                let a = mk_antiquot_node(m, stx, id)?;
                return Ok((g, a));
            }
        }
    };
    Ok((stx.clone(), pat))
}

slean_version::if_lt_4_37! {
/// `expandMacros`' default predicate (Init/Meta/Defs.lean): `fun k => k != ``Lean.Parser.Term.byTactic`.
fn default_p() -> Obj {
    lean_obj::closure::Closure::from_fn_with(vec![], 1, |_, args| {
        let by_tactic = name(&["Lean", "Parser", "Term", "byTactic"]);
        let k = Name::from_obj(args.into_iter().next().expect("one argument"));
        Obj::boxed((k != by_tactic) as usize)
    })
    .into_obj()
}
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `expandMacroArg stx`: v4.37's compiled original (its port is held there).
        fn expand_macro_arg_v437(m: &mut CommandM<'_>, stx0: Syntax) -> core::result::Result<lean_types::Prod<Syntax, Syntax>, lean_types::lean::exception::Exception> = "l_Lean_Elab_Command_expandMacroArg"(stx0, m..2);
    }
}

/// `expandMacroArg stx`: the `syntax` item and the pattern element of the `macro` argument `stx`.
pub fn expand_macro_arg(m: &mut CommandM<'_>, stx: Syntax) -> R<(Syntax, Syntax)> {
    // Held on v4.37 (deprecated syntax and names are reported there): Rust callers reach the
    // compiled original.
    slean_version::if_else_ge_4_37!({
        expand_macro_arg_v437(m, stx).map(|r| (r.fst().clone(), r.snd().clone()))
    } else {{
    let e = imports::lift_macro_m(m, imports::expand_macros_pap(stx, default_p()).into_obj())?;
    let e = Syntax::from_obj(e);
    let a0 = arg(&e, 0);
    if !is_of_kind(&e, &name(&["Lean", "Parser", "Command", "macroArg"])) {
        return unsupported();
    }
    if matches_null(&a0, 2) && is_of_kind(&arg(&a0, 0), &name(&["ident"])) {
        let id = arg(&a0, 0);
        return mk_syntax_and_pat(m, Some(&id), &id, &arg(&e, 1));
    }
    if matches_null(&a0, 0) {
        let x = command_quot(m).ident("x");
        return mk_syntax_and_pat(m, None, &x, &arg(&e, 1));
    }
    unsupported()
    }})
}

/// Port entries of `expandMacroArg`.
pub mod entries {
    use super::*;
    type TS = lean_types::init::prelude::TSyntax;

    fn ts(s: Syntax) -> TS {
        TS::from_obj(s.into_obj())
    }

    fn pair(r: (Syntax, Syntax)) -> Prod<TS, TS> {
        Prod::new(ts(r.0), ts(r.1))
    }

    /// `expandMacroArg`.
    pub fn expand_macro_arg(m: &mut CommandM<'_>, stx: TS) -> R<Prod<TS, TS>> {
        super::expand_macro_arg(m, stx.raw().clone()).map(pair)
    }
    /// `expandMacroArg.mkSyntaxAndPat` (private).
    pub fn mk_syntax_and_pat(
        m: &mut CommandM<'_>,
        id_q: lean_types::Option<TS>,
        id: TS,
        stx: TS,
    ) -> R<Prod<TS, TS>> {
        let idq = id_q.get().map(|i| i.raw().clone());
        super::mk_syntax_and_pat(m, idq.as_ref(), id.raw(), stx.raw()).map(pair)
    }
    /// `expandMacroArg.mkSplicePat` (private).
    pub fn mk_splice_pat(
        m: &mut CommandM<'_>,
        kind: Name,
        stx: TS,
        id: TS,
        suffix: LString,
    ) -> R<TS> {
        super::mk_splice_pat(m, kind, stx.raw(), id.raw(), suffix.as_str()).map(ts)
    }
    /// `expandMacroArg.mkAntiquotNode` (private).
    pub fn mk_antiquot_node(m: &mut CommandM<'_>, stx: TS, term: TS) -> R<TS> {
        super::mk_antiquot_node(m, stx.raw(), term.raw()).map(ts)
    }
    #[allow(dead_code)]
    fn _o(o: Obj) -> Obj {
        o
    }
}
