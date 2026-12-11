//! Port of Lean v4.36.0's `src/Lean/Linter/Builtin.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: the on-by-default `suspiciousUnexpanderPatterns` linter, which every
//! command runs: an `@[app_unexpander]` whose patterns match the function name literally.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat, Obj};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::MessageData;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    /// `getLinterOptions` at `CommandElabM`, as compiled `suspiciousUnexpanderPatterns` specializes it.
    fn get_linter_options(m: &mut CommandM<'_>) -> Result<LinterOptions, Exception> =
        "l_Lean_Linter_getLinterOptions___at___00Lean_Linter_suspiciousUnexpanderPatterns_spec__0"(m..2);
    /// `logLint` at `CommandElabM`, as compiled `suspiciousUnexpanderPatterns` specializes it.
    fn log_lint(m: &mut CommandM<'_>, opt: Obj, stx: Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_Linter_logLint___at___00Lean_Linter_suspiciousUnexpanderPatterns_spec__4"(opt, stx, msg, m..2);
}

lean_obj::global! {
    /// `linter.suspiciousUnexpanderPatterns : Lean.Option Bool`.
    pub static LINTER_SUSPICIOUS_UNEXPANDER_PATTERNS: Obj = "l_Lean_Linter_linter_suspiciousUnexpanderPatterns";
}

/// `getLinterSuspiciousUnexpanderPatterns o` (default on).
pub fn get_linter_suspicious_unexpander_patterns(o: &LinterOptions) -> bool {
    crate::init::get_linter_value(&name(&["linter", "suspiciousUnexpanderPatterns"]), true, o)
}

fn arg(s: &Syntax, i: usize) -> Syntax {
    lean_calls::init::prelude::get_arg(s, &Nat::small(i))
}

fn kind_is(s: &Syntax, k: &[&str]) -> bool {
    lean_calls::init::prelude::is_of_kind(s.clone(), &name(k))
}

fn matches_null(s: &Syntax, n: usize) -> bool {
    lean_calls::init::prelude::matches_null(s.clone(), &Nat::small(n))
}

/// The command's `@[$[$attrs:attr],*]` attributes and `| $pat => _` patterns when it has the
/// shape `$[$_:docComment]? @[$[$attrs:attr],*] $(_vis)? def $_ : $_ $[| $pats => $_]*`.
fn match_unexpander_def(cmd: &Syntax) -> Option<(Vec<Syntax>, Vec<Syntax>)> {
    if !kind_is(cmd, &["Lean", "Parser", "Command", "declaration"]) {
        return None;
    }
    let mods = arg(cmd, 0);
    if !kind_is(&mods, &["Lean", "Parser", "Command", "declModifiers"]) {
        return None;
    }
    let doc = arg(&mods, 0);
    if !is_none(&doc)
        && !(matches_null(&doc, 1)
            && kind_is(&arg(&doc, 0), &["Lean", "Parser", "Command", "docComment"]))
    {
        return None;
    }
    let attrs_opt = arg(&mods, 1);
    if !matches_null(&attrs_opt, 1) {
        return None;
    }
    let attrs_node = arg(&attrs_opt, 0);
    if !kind_is(&attrs_node, &["Lean", "Parser", "Term", "attributes"]) {
        return None;
    }
    // `$[$attrs:attr],*`: every attribute instance has no `scoped`/`local` kind.
    let mut attrs = Vec::new();
    for inst in lean_calls::init::prelude::get_args(&arg(&attrs_node, 1))
        .iter()
        .step_by(2)
    {
        if !kind_is(inst, &["Lean", "Parser", "Term", "attrInstance"]) {
            return None;
        }
        let kind = arg(inst, 0);
        if !kind_is(&kind, &["Lean", "Parser", "Term", "attrKind"])
            || !matches_null(&arg(&kind, 0), 0)
        {
            return None;
        }
        attrs.push(arg(inst, 1));
    }
    if !(3..=6).all(|i| matches_null(&arg(&mods, i), 0)) {
        return None;
    }
    let decl = arg(cmd, 1);
    if !kind_is(&decl, &["Lean", "Parser", "Command", "definition"]) {
        return None;
    }
    let sig = arg(&decl, 2);
    if !kind_is(&sig, &["Lean", "Parser", "Command", "optDeclSig"])
        || !matches_null(&arg(&sig, 0), 0)
    {
        return None;
    }
    let ty = arg(&sig, 1);
    if !matches_null(&ty, 1) || !kind_is(&arg(&ty, 0), &["Lean", "Parser", "Term", "typeSpec"]) {
        return None;
    }
    let val = arg(&decl, 3);
    if !kind_is(&val, &["Lean", "Parser", "Command", "declValEqns"]) {
        return None;
    }
    let mw = arg(&val, 0);
    if !kind_is(&mw, &["Lean", "Parser", "Term", "matchAltsWhereDecls"]) {
        return None;
    }
    let alts = arg(&mw, 0);
    if !kind_is(&alts, &["Lean", "Parser", "Term", "matchAlts"]) {
        return None;
    }
    let mut pats = Vec::new();
    for alt in lean_calls::init::prelude::get_args(&arg(&alts, 0)).iter() {
        if !kind_is(alt, &["Lean", "Parser", "Term", "matchAlt"]) {
            return None;
        }
        let groups = arg(alt, 1);
        if !matches_null(&groups, 1) {
            return None;
        }
        let group = arg(&groups, 0);
        if !matches_null(&group, 1) {
            return None;
        }
        pats.push(arg(&group, 0));
    }
    let suffix = arg(&mw, 1);
    if !kind_is(&suffix, &["Lean", "Parser", "Termination", "suffix"])
        || !matches_null(&arg(&suffix, 0), 0)
        || !matches_null(&arg(&suffix, 1), 0)
    {
        return None;
    }
    if !matches_null(&arg(&mw, 2), 0) || !matches_null(&arg(&decl, 4), 0) {
        return None;
    }
    Some((attrs, pats))
}

/// `suspiciousUnexpanderPatterns.run`'s body (`suspiciousUnexpanderPatterns._lam_0`).
pub fn run(m: &mut CommandM<'_>, cmd: &Syntax) -> R<()> {
    let lo = get_linter_options(m)?;
    if !get_linter_suspicious_unexpander_patterns(&lo) {
        return Ok(());
    }
    let Some((attrs, pats)) = match_unexpander_def(cmd) else {
        return Ok(());
    };
    // `attrs.any (· matches `(attr| app_unexpander $_))`.
    let is_unexpander = attrs.iter().any(|a| {
        kind_is(a, &["Lean", "Parser", "Attr", "simple"])
            && lean_calls::init::prelude::matches_ident(&arg(a, 0), &name(&["app_unexpander"]))
            && matches_null(&arg(a, 1), 1)
    });
    if !is_unexpander {
        return Ok(());
    }
    for pat in pats {
        if !kind_is(&pat, &["Lean", "Parser", "Term", "quot"]) {
            continue;
        }
        let q = arg(&pat, 1);
        let head = if kind_is(&q, &["Lean", "Parser", "Term", "app"]) {
            let h = arg(&q, 0);
            if !kind_is(&h, &["ident"]) {
                continue;
            }
            h
        } else if kind_is(&q, &["ident"]) {
            q
        } else {
            continue;
        };
        use lean_types::init::data::format::basic::{Format, FormatApi};
        let msg = lean_calls::lean::message::of_format(Format::text(LString::new(
            "Unexpanders should match the function name against an antiquotation `$_` so as to be independent of the specific pretty printing of the name.",
        )));
        log_lint(
            m,
            LINTER_SUSPICIOUS_UNEXPANDER_PATTERNS.get().clone(),
            head,
            msg,
        )?;
    }
    Ok(())
}

/// Port entries of `Lean.Linter.Builtin`.
pub mod entries {
    use super::*;

    /// `getLinterSuspiciousUnexpanderPatterns`.
    pub fn get_linter_suspicious_unexpander_patterns(o: &LinterOptions) -> bool {
        super::get_linter_suspicious_unexpander_patterns(o)
    }
    /// `suspiciousUnexpanderPatterns._lam_0` (the linter's `run`).
    pub fn lam_0(m: &mut CommandM<'_>, cmd: Obj) -> R<Obj> {
        super::run(m, &Syntax::from_obj(cmd)).map(|()| Obj::boxed(0))
    }
}

/// `Syntax.isNone`: `missing`, or a null node without arguments.
fn is_none(stx: &Syntax) -> bool {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => *kind == name(&["null"]) && args.is_empty(),
        SyntaxView::Missing => true,
        _ => false,
    }
}
