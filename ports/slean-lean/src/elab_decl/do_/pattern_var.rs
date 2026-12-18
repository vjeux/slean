//! Port of Lean v4.34.1's `src/Lean/Elab/Do/PatternVar.lean` (Copyright (c) 2026 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): the variables a `do` element's patterns and `let`
//! declarations bind.

use crate::elab_decl::dm::{R, name_of, text};
use crate::elab_decl::do_::basic::{arg, kind, term_throw_error, throw_unsupported_syntax};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::monad::TermM;

static K_LET_ID: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letId"]));
static K_HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));
static K_IDENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));
static K_HYGIENE_INFO: LeanLazy<Name> = LeanLazy::new(|| name_of(&["hygieneInfo"]));
static K_LET_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letDecl"]));
static K_LET_ID_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letIdDecl"]));
static K_LET_PAT_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letPatDecl"]));
static K_LET_EQNS_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letEqnsDecl"]));
static K_LET_REC_DECLS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letRecDecls"]));
static K_LET_REC_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letRecDecl"]));
static K_MATCH_EXPR_PAT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchExprPat"]));

/// `stx.isOfKind k`.
pub(crate) fn is_kind<T: Value>(stx: &T, k: &'static LeanLazy<Name>) -> bool {
    crate::elab_decl::dm::name_eq(&kind(Syntax::cast_ref(stx.as_obj())), k.get())
}

fn t(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn larray<T: Value>(v: Vec<T>) -> LArray<T> {
    v.into_iter().fold(LArray::new(), |a, x| a.push(x))
}

/// `TSyntax.Compat`'s `Array Syntax` as `Array Ident`.
fn idents(a: LArray<Syntax>) -> LArray<TSyntax> {
    LArray::from_obj(a.into_obj())
}

/// `x <|> y` in `TermElabM` (`Meta.orElse` through the readers): `y` after `x` fails, with the
/// `MetaM` state `x` started from.
fn or_else<T>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> R<T>,
    y: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    let s = crate::meta::basic_state::exports::save_state(m.inner_mut())?;
    match x(m) {
        Ok(v) => Ok(v),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                Err(ex)
            } else {
                crate::meta::basic_state::exports::saved_state_restore(m.inner_mut(), &s)?;
                y(m)
            }
        }
    }
}

/// `getPatternVarsEx pattern`: syntax-match pattern variables first, then term pattern
/// variables, whose error wins when both fail.
#[lean_obj::lean_export("Lean.Elab.Do.getPatternVarsEx", boxed)]
pub fn get_pattern_vars_ex(m: &mut TermM<'_>, pattern: TSyntax) -> R<LArray<TSyntax>> {
    let p = Syntax::from_obj(pattern.into_obj());
    let p2 = p.clone();
    or_else(
        m,
        |m| {
            Ok(idents(crate::elab::quotation::util::get_pattern_vars(
                m, p,
            )?))
        },
        |m| {
            Ok(idents(crate::elab_decl::pattern_var::get_pattern_vars(
                m, p2,
            )?))
        },
    )
}

/// `getPatternsVarsEx patterns`.
#[lean_obj::lean_export("Lean.Elab.Do.getPatternsVarsEx", boxed)]
pub fn get_patterns_vars_ex(m: &mut TermM<'_>, patterns: &LArray<TSyntax>) -> R<LArray<TSyntax>> {
    let ps = LArray::<Syntax>::cast_ref(patterns.as_obj()).clone();
    let ps2 = ps.clone();
    or_else(
        m,
        |m| {
            Ok(idents(crate::elab::quotation::util::get_patterns_vars(
                m, &ps,
            )?))
        },
        |m| {
            Ok(idents(crate::elab_decl::pattern_var::get_patterns_vars(
                m, &ps2,
            )?))
        },
    )
}

/// `getLetIdVars letId` (private).
#[lean_obj::lean_export("_private.Lean.Elab.Do.PatternVar.0.Lean.Elab.Do.getLetIdVars", boxed)]
pub fn get_let_id_vars(m: &mut TermM<'_>, let_id: TSyntax) -> R<LArray<TSyntax>> {
    let stx = Syntax::cast_ref(let_id.as_obj()).clone();
    if is_kind(&stx, &K_LET_ID) {
        let a = arg(&stx, 0);
        if is_kind(&a, &K_HOLE) {
            return Ok(LArray::new());
        }
        if is_kind(&a, &K_IDENT) {
            return Ok(LArray::new().push(t(a)));
        }
        if is_kind(&a, &K_HYGIENE_INFO) {
            return Ok(LArray::new().push(
                slean_init::core_data::init::meta::defs::hygiene_info_mk_ident(
                    &t(a),
                    name_of(&["this"]),
                    true,
                ),
            ));
        }
    }
    term_throw_error(
        m,
        crate::elab_decl::dm::msg(vec![
            text("Not a letId: "),
            crate::elab_decl::dm::of_syntax(&stx),
        ]),
    )
}

/// `getLetIdDeclVars letIdDecl`: `letIdLhs` (letId, binders, type) adds no node of its own.
#[lean_obj::lean_export("Lean.Elab.Do.getLetIdDeclVars", boxed)]
pub fn get_let_id_decl_vars(m: &mut TermM<'_>, let_id_decl: &TSyntax) -> R<LArray<TSyntax>> {
    get_let_id_vars(m, t(arg(Syntax::cast_ref(let_id_decl.as_obj()), 0)))
}

/// `getLetPatDeclVars letPatDecl`.
#[lean_obj::lean_export("Lean.Elab.Do.getLetPatDeclVars", boxed)]
pub fn get_let_pat_decl_vars(m: &mut TermM<'_>, let_pat_decl: &TSyntax) -> R<LArray<TSyntax>> {
    get_pattern_vars_ex(m, t(arg(Syntax::cast_ref(let_pat_decl.as_obj()), 0)))
}

/// `getLetEqnsDeclVars letEqnsDecl` (private).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.PatternVar.0.Lean.Elab.Do.getLetEqnsDeclVars",
    boxed
)]
pub fn get_let_eqns_decl_vars(m: &mut TermM<'_>, let_eqns_decl: &TSyntax) -> R<LArray<TSyntax>> {
    get_let_id_vars(m, t(arg(Syntax::cast_ref(let_eqns_decl.as_obj()), 0)))
}

/// `getLetDeclVars letDecl`.
#[lean_obj::lean_export("Lean.Elab.Do.getLetDeclVars", boxed)]
pub fn get_let_decl_vars(m: &mut TermM<'_>, let_decl: TSyntax) -> R<LArray<TSyntax>> {
    let stx = Syntax::cast_ref(let_decl.as_obj()).clone();
    if is_kind(&stx, &K_LET_DECL) {
        let a = arg(&stx, 0);
        if is_kind(&a, &K_LET_ID_DECL) {
            return get_let_id_decl_vars(m, &t(a));
        }
        if is_kind(&a, &K_LET_PAT_DECL) {
            return get_let_pat_decl_vars(m, &t(a));
        }
        if is_kind(&a, &K_LET_EQNS_DECL) {
            return get_let_eqns_decl_vars(m, &t(a));
        }
    }
    let s = LString::from_obj(
        Closure::cast_ref(
            slean_init::lean_globals::init::data::format::syntax::INST_TO_STRING
                .get()
                .as_obj(),
        )
        .apply1(stx.into_obj()),
    );
    term_throw_error(
        m,
        crate::elab_decl::dm::msg(vec![
            text("Not a let declaration: "),
            crate::data::vocab::message_format::string_to_message_data_port(s),
        ]),
    )
}

/// `getLetRecDeclVars letRecDecl` (private): docComment, attributes, letDecl, termination
/// suffix.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.PatternVar.0.Lean.Elab.Do.getLetRecDeclVars",
    boxed
)]
pub fn get_let_rec_decl_vars(m: &mut TermM<'_>, let_rec_decl: &TSyntax) -> R<LArray<TSyntax>> {
    get_let_decl_vars(m, t(arg(Syntax::cast_ref(let_rec_decl.as_obj()), 2)))
}

/// `getLetRecDeclsVars letRecDecls`.
#[lean_obj::lean_export("Lean.Elab.Do.getLetRecDeclsVars", boxed)]
pub fn get_let_rec_decls_vars(m: &mut TermM<'_>, let_rec_decls: TSyntax) -> R<LArray<TSyntax>> {
    let stx = Syntax::cast_ref(let_rec_decls.as_obj()).clone();
    if !is_kind(&stx, &K_LET_REC_DECLS) {
        return throw_unsupported_syntax();
    }
    // `$[$letRecDecls:letRecDecl],*`: every element a `letRecDecl`.
    let elems: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&arg(&stx, 0))
        .iter()
        .step_by(2)
        .cloned()
        .collect();
    if !elems.iter().all(|e| is_kind(e, &K_LET_REC_DECL)) {
        return throw_unsupported_syntax();
    }
    let mut all_vars: Vec<TSyntax> = Vec::new();
    for let_rec_decl in elems {
        let vars = get_let_rec_decl_vars(m, &t(let_rec_decl))?;
        all_vars.extend(vars.iter().cloned());
    }
    Ok(larray(all_vars))
}

/// `getExprPatternVarsEx exprPattern`: the variables of a `match_expr` pattern
/// `$[$var? @]? $_funName:ident $pvars*`.
#[lean_obj::lean_export(
    "Lean.Elab.Do.getExprPatternVarsEx",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn get_expr_pattern_vars_ex(m: &mut TermM<'_>, expr_pattern: TSyntax) -> R<LArray<TSyntax>> {
    let _ = m;
    let stx = Syntax::cast_ref(expr_pattern.as_obj()).clone();
    if !is_kind(&stx, &K_MATCH_EXPR_PAT) {
        return throw_unsupported_syntax();
    }
    let opt = arg(&stx, 0);
    let var_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt) {
        None
    } else if slean_init::core_data::init::prelude::syntax_matches_null(opt.clone(), &Nat::small(2))
    {
        Some(arg(&opt, 0))
    } else {
        return throw_unsupported_syntax();
    };
    if !is_kind(&arg(&stx, 1), &K_IDENT) {
        return throw_unsupported_syntax();
    }
    let pvars: Vec<TSyntax> = slean_init::core_data::init::prelude::syntax_get_args(&arg(&stx, 2))
        .iter()
        .filter(|p| slean_init::core_data::init::prelude::syntax_is_ident(p))
        .cloned()
        .map(t)
        .collect();
    let mut out = Vec::with_capacity(pvars.len() + 1);
    if let Some(var) = var_q {
        out.push(t(var));
    }
    out.extend(pvars);
    Ok(larray(out))
}
