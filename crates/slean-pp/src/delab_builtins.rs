//! Port of part of Lean v4.36.0's `src/Lean/PrettyPrinter/Delaborator/Builtins.lean` (Copyright
//! Sebastian Ullrich, Leonardo de Moura, Gabriel Ebner, Mario Carneiro; Apache 2.0) on lean-obj's
//! safe API: the delaborators of bound and free variables and sorts. Quotations build what the
//! compiled ones build: source information from the context's reference, then atoms and nodes.

#![forbid(unsafe_code)]

use crate::delab_basic::get_expr;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{
    Name, NameApi, SourceInfo, Syntax, SyntaxApi, TSyntax, TSyntaxApi,
};
use lean_types::lean::core_m::ContextApi as _;
use lean_types::lean::expr::ExprView;
use lean_types::lean::level::{Level, LevelView};
use lean_types::monad::DelabM;
use lean_types::prelude::*;

type Exception = lean_types::lean::exception::Exception;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

fn term_kind(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

/// The source information quotations give their atoms and nodes: `SourceInfo.fromRef ref`.
fn ref_info(m: &DelabM<'_>) -> SourceInfo {
    let r = m.inner().inner().ctx().r#ref().clone();
    lean_calls::init::prelude::from_ref(&r, false)
}

fn atom(info: &SourceInfo, s: &str) -> Syntax {
    Syntax::atom(info.clone(), LString::new(s))
}

fn node(info: &SourceInfo, kind: Name, args: Vec<Syntax>) -> Syntax {
    Syntax::node(info.clone(), kind, LArray::from_vec(args))
}

/// `panic!` in a delaborator: Lean prints the message and runs the default action (`throw default`).
fn delab_panic(m: &mut DelabM<'_>, decl: &str, line: u64, col: u64) -> Result<TSyntax, Exception> {
    let msg = lean_calls::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.PrettyPrinter.Delaborator.Builtins"),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new("unreachable code has been reached"),
    );
    let inst = lean_calls::lean::pretty_printer::delaborator::basic::inst_inhabited_delab_m();
    let act: Obj = lean_calls::init::prelude::panic_core(&inst, msg);
    let r = lean_obj::closure::Closure::from_obj(act).call(m, Vec::new());
    match r {
        Ok(v) => Ok(TSyntax::from_obj(v)),
        Err(e) => Err(Exception::from_obj(e)),
    }
}

/// `delabBVar`: `#i`.
pub fn delab_bvar(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    match get_expr(m).view() {
        ExprView::Bvar { de_bruijn_index } => {
            let n = Name::str(
                Name::anonymous(),
                LString::new(&format!("#{de_bruijn_index}")),
            );
            Ok(lean_calls::init::meta::defs::lean_mk_ident(n))
        }
        _ => delab_panic(m, "Lean.PrettyPrinter.Delaborator.delabBVar", 61, 32),
    }
}

/// `maybeAddBlockImplicit identLike`: `@identLike` when the analysis asks to block implicits.
pub fn maybe_add_block_implicit(
    m: &mut DelabM<'_>,
    ident_like: Syntax,
) -> Result<Syntax, Exception> {
    let opts = crate::delab_basic::get_options_at_curr_pos(m)?;
    if lean_calls::lean::pretty_printer::delaborator::top_down_analyze::get_pp_analysis_block_implicit(&opts) {
        let info = ref_info(m);
        Ok(node(&info, term_kind("explicit"), vec![atom(&info, "@"), ident_like]))
    } else {
        Ok(ident_like)
    }
}

/// `delabFVar`: the local's user name, else `_fvar.<id>` or `_fvar._`.
pub fn delab_fvar(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    let fvar_id = match get_expr(m).view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => return delab_panic(m, "Lean.PrettyPrinter.Delaborator.delabFVar", 46, 35),
    };
    let id2 = fvar_id.clone();
    lean_obj::except::try_catch(
        m,
        |m| {
            let decl = lean_calls::lean::meta::basic::f_var_id_get_decl(m.inner_mut(), fvar_id)?;
            let id = lean_calls::init::meta::defs::lean_mk_ident(
                lean_calls::lean::local_context::user_name(&decl),
            );
            Ok(TSyntax::mk(maybe_add_block_implicit(m, id.raw().clone())?))
        },
        |m, _| {
            let opts = crate::delab_basic::get_options_at_curr_pos(m)?;
            let n = if crate::delab_options::get_pp_fvars_anonymous(&opts) {
                use lean_types::lean::expr::FVarIdApi;
                lean_calls::init::meta::defs::replace_prefix(
                    id2.name().clone(),
                    &name(&["_uniq"]),
                    &name(&["_fvar"]),
                )
            } else {
                name(&["_fvar", "_"])
            };
            let id = lean_calls::init::meta::defs::lean_mk_ident(n);
            Ok(TSyntax::mk(maybe_add_block_implicit(m, id.raw().clone())?))
        },
    )
}

/// `delabSort`: `Prop`, `Type`, `Type u` or `Sort u`.
pub fn delab_sort(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    let l: Level = match get_expr(m).view() {
        ExprView::Sort { u } => u.clone(),
        _ => return delab_panic(m, "Lean.PrettyPrinter.Delaborator.delabSort", 75, 30),
    };
    match l.view() {
        LevelView::Zero => {
            let info = ref_info(m);
            return Ok(TSyntax::mk(node(
                &info,
                term_kind("prop"),
                vec![atom(&info, "Prop")],
            )));
        }
        LevelView::Succ { a0 } if matches!(a0.view(), LevelView::Zero) => {
            let info = ref_info(m);
            let none = node(
                &info,
                Name::str(Name::anonymous(), LString::new("null")),
                Vec::new(),
            );
            return Ok(TSyntax::mk(node(
                &info,
                term_kind("type"),
                vec![atom(&info, "Type"), none],
            )));
        }
        _ => {}
    }
    let max_prec = Nat::small(1024);
    let (kw, kind, lvl) = match lean_calls::lean::level::dec(&l).get() {
        Some(l2) => ("Type", "type", l2.clone()),
        None => ("Sort", "sort", l.clone()),
    };
    let ls = lean_calls::lean::pretty_printer::delaborator::basic::delaborator_delab_level(
        m, lvl, &max_prec,
    )?;
    let info = ref_info(m);
    let arg = node(
        &info,
        Name::str(Name::anonymous(), LString::new("null")),
        vec![ls.raw().clone()],
    );
    Ok(TSyntax::mk(node(
        &info,
        term_kind(kind),
        vec![atom(&info, kw), arg],
    )))
}

/// Port entries of the builtin delaborators, with abi-gen's signatures.
pub mod entries {
    use super::*;

    /// `delabBVar`.
    pub fn delab_bvar(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
        super::delab_bvar(m)
    }
    /// `delabFVar`.
    pub fn delab_fvar(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
        super::delab_fvar(m)
    }
    /// `delabSort`.
    pub fn delab_sort(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
        super::delab_sort(m)
    }
    /// `maybeAddBlockImplicit`.
    pub fn maybe_add_block_implicit(
        m: &mut DelabM<'_>,
        ident_like: Syntax,
    ) -> Result<Syntax, Exception> {
        super::maybe_add_block_implicit(m, ident_like)
    }
}
