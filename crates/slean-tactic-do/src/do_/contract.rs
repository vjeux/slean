//! `Lean.Elab.Tactic.Do.Contract` (`Lean/Elab/Tactic/Do/Contract.lean`): `def` contracts
//! (`given`/`requires`/`ensures`/`throws` clauses) and the `assert` do-element.
//!
//! Stays compiled: the macros `expandDefContract` and `extractSpecSection` (`MacroM` has no
//! handle), `elabContractEPosts` and `simpOnlyWith` (they run `Meta.simp` with its default
//! `Stats`), and `elabDoAssertion` (a `DoElab`).

use crate::name;
use crate::util::{arg, get_args, is_of_kind, null_kind, set_arg};
use lean_obj::LArray;
use lean_types::init::prelude::{Syntax, SyntaxApi, SyntaxView, TSyntax, TSyntaxApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;
use slean_core::m;

name! {
    EXPLICIT_BINDER = "Lean.Parser.Term.explicitBinder",
    DECL_VAL_SIMPLE = "Lean.Parser.Command.declValSimple",
    WHERE_STRUCT_INST = "Lean.Parser.Command.whereStructInst",
    DECL_VAL_EQNS = "Lean.Parser.Command.declValEqns",
    CONTRACT_DECL_VAL = "Lean.Parser.Command.contractDeclVal",
}

/// `stx.isNone`: a missing node or an empty null node.
fn is_none(stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => {
            crate::util::name_eq(kind, &null_kind()) && args.is_empty()
        }
        SyntaxView::Missing => true,
        _ => false,
    }
}

/// `stx.matchesNull n`: a null node with `n` arguments.
fn matches_null(stx: &Syntax, n: usize) -> bool {
    matches!(stx.view(), SyntaxView::Node { kind, args, .. }
        if crate::util::name_eq(kind, &null_kind()) && args.len() == n)
}

/// `stx.getAtomVal`.
fn get_atom_val(stx: &Syntax) -> lean_obj::LString {
    match stx.view() {
        SyntaxView::Atom { val, .. } => val.clone(),
        _ => lean_obj::LString::new(""),
    }
}

/// `stx.isIdent`.
fn is_ident(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Ident { .. })
}

/// `contractBinderIdents binder`: the identifiers a contract's binder introduces (`(x y : α)`
/// or a bare identifier).
pub fn contract_binder_idents(binder: &Syntax) -> Vec<Syntax> {
    // `(Lean.Parser.Term.bracketedBinderF| ($ids* $[: $_]? $(_annot?)?))`
    if is_of_kind(binder, EXPLICIT_BINDER.get()) {
        let ty = arg(binder, 2);
        if is_none(&ty) || matches_null(&ty, 2) {
            return get_args(&arg(binder, 1))
                .into_iter()
                .filter(is_ident)
                .collect();
        }
    }
    if is_ident(binder) {
        vec![binder.clone()]
    } else {
        Vec::new()
    }
}

/// `whereDeclsPath? v` (private): the path from a `declVal` alternative to its
/// `optional whereDecls` child.
pub fn where_decls_path_q(v: &Syntax) -> Option<Vec<usize>> {
    if is_of_kind(v, DECL_VAL_SIMPLE.get()) {
        Some(vec![3])
    } else if is_of_kind(v, WHERE_STRUCT_INST.get()) {
        Some(vec![2])
    } else if is_of_kind(v, DECL_VAL_EQNS.get()) {
        Some(vec![0, 2])
    } else {
        None
    }
}

/// `getPath s p` (private).
pub fn get_path(s: &Syntax, p: &[usize]) -> Syntax {
    match p.split_first() {
        None => s.clone(),
        Some((i, rest)) => get_path(&arg(s, *i), rest),
    }
}

/// `setPath s p r` (private).
pub fn set_path(s: &Syntax, p: &[usize], r: Syntax) -> Syntax {
    match p.split_first() {
        None => r,
        Some((i, rest)) => set_arg(s, *i, set_path(&arg(s, *i), rest, r)),
    }
}

/// `mkContractNotice val` (private): the marker command carrying a `def`'s contract clauses to
/// `elabContractNotice`.
pub fn mk_contract_notice(val: &Syntax) -> Syntax {
    let mut args = get_args(val);
    args.pop();
    args.push(Syntax::node(
        lean_types::init::prelude::SourceInfo::none(),
        null_kind(),
        LArray::new(),
    ));
    Syntax::node(
        lean_types::init::prelude::SourceInfo::none(),
        CONTRACT_DECL_VAL.get().clone(),
        LArray::from_vec(args),
    )
}

/// `elabContractNotice`: warns about the experimental status of each contract clause the notice
/// carries.
pub fn elab_contract_notice(c: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
    let mut groups = get_args(stx);
    groups.pop();
    for group in groups {
        for clause in get_args(&group) {
            let kw = arg(&clause, 0);
            let msg = m!(
                "`",
                lean_calls::lean::message::string_to_message_data(get_atom_val(&kw)),
                "` clause"
            );
            lean_calls::lean::elab::tactic::r#do::contract::warn_intrinsic_experimental_command(
                c, &kw, msg,
            )?;
        }
    }
    Ok(())
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;

    pub fn contract_binder_idents(binder: Syntax) -> LArray<TSyntax> {
        LArray::from_vec(
            super::contract_binder_idents(&binder)
                .into_iter()
                .map(TSyntax::mk)
                .collect::<Vec<_>>(),
        )
    }

    pub fn where_decls_path_q(v: Syntax) -> lean_types::Option<lean_types::List<lean_obj::Nat>> {
        lean_types::Option::from_option(
            super::where_decls_path_q(&v).map(|p| {
                lean_types::List::from_vec(p.into_iter().map(lean_obj::Nat::small).collect())
            }),
        )
    }

    pub fn get_path(s: Syntax, p: &lean_types::List<lean_obj::Nat>) -> Syntax {
        let p: Vec<usize> = p
            .iter()
            .map(|n| n.to_small().unwrap_or(usize::MAX))
            .collect();
        super::get_path(&s, &p)
    }

    pub fn set_path(s: Syntax, p: &lean_types::List<lean_obj::Nat>, r: &Syntax) -> Syntax {
        let p: Vec<usize> = p
            .iter()
            .map(|n| n.to_small().unwrap_or(usize::MAX))
            .collect();
        super::set_path(&s, &p, r.clone())
    }

    pub fn mk_contract_notice(val: &Syntax) -> Syntax {
        super::mk_contract_notice(val)
    }

    pub fn elab_contract_notice(c: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
        crate::util::init();
        super::elab_contract_notice(c, stx)
    }
}
