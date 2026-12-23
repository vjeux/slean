//! Port of `Lean.Compiler.LCNF.SplitSCC` (`src/Lean/Compiler/LCNF/SplitSCC.lean`, Copyright Lean
//! FRO, Apache 2.0) on lean-obj's safe API: an SCC of declarations split by the calls between them.

use crate::compiler::lcnf::compiler_m::CompilerTrace;
use crate::compiler::lcnf::toposort::{code_for_each, let_called_const};
use lean_obj::LString;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Decl, DeclApi as _, DeclValueView, SignatureApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean_std::data::hash_set::basic::HashSet as LeanHashSet;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::hash_set::HashSetExt;
use slean_rt::containers::key::Static;
use std::collections::HashMap;

fn decl_name(d: &Decl) -> Name {
    d.to_signature().name().clone()
}

/// `SplitScc.findSccCalls scc decl`: the SCC's declarations `decl` calls, as Lean's hash set
/// (whose `toList` order the SCC computation follows).
fn find_scc_calls(scc: &HashMap<Name, Decl>, decl: &Decl) -> LeanHashSet<Name> {
    let mut calls = LeanHashSet::<Name>::empty();
    if let DeclValueView::Code { code } = decl.value().view() {
        code_for_each(code, &mut |c| {
            if let Some(n) = let_called_const(c) {
                if scc.contains_key(&n) {
                    calls = std::mem::replace(&mut calls, LeanHashSet::<Name>::empty()).insert(n);
                }
            }
        });
    }
    calls
}

/// `Std.HashSet.toList` (`DHashMap.Raw.keys`): `foldRev (fun acc k _ => k :: acc) []`, the
/// `fold` order itself.
fn hash_set_to_list(s: &LeanHashSet<Name>) -> Vec<Name> {
    s.fold(Vec::new(), |mut v, k| {
        v.push(k.clone());
        v
    })
}

/// `splitScc scc`.
pub fn split_scc(m: &mut CompilerM<'_>, scc_decls: &[Decl]) -> Result<Vec<Vec<Decl>>, Exception> {
    if scc_decls.len() == 1 {
        return Ok(vec![scc_decls.to_vec()]);
    }
    let mut decl_map: HashMap<Name, Decl> = HashMap::new();
    for d in scc_decls {
        decl_map.insert(decl_name(d), d.clone());
    }
    let mut callers: HashMap<Name, Vec<Name>> = HashMap::new();
    for d in scc_decls {
        let calls = find_scc_calls(&decl_map, d);
        callers.insert(decl_name(d), hash_set_to_list(&calls));
    }
    let names: Vec<Name> = scc_decls.iter().map(decl_name).collect();
    let new_sccs = crate::data::util::scc::components(&Static::<Name>::OPS, &names, |n| {
        callers.get(n).cloned().unwrap_or_default()
    });
    let cls = ["Compiler", "splitSCC"]
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
    crate::core::rt::trace::trace(&mut CompilerTrace(m), &cls, || {
        let lists: Vec<lean_types::lean::message::MessageData> = new_sccs
            .iter()
            .map(|scc| {
                crate::data::vocab::message::message_of_list(lean_types::List::from_vec(
                    scc.iter()
                        .map(|n| crate::data::vocab::message::message_of_name(n.clone()))
                        .collect(),
                ))
            })
            .collect();
        lean_types::lean::message::MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "Split SCC into ",
            )),
            crate::data::vocab::message::message_of_list(lean_types::List::from_vec(lists)),
        )
    })?;
    // `declMap.get!`.
    Ok(new_sccs
        .iter()
        .map(|scc| scc.iter().map(|n| decl_map[n].clone()).collect())
        .collect())
}
