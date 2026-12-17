//! Port of `Lean.Compiler.LCNF.SplitSCC` (`src/Lean/Compiler/LCNF/SplitSCC.lean`, Copyright Lean
//! FRO, Apache 2.0) on lean-obj's safe API, with `Lean.SCC.scc` (`src/Lean/Util/SCC.lean`): an
//! SCC of declarations split by the calls between them.

use crate::compiler::lcnf::compiler_m::CompilerTrace;
use crate::compiler::lcnf::toposort::{code_for_each, let_called_const};
use lean_obj::{LArray, LString};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Decl, DeclApi as _, DeclValueView, SignatureApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean_std::data::hash_set::basic::HashSet as LeanHashSet;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::hash_set::HashSetExt;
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

/// `Lean.SCC.scc vertices successorsOf` (Tarjan's algorithm, in Lean's order).
pub fn scc(vertices: &[Name], successors_of: &dyn Fn(&Name) -> Vec<Name>) -> Vec<Vec<Name>> {
    #[derive(Clone, Copy, Default)]
    struct Data {
        index: Option<usize>,
        lowlink: Option<usize>,
        on_stack: bool,
    }
    struct State {
        stack: Vec<Name>,
        next_index: usize,
        data: HashMap<Name, Data>,
        sccs: Vec<Vec<Name>>,
    }
    fn get(s: &State, a: &Name) -> Data {
        s.data.get(a).copied().unwrap_or_default()
    }
    fn update_low_link(s: &mut State, a: &Name, v: Option<usize>) {
        if let Some(d) = s.data.get_mut(a) {
            d.lowlink = match (d.lowlink, v) {
                (i, None) => i,
                (None, i) => i,
                (Some(i), Some(j)) => Some(if i < j { i } else { j }),
            };
        }
    }
    fn add_scc(s: &mut State, a: &Name) {
        // The stack's head is its last element.
        let mut new_scc: Vec<Name> = Vec::new();
        loop {
            let Some(b) = s.stack.pop() else {
                s.stack.clear();
                break;
            };
            if let Some(d) = s.data.get_mut(&b) {
                d.on_stack = false;
            }
            let done = b == *a;
            new_scc.insert(0, b);
            if done {
                break;
            }
        }
        s.sccs.push(new_scc);
    }
    fn aux(s: &mut State, succ: &dyn Fn(&Name) -> Vec<Name>, a: &Name) {
        s.stack.push(a.clone());
        let i = s.next_index;
        s.next_index += 1;
        s.data.insert(
            a.clone(),
            Data {
                index: Some(i),
                lowlink: Some(i),
                on_stack: true,
            },
        );
        for b in succ(a) {
            let bd = get(s, &b);
            if bd.index.is_none() {
                aux(s, succ, &b);
                let bd = get(s, &b);
                update_low_link(s, a, bd.lowlink);
            } else if bd.on_stack {
                update_low_link(s, a, bd.index);
            }
        }
        let ad = get(s, a);
        if ad.lowlink == ad.index {
            add_scc(s, a);
        }
    }
    let mut s = State {
        stack: Vec::new(),
        next_index: 0,
        data: HashMap::new(),
        sccs: Vec::new(),
    };
    for a in vertices {
        if get(&s, a).index.is_none() {
            aux(&mut s, successors_of, a);
        }
    }
    // `s.sccs.reverse`, where `sccs` was consed: the first found comes first.
    s.sccs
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
    let new_sccs = scc(&names, &|n| callers.get(n).cloned().unwrap_or_default());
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

/// Port entries of `Lean.Compiler.LCNF.SplitSCC`.
pub mod entries {
    use super::*;

    /// `splitScc`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.splitScc", boxed, repr(x0 = u8))]
    pub fn split_scc(
        m: &mut CompilerM<'_>,
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        scc: LArray<Decl>,
    ) -> Result<LArray<LArray<Decl>>, Exception> {
        let v: Vec<Decl> = scc.iter().cloned().collect();
        let r = super::split_scc(m, &v)?;
        Ok(LArray::from_vec(
            r.into_iter().map(LArray::from_vec).collect(),
        ))
    }
}
