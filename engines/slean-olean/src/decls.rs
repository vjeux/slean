//! The declarations of an import closure as kernel input: every constant decoded into one
//! slean-term store, grouped into declaration records (inductive blocks with their
//! constructors and recursors, quotient constants one by one) and ordered so that each
//! record refers only to constants of earlier records, like a lean4export export.
//!
//! Modules come in Lean's import order; inside a module, records are ordered depth-first
//! by references, because a module's `constants` array is in hash-map order, not in
//! declaration order.

use crate::closure::ClosureModule;
use crate::decode::{ConstantInfo, Decoder};
use crate::error::{Result, corrupt};
use crate::image::Ptr;
use crate::term::TermsSink;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_term::decl::{self, ExportDecl};
use slean_term::{ExprId, ExprView, Frozen, NameId, NameView, Store, Terms};

/// The counts of a file in 32 bits, as a store has them; its names and terms are the store's already.
struct Counts;

impl decl::Parts<NameId, ExprId, u64> for Counts {
    type Name = NameId;
    type Expr = ExprId;
    type Count = u32;
    type Error = crate::error::Error;
    fn name(&mut self, n: NameId) -> Result<NameId> {
        Ok(n)
    }
    fn expr(&mut self, e: ExprId) -> Result<ExprId> {
        Ok(e)
    }
    fn count(&mut self, c: u64, what: &'static str) -> Result<u32> {
        u32::try_from(c).map_err(|_| corrupt(format!("{what} {c} exceeds 32 bits")))
    }
}

/// A decoded constant as the kernel takes it.
pub fn to_kernel(c: ConstantInfo<NameId, ExprId>) -> Result<decl::ConstantInfo> {
    c.map(&mut Counts)
}

/// The constants an expression refers to (`visited` is a scratch set).
pub fn collect_consts(
    t: &impl Terms,
    e: ExprId,
    visited: &mut FxHashSet<u32>,
    out: &mut FxHashSet<NameId>,
) {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !visited.insert(e.0) {
            continue;
        }
        match t.expr_view(e) {
            ExprView::Const(n, _) => {
                out.insert(n);
            }
            ExprView::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprView::Lam(_, ty, b, _) | ExprView::Pi(_, ty, b, _) => {
                stack.push(ty);
                stack.push(b);
            }
            ExprView::Let(_, ty, v, b, _) => {
                stack.push(ty);
                stack.push(v);
                stack.push(b);
            }
            ExprView::MData(_, b) => stack.push(b),
            ExprView::Proj(s, _, b) => {
                // A projection needs its structure.
                out.insert(s);
                stack.push(b);
            }
            _ => {}
        }
    }
}

/// A record before ordering: its constants (by index in the module) and what it refers to.
struct Unit {
    members: Vec<usize>,
    decl: ExportDecl,
}

/// The constants of a closure in the kernel's representation, before [`order_decls`] groups
/// them into records: every copy of a constant that several modules declare is here.
pub struct ClosureInfos {
    /// Every term of every constant (types, values, proofs), but the proofs left out.
    pub store: Frozen,
    /// Module `m`'s constants, in its `constants` order.
    pub infos: Vec<Vec<decl::ConstantInfo>>,
    /// Module `m`'s theorems whose proofs were left out of the store (their value is
    /// `ExprId::NONE` in `infos`): (index in `infos[m]`, the proof's object in the module's
    /// image), to decode on demand.
    pub proofs: Vec<Vec<(u32, Ptr)>>,
    /// For [`closure_infos_lazy`]: the constants each left-out proof of module `m` refers to, by
    /// the theorem's index in `infos[m]` (for [`order_decls`]' `outside_refs`).
    pub proof_refs: Vec<FxHashMap<u32, Vec<NameId>>>,
}

/// Decode every constant of every module of the closure into one store, proofs too: what
/// [`closure_infos_lazy`] is compared with.
pub fn closure_infos(closure: &[ClosureModule]) -> Result<ClosureInfos> {
    // Every private constant of every module, values and proofs included.
    let store = Store::new();
    // An expression object of an image takes at least 24 bytes, so a sixteenth of the
    // images' bytes over-estimates the expressions: one contiguous block for them, which
    // the NbE kernel indexes directly (slean-term's `Frozen::expr_table`).
    let bytes: usize = closure
        .iter()
        .flat_map(|m| m.image.parts())
        .map(|p| p.len())
        .sum();
    store.reserve_exprs(u32::try_from(bytes / 16).unwrap_or(u32::MAX));
    // spec 010 FR58: on the threads the process's budget lends as the decoding gains from them.
    let infos: Vec<Vec<decl::ConstantInfo>> = slean_base::concurrency::par_map_init_with_mem(
        closure.len(),
        0,
        || store.builder(),
        |b, mi| -> Result<Vec<decl::ConstantInfo>> {
            let m = &closure[mi];
            let mut sink = TermsSink(b);
            let mut dec = Decoder::new(&m.image, &mut sink);
            (m.data.constants.iter())
                .map(|&c| {
                    dec.constant(c)
                        .and_then(to_kernel)
                        .map_err(|e| e.in_file(&m.path))
                })
                .collect()
        },
    )
    .into_iter()
    .collect::<Result<_>>()?;
    Ok(ClosureInfos {
        store: store.freeze(),
        infos,
        proofs: vec![Vec::new(); closure.len()],
        proof_refs: vec![FxHashMap::default(); closure.len()],
    })
}

/// How many expressions [`closure_infos_lazy`] makes room for at the most: an over-estimate, as in `closure_infos`, now without most proofs.
pub fn lazy_exprs_estimate(closure: &[ClosureModule]) -> u32 {
    let bytes: usize = closure
        .iter()
        .flat_map(|m| m.image.parts())
        .map(|p| p.len())
        .sum();
    u32::try_from(bytes / 32).unwrap_or(u32::MAX)
}

/// [`closure_infos`] with every theorem's proof left out of the store ([`ClosureInfos::proofs`]),
/// but those of the theorems whose name several constants of the closure declare: their copies
/// keep their proofs, so that a caller can compare them.
pub fn closure_infos_lazy(closure: &[ClosureModule]) -> Result<ClosureInfos> {
    let store = Store::new();
    store.reserve_exprs(lazy_exprs_estimate(closure));
    /// A module's constants, and the proofs left out: the constant's place among them and where its proof lies.
    type Lazy = (Vec<decl::ConstantInfo>, Vec<(u32, Ptr)>);
    // spec 010 FR58: on the threads the process's budget lends as the decoding gains from them.
    let decoded: Vec<Lazy> = slean_base::concurrency::par_map_init_with_mem(
        closure.len(),
        0,
        || store.builder(),
        |b, mi| -> Result<Lazy> {
            let m = &closure[mi];
            let mut sink = TermsSink(b);
            let mut dec = Decoder::new(&m.image, &mut sink);
            let mut cs = Vec::with_capacity(m.data.constants.len());
            let mut left_out = Vec::new();
            for (i, &c) in m.data.constants.iter().enumerate() {
                let (ci, proof) = dec
                    .constant_opts(c, false)
                    .map_err(|e| e.in_file(&m.path))?;
                if let Some(p) = proof {
                    left_out.push((i as u32, p));
                }
                cs.push(to_kernel(ci).map_err(|e| e.in_file(&m.path))?);
            }
            Ok((cs, left_out))
        },
    )
    .into_iter()
    .collect::<Result<_>>()?;
    // The names more than one constant declares.
    let mut seen: FxHashMap<NameId, u32> = FxHashMap::default();
    for (cs, _) in &decoded {
        for c in cs {
            *seen.entry(c.name()).or_insert(0) += 1;
        }
    }
    let shared: FxHashSet<NameId> = seen
        .into_iter()
        .filter(|&(_, k)| k > 1)
        .map(|(n, _)| n)
        .collect();
    // The shared names' copies get their proofs; the other proofs, the constants they refer to
    // (for `order_decls`).
    let cells: Vec<slean_base::sync::Mutex<Lazy>> = decoded
        .into_iter()
        .map(slean_base::sync::Mutex::new)
        .collect();
    let proof_refs: Vec<FxHashMap<u32, Vec<NameId>>> =
        slean_base::concurrency::par_map_init_with_mem(
            closure.len(),
            0,
            || store.builder(),
            |b, k| -> Result<FxHashMap<u32, Vec<NameId>>> {
                let m = &closure[k];
                let mut cell = cells[k].lock().unwrap_or_else(|e| e.into_inner());
                let (cs, left_out) = &mut *cell;
                let mut sink = TermsSink(b);
                let mut dec = Decoder::new(&m.image, &mut sink);
                let mut kept = Vec::with_capacity(left_out.len());
                let mut refs: FxHashMap<u32, Vec<NameId>> = FxHashMap::default();
                let mut visited = FxHashSet::default();
                for &(i, p) in left_out.iter() {
                    let c = &mut cs[i as usize];
                    if !shared.contains(&c.name()) {
                        let mut rs = Vec::new();
                        visited.clear();
                        dec.const_refs(p, &mut visited, &mut rs)
                            .map_err(|e| e.in_file(&m.path))?;
                        rs.sort_unstable_by_key(|n: &NameId| n.0);
                        rs.dedup();
                        refs.insert(i, rs);
                        kept.push((i, p));
                        continue;
                    }
                    let proof = dec.expr(p).map_err(|e| e.in_file(&m.path))?;
                    if let decl::ConstantInfo::Thm(t) = c {
                        t.value = proof;
                    }
                }
                *left_out = kept;
                Ok(refs)
            },
        )
        .into_iter()
        .collect::<Result<_>>()?;
    let store = store.freeze();
    let (mut infos, mut proofs) = (Vec::new(), Vec::new());
    for cell in cells {
        let (mut cs, left_out) = cell.into_inner().unwrap_or_else(|e| e.into_inner());
        for &(i, _) in &left_out {
            if let decl::ConstantInfo::Thm(t) = &mut cs[i as usize] {
                t.value = ExprId::NONE;
            }
        }
        infos.push(cs);
        proofs.push(left_out);
    }
    Ok(ClosureInfos {
        store,
        infos,
        proofs,
        proof_refs,
    })
}

/// Declaration records in the kernel's order ([`order_decls`]).
pub struct OrderedDecls {
    /// Declaration records in an order where each refers only to earlier ones.
    pub decls: Vec<ExportDecl>,
    /// For each record, the index of its module.
    pub module_of: Vec<u32>,
    /// Constants seen again in a later module (Lean keeps one; so does `decls`), with the
    /// module that repeats them.
    pub duplicates: Vec<(NameId, u32)>,
}

/// Whether Lean's `Replay` checks what `d` declares, or a part of it: nothing that is unsafe or partial.
pub fn replayed(d: &ExportDecl) -> bool {
    match d {
        ExportDecl::Constant(decl::ConstantInfo::Defn(d)) => {
            d.safety == decl::DefinitionSafety::Safe
        }
        ExportDecl::Constant(c) => !c.is_unsafe(),
        ExportDecl::Inductive { types, ctors, recs } => {
            types.iter().any(|t| !t.is_unsafe)
                || ctors.iter().any(|c| !c.is_unsafe)
                || recs.iter().any(|r| !r.is_unsafe)
        }
    }
}

/// Groups the constants of the modules (`infos[m]`: module `m`'s, modules in import order)
/// into declaration records (inductive blocks with their constructors and recursors, quotient
/// constants one by one), in an order where each refers only to earlier ones: modules in
/// order, each module's records depth-first by references. The constants' terms are in
/// `store`, except a theorem value that is `ExprId::NONE` (a proof left in its `.olean` file,
/// spec 014 FR26): `outside_refs(m, i, out)` adds to `out` the constants the terms of
/// constant `i` of module `m` that are not in `store` refer to. Records that lead to one another, or one that leads to itself, are
/// an error where `has_order` says of their module that there's an order; elsewhere they come as they are met, and so do those
/// that are unsafe or partial ([`replayed`]): these may name one another.
pub fn order_decls(
    store: &Frozen,
    infos: &[Vec<decl::ConstantInfo>],
    outside_refs: &(dyn Fn(u32, usize, &mut FxHashSet<NameId>) + Sync),
    has_order: &(dyn Fn(u32) -> bool + Sync),
) -> Result<OrderedDecls> {
    // The first occurrence of each name wins, as in Lean (a later copy may only replace it if
    // it subsumes it, and then the two have alpha-equivalent types).
    let mut owner: FxHashMap<NameId, (u32, u32)> = FxHashMap::default();
    let mut duplicates = Vec::new();
    for (mi, cs) in infos.iter().enumerate() {
        for (ci, c) in cs.iter().enumerate() {
            let n = c.name();
            match owner.entry(n) {
                std::collections::hash_map::Entry::Occupied(_) => duplicates.push((n, mi as u32)),
                std::collections::hash_map::Entry::Vacant(v) => {
                    v.insert((mi as u32, ci as u32));
                }
            }
        }
    }

    // Per module: records, then a depth-first order by same-module references.
    let per_module: Vec<Vec<ExportDecl>> =
        slean_base::concurrency::par_map(infos.len(), |mi| -> Result<Vec<ExportDecl>> {
            let cs = &infos[mi];
            let mi = mi as u32;
            let kernel = cs;
            let local_index: FxHashMap<NameId, usize> = cs
                .iter()
                .enumerate()
                .filter(|(ci, c)| owner.get(&c.name()) == Some(&(mi, *ci as u32)))
                .map(|(ci, c)| (c.name(), ci))
                .collect();
            let mut unit_of: Vec<usize> = vec![usize::MAX; cs.len()];
            let mut units: Vec<Unit> = Vec::new();
            // Inductive blocks, keyed by their first type, and as the module's constants come to them: of several that
            // aren't whole the first is named, whatever the table's order is (spec 010 FR81).
            let mut blocks: FxHashMap<NameId, usize> = FxHashMap::default();
            let mut in_order: Vec<(NameId, usize)> = Vec::new();
            for (ci, k) in kernel.iter().enumerate() {
                if local_index.get(&k.name()) != Some(&ci) {
                    continue; // a duplicate (of another module's constant, or of this one's)
                }
                let block_key = match k {
                    decl::ConstantInfo::Induct(v) => v.all.first().copied(),
                    decl::ConstantInfo::Ctor(v) => match local_index.get(&v.induct) {
                        Some(&i) => match &kernel[i] {
                            decl::ConstantInfo::Induct(t) => t.all.first().copied(),
                            _ => None,
                        },
                        None => {
                            return Err(corrupt(format!(
                                "constructor {} without its inductive type in the module",
                                store.name_to_string(k.name())
                            )));
                        }
                    },
                    decl::ConstantInfo::Rec(v) => v.all.first().copied(),
                    _ => None,
                };
                let of_a_block = matches!(
                    k,
                    decl::ConstantInfo::Induct(_)
                        | decl::ConstantInfo::Ctor(_)
                        | decl::ConstantInfo::Rec(_)
                );
                if of_a_block && block_key.is_none() {
                    let name = store.name_to_string(k.name());
                    return Err(corrupt(format!("{name} is of no inductive block")));
                }
                match block_key {
                    Some(key) => {
                        let u = *blocks.entry(key).or_insert_with(|| {
                            units.push(Unit {
                                members: Vec::new(),
                                decl: ExportDecl::Inductive {
                                    types: Vec::new(),
                                    ctors: Vec::new(),
                                    recs: Vec::new(),
                                },
                            });
                            in_order.push((key, units.len() - 1));
                            units.len() - 1
                        });
                        units[u].members.push(ci);
                        unit_of[ci] = u;
                    }
                    None => {
                        units.push(Unit {
                            members: vec![ci],
                            decl: ExportDecl::Constant(k.clone()),
                        });
                        unit_of[ci] = units.len() - 1;
                    }
                }
            }
            // Fill the blocks in the kernel's order: types as in `all`, constructors type by
            // type, recursors `T.rec` for each type then the nested `rec_i`.
            for &(key, u) in &in_order {
                let member_ids = units[u].members.clone();
                let ExportDecl::Inductive { types, ctors, recs } = &mut units[u].decl else {
                    unreachable!()
                };
                let mut members: Vec<&decl::ConstantInfo> =
                    member_ids.iter().map(|&ci| &kernel[ci]).collect();
                let all = members
                    .iter()
                    .find_map(|m| match m {
                        decl::ConstantInfo::Induct(v) => Some(v.all.clone()),
                        _ => None,
                    })
                    .ok_or_else(|| {
                        corrupt(format!(
                            "recursor of {} without its inductive block in the module",
                            store.name_to_string(key)
                        ))
                    })?;
                let pos = |n: NameId| all.iter().position(|&a| a == n).unwrap_or(usize::MAX);
                members.sort_by_key(|m| (pos(m.name()), m.name().0));
                for t in &all {
                    let Some(decl::ConstantInfo::Induct(v)) =
                        members.iter().find(|m| m.name() == *t).copied()
                    else {
                        return Err(corrupt(format!(
                            "inductive block of {} lacks {}",
                            store.name_to_string(key),
                            store.name_to_string(*t)
                        )));
                    };
                    types.push(v.clone());
                }
                for t in types.iter() {
                    for c in &t.ctors {
                        let Some(decl::ConstantInfo::Ctor(v)) =
                            members.iter().find(|m| m.name() == *c).copied()
                        else {
                            return Err(corrupt(format!(
                                "inductive {} lacks constructor {}",
                                store.name_to_string(t.cval.name),
                                store.name_to_string(*c)
                            )));
                        };
                        ctors.push(v.clone());
                    }
                }
                let mut rs: Vec<&decl::RecursorVal> = members
                    .iter()
                    .filter_map(|m| match m {
                        decl::ConstantInfo::Rec(r) => Some(r),
                        _ => None,
                    })
                    .collect();
                // `T.rec` in the order of `all`, then `rec_1`, `rec_2`, ... by number.
                let rec_rank = |r: &decl::RecursorVal| -> (usize, u64) {
                    let NameView::Str(of, last) = store.name_view(r.cval.name) else {
                        return (1, u64::MAX);
                    };
                    let last = store.str(last);
                    if last == "rec"
                        && let Some(i) = all.iter().position(|&t| t == of)
                    {
                        return (0, i as u64);
                    }
                    let k = last.strip_prefix("rec_").and_then(|k| k.parse().ok());
                    (1, k.unwrap_or(u64::MAX))
                };
                rs.sort_by_key(|r| rec_rank(r));
                recs.extend(rs.into_iter().cloned());
                // (no member of the block is left out of its record: what the block's lists don't
                // name, nobody would check)
                let mut held: FxHashSet<NameId> = FxHashSet::default();
                held.extend(types.iter().map(|t| t.cval.name));
                held.extend(ctors.iter().map(|c| c.cval.name));
                held.extend(recs.iter().map(|r| r.cval.name));
                if let Some(m) = members.iter().find(|m| !held.contains(&m.name())) {
                    let of =
                        "is not among the types and constructors that its inductive block names";
                    let name = store.name_to_string(m.name());
                    return Err(corrupt(format!("{name} {of}")));
                }
            }
            // Same-module references of each unit.
            let mut visited = FxHashSet::default();
            let mut deps: Vec<Vec<usize>> = Vec::with_capacity(units.len());
            for unit in &units {
                let mut refs = FxHashSet::default();
                // (a safe constant that names itself is a circle)
                let has_its_own = matches!(unit.decl, ExportDecl::Inductive { .. });
                let has_its_own = has_its_own || !replayed(&unit.decl);
                let mut own: FxHashSet<NameId> = FxHashSet::default();
                for &ci in &unit.members {
                    // (a theorem's value left out is no term)
                    for e in kernel[ci].exprs().filter(|&e| e != ExprId::NONE) {
                        collect_consts(store, e, &mut visited, &mut refs);
                    }
                    outside_refs(mi, ci, &mut refs);
                    own.extend(has_its_own.then(|| kernel[ci].name()));
                    // Members of an unsafe or partial mutual block see each other. (A safe definition's `all` says nothing of what
                    // it may name: a program writes there what it likes.)
                    if let decl::ConstantInfo::Defn(d) = &kernel[ci]
                        && d.safety != decl::DefinitionSafety::Safe
                    {
                        own.extend(d.all.iter().copied());
                    }
                }
                visited.clear();
                let mut ds: Vec<usize> = refs
                    .iter()
                    .filter(|n| !own.contains(n))
                    .filter_map(|n| local_index.get(n))
                    .map(|&ci| unit_of[ci])
                    .filter(|&d| d != usize::MAX)
                    .collect();
                ds.sort_unstable();
                ds.dedup();
                deps.push(ds);
            }
            // Checking a member of an unsafe or partial mutual block may unfold the other members,
            // so each member needs what any member refers to.
            let mut groups: FxHashMap<NameId, Vec<usize>> = FxHashMap::default();
            for (u, unit) in units.iter().enumerate() {
                if let ExportDecl::Constant(decl::ConstantInfo::Defn(d)) = &unit.decl
                    && d.safety != decl::DefinitionSafety::Safe
                    && d.all.len() > 1
                {
                    groups.entry(d.all[0]).or_default().push(u);
                }
            }
            for members in groups.values() {
                let mut union: Vec<usize> = members
                    .iter()
                    .flat_map(|&u| deps[u].iter().copied())
                    .filter(|d| !members.contains(d))
                    .collect();
                union.sort_unstable();
                union.dedup();
                for &u in members {
                    deps[u] = union.clone();
                }
            }
            // Depth-first post-order (iterative), starting from units in module order.
            let mut state = vec![0u8; units.len()]; // 0 new, 1 open, 2 done
            let mut order = Vec::with_capacity(units.len());
            for start in 0..units.len() {
                if state[start] != 0 {
                    continue;
                }
                let mut stack = vec![(start, 0usize)];
                state[start] = 1;
                while let Some((u, i)) = stack.last_mut() {
                    if *i < deps[*u].len() {
                        let d = deps[*u][*i];
                        *i += 1;
                        match state[d] {
                            0 => {
                                state[d] = 1;
                                stack.push((d, 0));
                            }
                            1 if has_order(mi) && replayed(&units[d].decl) => {
                                return Err(corrupt(format!(
                                    "reference cycle through {}",
                                    store.name_to_string(kernel[units[d].members[0]].name())
                                )));
                            }
                            _ => {}
                        }
                    } else {
                        state[*u] = 2;
                        order.push(*u);
                        stack.pop();
                    }
                }
            }
            let mut units: Vec<Option<Unit>> = units.into_iter().map(Some).collect();
            Ok(order
                .into_iter()
                .map(|u| units[u].take().expect("each unit once").decl)
                .collect())
        })
        .into_iter()
        .collect::<Result<_>>()?;

    let mut decls = Vec::new();
    let mut module_of = Vec::new();
    for (mi, mut ds) in per_module.into_iter().enumerate() {
        // Quotient constants: `Quot` first (they come from one module, whose order puts their
        // dependencies before them, but the kernel wants `Quot` before the other three).
        order_quot(&mut ds);
        module_of.extend(std::iter::repeat_n(mi as u32, ds.len()));
        decls.extend(ds);
    }
    Ok(OrderedDecls {
        decls,
        module_of,
        duplicates,
    })
}

/// Move `Quot` right before the first of `Quot.mk`, `Quot.lift`, `Quot.ind`.
fn order_quot(decls: &mut [ExportDecl]) {
    let is_quot = |d: &ExportDecl, k: decl::QuotKind| matches!(d, ExportDecl::Constant(decl::ConstantInfo::Quot(q)) if q.kind == k);
    let Some(ty) = decls.iter().position(|d| is_quot(d, decl::QuotKind::Type)) else {
        return;
    };
    let first = decls.iter().position(|d| {
        matches!(d, ExportDecl::Constant(decl::ConstantInfo::Quot(q)) if q.kind != decl::QuotKind::Type)
    });
    if let Some(f) = first
        && f < ty
    {
        decls[f..=ty].rotate_right(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_term::TermsMut as _;

    /// spec 010 FR81: of a module's inductive blocks that aren't whole, the message names the one that its constants come
    /// to first, whatever a table's order is.
    #[test]
    fn of_two_blocks_that_are_not_whole_the_first_is_named() {
        let store = Store::new();
        let (a, b) = {
            let mut st = store.builder();
            let ty = st.mk_sort(slean_term::LevelId::ZERO);
            let mut rec = |of: &str| {
                let of = st.mk_name_from_dotted(of);
                let word = st.intern_str("rec");
                decl::ConstantInfo::Rec(decl::RecursorVal {
                    cval: decl::ConstantVal {
                        name: st.intern_name(NameView::Str(of, word)),
                        level_params: Vec::new(),
                        ty,
                    },
                    all: vec![of],
                    num_params: 0,
                    num_indices: 0,
                    num_motives: 1,
                    num_minors: 0,
                    rules: Vec::new(),
                    k: false,
                    is_unsafe: false,
                })
            };
            (rec("A"), rec("B"))
        };
        let store = store.freeze();
        let said = |cs: [&decl::ConstantInfo; 2]| {
            let module = vec![cs.map(Clone::clone).to_vec()];
            match order_decls(&store, &module, &|_, _, _| {}, &|_| true) {
                Ok(_) => "right".to_string(),
                Err(e) => e.to_string(),
            }
        };
        for (cs, first) in [([&a, &b], "recursor of A"), ([&b, &a], "recursor of B")] {
            let e = said(cs);
            assert!(
                e.contains(first) && e.contains("without its inductive block"),
                "{e}"
            );
        }
    }

    /// spec 014 FR16: a circle is found whatever a safe definition says of its block: `d := p` with `p := d` is one, also where
    /// `d` has `p` in its `all`, and so is `d := d`. Unsafe and partial definitions may name themselves and one another.
    #[test]
    fn a_safe_definition_has_no_block() {
        use slean_term::TermsMut;
        let store = Store::new();
        let mut b = store.builder();
        let ty = b.mk_sort(slean_term::LevelId::ZERO);
        let [d, p] = ["d", "p"].map(|n| b.mk_name_from_dotted(n));
        let [is_d, is_p] = [d, p].map(|n| b.mk_const(n, slean_term::LevelsId::EMPTY));
        let defn = |name, value, safety| {
            decl::ConstantInfo::Defn(decl::DefinitionVal {
                cval: decl::ConstantVal {
                    name,
                    level_params: Vec::new(),
                    ty,
                },
                value,
                hints: decl::ReducibilityHints::Opaque,
                safety,
                all: vec![d, p],
            })
        };
        let store = store.freeze();
        let is_right = |module: Vec<decl::ConstantInfo>| {
            order_decls(&store, &[module], &|_, _, _| {}, &|_| true).is_ok()
        };
        use decl::DefinitionSafety::{Partial, Safe, Unsafe};
        assert!(!is_right(vec![defn(d, is_p, Safe), defn(p, is_d, Safe)]));
        assert!(is_right(vec![defn(d, is_p, Unsafe), defn(p, is_d, Unsafe)]));
        // One that names itself, and two that name one another and are of no common block.
        assert!(!is_right(vec![defn(d, is_d, Safe)]));
        for safety in [Unsafe, Partial] {
            let alone = |name, value| match defn(name, value, safety) {
                decl::ConstantInfo::Defn(mut of) => {
                    of.all = vec![name];
                    decl::ConstantInfo::Defn(of)
                }
                _ => unreachable!("a definition"),
            };
            assert!(is_right(vec![alone(d, is_d)]));
            assert!(is_right(vec![alone(d, is_p), alone(p, is_d)]));
        }
    }

    /// spec 014 FR16: `order_quot` must only reorder within the module that declares the quotient
    /// constants; rotating across modules desynchronizes `decls` and `module_of`.
    #[test]
    fn order_quot_stays_within_module_and_preserves_module_of() {
        let store = Store::new();
        let mut b = store.builder();
        let prop = b.mk_sort(slean_term::LevelId::ZERO);
        let [q_mk, q_ty, boom, other] =
            ["Quot.mk", "Quot", "boom", "other"].map(|n| b.mk_name_from_dotted(n));
        let quot = |name, kind| {
            decl::ConstantInfo::Quot(decl::QuotVal {
                cval: decl::ConstantVal {
                    name,
                    level_params: Vec::new(),
                    ty: prop,
                },
                kind,
            })
        };
        let thm = |name| {
            decl::ConstantInfo::Thm(decl::TheoremVal {
                cval: decl::ConstantVal {
                    name,
                    level_params: Vec::new(),
                    ty: prop,
                },
                value: prop,
                all: vec![name],
            })
        };
        let store = store.freeze();

        // Cross-module: `Quot.mk` in module 0, `boom` in module 1, `other` in module 2,
        // `Quot` in module 3. Every declaration must keep its owning module in `module_of`.
        let modules = [
            vec![quot(q_mk, decl::QuotKind::Ctor)],
            vec![thm(boom)],
            vec![thm(other)],
            vec![quot(q_ty, decl::QuotKind::Type)],
        ];
        let ordered = order_decls(&store, &modules, &|_, _, _| {}, &|_| true).unwrap();
        let got: Vec<(NameId, u32)> = ordered
            .decls
            .iter()
            .zip(&ordered.module_of)
            .map(|(d, &m)| match d {
                ExportDecl::Constant(c) => (c.name(), m),
                _ => panic!("unexpected export decl"),
            })
            .collect();
        assert_eq!(got, vec![(q_mk, 0), (boom, 1), (other, 2), (q_ty, 3)]);

        // Intra-module: `Quot` still moves before `Quot.mk` within the same module.
        let same_module = [vec![
            quot(q_mk, decl::QuotKind::Ctor),
            quot(q_ty, decl::QuotKind::Type),
        ]];
        let ordered = order_decls(&store, &same_module, &|_, _, _| {}, &|_| true).unwrap();
        let names: Vec<(NameId, u32)> = ordered
            .decls
            .iter()
            .zip(&ordered.module_of)
            .map(|(d, &m)| match d {
                ExportDecl::Constant(c) => (c.name(), m),
                _ => panic!("unexpected export decl"),
            })
            .collect();
        assert_eq!(names, vec![(q_ty, 0), (q_mk, 0)]);
    }
}
