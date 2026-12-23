//! The declarations of an import closure as kernel input: every constant decoded into one
//! slean-term store, grouped into declaration records (inductive blocks with their
//! constructors and recursors, quotient constants one by one) and ordered so that each
//! record refers only to constants of earlier records, like a lean4export export.
//!
//! Modules come in Lean's import order; inside a module, records are ordered depth-first
//! by references, because a module's `constants` array is in hash-map order, not in
//! declaration order.

use crate::closure::ClosureModule;
use crate::decode::{self, ConstantInfo as OCI, Decoder};
use crate::error::{Result, corrupt};
use crate::image::Ptr;
use crate::term::TermsSink;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_term::decl::{self, ExportDecl};
use slean_term::{ExprId, ExprView, Frozen, NameId, NameView, Store, Terms};

type CI = OCI<NameId, ExprId>;

fn small(v: u64, what: &str) -> Result<u32> {
    u32::try_from(v).map_err(|_| corrupt(format!("{what} {v} exceeds 32 bits")))
}

fn cval(cv: &decode::ConstantVal<NameId, ExprId>) -> decl::ConstantVal {
    decl::ConstantVal {
        name: cv.name,
        level_params: cv.level_params.clone(),
        ty: cv.ty,
    }
}

/// Convert a decoded constant to the kernel's representation.
pub fn to_kernel(c: &CI) -> Result<decl::ConstantInfo> {
    use decl::ConstantInfo as K;
    Ok(match c {
        OCI::Axiom { cv, is_unsafe } => K::Axiom(decl::AxiomVal {
            cval: cval(cv),
            is_unsafe: *is_unsafe,
        }),
        OCI::Defn {
            cv,
            value,
            hints,
            safety,
            all,
        } => K::Defn(decl::DefinitionVal {
            cval: cval(cv),
            value: *value,
            hints: match hints {
                decode::ReducibilityHints::Opaque => decl::ReducibilityHints::Opaque,
                decode::ReducibilityHints::Abbrev => decl::ReducibilityHints::Abbrev,
                decode::ReducibilityHints::Regular(h) => decl::ReducibilityHints::Regular(*h),
            },
            safety: match safety {
                decode::DefinitionSafety::Unsafe => decl::DefinitionSafety::Unsafe,
                decode::DefinitionSafety::Safe => decl::DefinitionSafety::Safe,
                decode::DefinitionSafety::Partial => decl::DefinitionSafety::Partial,
            },
            all: all.clone(),
        }),
        OCI::Thm { cv, value, all } => K::Thm(decl::TheoremVal {
            cval: cval(cv),
            value: *value,
            all: all.clone(),
        }),
        OCI::Opaque {
            cv,
            value,
            is_unsafe,
            all,
        } => K::Opaque(decl::OpaqueVal {
            cval: cval(cv),
            value: *value,
            is_unsafe: *is_unsafe,
            all: all.clone(),
        }),
        OCI::Quot { cv, kind } => K::Quot(decl::QuotVal {
            cval: cval(cv),
            kind: match kind {
                decode::QuotKind::Type => decl::QuotKind::Type,
                decode::QuotKind::Ctor => decl::QuotKind::Ctor,
                decode::QuotKind::Lift => decl::QuotKind::Lift,
                decode::QuotKind::Ind => decl::QuotKind::Ind,
            },
        }),
        OCI::Induct {
            cv,
            num_params,
            num_indices,
            all,
            ctors,
            num_nested,
            is_rec,
            is_unsafe,
            is_reflexive,
        } => K::Induct(decl::InductiveVal {
            cval: cval(cv),
            num_params: small(*num_params, "numParams")?,
            num_indices: small(*num_indices, "numIndices")?,
            all: all.clone(),
            ctors: ctors.clone(),
            num_nested: small(*num_nested, "numNested")?,
            is_rec: *is_rec,
            is_unsafe: *is_unsafe,
            is_reflexive: *is_reflexive,
        }),
        OCI::Ctor {
            cv,
            induct,
            cidx,
            num_params,
            num_fields,
            is_unsafe,
        } => K::Ctor(decl::ConstructorVal {
            cval: cval(cv),
            induct: *induct,
            cidx: small(*cidx, "cidx")?,
            num_params: small(*num_params, "numParams")?,
            num_fields: small(*num_fields, "numFields")?,
            is_unsafe: *is_unsafe,
        }),
        OCI::Rec {
            cv,
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
            is_unsafe,
        } => K::Rec(decl::RecursorVal {
            cval: cval(cv),
            all: all.clone(),
            num_params: small(*num_params, "numParams")?,
            num_indices: small(*num_indices, "numIndices")?,
            num_motives: small(*num_motives, "numMotives")?,
            num_minors: small(*num_minors, "numMinors")?,
            rules: rules
                .iter()
                .map(|r| {
                    Ok(decl::RecursorRule {
                        ctor: r.ctor,
                        nfields: small(r.nfields, "nfields")?,
                        rhs: r.rhs,
                    })
                })
                .collect::<Result<_>>()?,
            k: *k,
            is_unsafe: *is_unsafe,
        }),
    })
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

/// The terms of a kernel constant that are in the store (not a theorem value left out:
/// `ExprId::NONE`).
fn exprs_of(c: &decl::ConstantInfo, out: &mut Vec<ExprId>) {
    out.push(c.cval().ty);
    if let Some(v) = c.value()
        && v != ExprId::NONE
    {
        out.push(v);
    }
    if let decl::ConstantInfo::Rec(r) = c {
        out.extend(r.rules.iter().map(|x| x.rhs));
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
    let decoded: Vec<Vec<CI>> = slean_base::concurrency::par_map_init_with_mem(
        closure.len(),
        0,
        || store.builder(),
        |b, mi| -> Result<Vec<CI>> {
            let m = &closure[mi];
            let mut sink = TermsSink(b);
            let mut dec = Decoder::new(&m.image, &mut sink);
            (m.data.constants.iter())
                .map(|&c| dec.constant(c).map_err(|e| e.in_file(&m.path)))
                .collect()
        },
    )
    .into_iter()
    .collect::<Result<_>>()?;
    let infos: Vec<Vec<decl::ConstantInfo>> =
        slean_base::concurrency::par_map(decoded.len(), |k| {
            decoded[k].iter().map(to_kernel).collect::<Result<_>>()
        })
        .into_iter()
        .collect::<Result<_>>()?;
    Ok(ClosureInfos {
        store: store.freeze(),
        infos,
        proofs: vec![Vec::new(); closure.len()],
        proof_refs: vec![FxHashMap::default(); closure.len()],
    })
}

/// [`closure_infos`] with every theorem's proof left out of the store ([`ClosureInfos::proofs`]),
/// but those of the theorems whose name several constants of the closure declare: their copies
/// keep their proofs, so that a caller can compare them.
pub fn closure_infos_lazy(closure: &[ClosureModule]) -> Result<ClosureInfos> {
    let store = Store::new();
    store.reserve_exprs(lazy_exprs_estimate(closure));
    closure_infos_lazy_in(store, closure, &FxHashSet::default())
}

/// What [`closure_infos_lazy`] reserves for the expressions of `closure` (as in
/// `closure_infos`: an over-estimate, now without most proofs), for a caller of
/// [`closure_infos_lazy_in`].
pub fn lazy_exprs_estimate(closure: &[ClosureModule]) -> u32 {
    let bytes: usize = closure
        .iter()
        .flat_map(|m| m.image.parts())
        .map(|p| p.len())
        .sum();
    u32::try_from(bytes / 32).unwrap_or(u32::MAX)
}

/// [`closure_infos_lazy`] into `store`, which may hold terms already (spec 014 FR16: the
/// constants of a package pack's modules of the same closure, decoded first, leanchecker's fast
/// path); `declared_elsewhere` names the constants declared outside `closure`, whose copies here
/// keep their proofs as those of a name several modules of `closure` declare.
pub fn closure_infos_lazy_in(
    store: Store,
    closure: &[ClosureModule],
    declared_elsewhere: &FxHashSet<NameId>,
) -> Result<ClosureInfos> {
    #[allow(clippy::type_complexity)]
    // spec 010 FR58: on the threads the process's budget lends as the decoding gains from them.
    let mut decoded: Vec<(Vec<CI>, Vec<(u32, Ptr)>)> =
        slean_base::concurrency::par_map_init_with_mem(
            closure.len(),
            0,
            || store.builder(),
            |b, mi| -> Result<(Vec<CI>, Vec<(u32, Ptr)>)> {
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
                    cs.push(ci);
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
            *seen.entry(*c.name()).or_insert(0) += 1;
        }
    }
    let shared: FxHashSet<NameId> = seen
        .into_iter()
        .filter(|&(n, k)| k > 1 || declared_elsewhere.contains(&n))
        .map(|(n, _)| n)
        .collect();
    // The shared names' copies get their proofs; the other proofs, the constants they refer to
    // (for `order_decls`).
    let cells: Vec<slean_base::sync::Mutex<(Vec<CI>, Vec<(u32, Ptr)>)>> =
        std::mem::take(&mut decoded)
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
                    if !shared.contains(c.name()) {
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
                    if let OCI::Thm { value, .. } = c {
                        *value = proof;
                    }
                }
                *left_out = kept;
                Ok(refs)
            },
        )
        .into_iter()
        .collect::<Result<_>>()?;
    let decoded: Vec<(Vec<CI>, Vec<(u32, Ptr)>)> = cells
        .into_iter()
        .map(|c| c.into_inner().unwrap_or_else(|e| e.into_inner()))
        .collect();
    let store = store.freeze();
    let infos: Vec<Vec<decl::ConstantInfo>> =
        slean_base::concurrency::par_map(decoded.len(), |k| {
            let (cs, left_out) = &decoded[k];
            let mut ks: Vec<decl::ConstantInfo> =
                cs.iter().map(to_kernel).collect::<Result<_>>()?;
            for &(i, _) in left_out {
                if let decl::ConstantInfo::Thm(t) = &mut ks[i as usize] {
                    t.value = ExprId::NONE;
                }
            }
            Ok(ks)
        })
        .into_iter()
        .collect::<Result<_>>()?;
    let proofs = decoded.into_iter().map(|(_, p)| p).collect();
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

/// Groups the constants of the modules (`infos[m]`: module `m`'s, modules in import order)
/// into declaration records (inductive blocks with their constructors and recursors, quotient
/// constants one by one), in an order where each refers only to earlier ones: modules in
/// order, each module's records depth-first by references. The constants' terms are in
/// `store`, except a theorem value that is `ExprId::NONE` (a proof left in its `.olean` file,
/// spec 014 FR26): `outside_refs(m, i, out)` adds to `out` the constants the terms of
/// constant `i` of module `m` that are not in `store` refer to.
pub fn order_decls(
    store: &Frozen,
    infos: &[Vec<decl::ConstantInfo>],
    outside_refs: &(dyn Fn(u32, usize, &mut FxHashSet<NameId>) + Sync),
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
            let mut exprs = Vec::new();
            for (u, unit) in units.iter().enumerate() {
                let mut refs = FxHashSet::default();
                let mut own: FxHashSet<NameId> = FxHashSet::default();
                for &ci in &unit.members {
                    exprs.clear();
                    exprs_of(&kernel[ci], &mut exprs);
                    for &e in &exprs {
                        collect_consts(store, e, &mut visited, &mut refs);
                    }
                    outside_refs(mi, ci, &mut refs);
                    own.insert(kernel[ci].name());
                    // Members of an unsafe or partial mutual block see each other.
                    if let decl::ConstantInfo::Defn(d) = &kernel[ci] {
                        own.extend(d.all.iter().copied());
                    }
                }
                visited.clear();
                let mut ds: Vec<usize> = refs
                    .iter()
                    .filter(|n| !own.contains(n))
                    .filter_map(|n| local_index.get(n))
                    .map(|&ci| unit_of[ci])
                    .filter(|&d| d != u && d != usize::MAX)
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
                            1 => {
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
    for (mi, ds) in per_module.into_iter().enumerate() {
        module_of.extend(std::iter::repeat_n(mi as u32, ds.len()));
        decls.extend(ds);
    }
    // Quotient constants: `Quot` first (they come from one module, whose order puts their
    // dependencies before them, but the kernel wants `Quot` before the other three).
    order_quot(&mut decls);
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
            match order_decls(&store, &module, &|_, _, _| {}) {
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
}
