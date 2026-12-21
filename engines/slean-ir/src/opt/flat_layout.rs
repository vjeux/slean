//! Heap-layout optimizations for executable AOT modules:
//!
//! - **Part 3A (`flatten_nested_structs`):** Inlines flat non-recursive scalar sub-structs
//!   (`size == 0, usize == 0, 1 <= ssize <= 127`, e.g. `Vec3`) directly into their enclosing
//!   closed-world single-constructor parent structs (e.g. `Particle { pos: Vec3, vel: Vec3, mass }`),
//!   emitting pure standard Lean IR (`Ctor`/`Proj`/`SProj`/`SSet`) with updated offsets and zero
//!   changes to `types.rs` or Cranelift lowering.
//! - **Part 3B (`flatten_monomorphic_arrays`):** Specializes closed-world monomorphic `Array T`
//!   whose element type `T` has a flat scalar struct shape (`1 <= ssize <= 127` bytes — including
//!   structs flattened by Part 3A!) onto contiguous `lean_sarray_object` storage (`m_tag = 248`,
//!   `m_other = elem_size`, `m_size` at `+8`, `m_capacity` at `+16`, inline contiguous elements at
//!   `+24`, O(1) free in `lean_free_object`). Combines structural IR shape inference with
//!   `JitEnv::facts` (`DeclFacts::param_elem` / `ret_elem`, spec 047 FR8).

#![forbid(unsafe_code)]

use crate::code::{FxMap, FxSet};
use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;

use crate::name::Name;
use crate::types::{
    Alt, Arg, CtorInfo, Decl, Expr, FnBody, Instr, IrType, JoinPointId, Terminal, VarId,
};

use super::{clone_decl, recompute_max_ids};

/// Flat scalar struct shape (`size == 0, usize == 0, 1 <= ssize <= 127`).
/// Combined with `DeclFacts::param_elem` / `ret_elem` (spec 047 FR8) in `flatten_monomorphic_arrays`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FlatStructShape {
    pub ctor: CtorInfo,
    /// Scalar fields `(byte_offset, IrType)` sorted ascending by `byte_offset`.
    pub fields: Vec<(u32, IrType)>,
}

impl FlatStructShape {
    pub fn elem_size(&self) -> u32 {
        self.ctor.ssize
    }

    pub fn max_align(&self) -> u32 {
        self.fields
            .iter()
            .map(|(_, t)| scalar_type_size(t))
            .max()
            .unwrap_or(1)
            .clamp(1, 8)
    }
}

/// Extension point for element-shape queries (implemented structurally on IR and enriched with
/// `JitEnv::facts` / `DeclFacts` from spec 047 FR8).
pub trait FlatShapeProvider {
    fn elem_shape(&self, fn_name: &Name, var: VarId) -> Option<&FlatStructShape>;
}

/// Side-table annotations consumed by `Translator` in `jit/mod.rs` for contiguous `lean_sarray_object`
/// array operations (zero changes to `types.rs` or `jit/ops.rs`).
#[derive(Clone, Debug, Default)]
pub struct FlatArrayAnnotations {
    /// `Vdecl(dest, _, Expr::Fap(..))` lowered as an inline contiguous `lean_sarray_object` op.
    pub ops: FxMap<VarId, FlatArrayOp>,
    /// Variables holding raw element pointers (`arr + 24 + idx * elem_size`, or `def + 8`) rather
    /// than `lean_object*` headers: `Expr::SProj(0, off, ptr)` loads directly from `[ptr + off]`.
    pub raw_sproj_ptrs: FxSet<VarId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FlatArrayOp {
    /// Allocate an empty `lean_sarray_object` with `m_other = elem_size` and capacity `args[0]`.
    /// `args = [cap : tobj]`.
    MkEmpty { elem_size: u32 },
    /// Push raw scalar fields directly into `lean_sarray_object` (`args = [arr, f0, f1, ...]`).
    Push {
        elem_size: u32,
        fields: Vec<(u32, IrType)>,
    },
    /// Compute raw element pointer `if idx < m_size { arr + 24 + idx * elem_size } else { def + 8 }`.
    /// `args = [arr, idx, def]`.
    ElemPtr {
        elem_size: u32,
        checked: bool,
        idx_is_usize: bool,
    },
    /// Materialize an owned `Ctor` copy of element `idx` from `lean_sarray_object` (fallback when
    /// the read element escapes as an `obj`). `args = [arr, idx, def]`.
    GetCtor {
        ctor: CtorInfo,
        fields: Vec<(u32, IrType)>,
        checked: bool,
        idx_is_usize: bool,
    },
    /// In-place (COW when shared) write of raw scalar fields at `idx` (`args = [arr, idx, f0, ...]`).
    Set {
        elem_size: u32,
        fields: Vec<(u32, IrType)>,
        checked: bool,
        idx_is_usize: bool,
    },
    /// In-place (COW when shared) swap of two raw `elem_size`-byte elements (`args = [arr, i, j]`).
    Swap { elem_size: u32, checked: bool },
}

/// Result of Part 3B (`flatten_monomorphic_arrays`).
#[derive(Default)]
pub struct FlatArrayPlan {
    /// Rewritten original functions (e.g. `runArrayVec3`, `spec_0._slean_loop`).
    pub rewritten: FxMap<Name, Decl>,
    /// Newly created `Linkage::Local` clones (`<f>._slean_flat`) preserving exported ABI.
    pub clones: Vec<Arc<Decl>>,
    /// Per-function side-table annotations for `Jit`.
    pub annotations: FxMap<Name, FlatArrayAnnotations>,
}

fn scalar_type_size(t: &IrType) -> u32 {
    match t {
        IrType::UInt8 => 1,
        IrType::UInt16 => 2,
        IrType::UInt32 | IrType::Float32 => 4,
        IrType::UInt64 | IrType::USize | IrType::Float => 8,
        _ => 0,
    }
}

fn align_up(v: u32, align: u32) -> u32 {
    let a = align.max(1);
    (v + a - 1) & !(a - 1)
}

fn is_flat_scalar_ctor(ci: &CtorInfo) -> bool {
    ci.cidx == 0 && ci.size == 0 && ci.usize == 0 && ci.ssize > 0 && ci.ssize <= 127
}

fn is_heap_boxed_scalar_ty(t: &IrType) -> bool {
    matches!(
        t,
        IrType::UInt64 | IrType::USize | IrType::Float | IrType::Float32
    )
}

fn boxed_scalar_shape(t: &IrType) -> Option<FlatStructShape> {
    let (label, ssize) = match t {
        IrType::UInt64 => ("_slean_boxed.UInt64", 8),
        IrType::USize => ("_slean_boxed.USize", 8),
        IrType::Float => ("_slean_boxed.Float", 8),
        IrType::Float32 => ("_slean_boxed.Float32", 4),
        _ => return None,
    };
    Some(FlatStructShape {
        ctor: CtorInfo {
            name: Name::from_dotted(label),
            cidx: 0,
            size: 0,
            usize: 0,
            ssize,
        },
        fields: vec![(0, t.clone())],
    })
}

fn is_tracked_container_ctor(ci: &CtorInfo) -> bool {
    let s = ci.name.to_string();
    (ci.cidx == 0 && ci.size == 2 && s.ends_with("Prod.mk"))
        || (ci.cidx == 0
            && ci.size == 1
            && (s.ends_with("EStateM.Result.ok") || s.ends_with("EST.Out.ok")))
}

fn is_array_op_name(f: &Name) -> bool {
    matches!(
        f.to_string().as_str(),
        "Array.emptyWithCapacity"
            | "Array.mkEmpty"
            | "Array.size"
            | "Array.push"
            | "Array.get!Internal"
            | "Array.get!InternalBorrowed"
            | "Array.getInternal"
            | "Array.getInternalBorrowed"
            | "Array.uget"
            | "Array.ugetBorrowed"
            | "Array.fget"
            | "Array.set!"
            | "Array.uset"
            | "Array.fset"
            | "Array.swap"
            | "Array.fswap"
            | "Array.swapIfInBounds"
    )
}

fn should_skip_fn(name: &Name) -> bool {
    name.last_str() == Some("_boxed")
}

/// Collects all flat scalar struct shapes (`size == 0, usize == 0, 1 <= ssize <= 127`) constructed
/// or projected anywhere in `decls`, plus which nullary module constants return each flat struct!
fn collect_flat_struct_shapes(
    decls: &[Arc<Decl>],
) -> (FxMap<Name, FlatStructShape>, FxMap<Name, FlatStructShape>) {
    let mut ctor_map: FxMap<Name, CtorInfo> = FxMap::default();
    let mut fields_by_ctor: FxMap<Name, BTreeMap<u32, IrType>> = FxMap::default();
    let mut const_returns_flat: FxMap<Name, Name> = FxMap::default();

    fn scan_body(
        b: &FnBody,
        var_ctor: &mut FxMap<VarId, Name>,
        ctor_map: &mut FxMap<Name, CtorInfo>,
        fields_by_ctor: &mut FxMap<Name, BTreeMap<u32, IrType>>,
    ) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, _, Expr::Ctor(ci, _)) if is_flat_scalar_ctor(ci) => {
                    ctor_map
                        .entry(ci.name.clone())
                        .or_insert_with(|| ci.clone());
                    var_ctor.insert(*x, ci.name.clone());
                }
                Instr::Vdecl(x, _, Expr::Box(bt, _)) if is_heap_boxed_scalar_ty(bt) => {
                    if let Some(sh) = boxed_scalar_shape(bt) {
                        ctor_map
                            .entry(sh.ctor.name.clone())
                            .or_insert_with(|| sh.ctor.clone());
                        fields_by_ctor
                            .entry(sh.ctor.name.clone())
                            .or_default()
                            .insert(0, bt.clone());
                        var_ctor.insert(*x, sh.ctor.name);
                    }
                }
                Instr::SSet(x, 0, off, _, ty) => {
                    if let Some(cn) = var_ctor.get(x)
                        && scalar_type_size(ty) > 0
                    {
                        fields_by_ctor
                            .entry(cn.clone())
                            .or_default()
                            .insert(*off, ty.clone());
                    }
                }
                Instr::Vdecl(_, ty, Expr::SProj(0, off, x)) => {
                    if let Some(cn) = var_ctor.get(x)
                        && scalar_type_size(ty) > 0
                    {
                        fields_by_ctor
                            .entry(cn.clone())
                            .or_default()
                            .insert(*off, ty.clone());
                    }
                }
                Instr::Jdecl(_, _, jb) => {
                    let mut jc = var_ctor.clone();
                    scan_body(jb, &mut jc, ctor_map, fields_by_ctor);
                }
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                let mut ac = var_ctor.clone();
                scan_body(a.body(), &mut ac, ctor_map, fields_by_ctor);
            }
        }
    }

    for d in decls {
        let Decl::Fdecl {
            name, params, body, ..
        } = &**d
        else {
            continue;
        };
        let mut vc = FxMap::default();
        scan_body(body, &mut vc, &mut ctor_map, &mut fields_by_ctor);
        if params.is_empty()
            && let Terminal::Ret(Arg::Var(rv)) = body.term
            && let Some(cn) = vc.get(&rv)
        {
            const_returns_flat.insert(name.clone(), cn.clone());
        }
    }

    // Propagate `const_returns_flat` across nullary constant alias hops
    // (e.g. `instInhabitedVec3.default._closed_1` -> `instInhabitedVec3.default` -> `instInhabitedVec3`).
    for _ in 0..4 {
        let mut changed = false;
        for d in decls {
            let Decl::Fdecl {
                name, params, body, ..
            } = &**d
            else {
                continue;
            };
            if !params.is_empty() || const_returns_flat.contains_key(name) {
                continue;
            }
            if let Terminal::Ret(Arg::Var(rv)) = body.term {
                for i in &body.instrs {
                    if let Instr::Vdecl(x, _, Expr::Fap(f, args)) = i
                        && *x == rv
                        && args.is_empty()
                        && let Some(cn) = const_returns_flat.get(f).cloned()
                    {
                        const_returns_flat.insert(name.clone(), cn);
                        changed = true;
                        break;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Verify field coverage: every flat shape must have non-empty, non-overlapping fields within
    // `0..ci.ssize`.
    let mut shapes: FxMap<Name, FlatStructShape> = FxMap::default();
    for (cn, ci) in ctor_map {
        let Some(fmap) = fields_by_ctor.get(&cn) else {
            continue;
        };
        let fields: Vec<(u32, IrType)> = fmap.iter().map(|(&o, t)| (o, t.clone())).collect();
        let valid = !fields.is_empty()
            && fields
                .iter()
                .all(|(o, t)| *o + scalar_type_size(t) <= ci.ssize)
            && fields
                .windows(2)
                .all(|w| w[0].0 + scalar_type_size(&w[0].1) <= w[1].0);
        if valid {
            shapes.insert(cn, FlatStructShape { ctor: ci, fields });
        }
    }

    let mut const_shapes: FxMap<Name, FlatStructShape> = FxMap::default();
    for (cname, cn) in const_returns_flat {
        if let Some(sh) = shapes.get(&cn) {
            const_shapes.insert(cname, sh.clone());
        }
    }

    (shapes, const_shapes)
}

// =================================================================================================
// Part 3A: Inline Nested Non-Recursive Structs (`Particle { pos: Vec3, vel: Vec3, mass }` -> 56 B!)
// =================================================================================================

#[derive(Clone, Debug)]
struct FlattenedOuterPlan {
    old_ctor: CtorInfo,
    new_ctor: CtorInfo,
    /// `old_obj_idx -> new_obj_idx` for object fields NOT inlined.
    kept_obj_map: FxMap<u32, u32>,
    /// `old_obj_idx -> (inline_byte_offset_in_new_scalar_payload, inner_shape)`.
    inlined_slots: FxMap<u32, (u32, FlatStructShape)>,
}

fn reachable_decl_names(decls: &[Arc<Decl>]) -> Option<FxSet<Name>> {
    let main_d = decls.iter().find(|d| d.name().last_str() == Some("main"))?;
    let by_name: FxMap<&Name, &Decl> = decls.iter().map(|d| (d.name(), &**d)).collect();
    let mut vis = FxSet::default();
    let mut q = VecDeque::new();
    vis.insert(main_d.name().clone());
    q.push_back(main_d.name().clone());
    let mut cs = Vec::new();
    while let Some(cur) = q.pop_front() {
        if let Some(Decl::Fdecl { body, .. }) = by_name.get(&cur) {
            cs.clear();
            body.callees(&mut cs);
            for c in cs.drain(..) {
                if by_name.contains_key(&c) && vis.insert(c.clone()) {
                    q.push_back(c);
                }
            }
        }
    }
    Some(vis)
}

/// Discovers and flattens closed-world nested non-recursive structs across all functions and
/// nullary constants of an executable module. Returns how many outer struct types were flattened.
pub fn flatten_nested_structs(funcs: &mut Vec<Arc<Decl>>, consts: &mut Vec<Arc<Decl>>) -> usize {
    let all_decls: Vec<Arc<Decl>> = funcs.iter().chain(consts.iter()).cloned().collect();
    let (flat_shapes, const_flat_shapes) = collect_flat_struct_shapes(&all_decls);
    if flat_shapes.is_empty() {
        return 0;
    }

    let local_names: FxSet<Name> = all_decls.iter().map(|d| d.name().clone()).collect();
    // When compiling an executable module (`main` present), restrict closed-world analysis to
    // decls reachable from `main` so unused compiler-generated wrappers (`Particle.mk`,
    // `Particle.ctorElim`, `._boxed`) do not poison live structs!
    let reachable = reachable_decl_names(&all_decls);
    let has_main = reachable.is_some();
    let is_live = |name: &Name| -> bool {
        !should_skip_fn(name) && reachable.as_ref().is_none_or(|r| r.contains(name))
    };
    let live_names: FxSet<Name> = all_decls
        .iter()
        .map(|d| d.name().clone())
        .filter(|n| is_live(n))
        .collect();

    // Collect every constructor name seen per inductive type across ALL decls in the module so
    // multi-constructor inductives (`Value.prim`/`Value.set`, `Prim.bool`/`Prim.int`, ...) are
    // never mistaken for single-constructor structures.
    let mut all_ctors_by_type: FxMap<Name, FxSet<Name>> = FxMap::default();
    fn record_nested_ctors(b: &FnBody, out: &mut FxMap<Name, FxSet<Name>>) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::Ctor(ci, _) | Expr::Reuse(_, ci, _, _)) => {
                    if let Some(ty) = ctor_inductive_name(&ci.name) {
                        out.entry(ty).or_default().insert(ci.name.clone());
                    }
                }
                Instr::Jdecl(_, _, jb) => record_nested_ctors(jb, out),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                if let Alt::Ctor(ci, _) = a
                    && let Some(ty) = ctor_inductive_name(&ci.name)
                {
                    out.entry(ty).or_default().insert(ci.name.clone());
                }
                record_nested_ctors(a.body(), out);
            }
        }
    }
    for d in &all_decls {
        if let Decl::Fdecl { body, .. } = &**d {
            record_nested_ctors(body, &mut all_ctors_by_type);
        }
    }
    // Only single-constructor `.mk` structures (with no sibling constructors seen) may be
    // treated as flat inner structs or flattened outer structs.
    let is_single_mk_struct = |ctor_name: &Name| -> bool {
        ctor_name.last_str() == Some("mk")
            && ctor_inductive_name(ctor_name).is_some_and(|ty| {
                all_ctors_by_type
                    .get(&ty)
                    .is_none_or(|cs| cs.len() == 1 && cs.contains(ctor_name))
            })
    };
    let flat_shapes: FxMap<Name, FlatStructShape> = flat_shapes
        .into_iter()
        .filter(|(k, _)| is_single_mk_struct(k))
        .collect();
    let const_flat_shapes: FxMap<Name, FlatStructShape> = const_flat_shapes
        .into_iter()
        .filter(|(_, sh)| flat_shapes.contains_key(&sh.ctor.name))
        .collect();
    if flat_shapes.is_empty() {
        return 0;
    }

    // Step 1: Scan every `Ctor(outer, args)` with `cidx == 0, size > 0, usize == 0` across all
    // live decls, recording which object slots ALWAYS receive the exact same `FlatStructShape`.
    // Also detect any multi-ctor type (`cidx != 0` or `Case` with `cidx != 0`), `Reset`/`Reuse`,
    // wrapper/container storage (`Ctor`/`Reuse`/`Set`), closure capture (`Pap`/`Ap`), or
    // external escape of an `Outer` value.
    let mut outer_ctors: FxMap<Name, CtorInfo> = FxMap::default();
    let mut slot_shapes: FxMap<Name, Vec<Option<Option<Name>>>> = FxMap::default(); // None=unseen, Some(Some(inner))=unique, Some(None)=conflict
    let mut disqualified: FxSet<Name> = FxSet::default();

    // First identify `Outer` nullary constants too (e.g. `instInhabitedParticle.default`).
    let mut const_returns_outer: FxMap<Name, Name> = FxMap::default();

    // Helper: track `var -> flat_inner_name` and `var -> outer_name` inside each decl.
    for d in &all_decls {
        let Decl::Fdecl {
            name, params, body, ..
        } = &**d
        else {
            continue;
        };
        if !is_live(name) {
            continue;
        }
        let mut var_flat: FxMap<VarId, Name> = FxMap::default();
        let mut var_outer: FxMap<VarId, Name> = FxMap::default();

        #[allow(clippy::too_many_arguments)]
        fn scan_outer(
            b: &FnBody,
            fn_name: &Name,
            has_main: bool,
            flat_shapes: &FxMap<Name, FlatStructShape>,
            const_flat_shapes: &FxMap<Name, FlatStructShape>,
            all_ctors_by_type: &FxMap<Name, FxSet<Name>>,
            live_names: &FxSet<Name>,
            var_flat: &mut FxMap<VarId, Name>,
            var_outer: &mut FxMap<VarId, Name>,
            outer_ctors: &mut FxMap<Name, CtorInfo>,
            slot_shapes: &mut FxMap<Name, Vec<Option<Option<Name>>>>,
            disqualified: &mut FxSet<Name>,
        ) {
            let disq_args =
                |args: &[Arg], var_outer: &FxMap<VarId, Name>, disqualified: &mut FxSet<Name>| {
                    for a in args {
                        if let Arg::Var(v) = a
                            && let Some(on) = var_outer.get(v)
                        {
                            disqualified.insert(on.clone());
                        }
                    }
                };
            for i in &b.instrs {
                match i {
                    Instr::Vdecl(x, _, Expr::Ctor(ci, args)) => {
                        // Storing an `Outer` inside ANY constructor (e.g. `Except.ok`, `List.cons`)
                        // hides its layout behind a container and escapes the closed world!
                        disq_args(args, var_outer, disqualified);
                        let is_mk_single = ci.name.last_str() == Some("mk")
                            && ctor_inductive_name(&ci.name).is_some_and(|ty| {
                                all_ctors_by_type
                                    .get(&ty)
                                    .is_none_or(|cs| cs.len() == 1 && cs.contains(&ci.name))
                            });
                        if is_flat_scalar_ctor(ci) && flat_shapes.contains_key(&ci.name) {
                            var_flat.insert(*x, ci.name.clone());
                        } else if is_mk_single
                            && ci.cidx == 0
                            && ci.size > 0
                            && ci.usize == 0
                            && ci.name.to_string() != "Prod.mk"
                            && !ci.name.to_string().starts_with("Std.Legacy.Range")
                        {
                            // Candidate outer struct!
                            if let Some(prev) = outer_ctors.get(&ci.name) {
                                if prev.size != ci.size || prev.ssize != ci.ssize {
                                    disqualified.insert(ci.name.clone());
                                }
                            } else {
                                outer_ctors.insert(ci.name.clone(), ci.clone());
                                slot_shapes.insert(ci.name.clone(), vec![None; ci.size as usize]);
                            }
                            if let Some(slots) = slot_shapes.get_mut(&ci.name) {
                                for (k, a) in args.iter().enumerate() {
                                    let got = match a {
                                        Arg::Var(v) => var_flat.get(v).cloned(),
                                        Arg::Erased => None,
                                    };
                                    if k < slots.len() {
                                        slots[k] = match (&slots[k], got) {
                                            (None, Some(inn)) => Some(Some(inn)),
                                            (Some(Some(prev)), Some(inn)) if *prev == inn => {
                                                Some(Some(inn))
                                            }
                                            _ => Some(None),
                                        };
                                    }
                                }
                            }
                            var_outer.insert(*x, ci.name.clone());
                        } else if ci.cidx != 0 {
                            disqualified.insert(ci.name.clone());
                        }
                    }
                    Instr::Vdecl(x, _, Expr::Fap(f, args)) => {
                        if args.is_empty()
                            && let Some(sh) = const_flat_shapes.get(f)
                        {
                            var_flat.insert(*x, sh.ctor.name.clone());
                        } else if !live_names.contains(f) && !is_array_op_name(f) {
                            // External or non-live call: any `Outer` passed in escapes!
                            disq_args(args, var_outer, disqualified);
                        }
                    }
                    Instr::Vdecl(_, _, Expr::Pap(_, args)) => {
                        disq_args(args, var_outer, disqualified);
                    }
                    Instr::Vdecl(_, _, Expr::Ap(f, args)) => {
                        if let Some(on) = var_outer.get(f) {
                            disqualified.insert(on.clone());
                        }
                        disq_args(args, var_outer, disqualified);
                    }
                    Instr::Vdecl(_, _, Expr::Reset(_, p)) => {
                        if let Some(on) = var_outer.get(p) {
                            disqualified.insert(on.clone());
                        }
                    }
                    Instr::Vdecl(_, _, Expr::Reuse(p, _, _, args)) => {
                        if let Some(on) = var_outer.get(p) {
                            disqualified.insert(on.clone());
                        }
                        disq_args(args, var_outer, disqualified);
                    }
                    Instr::Set(x, _, a) => {
                        if let Some(on) = var_outer.get(x) {
                            disqualified.insert(on.clone());
                        }
                        if let Arg::Var(v) = a
                            && let Some(on) = var_outer.get(v)
                        {
                            disqualified.insert(on.clone());
                        }
                    }
                    Instr::Jdecl(_, _, jb) => {
                        let mut jf = var_flat.clone();
                        let mut jo = var_outer.clone();
                        scan_outer(
                            jb,
                            fn_name,
                            has_main,
                            flat_shapes,
                            const_flat_shapes,
                            all_ctors_by_type,
                            live_names,
                            &mut jf,
                            &mut jo,
                            outer_ctors,
                            slot_shapes,
                            disqualified,
                        );
                    }
                    _ => {}
                }
            }
            match &b.term {
                Terminal::Case { x, alts, .. } => {
                    if let Some(on) = var_outer.get(x)
                        && (alts.len() > 1
                            || alts
                                .iter()
                                .any(|a| !matches!(a, Alt::Ctor(ci, _) if ci.cidx == 0 && ci.name == *on)))
                    {
                        disqualified.insert(on.clone());
                    }
                    for a in alts {
                        let mut af = var_flat.clone();
                        let mut ao = var_outer.clone();
                        scan_outer(
                            a.body(),
                            fn_name,
                            has_main,
                            flat_shapes,
                            const_flat_shapes,
                            all_ctors_by_type,
                            live_names,
                            &mut af,
                            &mut ao,
                            outer_ctors,
                            slot_shapes,
                            disqualified,
                        );
                    }
                }
                Terminal::Ret(Arg::Var(rv)) if !has_main || fn_name.last_str() == Some("main") => {
                    if let Some(on) = var_outer.get(rv) {
                        disqualified.insert(on.clone());
                    }
                }
                _ => {}
            }
        }

        scan_outer(
            body,
            name,
            has_main,
            &flat_shapes,
            &const_flat_shapes,
            &all_ctors_by_type,
            &live_names,
            &mut var_flat,
            &mut var_outer,
            &mut outer_ctors,
            &mut slot_shapes,
            &mut disqualified,
        );
        if has_main
            && params.is_empty()
            && let Terminal::Ret(Arg::Var(rv)) = body.term
            && let Some(on) = var_outer.get(&rv)
        {
            const_returns_outer.insert(name.clone(), on.clone());
        }
    }
    let _ = local_names;

    // Propagate `const_returns_outer` across nullary constant alias hops
    // (e.g. `instInhabitedParticle.default._closed_0` -> `instInhabitedParticle.default`).
    for _ in 0..4 {
        let mut changed = false;
        for d in &all_decls {
            let Decl::Fdecl {
                name, params, body, ..
            } = &**d
            else {
                continue;
            };
            if !params.is_empty() || const_returns_outer.contains_key(name) {
                continue;
            }
            if let Terminal::Ret(Arg::Var(rv)) = body.term {
                for i in &body.instrs {
                    if let Instr::Vdecl(x, _, Expr::Fap(f, args)) = i
                        && *x == rv
                        && args.is_empty()
                        && let Some(on) = const_returns_outer.get(f).cloned()
                    {
                        const_returns_outer.insert(name.clone(), on);
                        changed = true;
                        break;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Step 2: Build `FlattenedOuterPlan` for every qualifying outer struct!
    let mut plans: FxMap<Name, FlattenedOuterPlan> = FxMap::default();
    for (oname, oci) in &outer_ctors {
        if disqualified.contains(oname) {
            continue;
        }
        let Some(slots) = slot_shapes.get(oname) else {
            continue;
        };
        // Require `oname` to be a type defined/constructed in this module whose `ssize` after
        // inlining stays <= 127 bytes (so it also composes cleanly with Part 3B flat arrays!).
        let mut inlined: Vec<(u32, FlatStructShape)> = Vec::new();
        let mut kept: Vec<u32> = Vec::new();
        for (k, s) in slots.iter().enumerate() {
            if let Some(Some(inn_name)) = s
                && let Some(sh) = flat_shapes.get(inn_name)
                && *inn_name != *oname
            {
                inlined.push((k as u32, sh.clone()));
            } else {
                kept.push(k as u32);
            }
        }
        if inlined.is_empty() {
            continue;
        }
        let mut cur_off = oci.ssize;
        let mut inlined_slots = FxMap::default();
        for (old_k, sh) in inlined {
            cur_off = align_up(cur_off, sh.max_align());
            inlined_slots.insert(old_k, (cur_off, sh.clone()));
            cur_off += sh.elem_size();
        }
        if cur_off > 127 {
            continue;
        }
        let mut kept_obj_map = FxMap::default();
        for (new_k, old_k) in kept.iter().enumerate() {
            kept_obj_map.insert(*old_k, new_k as u32);
        }
        let mut new_ctor = oci.clone();
        new_ctor.size = kept.len() as u32;
        new_ctor.ssize = cur_off;
        plans.insert(
            oname.clone(),
            FlattenedOuterPlan {
                old_ctor: oci.clone(),
                new_ctor,
                kept_obj_map,
                inlined_slots,
            },
        );
    }

    if plans.is_empty() {
        return 0;
    }

    // Step 3: Verify across ALL decls (including `Array.get!*` returning `Outer` via default
    // constant!) that every variable holding a planned `Outer` can be unambiguously identified and
    // rewritten, and that no `Outer` is accessed via `Reset`/`Reuse` or passed to an unknown extern.
    // Identify every `(decl_name, var_id) -> outer_name` via a small module-wide fixpoint!
    let mut fn_outer_vars: FxMap<Name, FxMap<VarId, Name>> = FxMap::default();
    let mut fn_param_outer: FxMap<Name, Vec<Option<Name>>> = FxMap::default();
    let mut fn_ret_outer: FxMap<Name, Option<Name>> = FxMap::default();
    let mut fn_param_arr_outer: FxMap<Name, Vec<Option<Name>>> = FxMap::default();
    let mut fn_ret_arr_outer: FxMap<Name, Option<Name>> = FxMap::default();
    for d in &all_decls {
        if let Decl::Fdecl { name, params, .. } = &**d {
            fn_param_outer.insert(name.clone(), vec![None; params.len()]);
            fn_ret_outer.insert(name.clone(), None);
            fn_param_arr_outer.insert(name.clone(), vec![None; params.len()]);
            fn_ret_arr_outer.insert(name.clone(), None);
        }
    }

    // Seed `const_returns_outer` for nullary constants.
    for (cname, oname) in &const_returns_outer {
        if plans.contains_key(oname) {
            fn_ret_outer.insert(cname.clone(), Some(oname.clone()));
        }
    }

    // Propagate `outer_name` through `Ctor`, `Array.get!*` (using `def` arg!), `Fap`, `Jdecl`/`Jmp`,
    // `Prod`/`Proj` across 6 rounds until fixpoint.
    let mut array_elem_outer: FxMap<(Name, VarId), Name> = FxMap::default();
    for _round in 0..6 {
        let mut changed = false;
        for d in &all_decls {
            let Decl::Fdecl {
                name, params, body, ..
            } = &**d
            else {
                continue;
            };
            if !is_live(name) {
                continue;
            }
            let mut vmap = fn_outer_vars.remove(name).unwrap_or_default();
            if let Some(pouts) = fn_param_outer.get(name) {
                for (p, po) in params.iter().zip(pouts) {
                    if let Some(on) = po
                        && vmap.insert(p.x, on.clone()).is_none()
                    {
                        changed = true;
                    }
                }
            }
            if let Some(paouts) = fn_param_arr_outer.get(name) {
                for (p, po) in params.iter().zip(paouts) {
                    if let Some(on) = po
                        && array_elem_outer
                            .insert((name.clone(), p.x), on.clone())
                            .is_none()
                    {
                        changed = true;
                    }
                }
            }
            let empty_jp: FxMap<JoinPointId, Vec<VarId>> = FxMap::default();
            propagate_outer_vars(
                name,
                body,
                has_main,
                &live_names,
                &plans,
                &const_returns_outer,
                &empty_jp,
                &mut vmap,
                &mut array_elem_outer,
                &mut fn_param_outer,
                &mut fn_ret_outer,
                &mut fn_param_arr_outer,
                &mut fn_ret_arr_outer,
                &mut disqualified,
                &mut changed,
            );
            fn_outer_vars.insert(name.clone(), vmap);
        }
        if !changed {
            break;
        }
    }

    // Step 3b: Strict closed-world agreement & escape verification!
    // Every call site to a local `fn_param_outer[f][idx]` / `fn_param_arr_outer[f][idx]`, every
    // `Jmp` to a `Jdecl` param in `vmap` / `array_elem_outer` (across nested `Case` arms), every
    // `Ret` of `fn_ret_outer[f]` / `fn_ret_arr_outer[f]`, every `Array` op on `array_elem_outer`,
    // and every escape into `Ctor`/`Reuse`/`Set`/`Pap`/`Ap`/external `Fap`/`Case` must agree 100%,
    // or `on` is disqualified!
    let empty_jp: FxMap<JoinPointId, Vec<VarId>> = FxMap::default();
    for d in &all_decls {
        let Decl::Fdecl { name, body, .. } = &**d else {
            continue;
        };
        if !is_live(name) {
            // If any non-live (exported/boxed) decl references a nullary constant returning `on`,
            // `on` escapes through that constant!
            let mut cs = Vec::new();
            body.callees(&mut cs);
            for c in cs {
                if let Some(on) = const_returns_outer.get(&c) {
                    disqualified.insert(on.clone());
                }
            }
            continue;
        }
        let empty = FxMap::default();
        let vmap = fn_outer_vars.get(name).unwrap_or(&empty);
        verify_outer_closed_world(
            name,
            body,
            has_main,
            &live_names,
            &empty_jp,
            vmap,
            &array_elem_outer,
            &fn_param_outer,
            &fn_ret_outer,
            &fn_param_arr_outer,
            &fn_ret_arr_outer,
            &mut disqualified,
        );
    }

    plans.retain(|k, _| !disqualified.contains(k));
    if plans.is_empty() {
        return 0;
    }

    slean_base::logln!(
        "jit",
        "flat-layout nested structs: {:?}",
        plans
            .values()
            .map(|p| format!(
                "{} (size {}->{}, ssize {}->{})",
                p.old_ctor.name,
                p.old_ctor.size,
                p.new_ctor.size,
                p.old_ctor.ssize,
                p.new_ctor.ssize
            ))
            .collect::<Vec<_>>()
    );

    // Step 4: Rewrite every `Decl` in `funcs` and `consts`!
    let rewrite_list = |list: &mut Vec<Arc<Decl>>| {
        for d in list.iter_mut() {
            let Decl::Fdecl {
                name,
                params,
                ty,
                body,
                info,
            } = &**d
            else {
                continue;
            };
            if should_skip_fn(name) {
                continue;
            }
            let Some(vmap) = fn_outer_vars.get(name) else {
                continue;
            };
            if vmap.is_empty() {
                continue;
            }
            let (mut next_var, _) = recompute_max_ids(params, body);
            let mut inlined_projs: FxMap<VarId, InlinedProjInfo> = FxMap::default();
            let mut local_inners: FxMap<VarId, LocalInnerCtor> = FxMap::default();
            let rewritten = rewrite_nested_body(
                body,
                vmap,
                &plans,
                &flat_shapes,
                &mut inlined_projs,
                &mut local_inners,
                &mut next_var,
            );
            let cleaned = cleanup_dead_flat_inners(rewritten);
            let (mv, mj) = recompute_max_ids(params, &cleaned);
            let mut new_info = info.clone();
            new_info.max_var = mv;
            new_info.max_jp = mj;
            *d = Arc::new(Decl::Fdecl {
                name: name.clone(),
                params: params.clone(),
                ty: ty.clone(),
                body: cleaned,
                info: new_info,
            });
        }
    };

    rewrite_list(funcs);
    rewrite_list(consts);

    plans.len()
}

#[allow(clippy::too_many_arguments)]
fn propagate_outer_vars(
    fn_name: &Name,
    b: &FnBody,
    has_main: bool,
    live_names: &FxSet<Name>,
    plans: &FxMap<Name, FlattenedOuterPlan>,
    const_returns_outer: &FxMap<Name, Name>,
    outer_jp_params: &FxMap<JoinPointId, Vec<VarId>>,
    vmap: &mut FxMap<VarId, Name>,
    array_elem_outer: &mut FxMap<(Name, VarId), Name>,
    fn_param_outer: &mut FxMap<Name, Vec<Option<Name>>>,
    fn_ret_outer: &mut FxMap<Name, Option<Name>>,
    fn_param_arr_outer: &mut FxMap<Name, Vec<Option<Name>>>,
    fn_ret_arr_outer: &mut FxMap<Name, Option<Name>>,
    disqualified: &mut FxSet<Name>,
    changed: &mut bool,
) {
    let mut jp_params = outer_jp_params.clone();
    for i in &b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) => {
                propagate_outer_vars(
                    fn_name,
                    jb,
                    has_main,
                    live_names,
                    plans,
                    const_returns_outer,
                    &jp_params,
                    vmap,
                    array_elem_outer,
                    fn_param_outer,
                    fn_ret_outer,
                    fn_param_arr_outer,
                    fn_ret_arr_outer,
                    disqualified,
                    changed,
                );
                jp_params.insert(*j, ps.iter().map(|p| p.x).collect());
            }
            Instr::Vdecl(x, _, Expr::Ctor(ci, args)) => {
                // Storing an `Outer` (or an array of `Outer`) inside ANY constructor escapes!
                for a in args {
                    if let Arg::Var(av) = a {
                        if let Some(on) = vmap.get(av) {
                            disqualified.insert(on.clone());
                        }
                        if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *av)) {
                            disqualified.insert(on.clone());
                        }
                    }
                }
                if plans.contains_key(&ci.name) && vmap.insert(*x, ci.name.clone()).is_none() {
                    *changed = true;
                }
            }
            Instr::Vdecl(x, _, Expr::Fap(f, args)) => {
                let fs = f.to_string();
                if args.is_empty()
                    && let Some(on) = const_returns_outer.get(f)
                    && plans.contains_key(on)
                {
                    if vmap.insert(*x, on.clone()).is_none() {
                        *changed = true;
                    }
                } else if matches!(
                    fs.as_str(),
                    "Array.get!Internal" | "Array.get!InternalBorrowed"
                ) && args.len() >= 4
                {
                    // `Array.get!Internal* ◾ def arr idx`: `args[1]` is `def`!
                    if let Arg::Var(def_v) = args[1]
                        && let Some(on) = vmap.get(&def_v).cloned()
                    {
                        if vmap.insert(*x, on.clone()).is_none() {
                            *changed = true;
                        }
                        if let Arg::Var(arr_v) = args[2]
                            && array_elem_outer
                                .insert((fn_name.clone(), arr_v), on)
                                .is_none()
                        {
                            *changed = true;
                        }
                    }
                } else if matches!(fs.as_str(), "Array.uget" | "Array.fget") && args.len() >= 3 {
                    if let Arg::Var(arr_v) = args[1]
                        && let Some(on) = array_elem_outer.get(&(fn_name.clone(), arr_v)).cloned()
                        && vmap.insert(*x, on).is_none()
                    {
                        *changed = true;
                    }
                } else if matches!(
                    fs.as_str(),
                    "Array.push" | "Array.set" | "Array.uset" | "Array.fset" | "Array.set!"
                ) && args.len() >= 3
                {
                    let elem_idx = if fs == "Array.push" { 2 } else { 3 };
                    if let Arg::Var(arr_v) = args[1]
                        && let Some(Arg::Var(elem_v)) = args.get(elem_idx)
                        && let Some(on) = vmap.get(elem_v).cloned()
                    {
                        if array_elem_outer
                            .insert((fn_name.clone(), arr_v), on.clone())
                            .is_none()
                        {
                            *changed = true;
                        }
                        if array_elem_outer.insert((fn_name.clone(), *x), on).is_none() {
                            *changed = true;
                        }
                    } else if let Arg::Var(arr_v) = args[1]
                        && let Some(on) = array_elem_outer.get(&(fn_name.clone(), arr_v)).cloned()
                    {
                        if array_elem_outer.insert((fn_name.clone(), *x), on).is_none() {
                            *changed = true;
                        }
                    }
                } else if live_names.contains(f)
                    && let Some(pouts) = fn_param_outer.get_mut(f)
                {
                    for (idx, a) in args.iter().enumerate() {
                        if let Arg::Var(av) = a
                            && let Some(on) = vmap.get(av)
                            && idx < pouts.len()
                        {
                            match &pouts[idx] {
                                None => {
                                    pouts[idx] = Some(on.clone());
                                    *changed = true;
                                }
                                Some(prev) if prev != on => {
                                    disqualified.insert(prev.clone());
                                    disqualified.insert(on.clone());
                                }
                                _ => {}
                            }
                        }
                    }
                    if let Some(Some(ron)) = fn_ret_outer.get(f)
                        && vmap.insert(*x, ron.clone()).is_none()
                    {
                        *changed = true;
                    }
                    if let Some(paouts) = fn_param_arr_outer.get_mut(f) {
                        for (idx, a) in args.iter().enumerate() {
                            if let Arg::Var(av) = a
                                && let Some(on) = array_elem_outer.get(&(fn_name.clone(), *av))
                                && idx < paouts.len()
                            {
                                match &paouts[idx] {
                                    None => {
                                        paouts[idx] = Some(on.clone());
                                        *changed = true;
                                    }
                                    Some(prev) if prev != on => {
                                        disqualified.insert(prev.clone());
                                        disqualified.insert(on.clone());
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    if let Some(Some(raon)) = fn_ret_arr_outer.get(f)
                        && array_elem_outer
                            .insert((fn_name.clone(), *x), raon.clone())
                            .is_none()
                    {
                        *changed = true;
                    }
                } else if !matches!(fs.as_str(), "Array.size" | "Array.isEmpty") {
                    // Only pure read-only metadata ops (`Array.size`, `Array.isEmpty`) are safe
                    // without explicit tracking; any other unhandled `Array.*` or external call
                    // disqualifies `Outer` values and `array_elem_outer` arrays passed to it!
                    for a in args {
                        if let Arg::Var(av) = a {
                            if let Some(on) = vmap.get(av) {
                                disqualified.insert(on.clone());
                            }
                            if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *av)) {
                                disqualified.insert(on.clone());
                            }
                        }
                    }
                }
            }
            Instr::Vdecl(_, _, Expr::Pap(_, args)) => {
                for a in args {
                    if let Arg::Var(av) = a {
                        if let Some(on) = vmap.get(av) {
                            disqualified.insert(on.clone());
                        }
                        if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *av)) {
                            disqualified.insert(on.clone());
                        }
                    }
                }
            }
            Instr::Vdecl(_, _, Expr::Ap(f, args)) => {
                if let Some(on) = vmap.get(f) {
                    disqualified.insert(on.clone());
                }
                if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *f)) {
                    disqualified.insert(on.clone());
                }
                for a in args {
                    if let Arg::Var(av) = a {
                        if let Some(on) = vmap.get(av) {
                            disqualified.insert(on.clone());
                        }
                        if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *av)) {
                            disqualified.insert(on.clone());
                        }
                    }
                }
            }
            Instr::Vdecl(_, _, Expr::Reset(_, p)) => {
                if let Some(on) = vmap.get(p) {
                    disqualified.insert(on.clone());
                }
                if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *p)) {
                    disqualified.insert(on.clone());
                }
            }
            Instr::Vdecl(_, _, Expr::Reuse(p, _, _, args)) => {
                if let Some(on) = vmap.get(p) {
                    disqualified.insert(on.clone());
                }
                if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *p)) {
                    disqualified.insert(on.clone());
                }
                for a in args {
                    if let Arg::Var(av) = a {
                        if let Some(on) = vmap.get(av) {
                            disqualified.insert(on.clone());
                        }
                        if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *av)) {
                            disqualified.insert(on.clone());
                        }
                    }
                }
            }
            Instr::Set(x, _, a) => {
                if let Some(on) = vmap.get(x) {
                    disqualified.insert(on.clone());
                }
                if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *x)) {
                    disqualified.insert(on.clone());
                }
                if let Arg::Var(av) = a {
                    if let Some(on) = vmap.get(av) {
                        disqualified.insert(on.clone());
                    }
                    if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *av)) {
                        disqualified.insert(on.clone());
                    }
                }
            }
            _ => {}
        }
    }
    match &b.term {
        Terminal::Ret(Arg::Var(rv)) => {
            if !has_main || fn_name.last_str() == Some("main") {
                if let Some(on) = vmap.get(rv) {
                    disqualified.insert(on.clone());
                }
                if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *rv)) {
                    disqualified.insert(on.clone());
                }
            } else {
                if let Some(on) = vmap.get(rv)
                    && let Some(slot) = fn_ret_outer.get_mut(fn_name)
                {
                    match slot {
                        None => {
                            *slot = Some(on.clone());
                            *changed = true;
                        }
                        Some(prev) if prev != on => {
                            disqualified.insert(prev.clone());
                            disqualified.insert(on.clone());
                        }
                        _ => {}
                    }
                }
                if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *rv))
                    && let Some(slot) = fn_ret_arr_outer.get_mut(fn_name)
                {
                    match slot {
                        None => {
                            *slot = Some(on.clone());
                            *changed = true;
                        }
                        Some(prev) if prev != on => {
                            disqualified.insert(prev.clone());
                            disqualified.insert(on.clone());
                        }
                        _ => {}
                    }
                }
            }
        }
        Terminal::Jmp(j, args) => {
            if let Some(ps) = jp_params.get(j) {
                for (&px, a) in ps.iter().zip(args.iter()) {
                    if let Arg::Var(av) = a {
                        if let Some(on) = vmap.get(av).cloned() {
                            match vmap.get(&px) {
                                None => {
                                    vmap.insert(px, on);
                                    *changed = true;
                                }
                                Some(prev) if *prev != on => {
                                    disqualified.insert(prev.clone());
                                    disqualified.insert(on);
                                }
                                _ => {}
                            }
                        }
                        if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *av)).cloned()
                            && array_elem_outer.insert((fn_name.clone(), px), on).is_none()
                        {
                            *changed = true;
                        }
                    }
                }
            }
        }
        Terminal::Case { x, alts, .. } => {
            if let Some(on) = vmap.get(x)
                && (alts.len() > 1
                    || alts
                        .iter()
                        .any(|a| !matches!(a, Alt::Ctor(ci, _) if ci.cidx == 0 && ci.name == *on)))
            {
                disqualified.insert(on.clone());
            }
            if let Some(on) = array_elem_outer.get(&(fn_name.clone(), *x)) {
                disqualified.insert(on.clone());
            }
            for a in alts {
                propagate_outer_vars(
                    fn_name,
                    a.body(),
                    has_main,
                    live_names,
                    plans,
                    const_returns_outer,
                    &jp_params,
                    vmap,
                    array_elem_outer,
                    fn_param_outer,
                    fn_ret_outer,
                    fn_param_arr_outer,
                    fn_ret_arr_outer,
                    disqualified,
                    changed,
                );
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_outer_closed_world(
    fn_name: &Name,
    b: &FnBody,
    has_main: bool,
    live_names: &FxSet<Name>,
    outer_jp_params: &FxMap<JoinPointId, Vec<VarId>>,
    vmap: &FxMap<VarId, Name>,
    array_elem_outer: &FxMap<(Name, VarId), Name>,
    fn_param_outer: &FxMap<Name, Vec<Option<Name>>>,
    fn_ret_outer: &FxMap<Name, Option<Name>>,
    fn_param_arr_outer: &FxMap<Name, Vec<Option<Name>>>,
    fn_ret_arr_outer: &FxMap<Name, Option<Name>>,
    disqualified: &mut FxSet<Name>,
) {
    let mut jp_params = outer_jp_params.clone();
    for i in &b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) => {
                verify_outer_closed_world(
                    fn_name,
                    jb,
                    has_main,
                    live_names,
                    &jp_params,
                    vmap,
                    array_elem_outer,
                    fn_param_outer,
                    fn_ret_outer,
                    fn_param_arr_outer,
                    fn_ret_arr_outer,
                    disqualified,
                );
                jp_params.insert(*j, ps.iter().map(|p| p.x).collect());
            }
            Instr::Vdecl(x, _, Expr::Fap(f, args)) => {
                let fs = f.to_string();
                if matches!(
                    fs.as_str(),
                    "Array.get!Internal" | "Array.get!InternalBorrowed"
                ) && args.len() >= 4
                {
                    let def_on = match args[1] {
                        Arg::Var(dv) => vmap.get(&dv),
                        Arg::Erased => None,
                    };
                    let arr_on = match args[2] {
                        Arg::Var(av) => array_elem_outer.get(&(fn_name.clone(), av)),
                        Arg::Erased => None,
                    };
                    let res_on = vmap.get(x);
                    if def_on != arr_on || def_on != res_on {
                        for on in [def_on, arr_on, res_on].into_iter().flatten() {
                            disqualified.insert(on.clone());
                        }
                    }
                } else if matches!(
                    fs.as_str(),
                    "Array.push" | "Array.set" | "Array.uset" | "Array.fset" | "Array.set!"
                ) && args.len() >= 3
                {
                    let elem_idx = if fs == "Array.push" { 2 } else { 3 };
                    if let Arg::Var(arr_v) = args[1]
                        && let Some(on) = array_elem_outer.get(&(fn_name.clone(), arr_v))
                    {
                        let ok = args.get(elem_idx).and_then(|a| match a {
                            Arg::Var(ev) => vmap.get(ev),
                            Arg::Erased => None,
                        }) == Some(on);
                        if !ok {
                            disqualified.insert(on.clone());
                        }
                    }
                } else if matches!(fs.as_str(), "Array.uget" | "Array.fget") && args.len() >= 3 {
                    if let Arg::Var(arr_v) = args[1]
                        && let Some(on) = array_elem_outer.get(&(fn_name.clone(), arr_v))
                        && vmap.get(x) != Some(on)
                    {
                        disqualified.insert(on.clone());
                    }
                } else if live_names.contains(f) {
                    if let Some(pouts) = fn_param_outer.get(f) {
                        for (idx, a) in args.iter().enumerate() {
                            let expected = pouts.get(idx).and_then(|o| o.as_ref());
                            let actual = match a {
                                Arg::Var(av) => vmap.get(av),
                                Arg::Erased => None,
                            };
                            if expected != actual {
                                if let Some(on) = expected {
                                    disqualified.insert(on.clone());
                                }
                                if let Some(on) = actual {
                                    disqualified.insert(on.clone());
                                }
                            }
                        }
                    }
                    if let Some(paouts) = fn_param_arr_outer.get(f) {
                        for (idx, a) in args.iter().enumerate() {
                            let expected = paouts.get(idx).and_then(|o| o.as_ref());
                            let actual = match a {
                                Arg::Var(av) => array_elem_outer.get(&(fn_name.clone(), *av)),
                                Arg::Erased => None,
                            };
                            if expected != actual {
                                if let Some(on) = expected {
                                    disqualified.insert(on.clone());
                                }
                                if let Some(on) = actual {
                                    disqualified.insert(on.clone());
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    match &b.term {
        Terminal::Ret(a) => {
            let expected = fn_ret_outer.get(fn_name).and_then(|o| o.as_ref());
            let actual = match a {
                Arg::Var(rv) => vmap.get(rv),
                Arg::Erased => None,
            };
            if (!has_main || fn_name.last_str() == Some("main"))
                && let Some(on) = actual
            {
                disqualified.insert(on.clone());
            } else if expected != actual {
                if let Some(on) = expected {
                    disqualified.insert(on.clone());
                }
                if let Some(on) = actual {
                    disqualified.insert(on.clone());
                }
            }
            let arr_expected = fn_ret_arr_outer.get(fn_name).and_then(|o| o.as_ref());
            let arr_actual = match a {
                Arg::Var(rv) => array_elem_outer.get(&(fn_name.clone(), *rv)),
                Arg::Erased => None,
            };
            if (!has_main || fn_name.last_str() == Some("main"))
                && let Some(on) = arr_actual
            {
                disqualified.insert(on.clone());
            } else if arr_expected != arr_actual {
                if let Some(on) = arr_expected {
                    disqualified.insert(on.clone());
                }
                if let Some(on) = arr_actual {
                    disqualified.insert(on.clone());
                }
            }
        }
        Terminal::Jmp(j, args) => {
            if let Some(ps) = jp_params.get(j) {
                for (&px, a) in ps.iter().zip(args.iter()) {
                    let expected = vmap.get(&px);
                    let actual = match a {
                        Arg::Var(av) => vmap.get(av),
                        Arg::Erased => None,
                    };
                    if expected != actual {
                        if let Some(on) = expected {
                            disqualified.insert(on.clone());
                        }
                        if let Some(on) = actual {
                            disqualified.insert(on.clone());
                        }
                    }
                    let arr_expected = array_elem_outer.get(&(fn_name.clone(), px));
                    let arr_actual = match a {
                        Arg::Var(av) => array_elem_outer.get(&(fn_name.clone(), *av)),
                        Arg::Erased => None,
                    };
                    if arr_expected != arr_actual {
                        if let Some(on) = arr_expected {
                            disqualified.insert(on.clone());
                        }
                        if let Some(on) = arr_actual {
                            disqualified.insert(on.clone());
                        }
                    }
                }
            }
        }
        Terminal::Case { alts, .. } => {
            for a in alts {
                verify_outer_closed_world(
                    fn_name,
                    a.body(),
                    has_main,
                    live_names,
                    &jp_params,
                    vmap,
                    array_elem_outer,
                    fn_param_outer,
                    fn_ret_outer,
                    fn_param_arr_outer,
                    fn_ret_arr_outer,
                    disqualified,
                );
            }
        }
        _ => {}
    }
}

#[derive(Clone)]
struct InlinedProjInfo {
    outer_var: VarId,
    outer_new_size: u32,
    base_off: u32,
    shape: FlatStructShape,
    materialized: Option<VarId>,
}

#[derive(Clone)]
struct LocalInnerCtor {
    ctor_name: Name,
    field_vals: FxMap<u32, VarId>,
}

fn materialize_inlined_inner(
    info: &mut InlinedProjInfo,
    next_var: &mut u32,
    out: &mut Vec<Instr>,
) -> VarId {
    if let Some(mv) = info.materialized {
        return mv;
    }
    *next_var += 1;
    let mv = *next_var;
    out.push(Instr::Vdecl(
        mv,
        IrType::Object,
        Expr::Ctor(info.shape.ctor.clone(), Vec::new()),
    ));
    for (foff, fty) in &info.shape.fields {
        *next_var += 1;
        let sv = *next_var;
        out.push(Instr::Vdecl(
            sv,
            fty.clone(),
            Expr::SProj(info.outer_new_size, info.base_off + *foff, info.outer_var),
        ));
        out.push(Instr::SSet(mv, 0, *foff, sv, fty.clone()));
    }
    info.materialized = Some(mv);
    mv
}

fn rewrite_nested_body(
    b: &FnBody,
    vmap: &FxMap<VarId, Name>,
    plans: &FxMap<Name, FlattenedOuterPlan>,
    flat_shapes: &FxMap<Name, FlatStructShape>,
    inlined_projs: &mut FxMap<VarId, InlinedProjInfo>,
    local_inners: &mut FxMap<VarId, LocalInnerCtor>,
    next_var: &mut u32,
) -> FnBody {
    let mut out = Vec::with_capacity(b.instrs.len() + 8);

    let ensure_real = |v: VarId,
                       inlined_projs: &mut FxMap<VarId, InlinedProjInfo>,
                       next_var: &mut u32,
                       out: &mut Vec<Instr>|
     -> VarId {
        if let Some(info) = inlined_projs.get_mut(&v) {
            materialize_inlined_inner(info, next_var, out)
        } else {
            v
        }
    };

    for i in &b.instrs {
        match i {
            Instr::Vdecl(x, ty, Expr::Ctor(ci, args)) => {
                if is_flat_scalar_ctor(ci) && flat_shapes.contains_key(&ci.name) {
                    local_inners.insert(
                        *x,
                        LocalInnerCtor {
                            ctor_name: ci.name.clone(),
                            field_vals: FxMap::default(),
                        },
                    );
                    out.push(Instr::Vdecl(
                        *x,
                        ty.clone(),
                        Expr::Ctor(ci.clone(), args.clone()),
                    ));
                    continue;
                }
                if let Some(plan) = plans.get(&ci.name) {
                    let mut kept_args = Vec::with_capacity(plan.new_ctor.size as usize);
                    let mut inline_copies: Vec<(u32, FlatStructShape, Arg)> = Vec::new();
                    for (k, a) in args.iter().enumerate() {
                        let ku = k as u32;
                        if let Some((base_off, sh)) = plan.inlined_slots.get(&ku) {
                            inline_copies.push((*base_off, sh.clone(), a.clone()));
                        } else {
                            let ra = match a {
                                Arg::Var(v) => {
                                    Arg::Var(ensure_real(*v, inlined_projs, next_var, &mut out))
                                }
                                Arg::Erased => Arg::Erased,
                            };
                            kept_args.push(ra);
                        }
                    }
                    out.push(Instr::Vdecl(
                        *x,
                        ty.clone(),
                        Expr::Ctor(plan.new_ctor.clone(), kept_args),
                    ));
                    for (base_off, sh, a) in inline_copies {
                        let Arg::Var(iv) = a else { continue };
                        if let Some(li) = local_inners.get(&iv)
                            && li.ctor_name == sh.ctor.name
                            && sh.fields.iter().all(|(o, _)| li.field_vals.contains_key(o))
                        {
                            // Direct scalar forwarding — avoids reading back from `iv` so `iv`'s
                            // `Ctor` becomes dead and eliminated!
                            for (foff, fty) in &sh.fields {
                                let fv = li.field_vals[foff];
                                out.push(Instr::SSet(
                                    *x,
                                    plan.new_ctor.size,
                                    base_off + *foff,
                                    fv,
                                    fty.clone(),
                                ));
                            }
                            out.push(Instr::Dec {
                                x: iv,
                                n: 1,
                                check: true,
                                persistent: true,
                            });
                        } else if let Some(ip) = inlined_projs.get(&iv).cloned() {
                            for (foff, fty) in &sh.fields {
                                *next_var += 1;
                                let sv = *next_var;
                                out.push(Instr::Vdecl(
                                    sv,
                                    fty.clone(),
                                    Expr::SProj(
                                        ip.outer_new_size,
                                        ip.base_off + *foff,
                                        ip.outer_var,
                                    ),
                                ));
                                out.push(Instr::SSet(
                                    *x,
                                    plan.new_ctor.size,
                                    base_off + *foff,
                                    sv,
                                    fty.clone(),
                                ));
                            }
                        } else {
                            for (foff, fty) in &sh.fields {
                                *next_var += 1;
                                let sv = *next_var;
                                out.push(Instr::Vdecl(sv, fty.clone(), Expr::SProj(0, *foff, iv)));
                                out.push(Instr::SSet(
                                    *x,
                                    plan.new_ctor.size,
                                    base_off + *foff,
                                    sv,
                                    fty.clone(),
                                ));
                            }
                            out.push(Instr::Dec {
                                x: iv,
                                n: 1,
                                check: true,
                                persistent: true,
                            });
                        }
                    }
                    continue;
                }
                // Ordinary `Ctor`: materialize any inlined proj args if needed.
                let rargs: Vec<Arg> = args
                    .iter()
                    .map(|a| match a {
                        Arg::Var(v) => Arg::Var(ensure_real(*v, inlined_projs, next_var, &mut out)),
                        Arg::Erased => Arg::Erased,
                    })
                    .collect();
                out.push(Instr::Vdecl(*x, ty.clone(), Expr::Ctor(ci.clone(), rargs)));
            }
            Instr::Vdecl(x, ty, Expr::Proj(k, p)) => {
                if let Some(on) = vmap.get(p)
                    && let Some(plan) = plans.get(on)
                {
                    if let Some((base_off, sh)) = plan.inlined_slots.get(k) {
                        inlined_projs.insert(
                            *x,
                            InlinedProjInfo {
                                outer_var: *p,
                                outer_new_size: plan.new_ctor.size,
                                base_off: *base_off,
                                shape: sh.clone(),
                                materialized: None,
                            },
                        );
                        continue;
                    }
                    if let Some(&new_k) = plan.kept_obj_map.get(k) {
                        out.push(Instr::Vdecl(*x, ty.clone(), Expr::Proj(new_k, *p)));
                        continue;
                    }
                }
                let rp = ensure_real(*p, inlined_projs, next_var, &mut out);
                out.push(Instr::Vdecl(*x, ty.clone(), Expr::Proj(*k, rp)));
            }
            Instr::Vdecl(x, ty, Expr::SProj(n, off, p)) => {
                if *n == 0
                    && let Some(ip) = inlined_projs.get(p)
                {
                    // DIRECT INLINE LOAD FROM OUTER STRUCT — ZERO POINTER CHASE!
                    out.push(Instr::Vdecl(
                        *x,
                        ty.clone(),
                        Expr::SProj(ip.outer_new_size, ip.base_off + *off, ip.outer_var),
                    ));
                    continue;
                }
                if let Some(on) = vmap.get(p)
                    && let Some(plan) = plans.get(on)
                    && *n == plan.old_ctor.size
                {
                    out.push(Instr::Vdecl(
                        *x,
                        ty.clone(),
                        Expr::SProj(plan.new_ctor.size, *off, *p),
                    ));
                    continue;
                }
                out.push(Instr::Vdecl(*x, ty.clone(), Expr::SProj(*n, *off, *p)));
            }
            Instr::SSet(x, n, off, y, ty) => {
                if *n == 0
                    && let Some(li) = local_inners.get_mut(x)
                {
                    li.field_vals.insert(*off, *y);
                }
                if let Some(on) = vmap.get(x)
                    && let Some(plan) = plans.get(on)
                    && *n == plan.old_ctor.size
                {
                    out.push(Instr::SSet(*x, plan.new_ctor.size, *off, *y, ty.clone()));
                    continue;
                }
                let rx = ensure_real(*x, inlined_projs, next_var, &mut out);
                out.push(Instr::SSet(rx, *n, *off, *y, ty.clone()));
            }
            Instr::Set(x, k, a) => {
                if let Some(on) = vmap.get(x)
                    && let Some(plan) = plans.get(on)
                {
                    if let Some((base_off, sh)) = plan.inlined_slots.get(k) {
                        if let Arg::Var(iv) = a {
                            for (foff, fty) in &sh.fields {
                                *next_var += 1;
                                let sv = *next_var;
                                out.push(Instr::Vdecl(sv, fty.clone(), Expr::SProj(0, *foff, *iv)));
                                out.push(Instr::SSet(
                                    *x,
                                    plan.new_ctor.size,
                                    *base_off + *foff,
                                    sv,
                                    fty.clone(),
                                ));
                            }
                            out.push(Instr::Dec {
                                x: *iv,
                                n: 1,
                                check: true,
                                persistent: true,
                            });
                        }
                        continue;
                    }
                    if let Some(&new_k) = plan.kept_obj_map.get(k) {
                        let ra = match a {
                            Arg::Var(v) => {
                                Arg::Var(ensure_real(*v, inlined_projs, next_var, &mut out))
                            }
                            Arg::Erased => Arg::Erased,
                        };
                        out.push(Instr::Set(*x, new_k, ra));
                        continue;
                    }
                }
                let rx = ensure_real(*x, inlined_projs, next_var, &mut out);
                let ra = match a {
                    Arg::Var(v) => Arg::Var(ensure_real(*v, inlined_projs, next_var, &mut out)),
                    Arg::Erased => Arg::Erased,
                };
                out.push(Instr::Set(rx, *k, ra));
            }
            Instr::Inc {
                x,
                n,
                check,
                persistent,
            } => {
                if let Some(ip) = inlined_projs.get(x) {
                    if let Some(mv) = ip.materialized {
                        out.push(Instr::Inc {
                            x: mv,
                            n: *n,
                            check: *check,
                            persistent: *persistent,
                        });
                    }
                    // If never materialized, `x` lives inline in `outer` — no separate RC!
                    continue;
                }
                out.push(Instr::Inc {
                    x: *x,
                    n: *n,
                    check: *check,
                    persistent: *persistent,
                });
            }
            Instr::Dec {
                x,
                n,
                check,
                persistent,
            } => {
                if let Some(ip) = inlined_projs.get(x) {
                    if let Some(mv) = ip.materialized {
                        out.push(Instr::Dec {
                            x: mv,
                            n: *n,
                            check: *check,
                            persistent: *persistent,
                        });
                    }
                    continue;
                }
                out.push(Instr::Dec {
                    x: *x,
                    n: *n,
                    check: *check,
                    persistent: *persistent,
                });
            }
            Instr::Jdecl(j, ps, jb) => {
                let mut jp_ip = inlined_projs.clone();
                let mut jp_li = local_inners.clone();
                for p in ps {
                    jp_ip.remove(&p.x);
                    jp_li.remove(&p.x);
                }
                let jb2 = rewrite_nested_body(
                    jb,
                    vmap,
                    plans,
                    flat_shapes,
                    &mut jp_ip,
                    &mut jp_li,
                    next_var,
                );
                out.push(Instr::Jdecl(*j, ps.clone(), jb2));
            }
            Instr::Vdecl(x, ty, e) => {
                let e2 = match e {
                    Expr::Fap(f, args) => Expr::Fap(
                        f.clone(),
                        args.iter()
                            .map(|a| match a {
                                Arg::Var(v) => {
                                    Arg::Var(ensure_real(*v, inlined_projs, next_var, &mut out))
                                }
                                Arg::Erased => Arg::Erased,
                            })
                            .collect(),
                    ),
                    Expr::Pap(f, args) => Expr::Pap(
                        f.clone(),
                        args.iter()
                            .map(|a| match a {
                                Arg::Var(v) => {
                                    Arg::Var(ensure_real(*v, inlined_projs, next_var, &mut out))
                                }
                                Arg::Erased => Arg::Erased,
                            })
                            .collect(),
                    ),
                    Expr::Ap(f, args) => {
                        let rf = ensure_real(*f, inlined_projs, next_var, &mut out);
                        Expr::Ap(
                            rf,
                            args.iter()
                                .map(|a| match a {
                                    Arg::Var(v) => {
                                        Arg::Var(ensure_real(*v, inlined_projs, next_var, &mut out))
                                    }
                                    Arg::Erased => Arg::Erased,
                                })
                                .collect(),
                        )
                    }
                    other => other.clone(),
                };
                out.push(Instr::Vdecl(*x, ty.clone(), e2));
            }
            other => out.push(other.clone()),
        }
    }

    let term = match &b.term {
        Terminal::Ret(Arg::Var(rv)) => Terminal::Ret(Arg::Var(ensure_real(
            *rv,
            inlined_projs,
            next_var,
            &mut out,
        ))),
        Terminal::Jmp(j, args) => Terminal::Jmp(
            *j,
            args.iter()
                .map(|a| match a {
                    Arg::Var(v) => Arg::Var(ensure_real(*v, inlined_projs, next_var, &mut out)),
                    Arg::Erased => Arg::Erased,
                })
                .collect(),
        ),
        Terminal::Case { tid, x, x_ty, alts } => {
            let rx = ensure_real(*x, inlined_projs, next_var, &mut out);
            let new_alts = alts
                .iter()
                .map(|a| {
                    let mut cip = inlined_projs.clone();
                    let mut cli = local_inners.clone();
                    let ab = rewrite_nested_body(
                        a.body(),
                        vmap,
                        plans,
                        flat_shapes,
                        &mut cip,
                        &mut cli,
                        next_var,
                    );
                    match a {
                        Alt::Ctor(ci, _) => Alt::Ctor(ci.clone(), ab),
                        Alt::Default(_) => Alt::Default(ab),
                    }
                })
                .collect();
            Terminal::Case {
                tid: tid.clone(),
                x: rx,
                x_ty: x_ty.clone(),
                alts: new_alts,
            }
        }
        t => t.clone(),
    };

    FnBody { instrs: out, term }
}

/// Removes dead freshly allocated flat scalar structs whose ONLY remaining uses in `b` are
/// `SSet(x, ..)` and `Dec { x, .. }` (left over right after Part 3A or Part 3B scalarizes `x`!).
fn cleanup_dead_flat_inners(b: FnBody) -> FnBody {
    let mut flat_ctors: FxSet<VarId> = FxSet::default();
    let mut real_uses: FxSet<VarId> = FxSet::default();
    collect_flat_ctor_uses(&b, &mut flat_ctors, &mut real_uses);
    let dead: FxSet<VarId> = flat_ctors.difference(&real_uses).copied().collect();
    if dead.is_empty() {
        return b;
    }
    strip_dead_vars(b, &dead)
}

fn collect_flat_ctor_uses(b: &FnBody, flat_ctors: &mut FxSet<VarId>, real_uses: &mut FxSet<VarId>) {
    let mark_args = |args: &[Arg], real_uses: &mut FxSet<VarId>| {
        for a in args {
            if let Arg::Var(v) = a {
                real_uses.insert(*v);
            }
        }
    };
    for i in &b.instrs {
        match i {
            Instr::Vdecl(x, _, Expr::Ctor(ci, args))
                if is_flat_scalar_ctor(ci) && args.is_empty() =>
            {
                flat_ctors.insert(*x);
            }
            Instr::Vdecl(x, _, Expr::Box(bt, y)) if is_heap_boxed_scalar_ty(bt) => {
                flat_ctors.insert(*x);
                real_uses.insert(*y);
            }
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, a) | Expr::Fap(_, a) | Expr::Pap(_, a) => mark_args(a, real_uses),
                Expr::Reuse(p, _, _, a) | Expr::Ap(p, a) => {
                    real_uses.insert(*p);
                    mark_args(a, real_uses);
                }
                Expr::Reset(_, p)
                | Expr::Proj(_, p)
                | Expr::UProj(_, p)
                | Expr::SProj(_, _, p)
                | Expr::Box(_, p)
                | Expr::Unbox(p)
                | Expr::IsShared(p) => {
                    real_uses.insert(*p);
                }
                Expr::Lit(..) => {}
            },
            Instr::Jdecl(_, _, jb) => collect_flat_ctor_uses(jb, flat_ctors, real_uses),
            Instr::SSet(_, _, _, y, _) | Instr::USet(_, _, y) => {
                // Note: `x` (the target of `SSet`) is NOT a real read use; `y` IS!
                real_uses.insert(*y);
            }
            Instr::Set(x, _, a) => {
                real_uses.insert(*x);
                if let Arg::Var(v) = a {
                    real_uses.insert(*v);
                }
            }
            Instr::SetTag(x, _) => {
                real_uses.insert(*x);
            }
            Instr::Inc { x, .. } => {
                real_uses.insert(*x);
            }
            Instr::Dec { .. } | Instr::Del(_) => {}
        }
    }
    match &b.term {
        Terminal::Ret(Arg::Var(v)) => {
            real_uses.insert(*v);
        }
        Terminal::Jmp(_, args) => mark_args(args, real_uses),
        Terminal::Case { x, alts, .. } => {
            real_uses.insert(*x);
            for a in alts {
                collect_flat_ctor_uses(a.body(), flat_ctors, real_uses);
            }
        }
        _ => {}
    }
}

fn strip_dead_vars(b: FnBody, dead: &FxSet<VarId>) -> FnBody {
    let instrs = b
        .instrs
        .into_iter()
        .filter_map(|i| match i {
            Instr::Vdecl(x, _, _) if dead.contains(&x) => None,
            Instr::SSet(x, ..) | Instr::Dec { x, .. } | Instr::Del(x) if dead.contains(&x) => None,
            Instr::Jdecl(j, ps, jb) => Some(Instr::Jdecl(j, ps, strip_dead_vars(jb, dead))),
            other => Some(other),
        })
        .collect();
    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(ci, ab) => Alt::Ctor(ci, strip_dead_vars(ab, dead)),
                    Alt::Default(ab) => Alt::Default(strip_dead_vars(ab, dead)),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs, term }
}

// =================================================================================================
// Part 3B: Monomorphic Flat Contiguous `Array Struct` (`lean_sarray_object`, `Vec<Point>` layout!)
// =================================================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct VarKey(Name, VarId);

struct UnionFind {
    parent: FxMap<VarKey, VarKey>,
}

impl UnionFind {
    fn new() -> Self {
        Self {
            parent: FxMap::default(),
        }
    }

    fn find(&mut self, k: &VarKey) -> VarKey {
        let Some(p) = self.parent.get(k).cloned() else {
            self.parent.insert(k.clone(), k.clone());
            return k.clone();
        };
        if p == *k {
            return p;
        }
        let root = self.find(&p);
        self.parent.insert(k.clone(), root.clone());
        root
    }

    fn union(&mut self, a: VarKey, b: VarKey) {
        let ra = self.find(&a);
        let rb = self.find(&b);
        if ra != rb {
            self.parent.insert(ra, rb);
        }
    }
}

/// Structural `FlatShapeProvider` built directly from IR (ready to swap/combine with `DeclFacts`).
struct IrShapeProvider {
    var_shapes: FxMap<VarKey, FlatStructShape>,
}

impl FlatShapeProvider for IrShapeProvider {
    fn elem_shape(&self, fn_name: &Name, var: VarId) -> Option<&FlatStructShape> {
        self.var_shapes.get(&VarKey(fn_name.clone(), var))
    }
}

/// Derives the inductive type name (parent of constructor name, e.g. `Vec3` from `Vec3.mk`)
/// for mapping `DeclFacts::param_elem` / `ret_elem` (`Array S`, spec 047 FR8) to `FlatStructShape`.
fn ctor_inductive_name(ctor_name: &Name) -> Option<Name> {
    let comps = ctor_name.comps();
    if comps.len() < 2 {
        return None;
    }
    Some(Name::from_comps(comps[..comps.len() - 1].to_vec()))
}

/// Analyzes and lowers closed-world monomorphic `Array T` (for flat scalar structs `T` with
/// `1 <= ssize <= 127`, including nested structs flattened by Part 3A!) to contiguous
/// `lean_sarray_object` layout.
///
/// Consumes kernel-type array element facts (`DeclFacts::param_elem` / `ret_elem`, spec 047 FR8)
/// alongside structural IR shape inference so `Array S` parameters and returns are resolved across
/// True iff an unreachable `._closed_*` constant's initializer body only reads nullary constants,
/// literals, and allocates `Pap`/`Ctor` wrappers (never calling any non-nullary function,
/// projecting, branching, or inspecting an array's representation at module init time).
fn dead_closed_init_is_passive(b: &FnBody) -> bool {
    matches!(b.term, Terminal::Ret(_))
        && b.instrs.iter().all(|i| match i {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Lit(..) | Expr::Pap(..) | Expr::Ctor(..) => true,
                Expr::Fap(c, args) => {
                    args.is_empty()
                        && c.last_str().is_some_and(|s| {
                            s.starts_with("_closed_") || s.starts_with("_boxed_const_")
                        })
                }
                _ => false,
            },
            Instr::Inc { .. } | Instr::Dec { .. } => true,
            _ => false,
        })
}

/// function boundaries.
pub fn flatten_monomorphic_arrays(
    funcs: &[Arc<Decl>],
    consts: &[Arc<Decl>],
    facts: &dyn Fn(&Name) -> Option<Arc<crate::facts::DeclFacts>>,
) -> FlatArrayPlan {
    let all_decls: Vec<Arc<Decl>> = funcs.iter().chain(consts.iter()).cloned().collect();
    let (flat_shapes, const_flat_shapes) = collect_flat_struct_shapes(&all_decls);
    if flat_shapes.is_empty() {
        return FlatArrayPlan::default();
    }

    // Map inductive type name `S` -> unique `FlatStructShape`, counting ALL distinct constructors
    // of `S` seen anywhere in `all_decls` (not only those in `flat_shapes`) so multi-ctor
    // inductives combining a flat `cidx=0` ctor with an empty or boxed `cidx=1` ctor are excluded
    // directly at the source!
    let mut all_ctors_by_type: FxMap<Name, FxSet<Name>> = FxMap::default();
    fn record_all_ctors(b: &FnBody, out: &mut FxMap<Name, FxSet<Name>>) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::Ctor(ci, _) | Expr::Reuse(_, ci, _, _)) => {
                    if let Some(ty_name) = ctor_inductive_name(&ci.name) {
                        out.entry(ty_name).or_default().insert(ci.name.clone());
                    }
                }
                Instr::Jdecl(_, _, jb) => record_all_ctors(jb, out),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                if let Alt::Ctor(ci, _) = a
                    && let Some(ty_name) = ctor_inductive_name(&ci.name)
                {
                    out.entry(ty_name).or_default().insert(ci.name.clone());
                }
                record_all_ctors(a.body(), out);
            }
        }
    }
    for d in &all_decls {
        if let Decl::Fdecl { body, .. } = &**d {
            record_all_ctors(body, &mut all_ctors_by_type);
        }
    }
    let mut type_to_shape: FxMap<Name, FlatStructShape> = FxMap::default();
    for (ctor_name, shape) in &flat_shapes {
        if ctor_name.last_str() == Some("mk")
            && let Some(ty_name) = ctor_inductive_name(ctor_name)
            && all_ctors_by_type
                .get(&ty_name)
                .is_none_or(|cs| cs.len() == 1 && cs.contains(ctor_name))
        {
            type_to_shape.insert(ty_name, shape.clone());
        }
    }
    // Core Lean 4 heap-boxed scalar types (`UInt64`, `USize`, `Float`, `Float32`) are single-field
    // 8/4-byte scalar ctors in the runtime ABI (identically laid out to `Ctor(tag=0, size=0, ssize=8|4)`).
    for (tn, ir_ty) in [
        ("UInt64", IrType::UInt64),
        ("USize", IrType::USize),
        ("Float", IrType::Float),
        ("Float32", IrType::Float32),
    ] {
        if let Some(sh) = boxed_scalar_shape(&ir_ty) {
            type_to_shape.insert(Name::from_dotted(tn), sh);
        }
    }

    let reachable = reachable_decl_names(&all_decls);
    let is_live = |name: &Name| -> bool {
        !should_skip_fn(name) && reachable.as_ref().is_none_or(|r| r.contains(name))
    };
    let is_local_closed_const = |name: &Name| -> bool {
        name.last_str().is_some_and(|s| s.starts_with("_closed_"))
            || name.to_string().contains("._closed_")
    };
    let live_decls: Vec<Arc<Decl>> = funcs
        .iter()
        .filter(|d| is_live(d.name()))
        .chain(
            consts
                .iter()
                .filter(|d| is_live(d.name()) && is_local_closed_const(d.name())),
        )
        .cloned()
        .collect();
    let func_map: FxMap<Name, &Decl> = live_decls
        .iter()
        .map(|d| (d.name().clone(), &**d))
        .collect();

    // Step 1: Infer `elem_shape(fn_name, var)` structurally for every local flat-struct value.
    let mut provider = IrShapeProvider {
        var_shapes: FxMap::default(),
    };
    for d in &live_decls {
        let Decl::Fdecl { name, body, .. } = &**d else {
            continue;
        };
        infer_var_flat_shapes(name, body, &flat_shapes, &const_flat_shapes, &mut provider);
    }

    // Step 2: Union-find every `Array` variable across all live functions in the module,
    // tracking `elem_shape` constraints and poisoning any `ArrayClass` that escapes to an unknown
    // function, `Pap`, `main` return, or receives a non-flat element!
    let mut uf = UnionFind::new();
    let mut is_array_var: FxSet<VarKey> = FxSet::default();
    let mut array_creators: Vec<VarKey> = Vec::new();
    let mut poisoned_vars: FxSet<VarKey> = FxSet::default();
    // Element shape observations attached to an `Array` variable: `Some(shape)` = flat, `None` = non-flat!
    let mut elem_obs: Vec<(VarKey, Option<FlatStructShape>)> = Vec::new();
    // Track `Prod.mk` container field `0`/`1` AND `Proj(k, p)` edges across the whole module so
    // `Prod(arr, i)` passing through a `Fap` wrapper links `arr` with `proj[0]` in the callee!
    let mut prod_edges: Vec<(VarKey, u32, VarKey)> = Vec::new(); // (prod_var, field_k, field_val)
    let mut inherit_edges: Vec<(VarKey, VarKey)> = Vec::new(); // (post_set_var, prev_container_var)
    let mut proj_edges: Vec<(VarKey, u32, VarKey)> = Vec::new(); // (proj_dst, field_k, prod_var)
    let mut fn_ret_vars: FxMap<Name, Vec<VarKey>> = FxMap::default();

    // Pass 2a: Collect array-producing ops (`emptyWithCapacity`/`mkEmpty`/`push`/`set!`/`get!*`/`size`),
    // `Prod`/`EST.Out.ok` links, `Jmp`/`Jdecl` links, and return vars.
    let mut synth_var_id: u32 = 1_000_000;
    let mut var_versions: FxMap<(Name, VarId), Vec<VarKey>> = FxMap::default();
    let mut set_versions: Vec<(Name, VarId, VarKey)> = Vec::new();
    for d in &live_decls {
        let Decl::Fdecl { name, body, .. } = &**d else {
            continue;
        };
        let mut jp_params: FxMap<JoinPointId, Vec<VarId>> = FxMap::default();
        let mut cur_ver: FxMap<VarId, VarKey> = FxMap::default();
        let mut cur_slots: FxMap<VarId, [Option<VarKey>; 2]> = FxMap::default();
        collect_array_graph(
            name,
            body,
            &func_map,
            &provider,
            &mut uf,
            &mut is_array_var,
            &mut array_creators,
            &mut poisoned_vars,
            &mut elem_obs,
            &mut prod_edges,
            &mut inherit_edges,
            &mut proj_edges,
            &mut fn_ret_vars,
            &mut jp_params,
            &mut cur_ver,
            &mut cur_slots,
            &FxSet::default(),
            &mut synth_var_id,
            &mut var_versions,
            &mut set_versions,
        );
    }

    // Seed parameter and return array element shapes from kernel types (`DeclFacts`, spec 047 FR8):
    // a parameter/return typed `Array S` where `S` has a unique flat struct shape supplies
    // `Some(shape)` even in functions that never `push`, while `Array NonFlat` supplies `None`
    // (poisoning non-flat arrays early!).
    for d in funcs {
        let Decl::Fdecl { name, params, .. } = &**d else {
            continue;
        };
        if !is_live(name) {
            continue;
        }
        let Some(df) = facts(name) else {
            continue;
        };
        if df.params.len() != params.len() {
            continue;
        }
        for (i, p) in params.iter().enumerate() {
            if let Some(elem_ty) = df.param_elem(i) {
                let vk = VarKey(name.clone(), p.x);
                is_array_var.insert(vk.clone());
                elem_obs.push((vk, type_to_shape.get(elem_ty).cloned()));
            }
        }
        if let Some(ret_ty) = df.ret_elem()
            && let Some(rets) = fn_ret_vars.get(name)
        {
            let shape = type_to_shape.get(ret_ty).cloned();
            for rv in rets {
                is_array_var.insert(rv.clone());
                elem_obs.push((rv.clone(), shape.clone()));
            }
        }
    }

    if array_creators.is_empty() {
        return FlatArrayPlan::default();
    }

    // Pass 2b: Link `Fap` results <-> `callee` returns, AND iterate `Prod(p, k, v)` + `Proj(dst, k, p)`
    // across union-find equivalence classes (handles `Prod(arr, i)` crossing wrapper/loop boundaries!).
    for d in &live_decls {
        let Decl::Fdecl { name, body, .. } = &**d else {
            continue;
        };
        link_call_returns(name, body, &func_map, &fn_ret_vars, &mut uf);
    }
    // Until nothing changes (each change merges two classes): stopped early, two names of one array
    // stay in two classes, one laid out flat and the other not.
    loop {
        let mut root_field_vals: FxMap<(VarKey, u32), Vec<VarKey>> = FxMap::default();
        for (pv, k, fv) in &prod_edges {
            let pr = uf.find(pv);
            root_field_vals
                .entry((pr, *k))
                .or_default()
                .push(fv.clone());
        }
        let mut changed = false;
        for (dst, k, pv) in &proj_edges {
            let pr = uf.find(pv);
            if let Some(fvs) = root_field_vals.get(&(pr, *k)) {
                for fv in fvs {
                    if uf.find(dst) != uf.find(fv) {
                        uf.union(dst.clone(), fv.clone());
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Pass 2c: Track every `Prod` equivalence class that transitively contains an `array_roots`
    // array, then audit every use of BOTH `array_roots` AND `prod_contains_arr` for escapes!
    let mut array_roots: FxSet<VarKey> = is_array_var.iter().map(|k| uf.find(k)).collect();
    let mut prod_contains_arr: FxMap<VarKey, Vec<VarKey>> = FxMap::default();
    // Until nothing changes (entries are only added): stopped early, the escape of a container
    // nested deeper than the rounds would not poison the array it holds.
    loop {
        let mut changed = false;
        for (pv, _k, fv) in &prod_edges {
            let pr = uf.find(pv);
            let fr = uf.find(fv);
            let mut add: Vec<VarKey> = Vec::new();
            if array_roots.contains(&fr) {
                add.push(fr.clone());
            }
            if let Some(nested) = prod_contains_arr.get(&fr) {
                add.extend(nested.iter().cloned());
            }
            if !add.is_empty() {
                let entry = prod_contains_arr.entry(pr).or_default();
                for ar in add {
                    if !entry.contains(&ar) {
                        entry.push(ar);
                        changed = true;
                    }
                }
            }
        }
        for (dst_c, src_c) in &inherit_edges {
            let dr = uf.find(dst_c);
            let sr = uf.find(src_c);
            if let Some(nested) = prod_contains_arr.get(&sr).cloned() {
                let entry = prod_contains_arr.entry(dr).or_default();
                for ar in nested {
                    if !entry.contains(&ar) {
                        entry.push(ar);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let known_prod_roots: FxSet<VarKey> = prod_edges.iter().map(|(pv, _, _)| uf.find(pv)).collect();
    // Bonus closed-world check: if any non-live / skipped decl that CAN be reached from outside
    // `live_decls` (i.e., any non-`._closed_*` decl or any `._closed_*` reachable from one, OR any
    // dead `._closed_*` whose init body itself runs non-trivial calls/projections) references a
    // `live_decls` module-local `._closed_*` constant, poison every array inside that constant's
    // return values! A dead `Linkage::Local` `._closed_*` constant whose init body only builds a
    // `Pap`/`Ctor` (e.g. `main._closed_2` after `cross_inline` beta-reduces it out of `main`) is
    // unreachable from every exported or live function and never inspects the array during init.
    let live_names: FxSet<Name> = live_decls.iter().map(|d| d.name().clone()).collect();
    let mut non_live_map: FxMap<Name, &Decl> = FxMap::default();
    for d in funcs.iter().chain(consts.iter()) {
        if !live_names.contains(d.name()) {
            non_live_map.insert(d.name().clone(), d);
        }
    }
    let mut reachable_non_live: FxSet<Name> = FxSet::default();
    let mut nl_work: Vec<Name> = non_live_map
        .keys()
        .filter(|n| !is_local_closed_const(n))
        .cloned()
        .collect();
    while let Some(n) = nl_work.pop() {
        if !reachable_non_live.insert(n.clone()) {
            continue;
        }
        if let Some(Decl::Fdecl { body, .. }) = non_live_map.get(&n) {
            let mut cs = Vec::new();
            body.callees(&mut cs);
            for c in cs {
                if non_live_map.contains_key(&c) && !reachable_non_live.contains(&c) {
                    nl_work.push(c);
                }
            }
        }
    }
    for d in funcs.iter().chain(consts.iter()) {
        if live_names.contains(d.name()) {
            continue;
        }
        let Decl::Fdecl { body, .. } = &**d else {
            continue;
        };
        if is_local_closed_const(d.name())
            && !reachable_non_live.contains(d.name())
            && dead_closed_init_is_passive(body)
        {
            continue;
        }
        let mut callees = Vec::new();
        body.callees(&mut callees);
        for c in callees {
            if is_local_closed_const(&c)
                && let Some(rets) = fn_ret_vars.get(&c)
            {
                for rv in rets {
                    let r = uf.find(rv);
                    if array_roots.contains(&r) {
                        poisoned_vars.insert(rv.clone());
                    }
                    if let Some(ars) = prod_contains_arr.get(&r) {
                        for ar in ars {
                            poisoned_vars.insert(ar.clone());
                        }
                    }
                }
            }
        }
    }
    let mut set_ver_cursor = 0usize;
    for d in &live_decls {
        let Decl::Fdecl { name, body, .. } = &**d else {
            continue;
        };
        let mut cur_ver: FxMap<VarId, VarKey> = FxMap::default();
        audit_array_escapes(
            name,
            body,
            &func_map,
            &mut uf,
            &array_roots,
            &prod_contains_arr,
            &known_prod_roots,
            &var_versions,
            &set_versions,
            &mut set_ver_cursor,
            &mut cur_ver,
            false,
            &FxSet::default(),
            &FxSet::default(),
            &mut poisoned_vars,
        );
    }

    let poisoned_roots: FxSet<VarKey> = poisoned_vars.iter().map(|k| uf.find(k)).collect();

    // Pass 2d: Check that every surviving `ArrayClass` has at least one `Array.emptyWithCapacity` /
    // `Array.mkEmpty` creator AND a single unique `FlatStructShape` across all `elem_obs`!
    let creator_roots: FxSet<VarKey> = array_creators.iter().map(|k| uf.find(k)).collect();
    let mut root_shape: FxMap<VarKey, Option<FlatStructShape>> = FxMap::default();
    for (vk, sh_opt) in elem_obs {
        let r = uf.find(&vk);
        if poisoned_roots.contains(&r) {
            continue;
        }
        match (root_shape.get(&r), sh_opt) {
            (None, Some(sh)) => {
                root_shape.insert(r, Some(sh));
            }
            (Some(Some(prev)), Some(sh)) if *prev == sh => {}
            _ => {
                // Non-flat element OR conflicting shapes -> poison!
                root_shape.insert(r, None);
            }
        }
    }

    let mut approved_roots: FxMap<VarKey, FlatStructShape> = FxMap::default();
    for r in array_roots.drain() {
        if poisoned_roots.contains(&r) || !creator_roots.contains(&r) {
            continue;
        }
        if let Some(Some(sh)) = root_shape.get(&r) {
            approved_roots.insert(r, sh.clone());
        }
    }

    if approved_roots.is_empty() {
        return FlatArrayPlan::default();
    }

    // Step 3: Map every `(fn_name, var_id)` belonging to an approved root to its `FlatStructShape`.
    let mut flat_arr_vars: FxMap<Name, FxMap<VarId, FlatStructShape>> = FxMap::default();
    let all_keys: Vec<VarKey> = uf.parent.keys().cloned().collect();
    for k in all_keys {
        let r = uf.find(&k);
        if let Some(sh) = approved_roots.get(&r) {
            flat_arr_vars
                .entry(k.0.clone())
                .or_default()
                .insert(k.1, sh.clone());
        }
    }

    // Identify exported functions that take OR return a flat `Array` (directly or inside a `Prod`)
    // and are NOT already `Linkage::Local` `._slean_*` clones: clone them as `<f>._slean_flat` so
    // EVERY exported symbol preserves its exact boxed `LeanArray (246)` ABI!
    let mut flat_prod_vars: FxMap<Name, FxSet<VarId>> = FxMap::default();
    for k in uf.parent.keys().cloned().collect::<Vec<_>>() {
        let r = uf.find(&k);
        if let Some(ars) = prod_contains_arr.get(&r)
            && ars.iter().any(|ar| approved_roots.contains_key(ar))
        {
            flat_prod_vars.entry(k.0.clone()).or_default().insert(k.1);
        }
    }

    let mut flat_clone_names: FxMap<Name, Name> = FxMap::default();
    for d in funcs {
        let Decl::Fdecl { name, params, .. } = &**d else {
            continue;
        };
        if should_skip_fn(name) || name.last_str() == Some("main") {
            continue;
        }
        let is_already_local = name.last_str().is_some_and(|s| s.starts_with("_slean_"));
        if is_already_local {
            continue;
        }
        let fvars = flat_arr_vars.get(name);
        let pvars = flat_prod_vars.get(name);
        let param_has_flat = params.iter().any(|p| {
            fvars.is_some_and(|m| m.contains_key(&p.x)) || pvars.is_some_and(|m| m.contains(&p.x))
        });
        let ret_has_flat = fn_ret_vars.get(name).is_some_and(|rvs| {
            rvs.iter().any(|rv| {
                fvars.is_some_and(|m| m.contains_key(&rv.1))
                    || pvars.is_some_and(|m| m.contains(&rv.1))
            })
        });
        if param_has_flat || ret_has_flat {
            flat_clone_names.insert(name.clone(), name.str("_slean_flat"));
        }
    }

    slean_base::logln!(
        "jit",
        "flat-layout arrays: {} fn(s), {} clone(s)",
        flat_arr_vars.len(),
        flat_clone_names.len()
    );

    // Step 4: Rewrite every affected function (and materialize `_slean_flat` clones)!
    // If any function has a `*Borrowed` getter whose `elem_ptr_is_safe` fails (cannot use
    // zero-alloc `ElemPtr` without leaking `GetCtor`), abort cleanly so no partial plan leaks!
    let mut plan = FlatArrayPlan::default();
    let empty_prod_set: FxSet<VarId> = FxSet::default();
    let no_flat_arrays: FxMap<VarId, FlatStructShape> = FxMap::default();
    for d in &live_decls {
        let Decl::Fdecl {
            name,
            params,
            ty,
            body,
            info,
        } = &**d
        else {
            continue;
        };
        if should_skip_fn(name) {
            continue;
        }
        // A function holding flat arrays only inside pairs is rewritten too: its calls go to the
        // clones that make and take those pairs, and callers may name its own.
        let (fvars, pvars) = match (flat_arr_vars.get(name), flat_prod_vars.get(name)) {
            (None, None) => continue,
            (f, p) => (f.unwrap_or(&no_flat_arrays), p.unwrap_or(&empty_prod_set)),
        };
        let (mut next_var, _) = recompute_max_ids(params, body);
        let mut ann = FlatArrayAnnotations::default();
        let (rw_body, borrowed_failed) = rewrite_flat_array_body(
            body,
            fvars,
            pvars,
            &flat_clone_names,
            &mut ann,
            &mut next_var,
        );
        if borrowed_failed {
            return FlatArrayPlan::default();
        }
        let cleaned = cleanup_dead_flat_inners(rw_body);
        let (mv, mj) = recompute_max_ids(params, &cleaned);
        let mut new_info = info.clone();
        new_info.max_var = mv;
        new_info.max_jp = mj;

        if let Some(cname) = flat_clone_names.get(name) {
            // Keep original exported `name` untouched; emit `Linkage::Local` `cname`!
            let Some(mut cloned) = clone_decl(d, cname.clone(), &FxMap::default()) else {
                continue;
            };
            if let Decl::Fdecl {
                body: cb, info: ci, ..
            } = &mut cloned
            {
                *cb = cleaned;
                *ci = new_info;
            }
            plan.annotations.insert(cname.clone(), ann);
            plan.clones.push(Arc::new(cloned));
        } else {
            plan.annotations.insert(name.clone(), ann);
            plan.rewritten.insert(
                name.clone(),
                Decl::Fdecl {
                    name: name.clone(),
                    params: params.clone(),
                    ty: ty.clone(),
                    body: cleaned,
                    info: new_info,
                },
            );
        }
    }

    // Prune any `_slean_flat` clone that is never called by any rewritten function or other clone.
    if !plan.clones.is_empty() {
        let mut reach = FxSet::default();
        let mut q = VecDeque::new();
        for d in plan.rewritten.values() {
            if let Decl::Fdecl { body, .. } = d {
                let mut cs = Vec::new();
                body.callees(&mut cs);
                for c in cs {
                    if reach.insert(c.clone()) {
                        q.push_back(c);
                    }
                }
            }
        }
        let cmap: FxMap<Name, Arc<Decl>> = plan
            .clones
            .iter()
            .map(|c| (c.name().clone(), c.clone()))
            .collect();
        while let Some(cn) = q.pop_front() {
            if let Some(cd) = cmap.get(&cn)
                && let Decl::Fdecl { body, .. } = &**cd
            {
                let mut cs = Vec::new();
                body.callees(&mut cs);
                for c in cs {
                    if reach.insert(c.clone()) {
                        q.push_back(c);
                    }
                }
            }
        }
        plan.clones.retain(|c| reach.contains(c.name()));
    }

    plan
}

fn infer_var_flat_shapes(
    fn_name: &Name,
    b: &FnBody,
    flat_shapes: &FxMap<Name, FlatStructShape>,
    const_flat_shapes: &FxMap<Name, FlatStructShape>,
    provider: &mut IrShapeProvider,
) {
    let mut jp_params: FxMap<JoinPointId, Vec<VarId>> = FxMap::default();
    for i in &b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) => {
                jp_params.insert(*j, ps.iter().map(|p| p.x).collect());
                infer_var_flat_shapes(fn_name, jb, flat_shapes, const_flat_shapes, provider);
            }
            Instr::Vdecl(x, _, Expr::Ctor(ci, _)) if is_flat_scalar_ctor(ci) => {
                if let Some(sh) = flat_shapes.get(&ci.name) {
                    provider
                        .var_shapes
                        .insert(VarKey(fn_name.clone(), *x), sh.clone());
                }
            }
            Instr::Vdecl(x, _, Expr::Box(bt, _)) if is_heap_boxed_scalar_ty(bt) => {
                if let Some(sh) = boxed_scalar_shape(bt) {
                    provider.var_shapes.insert(VarKey(fn_name.clone(), *x), sh);
                }
            }
            Instr::Vdecl(x, _, Expr::Fap(f, args)) => {
                if args.is_empty()
                    && let Some(sh) = const_flat_shapes.get(f)
                {
                    provider
                        .var_shapes
                        .insert(VarKey(fn_name.clone(), *x), sh.clone());
                } else if matches!(
                    f.to_string().as_str(),
                    "Array.get!Internal" | "Array.get!InternalBorrowed"
                ) && args.len() >= 4
                    && let Arg::Var(def_v) = args[1]
                    && let Some(sh) = provider.elem_shape(fn_name, def_v).cloned()
                {
                    provider.var_shapes.insert(VarKey(fn_name.clone(), *x), sh);
                }
            }
            _ => {}
        }
    }
    match &b.term {
        Terminal::Jmp(j, args) => {
            if let Some(ps) = jp_params.get(j) {
                for (&px, a) in ps.iter().zip(args.iter()) {
                    if let Arg::Var(av) = a
                        && let Some(sh) = provider.elem_shape(fn_name, *av).cloned()
                    {
                        provider.var_shapes.insert(VarKey(fn_name.clone(), px), sh);
                    }
                }
            }
        }
        Terminal::Case { alts, .. } => {
            for a in alts {
                infer_var_flat_shapes(fn_name, a.body(), flat_shapes, const_flat_shapes, provider);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_array_graph(
    fn_name: &Name,
    b: &FnBody,
    func_map: &FxMap<Name, &Decl>,
    provider: &IrShapeProvider,
    uf: &mut UnionFind,
    is_array_var: &mut FxSet<VarKey>,
    array_creators: &mut Vec<VarKey>,
    poisoned_vars: &mut FxSet<VarKey>,
    elem_obs: &mut Vec<(VarKey, Option<FlatStructShape>)>,
    prod_edges: &mut Vec<(VarKey, u32, VarKey)>,
    inherit_edges: &mut Vec<(VarKey, VarKey)>,
    proj_edges: &mut Vec<(VarKey, u32, VarKey)>,
    fn_ret_vars: &mut FxMap<Name, Vec<VarKey>>,
    jp_params: &mut FxMap<JoinPointId, Vec<VarId>>,
    cur_ver: &mut FxMap<VarId, VarKey>,
    cur_slots: &mut FxMap<VarId, [Option<VarKey>; 2]>,
    nonzero_tag_vars: &FxSet<VarId>,
    synth_var_id: &mut u32,
    var_versions: &mut FxMap<(Name, VarId), Vec<VarKey>>,
    set_versions: &mut Vec<(Name, VarId, VarKey)>,
) {
    let vk_of = |cur: &FxMap<VarId, VarKey>, v: VarId| -> VarKey {
        cur.get(&v)
            .cloned()
            .unwrap_or_else(|| VarKey(fn_name.clone(), v))
    };
    let vk = |v: VarId| VarKey(fn_name.clone(), v);
    let mut nz = nonzero_tag_vars.clone();
    for i in &b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) => {
                jp_params.insert(*j, ps.iter().map(|p| p.x).collect());
                let mut jver = cur_ver.clone();
                let mut jslots = cur_slots.clone();
                let mut jnz = nz.clone();
                for p in ps {
                    jver.remove(&p.x);
                    jslots.remove(&p.x);
                    jnz.remove(&p.x);
                }
                collect_array_graph(
                    fn_name,
                    jb,
                    func_map,
                    provider,
                    uf,
                    is_array_var,
                    array_creators,
                    poisoned_vars,
                    elem_obs,
                    prod_edges,
                    inherit_edges,
                    proj_edges,
                    fn_ret_vars,
                    jp_params,
                    &mut jver,
                    &mut jslots,
                    &jnz,
                    synth_var_id,
                    var_versions,
                    set_versions,
                );
            }
            Instr::SetTag(x, tag) => {
                if *tag == 0 {
                    nz.remove(x);
                } else {
                    nz.insert(*x);
                    cur_slots.remove(x);
                }
            }
            Instr::Vdecl(x, _, Expr::Ctor(ci, args) | Expr::Reuse(_, ci, _, args))
                if is_tracked_container_ctor(ci) =>
            {
                let mut slots: [Option<VarKey>; 2] = [None, None];
                for (k, a) in args.iter().enumerate() {
                    if let Arg::Var(av) = a
                        && !nz.contains(av)
                    {
                        let avk = vk_of(cur_ver, *av);
                        prod_edges.push((vk(*x), k as u32, avk.clone()));
                        if k < 2 {
                            slots[k] = Some(avk);
                        }
                    }
                }
                cur_slots.insert(*x, slots);
            }
            Instr::Set(x, k, Arg::Erased) if *k < 2 => {
                if let Some(slots) = cur_slots.get_mut(x) {
                    slots[*k as usize] = None;
                }
            }
            Instr::Set(x, k, Arg::Var(av)) if *k < 2 => {
                // Flow-sensitive SSA version on in-place `Set(x, k, av)`:
                // - If `x` came from a local tracked `Ctor`/`Reuse` (`cur_slots.contains_key(x)`),
                //   all slots of `x` are statically known: overwrite ONLY slot `k` and emit
                //   `prod_edges` for every surviving slot.
                // - Otherwise (`x` came from a param / `Fap` / `Proj` / `Jdecl` param), untouched
                //   slots are NOT in `cur_slots`: add a directed `inherit_edges` link
                //   `(fresh, prev_vk)` so `fresh` inherits every array previously contained in `x`
                //   without backwards-aliasing `prev_vk` (sealing R6-1)!
                *synth_var_id += 1;
                let fresh = VarKey(fn_name.clone(), *synth_var_id);
                let prev_vk = vk_of(cur_ver, *x);
                let val_k = vk_of(cur_ver, *av);
                cur_ver.insert(*x, fresh.clone());
                var_versions
                    .entry((fn_name.clone(), *x))
                    .or_default()
                    .push(fresh.clone());
                set_versions.push((fn_name.clone(), *x, fresh.clone()));
                if let Some(slots) = cur_slots.get_mut(x) {
                    slots[*k as usize] = if !nz.contains(x) && !nz.contains(av) {
                        Some(val_k)
                    } else {
                        None
                    };
                    let snap = slots.clone();
                    if !nz.contains(x) {
                        for (sk, sv) in snap.into_iter().enumerate() {
                            if let Some(svk) = sv {
                                prod_edges.push((fresh.clone(), sk as u32, svk));
                            }
                        }
                    }
                } else {
                    inherit_edges.push((fresh.clone(), prev_vk));
                    if !nz.contains(x) && !nz.contains(av) {
                        prod_edges.push((fresh, *k, val_k));
                    }
                }
            }
            Instr::Vdecl(x, _, Expr::Proj(k, p)) if *k < 2 => {
                if !nz.contains(p) {
                    proj_edges.push((vk(*x), *k, vk_of(cur_ver, *p)));
                }
            }
            Instr::Vdecl(x, _, Expr::Fap(f, args)) => {
                let fs = f.to_string();
                match fs.as_str() {
                    "Array.emptyWithCapacity" | "Array.mkEmpty" => {
                        let k = vk(*x);
                        is_array_var.insert(k.clone());
                        array_creators.push(k);
                    }
                    "Array.push" if args.len() >= 3 => {
                        let rx = vk(*x);
                        is_array_var.insert(rx.clone());
                        if let Arg::Var(av) = args[1] {
                            let ak = vk_of(cur_ver, av);
                            is_array_var.insert(ak.clone());
                            uf.union(ak, rx.clone());
                        }
                        let sh = match args[2] {
                            Arg::Var(ev) => provider.elem_shape(fn_name, ev).cloned(),
                            Arg::Erased => None,
                        };
                        elem_obs.push((rx, sh));
                    }
                    "Array.set!" | "Array.uset" | "Array.fset" if args.len() >= 4 => {
                        let rx = vk(*x);
                        is_array_var.insert(rx.clone());
                        if let Arg::Var(av) = args[1] {
                            let ak = vk_of(cur_ver, av);
                            is_array_var.insert(ak.clone());
                            uf.union(ak, rx.clone());
                        }
                        let sh = match args[3] {
                            Arg::Var(ev) => provider.elem_shape(fn_name, ev).cloned(),
                            Arg::Erased => None,
                        };
                        elem_obs.push((rx, sh));
                    }
                    "Array.get!Internal" | "Array.get!InternalBorrowed" if args.len() >= 4 => {
                        if let Arg::Var(av) = args[2] {
                            let ak = vk_of(cur_ver, av);
                            is_array_var.insert(ak.clone());
                            let sh = match args[1] {
                                Arg::Var(dv) => provider.elem_shape(fn_name, dv).cloned(),
                                Arg::Erased => None,
                            };
                            elem_obs.push((ak, sh));
                        }
                    }
                    "Array.uget"
                    | "Array.ugetBorrowed"
                    | "Array.fget"
                    | "Array.getInternal"
                    | "Array.getInternalBorrowed"
                        if args.len() >= 3 =>
                    {
                        if let Arg::Var(av) = args[1] {
                            is_array_var.insert(vk_of(cur_ver, av));
                        }
                    }
                    "Array.swap" | "Array.fswap" | "Array.swapIfInBounds" if args.len() >= 4 => {
                        let rx = vk(*x);
                        is_array_var.insert(rx.clone());
                        if let Arg::Var(av) = args[1] {
                            let ak = vk_of(cur_ver, av);
                            is_array_var.insert(ak.clone());
                            uf.union(ak, rx);
                        }
                    }
                    "Array.size" if args.len() >= 2 => {
                        if let Arg::Var(av) = args[1] {
                            is_array_var.insert(vk_of(cur_ver, av));
                        }
                    }
                    _ => {
                        if let Some(Decl::Fdecl { params, .. }) = func_map.get(f) {
                            for (p, a) in params.iter().zip(args.iter()) {
                                if let Arg::Var(av) = a {
                                    uf.union(vk_of(cur_ver, *av), VarKey(f.clone(), p.x));
                                }
                            }
                        } else {
                            // External function call: any arg or result is NOT a closed-world flat array!
                            poisoned_vars.insert(vk(*x));
                            for a in args {
                                if let Arg::Var(av) = a {
                                    poisoned_vars.insert(vk_of(cur_ver, *av));
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    match &b.term {
        Terminal::Ret(Arg::Var(rv)) => {
            if !nz.contains(rv) {
                let rk = vk_of(cur_ver, *rv);
                fn_ret_vars.entry(fn_name.clone()).or_default().push(rk);
            }
        }
        Terminal::Jmp(j, args) => {
            if let Some(ps) = jp_params.get(j) {
                for (&px, a) in ps.iter().zip(args.iter()) {
                    if let Arg::Var(av) = a
                        && !nz.contains(av)
                    {
                        uf.union(vk_of(cur_ver, *av), vk(px));
                    }
                }
            }
        }
        Terminal::Case { x, alts, .. } => {
            let has_zero_arm = alts
                .iter()
                .any(|o| matches!(o, Alt::Ctor(ci, _) if ci.cidx == 0));
            for a in alts {
                let is_nonzero_arm = match a {
                    Alt::Ctor(ci, _) => ci.cidx != 0,
                    Alt::Default(_) => has_zero_arm,
                };
                let mut aver = cur_ver.clone();
                let mut aslots = cur_slots.clone();
                let mut anz = nz.clone();
                if is_nonzero_arm {
                    anz.insert(*x);
                }
                collect_array_graph(
                    fn_name,
                    a.body(),
                    func_map,
                    provider,
                    uf,
                    is_array_var,
                    array_creators,
                    poisoned_vars,
                    elem_obs,
                    prod_edges,
                    inherit_edges,
                    proj_edges,
                    fn_ret_vars,
                    jp_params,
                    &mut aver,
                    &mut aslots,
                    &anz,
                    synth_var_id,
                    var_versions,
                    set_versions,
                );
            }
        }
        _ => {}
    }
}

fn link_call_returns(
    fn_name: &Name,
    b: &FnBody,
    func_map: &FxMap<Name, &Decl>,
    fn_ret_vars: &FxMap<Name, Vec<VarKey>>,
    uf: &mut UnionFind,
) {
    let vk = |v: VarId| VarKey(fn_name.clone(), v);
    for i in &b.instrs {
        match i {
            Instr::Jdecl(_, _, jb) => link_call_returns(fn_name, jb, func_map, fn_ret_vars, uf),
            Instr::Vdecl(x, _, Expr::Fap(f, _)) if func_map.contains_key(f) => {
                if let Some(rvars) = fn_ret_vars.get(f) {
                    for rk in rvars {
                        uf.union(vk(*x), rk.clone());
                    }
                }
            }
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            link_call_returns(fn_name, a.body(), func_map, fn_ret_vars, uf);
        }
    }
}

fn var_is_in_array_roots(
    fn_name: &Name,
    v: VarId,
    uf: &mut UnionFind,
    array_roots: &FxSet<VarKey>,
) -> bool {
    let k = VarKey(fn_name.clone(), v);
    let r = uf.find(&k);
    array_roots.contains(&r)
}

#[allow(clippy::too_many_arguments)]
fn poison_if_arr_or_prod(
    fn_name: &Name,
    v: VarId,
    uf: &mut UnionFind,
    array_roots: &FxSet<VarKey>,
    prod_contains_arr: &FxMap<VarKey, Vec<VarKey>>,
    var_versions: &FxMap<(Name, VarId), Vec<VarKey>>,
    cur_ver: &FxMap<VarId, VarKey>,
    in_jdecl: bool,
    poisoned_vars: &mut FxSet<VarKey>,
) {
    let mut check_key = |k: VarKey| {
        let r = uf.find(&k);
        if array_roots.contains(&r) {
            poisoned_vars.insert(k);
        }
        if let Some(ars) = prod_contains_arr.get(&r) {
            for ar in ars {
                poisoned_vars.insert(ar.clone());
            }
        }
    };
    if in_jdecl {
        // Inside a `Jdecl`, an outer variable `v` could arrive from any `Jmp` site carrying any
        // post-`Set` version: conservatively check the base key AND all versions of `v`.
        check_key(VarKey(fn_name.clone(), v));
        if let Some(vers) = var_versions.get(&(fn_name.clone(), v)) {
            for vk in vers {
                check_key(vk.clone());
            }
        }
    } else if let Some(live_vk) = cur_ver.get(&v) {
        // Flow-sensitive exact live version after `Set(v, k, _)` (whose `prod_edges` already
        // carry every surviving slot of `v`, without falsely poisoning an earlier overwritten
        // `EST.Out.ok` payload!).
        check_key(live_vk.clone());
    } else {
        check_key(VarKey(fn_name.clone(), v));
    }
}

#[allow(clippy::too_many_arguments)]
fn audit_array_escapes(
    fn_name: &Name,
    b: &FnBody,
    func_map: &FxMap<Name, &Decl>,
    uf: &mut UnionFind,
    array_roots: &FxSet<VarKey>,
    prod_contains_arr: &FxMap<VarKey, Vec<VarKey>>,
    known_prod_roots: &FxSet<VarKey>,
    var_versions: &FxMap<(Name, VarId), Vec<VarKey>>,
    set_versions: &[(Name, VarId, VarKey)],
    set_ver_cursor: &mut usize,
    cur_ver: &mut FxMap<VarId, VarKey>,
    in_jdecl: bool,
    known_tracked_vars: &FxSet<VarId>,
    nonzero_tag_vars: &FxSet<VarId>,
    poisoned_vars: &mut FxSet<VarKey>,
) {
    let mut tracked_vars = known_tracked_vars.clone();
    let mut nz = nonzero_tag_vars.clone();
    for i in &b.instrs {
        match i {
            Instr::Jdecl(_, ps, jb) => {
                let mut jt = tracked_vars.clone();
                let mut jnz = nz.clone();
                let mut jver = cur_ver.clone();
                for p in ps {
                    jt.remove(&p.x);
                    jnz.remove(&p.x);
                    jver.remove(&p.x);
                }
                audit_array_escapes(
                    fn_name,
                    jb,
                    func_map,
                    uf,
                    array_roots,
                    prod_contains_arr,
                    known_prod_roots,
                    var_versions,
                    set_versions,
                    set_ver_cursor,
                    &mut jver,
                    true,
                    &jt,
                    &jnz,
                    poisoned_vars,
                );
            }
            Instr::SetTag(x, tag) => {
                if *tag == 0 {
                    nz.remove(x);
                } else {
                    nz.insert(*x);
                    tracked_vars.remove(x);
                }
            }
            Instr::Vdecl(x, _, Expr::Ctor(ci, args)) => {
                if is_tracked_container_ctor(ci) {
                    tracked_vars.insert(*x);
                } else {
                    for a in args {
                        if let Arg::Var(v) = a {
                            poison_if_arr_or_prod(
                                fn_name,
                                *v,
                                uf,
                                array_roots,
                                prod_contains_arr,
                                var_versions,
                                cur_ver,
                                in_jdecl,
                                poisoned_vars,
                            );
                        }
                    }
                }
            }
            Instr::Vdecl(_, _, Expr::Pap(_, args)) => {
                for a in args {
                    if let Arg::Var(v) = a {
                        poison_if_arr_or_prod(
                            fn_name,
                            *v,
                            uf,
                            array_roots,
                            prod_contains_arr,
                            var_versions,
                            cur_ver,
                            in_jdecl,
                            poisoned_vars,
                        );
                    }
                }
            }
            Instr::Vdecl(_, _, Expr::Ap(f, args)) => {
                poison_if_arr_or_prod(
                    fn_name,
                    *f,
                    uf,
                    array_roots,
                    prod_contains_arr,
                    var_versions,
                    cur_ver,
                    in_jdecl,
                    poisoned_vars,
                );
                for a in args {
                    if let Arg::Var(v) = a {
                        poison_if_arr_or_prod(
                            fn_name,
                            *v,
                            uf,
                            array_roots,
                            prod_contains_arr,
                            var_versions,
                            cur_ver,
                            in_jdecl,
                            poisoned_vars,
                        );
                    }
                }
            }
            Instr::Vdecl(_, _, Expr::Fap(f, args)) => {
                if !func_map.contains_key(f) && !is_array_op_name(f) {
                    for a in args {
                        if let Arg::Var(v) = a {
                            poison_if_arr_or_prod(
                                fn_name,
                                *v,
                                uf,
                                array_roots,
                                prod_contains_arr,
                                var_versions,
                                cur_ver,
                                in_jdecl,
                                poisoned_vars,
                            );
                        }
                    }
                }
            }
            Instr::Vdecl(x, _, Expr::Reuse(p, ci, _, args)) => {
                // `p` is a `Reset` slot (recycled container shell — e.g. `EST.Out.ok` or `Prod.mk`),
                // NEVER an `Array`; only poison `p` if `p` itself is in `array_roots` (same rule
                // as `Expr::Reset` below!).
                if var_is_in_array_roots(fn_name, *p, uf, array_roots) {
                    poisoned_vars.insert(VarKey(fn_name.clone(), *p));
                }
                if is_tracked_container_ctor(ci) {
                    tracked_vars.insert(*x);
                } else {
                    for a in args {
                        if let Arg::Var(v) = a {
                            poison_if_arr_or_prod(
                                fn_name,
                                *v,
                                uf,
                                array_roots,
                                prod_contains_arr,
                                var_versions,
                                cur_ver,
                                in_jdecl,
                                poisoned_vars,
                            );
                        }
                    }
                }
            }
            Instr::Vdecl(
                _,
                _,
                Expr::Proj(_, p) | Expr::UProj(_, p) | Expr::SProj(_, _, p) | Expr::Reset(_, p),
            ) => {
                // `Proj` on a `Prod` is allowed (handled via `proj_edges`); `Proj`/`Reset` directly
                // on an `Array` root is not!
                if var_is_in_array_roots(fn_name, *p, uf, array_roots) {
                    poisoned_vars.insert(VarKey(fn_name.clone(), *p));
                }
            }
            Instr::Set(x, k, a) => {
                if var_is_in_array_roots(fn_name, *x, uf, array_roots) {
                    poisoned_vars.insert(VarKey(fn_name.clone(), *x));
                }
                let x_root = uf.find(&VarKey(fn_name.clone(), *x));
                if !known_prod_roots.contains(&x_root)
                    && !tracked_vars.contains(x)
                    && let Arg::Var(v) = a
                {
                    poison_if_arr_or_prod(
                        fn_name,
                        *v,
                        uf,
                        array_roots,
                        prod_contains_arr,
                        var_versions,
                        cur_ver,
                        in_jdecl,
                        poisoned_vars,
                    );
                }
                if *k < 2
                    && matches!(a, Arg::Var(_))
                    && let Some((sn, sx, svk)) = set_versions.get(*set_ver_cursor)
                {
                    debug_assert!(sn == fn_name && sx == x);
                    if sn == fn_name && sx == x {
                        cur_ver.insert(*x, svk.clone());
                        *set_ver_cursor += 1;
                    }
                }
            }
            _ => {}
        }
    }
    match &b.term {
        Terminal::Ret(Arg::Var(rv)) if fn_name.last_str() == Some("main") => {
            // If `rv` is dynamically proven to have `cidx != 0` (e.g. early-returning an
            // `EST.Out.error` from `main : IO Unit`), it CANNOT be a `cidx == 0` `Prod.mk` or
            // `EST.Out.ok` container holding an `Array`!
            if !nz.contains(rv) {
                poison_if_arr_or_prod(
                    fn_name,
                    *rv,
                    uf,
                    array_roots,
                    prod_contains_arr,
                    var_versions,
                    cur_ver,
                    in_jdecl,
                    poisoned_vars,
                );
            }
        }
        Terminal::Case { x, alts, .. } => {
            if var_is_in_array_roots(fn_name, *x, uf, array_roots) {
                poisoned_vars.insert(VarKey(fn_name.clone(), *x));
            }
            let has_zero_arm = alts
                .iter()
                .any(|o| matches!(o, Alt::Ctor(ci, _) if ci.cidx == 0));
            for a in alts {
                let mut arm_tracked = tracked_vars.clone();
                let mut arm_nonzero = nz.clone();
                let mut arm_ver = cur_ver.clone();
                match a {
                    Alt::Ctor(ci, _) => {
                        if is_tracked_container_ctor(ci) {
                            arm_tracked.insert(*x);
                        }
                        if ci.cidx != 0 {
                            arm_nonzero.insert(*x);
                        }
                    }
                    Alt::Default(_) if has_zero_arm => {
                        arm_nonzero.insert(*x);
                    }
                    Alt::Default(_) => {}
                }
                audit_array_escapes(
                    fn_name,
                    a.body(),
                    func_map,
                    uf,
                    array_roots,
                    prod_contains_arr,
                    known_prod_roots,
                    var_versions,
                    set_versions,
                    set_ver_cursor,
                    &mut arm_ver,
                    in_jdecl,
                    &arm_tracked,
                    &arm_nonzero,
                    poisoned_vars,
                );
            }
        }
        _ => {}
    }
}

/// Rewrites flat `Array` operations inside one function body and populates `ann`.
fn rewrite_flat_array_body(
    b: &FnBody,
    fvars: &FxMap<VarId, FlatStructShape>,
    pvars: &FxSet<VarId>,
    flat_clone_names: &FxMap<Name, Name>,
    ann: &mut FlatArrayAnnotations,
    next_var: &mut u32,
) -> (FnBody, bool) {
    // Pass A: Rewrite `MkEmpty`, `Push`, `Set` (pulling scalar fields directly from local `SSet`s
    // when available!), and redirect local calls to `_slean_flat` clones (whether flat arrays flow
    // through arguments, return values, or `Prod` wrappers).
    let mut local_ssets: FxMap<VarId, FxMap<u32, VarId>> = FxMap::default();
    let b1 = rewrite_flat_writes(
        b,
        fvars,
        pvars,
        flat_clone_names,
        &mut local_ssets,
        ann,
        next_var,
    );

    // Pass B: Prune dead `isShared` reuse JPs whose ONLY consumer was a now-scalarized `Array.set!`
    // (such as `runArrayVec3.spec_1`'s `block_3`/`block_4`!) so `get!Internal` results only have
    // `SProj` uses left!
    let b2 = simplify_dead_set_shells(b1);

    // Pass C: Rewrite `Array.get!Internal*` / `Array.uget*` / `Array.fget` / `Array.getInternal*`
    // on flat arrays:
    // - If `res` has ONLY `SProj(0, off, res)` or `Unbox(res)` (+ optional `Dec(res)`) uses AND
    //   every read occurs in the same straight-line block strictly before any instruction that
    //   could free, mutate, or reallocate the array (or any alias in `fvars`) -> `ElemPtr` (0 alloc!).
    // - Else -> `GetCtor` for owned getters (or bail out for `*Borrowed` getters so a newly
    //   allocated `Ctor` is never leaked!).
    let mut non_sproj_uses: FxSet<VarId> = FxSet::default();
    collect_non_sproj_uses(&b2, &mut non_sproj_uses);
    let mut borrowed_fallback_failed = false;
    let b3 = rewrite_flat_reads_with_ptrs(
        b2,
        fvars,
        &non_sproj_uses,
        &FxSet::default(),
        ann,
        &mut borrowed_fallback_failed,
    );
    (b3, borrowed_fallback_failed)
}

fn extract_scalar_args(
    elem_var: VarId,
    shape: &FlatStructShape,
    local_ssets: &FxMap<VarId, FxMap<u32, VarId>>,
    next_var: &mut u32,
    out: &mut Vec<Instr>,
    drop_elem: bool,
) -> Vec<Arg> {
    let mut fargs = Vec::with_capacity(shape.fields.len());
    if let Some(smap) = local_ssets.get(&elem_var)
        && shape.fields.iter().all(|(o, _)| smap.contains_key(o))
    {
        for (o, _) in &shape.fields {
            fargs.push(Arg::Var(smap[o]));
        }
        if drop_elem {
            out.push(Instr::Dec {
                x: elem_var,
                n: 1,
                check: true,
                persistent: true,
            });
        }
    } else {
        for (o, ty) in &shape.fields {
            *next_var += 1;
            let sv = *next_var;
            out.push(Instr::Vdecl(sv, ty.clone(), Expr::SProj(0, *o, elem_var)));
            fargs.push(Arg::Var(sv));
        }
        if drop_elem {
            out.push(Instr::Dec {
                x: elem_var,
                n: 1,
                check: true,
                persistent: true,
            });
        }
    }
    fargs
}

fn rewrite_flat_writes(
    b: &FnBody,
    fvars: &FxMap<VarId, FlatStructShape>,
    pvars: &FxSet<VarId>,
    flat_clone_names: &FxMap<Name, Name>,
    local_ssets: &mut FxMap<VarId, FxMap<u32, VarId>>,
    ann: &mut FlatArrayAnnotations,
    next_var: &mut u32,
) -> FnBody {
    let mut out = Vec::with_capacity(b.instrs.len() + 4);
    for i in &b.instrs {
        match i {
            Instr::SSet(x, 0, off, y, ty) => {
                local_ssets.entry(*x).or_default().insert(*off, *y);
                out.push(Instr::SSet(*x, 0, *off, *y, ty.clone()));
            }
            Instr::Vdecl(x, ty, Expr::Box(bt, y)) if is_heap_boxed_scalar_ty(bt) => {
                local_ssets.entry(*x).or_default().insert(0, *y);
                out.push(Instr::Vdecl(*x, ty.clone(), Expr::Box(bt.clone(), *y)));
            }
            Instr::Vdecl(x, ty, Expr::Fap(f, args)) => {
                let fs = f.to_string();
                if matches!(fs.as_str(), "Array.emptyWithCapacity" | "Array.mkEmpty")
                    && let Some(sh) = fvars.get(x)
                    && args.len() >= 2
                {
                    ann.ops.insert(
                        *x,
                        FlatArrayOp::MkEmpty {
                            elem_size: sh.elem_size(),
                        },
                    );
                    out.push(Instr::Vdecl(
                        *x,
                        ty.clone(),
                        Expr::Fap(f.clone(), vec![args[1].clone()]),
                    ));
                    continue;
                }
                if fs == "Array.push"
                    && let Some(sh) = fvars.get(x)
                    && args.len() >= 3
                    && let Arg::Var(ev) = args[2]
                {
                    let mut new_args = vec![args[1].clone()];
                    let fargs = extract_scalar_args(ev, sh, local_ssets, next_var, &mut out, true);
                    new_args.extend(fargs);
                    ann.ops.insert(
                        *x,
                        FlatArrayOp::Push {
                            elem_size: sh.elem_size(),
                            fields: sh.fields.clone(),
                        },
                    );
                    out.push(Instr::Vdecl(*x, ty.clone(), Expr::Fap(f.clone(), new_args)));
                    continue;
                }
                if matches!(fs.as_str(), "Array.set!" | "Array.uset" | "Array.fset")
                    && let Some(sh) = fvars.get(x)
                    && args.len() >= 4
                    && let Arg::Var(ev) = args[3]
                {
                    let checked = fs == "Array.set!";
                    let idx_is_usize = fs == "Array.uset";
                    let mut new_args = vec![args[1].clone(), args[2].clone()];
                    let fargs = extract_scalar_args(ev, sh, local_ssets, next_var, &mut out, true);
                    new_args.extend(fargs);
                    ann.ops.insert(
                        *x,
                        FlatArrayOp::Set {
                            elem_size: sh.elem_size(),
                            fields: sh.fields.clone(),
                            checked,
                            idx_is_usize,
                        },
                    );
                    out.push(Instr::Vdecl(*x, ty.clone(), Expr::Fap(f.clone(), new_args)));
                    continue;
                }
                if matches!(
                    fs.as_str(),
                    "Array.swap" | "Array.fswap" | "Array.swapIfInBounds"
                ) && let Some(sh) = fvars.get(x)
                    && args.len() >= 4
                {
                    let checked = fs == "Array.swapIfInBounds";
                    let new_args = vec![args[1].clone(), args[2].clone(), args[3].clone()];
                    ann.ops.insert(
                        *x,
                        FlatArrayOp::Swap {
                            elem_size: sh.elem_size(),
                            checked,
                        },
                    );
                    out.push(Instr::Vdecl(*x, ty.clone(), Expr::Fap(f.clone(), new_args)));
                    continue;
                }
                // Redirect local call to `_slean_flat` if passing OR returning a flat array (or a
                // `Prod` containing one)!
                if let Some(cname) = flat_clone_names.get(f)
                    && (fvars.contains_key(x)
                        || pvars.contains(x)
                        || args.iter().any(
                            |a| matches!(a, Arg::Var(v) if fvars.contains_key(v) || pvars.contains(v)),
                        ))
                {
                    out.push(Instr::Vdecl(
                        *x,
                        ty.clone(),
                        Expr::Fap(cname.clone(), args.clone()),
                    ));
                    continue;
                }
                out.push(Instr::Vdecl(
                    *x,
                    ty.clone(),
                    Expr::Fap(f.clone(), args.clone()),
                ));
            }
            Instr::Jdecl(j, ps, jb) => {
                let mut js = local_ssets.clone();
                for p in ps {
                    js.remove(&p.x);
                }
                let jb2 =
                    rewrite_flat_writes(jb, fvars, pvars, flat_clone_names, &mut js, ann, next_var);
                out.push(Instr::Jdecl(*j, ps.clone(), jb2));
            }
            other => out.push(other.clone()),
        }
    }
    let term = match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid: tid.clone(),
            x: *x,
            x_ty: x_ty.clone(),
            alts: alts
                .iter()
                .map(|a| {
                    let mut cs = local_ssets.clone();
                    let ab = rewrite_flat_writes(
                        a.body(),
                        fvars,
                        pvars,
                        flat_clone_names,
                        &mut cs,
                        ann,
                        next_var,
                    );
                    match a {
                        Alt::Ctor(ci, _) => Alt::Ctor(ci.clone(), ab),
                        Alt::Default(_) => Alt::Default(ab),
                    }
                })
                .collect(),
        },
        t => t.clone(),
    };
    FnBody { instrs: out, term }
}

/// Cleans up `block_4 (x_25)` / `block_3 (x_15, x_16)` reuse shells after `Array.set!` stops using
/// `x_25` (so `x_11` from `Array.get!Internal` loses its dead `isShared x_11` branch and becomes a
/// zero-allocation `ElemPtr`!).
fn simplify_dead_set_shells(mut b: FnBody) -> FnBody {
    for _ in 0..3 {
        let mut changed = false;
        b = drop_dead_jp_params_and_is_shared(b, &mut changed);
        if !changed {
            break;
        }
    }
    b
}

fn drop_dead_jp_params_and_is_shared(b: FnBody, changed: &mut bool) -> FnBody {
    // Look for `Jdecl(j, ps, jb)` where `p` in `ps` is ONLY used in `SSet(p, ..)` and `Dec(p)`
    // (dead after `Array.set!` was scalarized!): strip `SSet(p, ..)` and `Dec(p)` inside `jb`, and
    // erase the dead `Ctor` / `isShared` case that existed solely to supply `p`!
    let mut dead_jp_param_idx: FxMap<JoinPointId, FxSet<usize>> = FxMap::default();
    let mut instrs = Vec::with_capacity(b.instrs.len());
    let mut dead_is_shared_vars: FxSet<VarId> = FxSet::default();

    for i in b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) => {
                let jb = drop_dead_jp_params_and_is_shared(jb, changed);
                let mut dead_pvars = FxSet::default();
                let mut dead_idxs = FxSet::default();
                let mut real_uses = FxSet::default();
                let mut dummy_ctors = FxSet::default();
                collect_flat_ctor_uses(&jb, &mut dummy_ctors, &mut real_uses);
                for (idx, p) in ps.iter().enumerate() {
                    if p.ty.is_obj() && !real_uses.contains(&p.x) {
                        dead_pvars.insert(p.x);
                        dead_idxs.insert(idx);
                    }
                }
                let jb = if !dead_pvars.is_empty() {
                    *changed = true;
                    dead_jp_param_idx.insert(j, dead_idxs);
                    strip_dead_vars(jb, &dead_pvars)
                } else {
                    jb
                };
                // Also if a JP `j` has `Case(flag)` where BOTH arms jump to the SAME `target_jp`
                // with identical live args (after `x_25` became dead!), collapse the `Case`!
                let jb = collapse_identical_jmp_case(jb, &dead_jp_param_idx, changed);
                instrs.push(Instr::Jdecl(j, ps, jb));
            }
            Instr::Vdecl(x, ty, Expr::IsShared(p)) => {
                dead_is_shared_vars.insert(x);
                instrs.push(Instr::Vdecl(x, ty, Expr::IsShared(p)));
            }
            other => instrs.push(other),
        }
    }

    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => {
            // If `x` is an `isShared` variable and ALL arms end in `Jmp(j, args)` where the only
            // differing args are dead params (or `x` itself isn't used in `j`!), collapse to ONE
            // `Jmp` and drop `isShared` + `dec`!
            if dead_is_shared_vars.contains(&x)
                && alts.len() == 2
                && let (Terminal::Jmp(j0, a0), Terminal::Jmp(j1, a1)) =
                    (&alts[0].body().term, &alts[1].body().term)
                && j0 == j1
                && let Some(dead_idxs) = dead_jp_param_idx.get(j0)
                && a0.len() == a1.len()
                && a0
                    .iter()
                    .zip(a1.iter())
                    .enumerate()
                    .all(|(k, (u, v))| dead_idxs.contains(&k) || u == v)
                && alts[0].body().instrs.is_empty()
                && alts[1]
                    .body()
                    .instrs
                    .iter()
                    .all(|i| matches!(i, Instr::Dec { .. }))
            {
                // Replace with `Bool.true` arm (which frees the dummy handle via `dec` and jumps
                // with `Erased` for the dead slot!) and delete the `isShared` Vdecl!
                *changed = true;
                instrs.retain(|i| !matches!(i, Instr::Vdecl(vx, _, Expr::IsShared(_)) if *vx == x));
                instrs.extend(alts[1].body().instrs.clone());
                let new_args: Vec<Arg> = a1
                    .iter()
                    .enumerate()
                    .map(|(k, a)| {
                        if dead_idxs.contains(&k) {
                            Arg::Erased
                        } else {
                            a.clone()
                        }
                    })
                    .collect();
                return FnBody {
                    instrs,
                    term: Terminal::Jmp(*j1, new_args),
                };
            }
            Terminal::Case {
                tid,
                x,
                x_ty,
                alts: alts
                    .into_iter()
                    .map(|a| match a {
                        Alt::Ctor(ci, ab) => {
                            Alt::Ctor(ci, drop_dead_jp_params_and_is_shared(ab, changed))
                        }
                        Alt::Default(ab) => {
                            Alt::Default(drop_dead_jp_params_and_is_shared(ab, changed))
                        }
                    })
                    .collect(),
            }
        }
        Terminal::Jmp(j, args) => {
            if let Some(dead_idxs) = dead_jp_param_idx.get(&j) {
                let new_args: Vec<Arg> = args
                    .into_iter()
                    .enumerate()
                    .map(|(k, a)| {
                        if dead_idxs.contains(&k) {
                            Arg::Erased
                        } else {
                            a
                        }
                    })
                    .collect();
                Terminal::Jmp(j, new_args)
            } else {
                Terminal::Jmp(j, args)
            }
        }
        t => t,
    };

    FnBody { instrs, term }
}

fn collapse_identical_jmp_case(
    b: FnBody,
    dead_jp_param_idx: &FxMap<JoinPointId, FxSet<usize>>,
    changed: &mut bool,
) -> FnBody {
    if let Terminal::Case { alts, .. } = &b.term
        && alts.len() == 2
        && let (Terminal::Jmp(j0, a0), Terminal::Jmp(j1, a1)) =
            (&alts[0].body().term, &alts[1].body().term)
        && j0 == j1
        && let Some(dead_idxs) = dead_jp_param_idx.get(j0)
        && a0.len() == a1.len()
        && a0
            .iter()
            .zip(a1.iter())
            .enumerate()
            .all(|(k, (u, v))| dead_idxs.contains(&k) || u == v)
        && alts[0].body().instrs.is_empty()
        && alts[1]
            .body()
            .instrs
            .iter()
            .all(|i| matches!(i, Instr::Vdecl(_, _, Expr::Ctor(ci, _)) if is_flat_scalar_ctor(ci)))
    {
        *changed = true;
        let new_args: Vec<Arg> = a0
            .iter()
            .enumerate()
            .map(|(k, a)| {
                if dead_idxs.contains(&k) {
                    Arg::Erased
                } else {
                    a.clone()
                }
            })
            .collect();
        return FnBody {
            instrs: b.instrs,
            term: Terminal::Jmp(*j0, new_args),
        };
    }
    b
}

/// Records every variable `v` that has ANY use other than `Expr::SProj(0, _, v)` or `Instr::Dec(v)`.
fn collect_non_sproj_uses(b: &FnBody, out: &mut FxSet<VarId>) {
    let mark = |args: &[Arg], out: &mut FxSet<VarId>| {
        for a in args {
            if let Arg::Var(v) = a {
                out.insert(*v);
            }
        }
    };
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::SProj(0, _, _)) => {}
            Instr::Vdecl(_, ty, Expr::Unbox(_)) if is_heap_boxed_scalar_ty(ty) => {}
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, a) | Expr::Fap(_, a) | Expr::Pap(_, a) => mark(a, out),
                Expr::Reuse(p, _, _, a) | Expr::Ap(p, a) => {
                    out.insert(*p);
                    mark(a, out);
                }
                Expr::Reset(_, p)
                | Expr::Proj(_, p)
                | Expr::UProj(_, p)
                | Expr::SProj(_, _, p)
                | Expr::Box(_, p)
                | Expr::Unbox(p)
                | Expr::IsShared(p) => {
                    out.insert(*p);
                }
                Expr::Lit(..) => {}
            },
            Instr::Jdecl(_, _, jb) => collect_non_sproj_uses(jb, out),
            Instr::Set(x, _, a) => {
                out.insert(*x);
                if let Arg::Var(v) = a {
                    out.insert(*v);
                }
            }
            Instr::SetTag(x, _) | Instr::Del(x) => {
                out.insert(*x);
            }
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                out.insert(*x);
                out.insert(*y);
            }
            Instr::Inc { x, .. } => {
                out.insert(*x);
            }
            Instr::Dec { .. } => {}
        }
    }
    match &b.term {
        Terminal::Ret(Arg::Var(v)) => {
            out.insert(*v);
        }
        Terminal::Jmp(_, a) => mark(a, out),
        Terminal::Case { x, alts, .. } => {
            out.insert(*x);
            for a in alts {
                collect_non_sproj_uses(a.body(), out);
            }
        }
        _ => {}
    }
}

/// Returns `true` iff `b` contains any `Expr::SProj(_, _, v)` or `Expr::Unbox(v)` referencing `var`.
fn body_has_sproj_of(b: &FnBody, var: VarId) -> bool {
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::SProj(_, _, p) | Expr::Unbox(p)) if *p == var => return true,
            Instr::Jdecl(_, _, jb) if body_has_sproj_of(jb, var) => return true,
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            if body_has_sproj_of(a.body(), var) {
                return true;
            }
        }
    }
    false
}

/// Returns `true` iff `instr` may free, mutate, or reallocate `arr` (or `def_var`, or any aliased
/// flat array in `fvars`). Pure read-only array ops (`Array.size`, `Array.get!*`, `Array.uget`,
/// `Array.fget`) and pure non-array ops return `false`.
fn instr_may_mutate_or_free_array(
    instr: &Instr,
    arr: VarId,
    def_var: Option<VarId>,
    fvars: &FxMap<VarId, FlatStructShape>,
) -> bool {
    let is_watched = |v: VarId| v == arr || Some(v) == def_var || fvars.contains_key(&v);
    match instr {
        Instr::Dec { x, .. } | Instr::Del(x) => is_watched(*x),
        Instr::Vdecl(_, _, Expr::Fap(f, args)) => {
            let fs = f.to_string();
            if matches!(
                fs.as_str(),
                "Array.size"
                    | "Array.get!Internal"
                    | "Array.get!InternalBorrowed"
                    | "Array.getInternal"
                    | "Array.getInternalBorrowed"
                    | "Array.uget"
                    | "Array.ugetBorrowed"
                    | "Array.fget"
            ) {
                return false;
            }
            // Any other call taking a flat array (e.g. `Array.set!`, `Array.push`, helper fn)
            // or `def_var` may mutate, reallocate, or free the borrowed backing storage!
            args.iter()
                .any(|a| matches!(a, Arg::Var(v) if is_watched(*v)))
        }
        Instr::Vdecl(_, _, Expr::Ap(..) | Expr::Pap(..)) => true,
        Instr::Vdecl(_, _, Expr::Reset(_, p) | Expr::Reuse(p, ..)) => is_watched(*p),
        _ => false,
    }
}

/// Proves that borrowing a raw element pointer (`FlatArrayOp::ElemPtr`) for `elem_var` read from
/// `arr` (with optional checked OOB fallback `def_var`) has NO use-after-free and NO stale-read
/// hazard:
/// 1. `elem_var` has only `SProj(0, _, elem_var)` (+ optional `Dec(elem_var)`) uses;
/// 2. EVERY `SProj(0, _, elem_var)` appears in the straight-line instruction list `rest` strictly
///    BEFORE any instruction that could free, mutate, or reallocate `arr`, `def_var`, or any
///    flat-array alias in `fvars`; and
/// 3. NO `SProj` of `elem_var` appears inside any nested `Jdecl` or `Case` arm (which could run
///    after a mutation/free on another path).
fn elem_ptr_is_safe(
    elem_var: VarId,
    arr: VarId,
    def_var: Option<VarId>,
    rest: &[Instr],
    term: &Terminal,
    fvars: &FxMap<VarId, FlatStructShape>,
    non_sproj_uses: &FxSet<VarId>,
) -> bool {
    if non_sproj_uses.contains(&elem_var) {
        return false;
    }
    let mut arr_touched = false;
    for instr in rest {
        match instr {
            Instr::Vdecl(_, _, Expr::SProj(0, _, p)) if *p == elem_var => {
                if arr_touched {
                    return false;
                }
            }
            Instr::Vdecl(_, ty, Expr::Unbox(p))
                if *p == elem_var && is_heap_boxed_scalar_ty(ty) =>
            {
                if arr_touched {
                    return false;
                }
            }
            Instr::Jdecl(_, _, jb) => {
                if body_has_sproj_of(jb, elem_var) {
                    return false;
                }
            }
            _ => {
                if instr_may_mutate_or_free_array(instr, arr, def_var, fvars) {
                    arr_touched = true;
                }
            }
        }
    }
    if let Terminal::Case { alts, .. } = term {
        for a in alts {
            if body_has_sproj_of(a.body(), elem_var) {
                return false;
            }
        }
    }
    true
}

fn rewrite_flat_reads_with_ptrs(
    b: FnBody,
    fvars: &FxMap<VarId, FlatStructShape>,
    non_sproj_uses: &FxSet<VarId>,
    outer_ptrs: &FxSet<VarId>,
    ann: &mut FlatArrayAnnotations,
    borrowed_fallback_failed: &mut bool,
) -> FnBody {
    let mut elem_ptr_vars = outer_ptrs.clone();
    let instrs = b.instrs;
    let term_in = b.term;
    let mut out = Vec::with_capacity(instrs.len());
    for idx in 0..instrs.len() {
        let rest = &instrs[idx + 1..];
        match &instrs[idx] {
            Instr::Vdecl(x, ty, Expr::Fap(f, args)) => {
                let fs = f.to_string();
                if matches!(
                    fs.as_str(),
                    "Array.get!Internal" | "Array.get!InternalBorrowed"
                ) && args.len() >= 4
                    && let Arg::Var(av) = args[2]
                    && let Some(sh) = fvars.get(&av)
                {
                    let is_borrowed = fs == "Array.get!InternalBorrowed";
                    let def_var = match args[1] {
                        Arg::Var(dv) => Some(dv),
                        Arg::Erased => None,
                    };
                    let new_args = vec![args[2].clone(), args[3].clone(), args[1].clone()];
                    if elem_ptr_is_safe(*x, av, def_var, rest, &term_in, fvars, non_sproj_uses) {
                        ann.ops.insert(
                            *x,
                            FlatArrayOp::ElemPtr {
                                elem_size: sh.elem_size(),
                                checked: true,
                                idx_is_usize: false,
                            },
                        );
                        ann.raw_sproj_ptrs.insert(*x);
                        elem_ptr_vars.insert(*x);
                    } else if is_borrowed {
                        *borrowed_fallback_failed = true;
                    } else {
                        ann.ops.insert(
                            *x,
                            FlatArrayOp::GetCtor {
                                ctor: sh.ctor.clone(),
                                fields: sh.fields.clone(),
                                checked: true,
                                idx_is_usize: false,
                            },
                        );
                    }
                    out.push(Instr::Vdecl(*x, ty.clone(), Expr::Fap(f.clone(), new_args)));
                    continue;
                }
                if matches!(
                    fs.as_str(),
                    "Array.uget"
                        | "Array.ugetBorrowed"
                        | "Array.fget"
                        | "Array.getInternal"
                        | "Array.getInternalBorrowed"
                ) && args.len() >= 3
                    && let Arg::Var(av) = args[1]
                    && let Some(sh) = fvars.get(&av)
                {
                    let is_borrowed = matches!(
                        fs.as_str(),
                        "Array.ugetBorrowed" | "Array.getInternalBorrowed"
                    );
                    let idx_is_usize = matches!(fs.as_str(), "Array.uget" | "Array.ugetBorrowed");
                    let new_args = vec![args[1].clone(), args[2].clone(), Arg::Erased];
                    if elem_ptr_is_safe(*x, av, None, rest, &term_in, fvars, non_sproj_uses) {
                        ann.ops.insert(
                            *x,
                            FlatArrayOp::ElemPtr {
                                elem_size: sh.elem_size(),
                                checked: false,
                                idx_is_usize,
                            },
                        );
                        ann.raw_sproj_ptrs.insert(*x);
                        elem_ptr_vars.insert(*x);
                    } else if is_borrowed {
                        *borrowed_fallback_failed = true;
                    } else {
                        ann.ops.insert(
                            *x,
                            FlatArrayOp::GetCtor {
                                ctor: sh.ctor.clone(),
                                fields: sh.fields.clone(),
                                checked: false,
                                idx_is_usize,
                            },
                        );
                    }
                    out.push(Instr::Vdecl(*x, ty.clone(), Expr::Fap(f.clone(), new_args)));
                    continue;
                }
                out.push(instrs[idx].clone());
            }
            Instr::Dec { x, .. } if elem_ptr_vars.contains(x) => {
                // `x` is a raw borrowed element pointer, not an owned heap object!
                continue;
            }
            Instr::Jdecl(j, ps, jb) => {
                let jb2 = rewrite_flat_reads_with_ptrs(
                    jb.clone(),
                    fvars,
                    non_sproj_uses,
                    &elem_ptr_vars,
                    ann,
                    borrowed_fallback_failed,
                );
                out.push(Instr::Jdecl(*j, ps.clone(), jb2));
            }
            other => out.push(other.clone()),
        }
    }
    let term = match term_in {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(ci, ab) => Alt::Ctor(
                        ci,
                        rewrite_flat_reads_with_ptrs(
                            ab,
                            fvars,
                            non_sproj_uses,
                            &elem_ptr_vars,
                            ann,
                            borrowed_fallback_failed,
                        ),
                    ),
                    Alt::Default(ab) => Alt::Default(rewrite_flat_reads_with_ptrs(
                        ab,
                        fvars,
                        non_sproj_uses,
                        &elem_ptr_vars,
                        ann,
                        borrowed_fallback_failed,
                    )),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs: out, term }
}

// =================================================================================================
// Unit tests (positive + negative controls for both Part 3A and Part 3B!)
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{DeclInfo, Param};
    use crate::types::{LitObj, LitVal, Nat};

    fn mk_ctor(name: &str, cidx: u32, size: u32, ssize: u32) -> CtorInfo {
        CtorInfo {
            name: Name::from_dotted(name),
            cidx,
            size,
            usize: 0,
            ssize,
        }
    }

    fn mk_fdecl(name: &str, params: Vec<Param>, ty: IrType, body: FnBody) -> Arc<Decl> {
        let (mv, mj) = recompute_max_ids(&params, &body);
        Arc::new(Decl::Fdecl {
            name: Name::from_dotted(name),
            params,
            ty,
            body,
            info: DeclInfo {
                max_var: mv,
                max_jp: mj,
                ..DeclInfo::default()
            },
        })
    }

    #[test]
    fn nested_struct_inlines_vec3_into_particle_and_eliminates_inner_allocs() {
        let vec3 = mk_ctor("Vec3.mk", 0, 0, 16);
        let part = mk_ctor("Particle.mk", 0, 1, 8);
        let f = mk_fdecl(
            "Test.step",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::Float,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::Float,
                },
                Param {
                    x: 3,
                    borrow: false,
                    ty: IrType::Float,
                },
            ],
            IrType::Float,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(4, IrType::Object, Expr::Ctor(vec3, Vec::new())),
                    Instr::SSet(4, 0, 0, 1, IrType::Float),
                    Instr::SSet(4, 0, 8, 2, IrType::Float),
                    Instr::Vdecl(5, IrType::Object, Expr::Ctor(part, vec![Arg::Var(4)])),
                    Instr::SSet(5, 1, 0, 3, IrType::Float),
                    Instr::Vdecl(6, IrType::Object, Expr::Proj(0, 5)),
                    Instr::Vdecl(7, IrType::Float, Expr::SProj(0, 0, 6)),
                    Instr::Vdecl(8, IrType::Float, Expr::SProj(0, 8, 6)),
                    Instr::Vdecl(9, IrType::Float, Expr::SProj(1, 0, 5)),
                    Instr::Vdecl(
                        10,
                        IrType::Float,
                        Expr::Fap(
                            Name::from_dotted("Float.add"),
                            vec![Arg::Var(7), Arg::Var(8)],
                        ),
                    ),
                    Instr::Vdecl(
                        11,
                        IrType::Float,
                        Expr::Fap(
                            Name::from_dotted("Float.add"),
                            vec![Arg::Var(10), Arg::Var(9)],
                        ),
                    ),
                    Instr::Dec {
                        x: 5,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                ],
                term: Terminal::Ret(Arg::Var(11)),
            },
        );
        let mut funcs = vec![f];
        let mut consts = Vec::new();
        let n = flatten_nested_structs(&mut funcs, &mut consts);
        assert_eq!(n, 1, "Particle.mk should be flattened");

        let Decl::Fdecl { body, .. } = &*funcs[0] else {
            panic!();
        };
        // `Vec3.mk` heap allocation must be gone, and `Particle.mk` must have `size=0, ssize=24`!
        assert!(
            !body.instrs.iter().any(|i| matches!(
                i,
                Instr::Vdecl(_, _, Expr::Ctor(ci, _)) if ci.name == Name::from_dotted("Vec3.mk")
            )),
            "inner Vec3.mk allocation should be eliminated: {body:?}"
        );
        assert!(
            body.instrs.iter().any(|i| matches!(
                i,
                Instr::Vdecl(_, _, Expr::Ctor(ci, args))
                    if ci.name == Name::from_dotted("Particle.mk")
                    && ci.size == 0
                    && ci.ssize == 24
                    && args.is_empty()
            )),
            "Particle.mk should now be flat (size=0, ssize=24): {body:?}"
        );
        // `Proj(0, 5)` should be gone — replaced by inline `SProj(0, 8, 5)` and `SProj(0, 16, 5)`!
        assert!(
            !body
                .instrs
                .iter()
                .any(|i| matches!(i, Instr::Vdecl(_, _, Expr::Proj(0, 5)))),
            "nested Proj should be replaced with inline SProj: {body:?}"
        );
    }

    #[test]
    fn monomorphic_array_of_vec3_flattens_to_sarray_and_boxed_elem_array_does_not() {
        let vec3 = mk_ctor("Vec3.mk", 0, 0, 16);
        let labeled = mk_ctor("Labeled.mk", 0, 1, 8); // has 1 object field -> NOT flat!

        let good = mk_fdecl(
            "Test.flatArr",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::TObject,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::Float,
                },
                Param {
                    x: 3,
                    borrow: false,
                    ty: IrType::Float,
                },
            ],
            IrType::Float,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.emptyWithCapacity"),
                            vec![Arg::Erased, Arg::Var(1)],
                        ),
                    ),
                    Instr::Vdecl(5, IrType::Object, Expr::Ctor(vec3.clone(), Vec::new())),
                    Instr::SSet(5, 0, 0, 2, IrType::Float),
                    Instr::SSet(5, 0, 8, 3, IrType::Float),
                    Instr::Vdecl(
                        6,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.push"),
                            vec![Arg::Erased, Arg::Var(4), Arg::Var(5)],
                        ),
                    ),
                    Instr::Vdecl(7, IrType::Object, Expr::Ctor(vec3, Vec::new())),
                    Instr::SSet(7, 0, 0, 2, IrType::Float),
                    Instr::SSet(7, 0, 8, 3, IrType::Float),
                    Instr::Vdecl(
                        8,
                        IrType::TObject,
                        Expr::Fap(
                            Name::from_dotted("Array.get!InternalBorrowed"),
                            vec![Arg::Erased, Arg::Var(7), Arg::Var(6), Arg::Var(1)],
                        ),
                    ),
                    Instr::Vdecl(9, IrType::Float, Expr::SProj(0, 0, 8)),
                    Instr::Dec {
                        x: 6,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                    Instr::Dec {
                        x: 7,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                ],
                term: Terminal::Ret(Arg::Var(9)),
            },
        );

        let bad = mk_fdecl(
            "Test.boxedArr",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::TObject,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::Object,
                },
                Param {
                    x: 3,
                    borrow: false,
                    ty: IrType::Float,
                },
            ],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.emptyWithCapacity"),
                            vec![Arg::Erased, Arg::Var(1)],
                        ),
                    ),
                    Instr::Vdecl(5, IrType::Object, Expr::Ctor(labeled, vec![Arg::Var(2)])),
                    Instr::SSet(5, 1, 0, 3, IrType::Float),
                    Instr::Vdecl(
                        6,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.push"),
                            vec![Arg::Erased, Arg::Var(4), Arg::Var(5)],
                        ),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(6)),
            },
        );

        let funcs = vec![good, bad];
        let plan = flatten_monomorphic_arrays(&funcs, &[], &|_| None);

        // Positive control: `Test.flatArr` gets `MkEmpty(16)` + `Push(16)` + `ElemPtr(16)` and
        // drops the pushed `Vec3.mk` heap allocation!
        let ann = plan
            .annotations
            .get(&Name::from_dotted("Test.flatArr"))
            .expect("flat Array Vec3 should specialize");
        assert!(matches!(
            ann.ops.get(&4),
            Some(FlatArrayOp::MkEmpty { elem_size: 16 })
        ));
        assert!(matches!(
            ann.ops.get(&6),
            Some(FlatArrayOp::Push { elem_size: 16, .. })
        ));
        assert!(matches!(
            ann.ops.get(&8),
            Some(FlatArrayOp::ElemPtr {
                elem_size: 16,
                checked: true,
                idx_is_usize: false,
            })
        ));
        assert!(ann.raw_sproj_ptrs.contains(&8));

        // Negative control: `Test.boxedArr` (element has `size = 1` object pointer!) stays untouched!
        assert!(
            !plan
                .annotations
                .contains_key(&Name::from_dotted("Test.boxedArr")),
            "negative control: Array of non-flat struct must NOT flatten"
        );
    }

    /// Regression (MV-1): `FlatArrayOp::ElemPtr` MUST NOT be used when `arr` is freed (`Dec`)
    /// or mutated (`Array.set!`) before an `SProj` reads from the borrowed element — it must fall
    /// back to `FlatArrayOp::GetCtor` and preserve `Dec(elem)` (preventing UAF & stale reads!).
    #[test]
    fn mv1_elem_ptr_falls_back_to_get_ctor_when_arr_freed_or_mutated_before_sproj() {
        let vec2 = CtorInfo {
            name: Name::from_dotted("Vec2.mk"),
            cidx: 0,
            size: 0,
            usize: 0,
            ssize: 16,
        };
        let f64_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::Float,
        };
        let obj_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::Object,
        };

        // Case 1 (UAF counterexample): `x := Array.get!Internal def arr 0; dec arr; f := sproj[0,0] x; dec x; ret f`
        let uaf_fn = mk_fdecl(
            "Test.readAfterDec",
            vec![f64_p(1), f64_p(2), obj_p(3)],
            IrType::Float,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("Array.mkEmpty"), vec![Arg::Var(3)]),
                    ),
                    Instr::Vdecl(5, IrType::Object, Expr::Ctor(vec2.clone(), vec![])),
                    Instr::SSet(5, 0, 0, 1, IrType::Float),
                    Instr::SSet(5, 0, 8, 2, IrType::Float),
                    Instr::Vdecl(
                        6,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.push"),
                            vec![Arg::Erased, Arg::Var(4), Arg::Var(5)],
                        ),
                    ),
                    Instr::Vdecl(
                        7,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.get!Internal"),
                            vec![Arg::Erased, Arg::Var(5), Arg::Var(6), Arg::Var(3)],
                        ),
                    ),
                    Instr::Dec {
                        x: 6,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                    Instr::Vdecl(8, IrType::Float, Expr::SProj(0, 0, 7)),
                    Instr::Dec {
                        x: 7,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                ],
                term: Terminal::Ret(Arg::Var(8)),
            },
        );

        // Case 2 (Stale-read counterexample): `old := arr[0]!; arr2 := arr.set! 0 newV; f := old.x; ...`
        let stale_fn = mk_fdecl(
            "Test.readAfterSet",
            vec![f64_p(1), f64_p(2), obj_p(3)],
            IrType::Float,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("Array.mkEmpty"), vec![Arg::Var(3)]),
                    ),
                    Instr::Vdecl(5, IrType::Object, Expr::Ctor(vec2.clone(), vec![])),
                    Instr::SSet(5, 0, 0, 1, IrType::Float),
                    Instr::SSet(5, 0, 8, 2, IrType::Float),
                    Instr::Vdecl(
                        6,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.push"),
                            vec![Arg::Erased, Arg::Var(4), Arg::Var(5)],
                        ),
                    ),
                    Instr::Vdecl(
                        7,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.get!Internal"),
                            vec![Arg::Erased, Arg::Var(5), Arg::Var(6), Arg::Var(3)],
                        ),
                    ),
                    Instr::Vdecl(8, IrType::Object, Expr::Ctor(vec2, vec![])),
                    Instr::SSet(8, 0, 0, 2, IrType::Float),
                    Instr::SSet(8, 0, 8, 1, IrType::Float),
                    Instr::Vdecl(
                        9,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.set!"),
                            vec![Arg::Erased, Arg::Var(6), Arg::Var(3), Arg::Var(8)],
                        ),
                    ),
                    Instr::Vdecl(10, IrType::Float, Expr::SProj(0, 0, 7)),
                    Instr::Dec {
                        x: 7,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                    Instr::Dec {
                        x: 9,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                ],
                term: Terminal::Ret(Arg::Var(10)),
            },
        );

        let funcs = vec![uaf_fn, stale_fn];
        let plan = flatten_monomorphic_arrays(&funcs, &[], &|_| None);

        for name in ["Test.readAfterDec", "Test.readAfterSet"] {
            let n = Name::from_dotted(name);
            let ann = plan
                .annotations
                .get(&n)
                .unwrap_or_else(|| panic!("{name} should still flatten Array"));
            assert!(
                matches!(ann.ops.get(&7), Some(FlatArrayOp::GetCtor { .. })),
                "MV-1 ({name}): read before Dec/Set MUST fall back to GetCtor, got: {:?}",
                ann.ops.get(&7)
            );
            assert!(
                !ann.raw_sproj_ptrs.contains(&7),
                "MV-1 ({name}): var 7 must NOT be a raw_sproj_ptr!"
            );
        }
    }

    /// Regression (MV-2): flat arrays escaping via `Instr::Set`, `Expr::Reuse` args, or an
    /// escaping `Prod(arr, x)` MUST be poisoned; exported functions returning a flat array MUST
    /// be cloned as `_slean_flat` so the original exported symbol stays boxed!
    #[test]
    fn mv2_escape_via_set_reuse_exported_return_and_prod_container_are_safe() {
        let vec2 = CtorInfo {
            name: Name::from_dotted("Vec2.mk"),
            cidx: 0,
            size: 0,
            usize: 0,
            ssize: 16,
        };
        let box1 = CtorInfo {
            name: Name::from_dotted("Box1.mk"),
            cidx: 0,
            size: 1,
            usize: 0,
            ssize: 0,
        };
        let prod = CtorInfo {
            name: Name::from_dotted("Prod.mk"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let f64_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::Float,
        };
        let obj_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::Object,
        };

        let mk_base_instrs = || {
            vec![
                Instr::Vdecl(
                    4,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("Array.mkEmpty"), vec![Arg::Var(3)]),
                ),
                Instr::Vdecl(5, IrType::Object, Expr::Ctor(vec2.clone(), vec![])),
                Instr::SSet(5, 0, 0, 1, IrType::Float),
                Instr::SSet(5, 0, 8, 2, IrType::Float),
                Instr::Vdecl(
                    6,
                    IrType::Object,
                    Expr::Fap(
                        Name::from_dotted("Array.push"),
                        vec![Arg::Erased, Arg::Var(4), Arg::Var(5)],
                    ),
                ),
            ]
        };

        // Hole 2a: escapes through `Instr::Set(slot, 0, arr)`
        let mut set_instrs = mk_base_instrs();
        set_instrs.push(Instr::Set(3, 0, Arg::Var(6)));
        let esc_set = mk_fdecl(
            "Test.escSet",
            vec![f64_p(1), f64_p(2), obj_p(3)],
            IrType::Object,
            FnBody {
                instrs: set_instrs,
                term: Terminal::Ret(Arg::Var(3)),
            },
        );

        // Hole 2b: escapes through `Expr::Reuse(slot, Box1.mk, false, [arr])`
        let mut reuse_instrs = mk_base_instrs();
        reuse_instrs.push(Instr::Vdecl(
            7,
            IrType::Object,
            Expr::Reuse(3, box1, false, vec![Arg::Var(6)]),
        ));
        let esc_reuse = mk_fdecl(
            "Test.escReuse",
            vec![f64_p(1), f64_p(2), obj_p(3)],
            IrType::Object,
            FnBody {
                instrs: reuse_instrs,
                term: Terminal::Ret(Arg::Var(7)),
            },
        );

        // Hole 2d: escapes inside `Prod.mk(arr, x)` passed to an external function!
        let mut prod_instrs = mk_base_instrs();
        prod_instrs.push(Instr::Vdecl(
            7,
            IrType::Object,
            Expr::Ctor(prod, vec![Arg::Var(6), Arg::Var(3)]),
        ));
        prod_instrs.push(Instr::Vdecl(
            8,
            IrType::Object,
            Expr::Fap(Name::from_dotted("External.sink"), vec![Arg::Var(7)]),
        ));
        let esc_prod = mk_fdecl(
            "Test.escProd",
            vec![f64_p(1), f64_p(2), obj_p(3)],
            IrType::Object,
            FnBody {
                instrs: prod_instrs,
                term: Terminal::Ret(Arg::Var(8)),
            },
        );

        // Hole 2c: exported function `Test.mkArr` returning flat `Array Vec2`, called by `main`!
        let mk_arr = mk_fdecl(
            "Test.mkArr",
            vec![f64_p(1), f64_p(2), obj_p(3)],
            IrType::Object,
            FnBody {
                instrs: mk_base_instrs(),
                term: Terminal::Ret(Arg::Var(6)),
            },
        );
        let main_fn = mk_fdecl(
            "main",
            vec![f64_p(1), f64_p(2), obj_p(3)],
            IrType::Float,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Test.mkArr"),
                            vec![Arg::Var(1), Arg::Var(2), Arg::Var(3)],
                        ),
                    ),
                    Instr::Vdecl(7, IrType::Object, Expr::Ctor(vec2.clone(), vec![])),
                    Instr::SSet(7, 0, 0, 1, IrType::Float),
                    Instr::SSet(7, 0, 8, 2, IrType::Float),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.get!Internal"),
                            vec![Arg::Erased, Arg::Var(7), Arg::Var(4), Arg::Var(3)],
                        ),
                    ),
                    Instr::Vdecl(6, IrType::Float, Expr::SProj(0, 0, 5)),
                ],
                term: Terminal::Ret(Arg::Var(6)),
            },
        );

        let funcs = vec![esc_set, esc_reuse, esc_prod, mk_arr, main_fn];
        let plan = flatten_monomorphic_arrays(&funcs, &[], &|_| None);

        for poisoned in ["Test.escSet", "Test.escReuse", "Test.escProd"] {
            assert!(
                !plan.annotations.contains_key(&Name::from_dotted(poisoned)),
                "MV-2: `{poisoned}` MUST poison and stay boxed!"
            );
        }
        assert!(
            !plan
                .rewritten
                .contains_key(&Name::from_dotted("Test.mkArr")),
            "MV-2c: original exported `Test.mkArr` returning Array MUST NOT be rewritten in place!"
        );
        assert!(
            plan.clones
                .iter()
                .any(|c| c.name() == &Name::from_dotted("Test.mkArr._slean_flat")),
            "MV-2c: exported `Test.mkArr` returning flat Array MUST be cloned as `_slean_flat`!"
        );
    }

    #[test]
    fn decl_facts_param_elem_seeds_and_poisons_flat_arrays() {
        // spec 047 FR8 integration:
        // 1. `Test.readFirst(arr)` only calls `Array.get!Internal` (no `push` inside it); its
        //    kernel-type `DeclFacts::param_elem(0) == Some(Vec2)` seeds the flat shape!
        // 2. `Test.readBoxed(arr)` declares `DeclFacts::param_elem(0) == Some(Nat)` (non-flat),
        //    which poisons the array class even if `mkEmpty` + `Array.size` never pushed!
        let vec2 = CtorInfo {
            name: Name::from_dotted("Vec2.mk"),
            cidx: 0,
            size: 0,
            usize: 0,
            ssize: 16,
        };
        let mk_vec2 = mk_fdecl(
            "Test.mkVec2",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::Float,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::Float,
                },
            ],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(3, IrType::Object, Expr::Ctor(vec2.clone(), vec![])),
                    Instr::SSet(3, 0, 0, 1, IrType::Float),
                    Instr::SSet(3, 0, 8, 2, IrType::Float),
                ],
                term: Terminal::Ret(Arg::Var(3)),
            },
        );
        let read_first = mk_fdecl(
            "Test.readFirst",
            vec![Param {
                x: 1,
                borrow: true,
                ty: IrType::Object,
            }],
            IrType::Float,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Tagged,
                        Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0)),
                    ),
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.fget"),
                            vec![Arg::Erased, Arg::Var(1), Arg::Var(3), Arg::Erased],
                        ),
                    ),
                    Instr::Vdecl(5, IrType::Float, Expr::SProj(0, 0, 4)),
                ],
                term: Terminal::Ret(Arg::Var(5)),
            },
        );
        let read_boxed = mk_fdecl(
            "Test.readBoxed",
            vec![Param {
                x: 1,
                borrow: true,
                ty: IrType::Object,
            }],
            IrType::Tagged,
            FnBody {
                instrs: vec![Instr::Vdecl(
                    2,
                    IrType::Tagged,
                    Expr::Fap(
                        Name::from_dotted("Array.size"),
                        vec![Arg::Erased, Arg::Var(1)],
                    ),
                )],
                term: Terminal::Ret(Arg::Var(2)),
            },
        );
        let main_fn = mk_fdecl(
            "main",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::Float,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::Float,
                },
            ],
            IrType::Float,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Tagged,
                        Expr::Lit(LitVal::Num(Nat::Small(4)), LitObj(0)),
                    ),
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.mkEmpty"),
                            vec![Arg::Erased, Arg::Var(3)],
                        ),
                    ),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Test.mkVec2"),
                            vec![Arg::Var(1), Arg::Var(2)],
                        ),
                    ),
                    Instr::Vdecl(
                        6,
                        IrType::Float,
                        Expr::Fap(Name::from_dotted("Test.readFirst"), vec![Arg::Var(4)]),
                    ),
                    Instr::Vdecl(
                        7,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.mkEmpty"),
                            vec![Arg::Erased, Arg::Var(3)],
                        ),
                    ),
                    Instr::Vdecl(
                        8,
                        IrType::Tagged,
                        Expr::Fap(Name::from_dotted("Test.readBoxed"), vec![Arg::Var(7)]),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(6)),
            },
        );

        let mut f_first = crate::facts::DeclFacts::none(1);
        f_first.elems = vec![Some(Name::from_dotted("Vec2")), None];
        let mut f_boxed = crate::facts::DeclFacts::none(1);
        f_boxed.elems = vec![Some(Name::from_dotted("Nat")), None];

        let mut facts_map: FxMap<Name, Arc<crate::facts::DeclFacts>> = FxMap::default();
        facts_map.insert(Name::from_dotted("Test.readFirst"), Arc::new(f_first));
        facts_map.insert(Name::from_dotted("Test.readBoxed"), Arc::new(f_boxed));

        let funcs = vec![mk_vec2, read_first, read_boxed, main_fn];
        let plan = flatten_monomorphic_arrays(&funcs, &[], &|n| facts_map.get(n).cloned());

        assert!(
            plan.annotations
                .contains_key(&Name::from_dotted("Test.readFirst._slean_flat")),
            "spec 047 FR8: `DeclFacts::param_elem(Vec2)` must seed flat array lowering across boundary!"
        );
        assert!(
            !plan
                .annotations
                .contains_key(&Name::from_dotted("Test.readBoxed"))
                && !plan
                    .annotations
                    .contains_key(&Name::from_dotted("Test.readBoxed._slean_flat")),
            "spec 047 FR8: `DeclFacts::param_elem(Nat)` must poison non-flat array class!"
        );
    }

    /// Regression (Cedar `prog-cedar-authorize` SIGSEGV in `Cedar.Spec.decValue`):
    /// `flatten_nested_structs` MUST NOT flatten:
    /// 1. Multi-constructor inductives (`Value.prim (Prim.bool true)` — neither `.mk`),
    /// 2. Any struct stored inside another constructor (`Except.ok (val)`),
    /// 3. Any struct returned from a nullary constant in a non-`main` module,
    /// 4. Any struct passed to a local function that is also called with a non-flattened value.
    #[test]
    fn cedar_value_prim_and_escaped_or_polymorphic_outer_must_not_flatten() {
        let prim_bool = mk_ctor("Cedar.Spec.Prim.bool", 0, 0, 1);
        let value_prim = mk_ctor("Cedar.Spec.Value.prim", 0, 1, 0);
        let except_ok = mk_ctor("Except.ok", 1, 1, 0);

        // Case 1: Exact Cedar `satisfied___closed__0 / _1 / _2` pattern (no `main`).
        let c0 = mk_fdecl(
            "Cedar.Spec.satisfied._closed_0",
            vec![],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(1, IrType::Object, Expr::Ctor(prim_bool, vec![])),
                    Instr::Vdecl(
                        2,
                        IrType::UInt8,
                        Expr::Lit(LitVal::Num(Nat::Small(1)), LitObj(1)),
                    ),
                    Instr::SSet(1, 0, 0, 2, IrType::UInt8),
                ],
                term: Terminal::Ret(Arg::Var(1)),
            },
        );
        let c1 = mk_fdecl(
            "Cedar.Spec.satisfied._closed_1",
            vec![],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        1,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("Cedar.Spec.satisfied._closed_0"), vec![]),
                    ),
                    Instr::Vdecl(2, IrType::Object, Expr::Ctor(value_prim, vec![Arg::Var(1)])),
                ],
                term: Terminal::Ret(Arg::Var(2)),
            },
        );
        let c2 = mk_fdecl(
            "Cedar.Spec.satisfied._closed_2",
            vec![],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        1,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("Cedar.Spec.satisfied._closed_1"), vec![]),
                    ),
                    Instr::Vdecl(
                        2,
                        IrType::Object,
                        Expr::Ctor(except_ok.clone(), vec![Arg::Var(1)]),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(2)),
            },
        );
        let mut funcs = vec![];
        let mut consts = vec![c0, c1, c2];
        assert_eq!(
            flatten_nested_structs(&mut funcs, &mut consts),
            0,
            "Cedar Value.prim (Prim.bool true) wrapped in Except.ok must NEVER flatten"
        );

        // Case 2: `.mk` single-ctor struct wrapped in `Except.ok` even inside a `main` module!
        let vec2 = mk_ctor("Vec2.mk", 0, 0, 16);
        let part = mk_ctor("Particle.mk", 0, 1, 8);
        let f64_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::Float,
        };
        let obj_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::Object,
        };
        let main_escape = mk_fdecl(
            "main",
            vec![f64_p(1)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(2, IrType::Object, Expr::Ctor(vec2.clone(), vec![])),
                    Instr::SSet(2, 0, 0, 1, IrType::Float),
                    Instr::SSet(2, 0, 8, 1, IrType::Float),
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Ctor(part.clone(), vec![Arg::Var(2)]),
                    ),
                    Instr::SSet(3, 1, 0, 1, IrType::Float),
                    Instr::Vdecl(4, IrType::Object, Expr::Ctor(except_ok, vec![Arg::Var(3)])),
                ],
                term: Terminal::Ret(Arg::Var(4)),
            },
        );
        let mut funcs2 = vec![main_escape];
        let mut consts2 = vec![];
        assert_eq!(
            flatten_nested_structs(&mut funcs2, &mut consts2),
            0,
            "Particle.mk stored inside Except.ok must NEVER flatten"
        );

        // Case 3: `.mk` single-ctor struct passed to a local helper that is ALSO called with an
        // external/non-flattened object (all-callers agreement check!).
        let helper = mk_fdecl(
            "Test.readX",
            vec![obj_p(1)],
            IrType::Float,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(2, IrType::Object, Expr::Proj(0, 1)),
                    Instr::Vdecl(3, IrType::Float, Expr::SProj(0, 0, 2)),
                ],
                term: Terminal::Ret(Arg::Var(3)),
            },
        );
        let main_poly = mk_fdecl(
            "main",
            vec![f64_p(1), obj_p(2)],
            IrType::Float,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(3, IrType::Object, Expr::Ctor(vec2, vec![])),
                    Instr::SSet(3, 0, 0, 1, IrType::Float),
                    Instr::SSet(3, 0, 8, 1, IrType::Float),
                    Instr::Vdecl(4, IrType::Object, Expr::Ctor(part, vec![Arg::Var(3)])),
                    Instr::SSet(4, 1, 0, 1, IrType::Float),
                    Instr::Vdecl(
                        5,
                        IrType::Float,
                        Expr::Fap(Name::from_dotted("Test.readX"), vec![Arg::Var(4)]),
                    ),
                    // Second call passes external parameter `x_2` (unflattened)!
                    Instr::Vdecl(
                        6,
                        IrType::Float,
                        Expr::Fap(Name::from_dotted("Test.readX"), vec![Arg::Var(2)]),
                    ),
                    Instr::Vdecl(
                        7,
                        IrType::Float,
                        Expr::Fap(
                            Name::from_dotted("Float.add"),
                            vec![Arg::Var(5), Arg::Var(6)],
                        ),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(7)),
            },
        );
        let mut funcs3 = vec![helper, main_poly];
        let mut consts3 = vec![];
        assert_eq!(
            flatten_nested_structs(&mut funcs3, &mut consts3),
            0,
            "Particle.mk flowing into a callee that also receives an unflattened arg must NEVER flatten"
        );

        // Case 4 (CF-2): `Jmp` inside a `Case` arm passing an unflattened var to an outer `Jdecl`
        // that also receives a `Particle.mk` from the other arm!
        let vec2_4 = mk_ctor("Vec2.mk", 0, 0, 16);
        let part_4 = mk_ctor("Particle.mk", 0, 1, 8);
        let bool_f = mk_ctor("Bool.false", 0, 0, 0);
        let bool_t = mk_ctor("Bool.true", 1, 0, 0);
        let main_case_jmp = mk_fdecl(
            "main",
            vec![
                f64_p(1),
                obj_p(2),
                Param {
                    x: 3,
                    borrow: false,
                    ty: IrType::UInt8,
                },
            ],
            IrType::Float,
            FnBody {
                instrs: vec![Instr::Jdecl(
                    1,
                    vec![obj_p(10)],
                    FnBody {
                        instrs: vec![
                            Instr::Vdecl(11, IrType::Object, Expr::Proj(0, 10)),
                            Instr::Vdecl(12, IrType::Float, Expr::SProj(0, 0, 11)),
                        ],
                        term: Terminal::Ret(Arg::Var(12)),
                    },
                )],
                term: Terminal::Case {
                    tid: Name::from_dotted("Bool"),
                    x: 3,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(
                            bool_f,
                            FnBody {
                                instrs: vec![
                                    Instr::Vdecl(4, IrType::Object, Expr::Ctor(vec2_4, vec![])),
                                    Instr::SSet(4, 0, 0, 1, IrType::Float),
                                    Instr::SSet(4, 0, 8, 1, IrType::Float),
                                    Instr::Vdecl(
                                        5,
                                        IrType::Object,
                                        Expr::Ctor(part_4, vec![Arg::Var(4)]),
                                    ),
                                    Instr::SSet(5, 1, 0, 1, IrType::Float),
                                ],
                                term: Terminal::Jmp(1, vec![Arg::Var(5)]),
                            },
                        ),
                        Alt::Ctor(
                            bool_t,
                            FnBody {
                                instrs: vec![],
                                term: Terminal::Jmp(1, vec![Arg::Var(2)]),
                            },
                        ),
                    ],
                },
            },
        );
        let mut funcs4 = vec![main_case_jmp];
        let mut consts4 = vec![];
        assert_eq!(
            flatten_nested_structs(&mut funcs4, &mut consts4),
            0,
            "CF-2: Jmp inside Case arm mixing flattened Particle.mk and unflattened param must NEVER flatten"
        );

        // Case 5 (CF-3): passing `Array Particle` to an unhandled `Array.*` op (`Array.toList`)!
        let vec2_5 = mk_ctor("Vec2.mk", 0, 0, 16);
        let part_5 = mk_ctor("Particle.mk", 0, 1, 8);
        let main_arr_escape = mk_fdecl(
            "main",
            vec![f64_p(1), obj_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(3, IrType::Object, Expr::Ctor(vec2_5, vec![])),
                    Instr::SSet(3, 0, 0, 1, IrType::Float),
                    Instr::SSet(3, 0, 8, 1, IrType::Float),
                    Instr::Vdecl(4, IrType::Object, Expr::Ctor(part_5, vec![Arg::Var(3)])),
                    Instr::SSet(4, 1, 0, 1, IrType::Float),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("Array.mkEmpty"), vec![Arg::Var(2)]),
                    ),
                    Instr::Vdecl(
                        6,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.push"),
                            vec![Arg::Erased, Arg::Var(5), Arg::Var(4)],
                        ),
                    ),
                    Instr::Vdecl(
                        7,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.toList"),
                            vec![Arg::Erased, Arg::Var(6)],
                        ),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(7)),
            },
        );
        let mut funcs5 = vec![main_arr_escape];
        let mut consts5 = vec![];
        assert_eq!(
            flatten_nested_structs(&mut funcs5, &mut consts5),
            0,
            "CF-3: Array Particle passed to unhandled Array.toList must NEVER flatten"
        );
    }

    /// spec 015 FR23: Monomorphic `Array UInt64` (heap-boxed scalar `Expr::Box(UInt64, ..)`) lowers
    /// onto contiguous 8-byte `lean_sarray_object` with `Push`, `Swap`, and zero-alloc `ElemPtr` +
    /// `Unbox` reads — and aborts cleanly if a `*Borrowed` getter cannot use `ElemPtr` (preventing
    /// `GetCtor` leaks on borrowed getters).
    #[test]
    fn boxed_u64_array_flattens_with_swap_and_unbox_and_borrowed_escape_aborts() {
        let obj_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::Object,
        };
        let u64_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::UInt64,
        };
        let main_ok = mk_fdecl(
            "main",
            vec![obj_p(1), u64_p(2)],
            IrType::UInt64,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.mkEmpty"),
                            vec![Arg::Erased, Arg::Var(1)],
                        ),
                    ),
                    Instr::Vdecl(4, IrType::Object, Expr::Box(IrType::UInt64, 2)),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.push"),
                            vec![Arg::Erased, Arg::Var(3), Arg::Var(4)],
                        ),
                    ),
                    Instr::Vdecl(
                        6,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.swapIfInBounds"),
                            vec![Arg::Erased, Arg::Var(5), Arg::Var(1), Arg::Var(1)],
                        ),
                    ),
                    Instr::Vdecl(
                        7,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.getInternalBorrowed"),
                            vec![Arg::Erased, Arg::Var(6), Arg::Var(1), Arg::Erased],
                        ),
                    ),
                    Instr::Vdecl(8, IrType::UInt64, Expr::Unbox(7)),
                    Instr::Dec {
                        x: 6,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                ],
                term: Terminal::Ret(Arg::Var(8)),
            },
        );
        let plan = flatten_monomorphic_arrays(&[main_ok], &[], &|_| None);
        let ann = plan
            .annotations
            .get(&Name::from_dotted("main"))
            .expect("Array UInt64 must flatten to 8-byte sarray");
        assert!(matches!(
            ann.ops.get(&3),
            Some(FlatArrayOp::MkEmpty { elem_size: 8 })
        ));
        assert!(matches!(
            ann.ops.get(&5),
            Some(FlatArrayOp::Push { elem_size: 8, .. })
        ));
        assert!(matches!(
            ann.ops.get(&6),
            Some(FlatArrayOp::Swap {
                elem_size: 8,
                checked: true
            })
        ));
        assert!(matches!(
            ann.ops.get(&7),
            Some(FlatArrayOp::ElemPtr {
                elem_size: 8,
                checked: false,
                idx_is_usize: false
            })
        ));
        assert!(
            ann.raw_sproj_ptrs.contains(&7),
            "raw ElemPtr result must be marked for offset-0 Unbox load"
        );
        // Dead `Box(UInt64)` allocation (var 4) must be eliminated!
        let rw = plan.rewritten.get(&Name::from_dotted("main")).unwrap();
        let Decl::Fdecl { body, .. } = rw else {
            panic!("expected Fdecl");
        };
        assert!(
            !body
                .instrs
                .iter()
                .any(|i| matches!(i, Instr::Vdecl(4, _, Expr::Box(..)))),
            "dead Box(UInt64) before Push must be stripped"
        );

        // Negative control: if `Array.getInternalBorrowed` is read AFTER `Dec(arr)` (failing
        // `elem_ptr_is_safe`), flattening must abort cleanly instead of leaking `GetCtor`!
        let main_borrowed_uaf = mk_fdecl(
            "main",
            vec![obj_p(1), u64_p(2)],
            IrType::UInt64,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.mkEmpty"),
                            vec![Arg::Erased, Arg::Var(1)],
                        ),
                    ),
                    Instr::Vdecl(4, IrType::Object, Expr::Box(IrType::UInt64, 2)),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.push"),
                            vec![Arg::Erased, Arg::Var(3), Arg::Var(4)],
                        ),
                    ),
                    Instr::Vdecl(
                        7,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.getInternalBorrowed"),
                            vec![Arg::Erased, Arg::Var(5), Arg::Var(1), Arg::Erased],
                        ),
                    ),
                    Instr::Dec {
                        x: 5,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                    Instr::Vdecl(8, IrType::UInt64, Expr::Unbox(7)),
                ],
                term: Terminal::Ret(Arg::Var(8)),
            },
        );
        let plan_bad = flatten_monomorphic_arrays(&[main_borrowed_uaf], &[], &|_| None);
        assert!(
            plan_bad.annotations.is_empty() && plan_bad.rewritten.is_empty(),
            "unsafe *Borrowed getter must abort flattening rather than leaking GetCtor"
        );

        // R5-1: FBIP `Instr::Set(x, 0, flat_arr)` followed by escaping `x` to an external call
        // must poison `flat_arr` via `var_versions`!
        let est_ok = CtorInfo {
            name: Name::from_dotted("EST.Out.ok"),
            cidx: 0,
            size: 1,
            usize: 0,
            ssize: 0,
        };
        let est_err = CtorInfo {
            name: Name::from_dotted("EST.Out.error"),
            cidx: 1,
            size: 1,
            usize: 0,
            ssize: 0,
        };
        let main_r51 = mk_fdecl(
            "main",
            vec![obj_p(1), u64_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.mkEmpty"),
                            vec![Arg::Erased, Arg::Var(1)],
                        ),
                    ),
                    Instr::Vdecl(4, IrType::Object, Expr::Box(IrType::UInt64, 2)),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.push"),
                            vec![Arg::Erased, Arg::Var(3), Arg::Var(4)],
                        ),
                    ),
                    Instr::Vdecl(
                        6,
                        IrType::Object,
                        Expr::Ctor(est_ok.clone(), vec![Arg::Var(1)]),
                    ),
                    Instr::Set(6, 0, Arg::Var(5)),
                    Instr::Vdecl(
                        7,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("External.sink"), vec![Arg::Var(6)]),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(7)),
            },
        );
        let plan_r51 = flatten_monomorphic_arrays(&[main_r51], &[], &|_| None);
        assert!(
            plan_r51.annotations.is_empty(),
            "R5-1: post-Set container escaping to External.sink must poison flat_arr"
        );

        // R5-2: `SetTag(x, 0)` in a `cidx != 0` arm followed by `Set(x, 0, flat_arr); Ret(x)`
        // from `main` must clear `x` from `nonzero_tag_vars` and poison `flat_arr`!
        let main_r52 = mk_fdecl(
            "main",
            vec![obj_p(1), u64_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.mkEmpty"),
                            vec![Arg::Erased, Arg::Var(1)],
                        ),
                    ),
                    Instr::Vdecl(4, IrType::Object, Expr::Box(IrType::UInt64, 2)),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.push"),
                            vec![Arg::Erased, Arg::Var(3), Arg::Var(4)],
                        ),
                    ),
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("EST.Out"),
                    x: 1,
                    x_ty: IrType::Object,
                    alts: vec![
                        Alt::Ctor(
                            est_ok,
                            FnBody {
                                instrs: vec![],
                                term: Terminal::Ret(Arg::Erased),
                            },
                        ),
                        Alt::Ctor(
                            est_err,
                            FnBody {
                                instrs: vec![Instr::SetTag(1, 0), Instr::Set(1, 0, Arg::Var(5))],
                                term: Terminal::Ret(Arg::Var(1)),
                            },
                        ),
                    ],
                },
            },
        );
        let plan_r52 = flatten_monomorphic_arrays(&[main_r52], &[], &|_| None);
        assert!(
            plan_r52.annotations.is_empty(),
            "R5-2: SetTag(x, 0) + Set(x, 0, flat_arr) + main Ret(x) must poison flat_arr"
        );

        // Flow-sensitive R5-1: `Set(x, 0, flat_arr)` followed by overwriting the SAME slot
        // `Set(x, 0, scalar); Ret(x)` MUST NOT falsely poison `flat_arr` (restores cb-io-compute
        // `EST.Out.ok` reuse!), whereas overwriting only the OTHER slot of a 2-field `Prod.mk`
        // (`Set(x, 0, flat_arr); Set(x, 1, scalar); Ret(x)`) MUST still poison `flat_arr`!
        let prod_mk = CtorInfo {
            name: Name::from_dotted("Prod.mk"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let main_r51_partial = mk_fdecl(
            "main",
            vec![obj_p(1), u64_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.mkEmpty"),
                            vec![Arg::Erased, Arg::Var(1)],
                        ),
                    ),
                    Instr::Vdecl(4, IrType::Object, Expr::Box(IrType::UInt64, 2)),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.push"),
                            vec![Arg::Erased, Arg::Var(3), Arg::Var(4)],
                        ),
                    ),
                    Instr::Vdecl(
                        6,
                        IrType::Object,
                        Expr::Ctor(prod_mk, vec![Arg::Var(1), Arg::Var(1)]),
                    ),
                    Instr::Set(6, 0, Arg::Var(5)),
                    Instr::Set(6, 1, Arg::Var(1)),
                ],
                term: Terminal::Ret(Arg::Var(6)),
            },
        );
        let plan_r51_partial = flatten_monomorphic_arrays(&[main_r51_partial], &[], &|_| None);
        assert!(
            plan_r51_partial.annotations.is_empty(),
            "R5-1 partial overwrite: Set(x, 0, flat_arr); Set(x, 1, other); main Ret(x) MUST poison flat_arr"
        );

        // R6-1: non-local `Prod.mk` returned from `Fap(make_prod, [flat_arr, scalar])` is NOT in
        // `cur_slots`; `Set(p, 1, other_scalar)` must inherit slot 0 (`flat_arr`) via
        // `inherit_edges` so `main Ret(p)` still poisons `flat_arr`!
        let make_prod = mk_fdecl(
            "Test.makeProd",
            vec![obj_p(1), obj_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![Instr::Vdecl(
                    3,
                    IrType::Object,
                    Expr::Ctor(
                        CtorInfo {
                            name: Name::from_dotted("Prod.mk"),
                            cidx: 0,
                            size: 2,
                            usize: 0,
                            ssize: 0,
                        },
                        vec![Arg::Var(1), Arg::Var(2)],
                    ),
                )],
                term: Terminal::Ret(Arg::Var(3)),
            },
        );
        let main_r61 = mk_fdecl(
            "main",
            vec![obj_p(1), u64_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.mkEmpty"),
                            vec![Arg::Erased, Arg::Var(1)],
                        ),
                    ),
                    Instr::Vdecl(4, IrType::Object, Expr::Box(IrType::UInt64, 2)),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Array.push"),
                            vec![Arg::Erased, Arg::Var(3), Arg::Var(4)],
                        ),
                    ),
                    Instr::Vdecl(
                        6,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Test.makeProd"),
                            vec![Arg::Var(5), Arg::Var(1)],
                        ),
                    ),
                    Instr::Set(6, 1, Arg::Var(1)),
                ],
                term: Terminal::Ret(Arg::Var(6)),
            },
        );
        let plan_r61 = flatten_monomorphic_arrays(&[make_prod, main_r61], &[], &|_| None);
        assert!(
            plan_r61.annotations.is_empty(),
            "R6-1: Set(p, 1, scalar) on Fap-returned Prod holding flat_arr in slot 0 MUST poison flat_arr"
        );
    }
}
