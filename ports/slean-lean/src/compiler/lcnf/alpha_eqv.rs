//! Port of `Lean.Compiler.LCNF.AlphaEqv` (`src/Lean/Compiler/LCNF/AlphaEqv.lean`): alpha
//! equivalence of LCNF code. `EqvM`'s reader map (`FVarIdMap FVarId`, only looked up) is a
//! Rust map for Rust callers, scoped as `withReader` scopes it, and Lean's own map for the
//! exported `EqvM` entries, which receive it.

use crate::compiler::lcnf::basic::FKey;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Code, CodeView, LetValue, LetValueView, Param, Purity,
};
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use rustc_hash::FxHashMap;
use slean_rt::containers::key::Key;
use slean_rt::containers::tree_map::TreeMapExt;
use std::cmp::Ordering;

/// `FVarIdMap`'s order: `Name.quickCmp` of the names.
fn fvar_cmp(a: &FVarId, b: &FVarId) -> Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

/// `EqvM`'s context, the second code's binders mapped to the first's: a Rust map, or Lean's
/// `FVarIdMap FVarId` as an exported entry receives it.
enum Map {
    Rust(FxHashMap<FKey, FVarId>),
    Lean(TreeMap<FVarId, FVarId>),
}

/// What `withFVar` restores.
enum Saved {
    Rust(Option<FVarId>),
    Lean(TreeMap<FVarId, FVarId>),
}

struct Eqv {
    map: Map,
}

impl Eqv {
    /// `eqvFVar`.
    fn fvar(&self, f1: &FVarId, f2: &FVarId) -> bool {
        let found = match &self.map {
            Map::Rust(m) => m.get(&FKey(f2.clone())).cloned(),
            Map::Lean(m) => m.get(fvar_cmp, f2).cloned(),
        };
        f1.key_eq(found.as_ref().unwrap_or(f2))
    }

    /// `eqvType`.
    fn ty(&self, e1: &Expr, e2: &Expr) -> bool {
        match (e1.view(), e2.view()) {
            (ExprView::App { r#fn: f1, arg: a1 }, ExprView::App { r#fn: f2, arg: a2 }) => {
                self.ty(a1, a2) && self.ty(f1, f2)
            }
            (ExprView::Fvar { fvar_id: x1 }, ExprView::Fvar { fvar_id: x2 }) => self.fvar(x1, x2),
            (
                ExprView::ForallE {
                    binder_type: d1,
                    body: b1,
                    ..
                },
                ExprView::ForallE {
                    binder_type: d2,
                    body: b2,
                    ..
                },
            ) => self.ty(d1, d2) && self.ty(b1, b2),
            _ => e1.key_eq(e2),
        }
    }

    /// `eqvArg`.
    fn arg(&self, a1: &Arg, a2: &Arg) -> bool {
        match (a1.view(), a2.view()) {
            (ArgView::Type { expr: e1 }, ArgView::Type { expr: e2 }) => self.ty(e1, e2),
            (ArgView::Fvar { fvar_id: x1 }, ArgView::Fvar { fvar_id: x2 }) => self.fvar(x1, x2),
            (ArgView::Erased, ArgView::Erased) => true,
            _ => false,
        }
    }

    /// `eqvArgs`.
    fn args(&self, as1: &LArray<Arg>, as2: &LArray<Arg>) -> bool {
        as1.len() == as2.len() && as1.iter().zip(as2.iter()).all(|(a, b)| self.arg(a, b))
    }

    /// `eqvLetValue`.
    fn let_value(&self, e1: &LetValue, e2: &LetValue) -> bool {
        use LetValueView as V;
        match (e1.view(), e2.view()) {
            (V::Lit { value: v1 }, V::Lit { value: v2 }) => {
                ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_lit_value_beq::<
                    crate::data::derive_rt::Rt,
                >(v1, v2)
            }
            (V::Erased, V::Erased) => true,
            (
                V::Proj {
                    type_name: s1,
                    idx: i1,
                    r#struct: x1,
                },
                V::Proj {
                    type_name: s2,
                    idx: i2,
                    r#struct: x2,
                },
            ) => s1.key_eq(s2) && i1 == i2 && self.fvar(x1, x2),
            (
                V::Const {
                    decl_name: n1,
                    us: u1,
                    args: as1,
                },
                V::Const {
                    decl_name: n2,
                    us: u2,
                    args: as2,
                },
            ) => {
                n1.key_eq(n2)
                    && u1.len() == u2.len()
                    && u1.iter().zip(u2.iter()).all(|(a, b)| a.key_eq(b))
                    && self.args(as1, as2)
            }
            (
                V::Fvar {
                    fvar_id: f1,
                    args: as1,
                },
                V::Fvar {
                    fvar_id: f2,
                    args: as2,
                },
            ) => self.fvar(f1, f2) && self.args(as1, as2),
            (V::Ctor { i: i1, args: as1 }, V::Ctor { i: i2, args: as2 }) => {
                ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_ctor_info_beq::<
                    crate::data::derive_rt::Rt,
                >(i1, i2)
                    && self.args(as1, as2)
            }
            (V::Oproj { i: i1, var: v1 }, V::Oproj { i: i2, var: v2 })
            | (V::Uproj { i: i1, var: v1 }, V::Uproj { i: i2, var: v2 }) => {
                i1 == i2 && self.fvar(v1, v2)
            }
            (
                V::Sproj {
                    n: i1,
                    offset: o1,
                    var: v1,
                },
                V::Sproj {
                    n: i2,
                    offset: o2,
                    var: v2,
                },
            ) => i1 == i2 && o1 == o2 && self.fvar(v1, v2),
            (
                V::Fap {
                    r#fn: f1,
                    args: as1,
                },
                V::Fap {
                    r#fn: f2,
                    args: as2,
                },
            )
            | (
                V::Pap {
                    r#fn: f1,
                    args: as1,
                },
                V::Pap {
                    r#fn: f2,
                    args: as2,
                },
            ) => f1.key_eq(f2) && self.args(as1, as2),
            (V::Reset { n: n1, var: v1 }, V::Reset { n: n2, var: v2 }) => {
                n1 == n2 && self.fvar(v1, v2)
            }
            (
                V::Reuse {
                    var: v1,
                    i: i1,
                    update_header: u1,
                    args: as1,
                },
                V::Reuse {
                    var: v2,
                    i: i2,
                    update_header: u2,
                    args: as2,
                },
            ) => {
                ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_ctor_info_beq::<
                    crate::data::derive_rt::Rt,
                >(i1, i2)
                    && u1 == u2
                    && self.fvar(v1, v2)
                    && self.args(as1, as2)
            }
            (
                V::Box {
                    ty: t1,
                    fvar_id: v1,
                },
                V::Box {
                    ty: t2,
                    fvar_id: v2,
                },
            ) => self.ty(t1, t2) && self.fvar(v1, v2),
            (V::Unbox { fvar_id: v1 }, V::Unbox { fvar_id: v2 })
            | (V::IsShared { fvar_id: v1 }, V::IsShared { fvar_id: v2 }) => self.fvar(v1, v2),
            _ => false,
        }
    }

    /// `withFVar`: `x` with `f2 ↦ f1`, restored afterwards.
    fn with_fvar(&mut self, f1: &FVarId, f2: &FVarId, x: impl FnOnce(&mut Self) -> bool) -> bool {
        let saved = match &mut self.map {
            Map::Rust(m) => Saved::Rust(m.insert(FKey(f2.clone()), f1.clone())),
            Map::Lean(m) => {
                let inserted = m.clone().insert(fvar_cmp, f2.clone(), f1.clone());
                Saved::Lean(std::mem::replace(m, inserted))
            }
        };
        let r = x(self);
        match (&mut self.map, saved) {
            (Map::Rust(m), Saved::Rust(prev)) => {
                let key = FKey(f2.clone());
                match prev {
                    Some(v) => m.insert(key, v),
                    None => m.remove(&key),
                };
            }
            (Map::Lean(m), Saved::Lean(prev)) => *m = prev,
            _ => unreachable!("an Eqv's map keeps its kind"),
        }
        r
    }

    /// `withParams`: the parameters' types pairwise equivalent, then `x` with them identified.
    fn with_params(
        &mut self,
        ps1: &LArray<Param>,
        ps2: &LArray<Param>,
        x: impl FnOnce(&mut Self) -> bool,
    ) -> bool {
        if ps1.len() != ps2.len() {
            return false;
        }
        let pairs: Vec<(Param, Param)> = ps1.iter().cloned().zip(ps2.iter().cloned()).collect();
        self.with_params_go(&pairs, x)
    }

    fn with_params_go(
        &mut self,
        pairs: &[(Param, Param)],
        x: impl FnOnce(&mut Self) -> bool,
    ) -> bool {
        let Some(((p1, p2), rest)) = pairs.split_first() else {
            return x(self);
        };
        if !self.ty(p1.r#type(), p2.r#type()) {
            return false;
        }
        self.with_fvar(p1.fvar_id(), p2.fvar_id(), |s| s.with_params_go(rest, x))
    }

    /// `eqvAlts`.
    fn alts(&mut self, alts1: &LArray<Alt>, alts2: &LArray<Alt>) -> bool {
        if alts1.len() != alts2.len() {
            return false;
        }
        let (a1, a2) = (sort_alts(alts1), sort_alts(alts2));
        for (alt1, alt2) in a1.iter().zip(a2.iter()) {
            let ok = match (alt1.view(), alt2.view()) {
                (
                    AltView::Alt {
                        ctor_name: c1,
                        params: ps1,
                        code: k1,
                    },
                    AltView::Alt {
                        ctor_name: c2,
                        params: ps2,
                        code: k2,
                    },
                ) => c1.key_eq(c2) && self.with_params(ps1, ps2, |s| s.code(k1, k2)),
                (
                    AltView::CtorAlt { info: i1, code: k1 },
                    AltView::CtorAlt { info: i2, code: k2 },
                ) => {
                    ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_ctor_info_beq::<crate::data::derive_rt::Rt>(i1, i2)
                        && self.code(k1, k2)
                }
                (AltView::Default { code: k1 }, AltView::Default { code: k2 }) => self.code(k1, k2),
                _ => false,
            };
            if !ok {
                return false;
            }
        }
        true
    }

    /// `eqv`.
    fn code(&mut self, c1: &Code, c2: &Code) -> bool {
        use CodeView as C;
        match (c1.view(), c2.view()) {
            (C::Let { decl: d1, k: k1 }, C::Let { decl: d2, k: k2 }) => {
                self.ty(d1.r#type(), d2.r#type())
                    && self.let_value(d1.value(), d2.value())
                    && self.with_fvar(d1.fvar_id(), d2.fvar_id(), |s| s.code(k1, k2))
            }
            (C::Fun { decl: d1, k: k1 }, C::Fun { decl: d2, k: k2 })
            | (C::Jp { decl: d1, k: k1 }, C::Jp { decl: d2, k: k2 }) => {
                self.ty(d1.r#type(), d2.r#type())
                    && self
                        .with_params(d1.params(), d2.params(), |s| s.code(d1.value(), d2.value()))
                    && self.with_fvar(d1.fvar_id(), d2.fvar_id(), |s| s.code(k1, k2))
            }
            (C::Return { fvar_id: f1 }, C::Return { fvar_id: f2 }) => self.fvar(f1, f2),
            (C::Unreach { r#type: t1 }, C::Unreach { r#type: t2 }) => self.ty(t1, t2),
            (
                C::Jmp {
                    fvar_id: f1,
                    args: as1,
                },
                C::Jmp {
                    fvar_id: f2,
                    args: as2,
                },
            ) => self.fvar(f1, f2) && self.args(as1, as2),
            (C::Cases { cases: c1 }, C::Cases { cases: c2 }) => {
                self.fvar(c1.discr(), c2.discr())
                    && self.ty(c1.result_type(), c2.result_type())
                    && self.alts(c1.alts(), c2.alts())
            }
            (
                C::Oset {
                    fvar_id: f1,
                    i: i1,
                    y: y1,
                    k: k1,
                },
                C::Oset {
                    fvar_id: f2,
                    i: i2,
                    y: y2,
                    k: k2,
                },
            ) => i1 == i2 && self.fvar(f1, f2) && self.arg(y1, y2) && self.code(k1, k2),
            (
                C::Sset {
                    fvar_id: f1,
                    i: i1,
                    offset: o1,
                    y: y1,
                    ty: t1,
                    k: k1,
                },
                C::Sset {
                    fvar_id: f2,
                    i: i2,
                    offset: o2,
                    y: y2,
                    ty: t2,
                    k: k2,
                },
            ) => {
                i1 == i2
                    && o1 == o2
                    && self.fvar(f1, f2)
                    && self.fvar(y1, y2)
                    && self.ty(t1, t2)
                    && self.code(k1, k2)
            }
            (
                C::Uset {
                    fvar_id: f1,
                    i: i1,
                    y: y1,
                    k: k1,
                },
                C::Uset {
                    fvar_id: f2,
                    i: i2,
                    y: y2,
                    k: k2,
                },
            ) => i1 == i2 && self.fvar(f1, f2) && self.fvar(y1, y2) && self.code(k1, k2),
            (
                C::SetTag {
                    fvar_id: f1,
                    cidx: i1,
                    k: k1,
                },
                C::SetTag {
                    fvar_id: f2,
                    cidx: i2,
                    k: k2,
                },
            ) => i1 == i2 && self.fvar(f1, f2) && self.code(k1, k2),
            (
                C::Inc {
                    fvar_id: f1,
                    n: n1,
                    check: c1,
                    persistent: p1,
                    k: k1,
                },
                C::Inc {
                    fvar_id: f2,
                    n: n2,
                    check: c2,
                    persistent: p2,
                    k: k2,
                },
            ) => n1 == n2 && c1 == c2 && p1 == p2 && self.fvar(f1, f2) && self.code(k1, k2),
            (
                C::Dec {
                    fvar_id: f1,
                    n: n1,
                    check: c1,
                    persistent: p1,
                    objs_q: o1,
                    k: k1,
                },
                C::Dec {
                    fvar_id: f2,
                    n: n2,
                    check: c2,
                    persistent: p2,
                    objs_q: o2,
                    k: k2,
                },
            ) => {
                n1 == n2
                    && c1 == c2
                    && p1 == p2
                    && o1.get() == o2.get()
                    && self.fvar(f1, f2)
                    && self.code(k1, k2)
            }
            (C::Del { fvar_id: f1, k: k1 }, C::Del { fvar_id: f2, k: k2 }) => {
                self.fvar(f1, f2) && self.code(k1, k2)
            }
            _ => false,
        }
    }
}

/// `sortAlts`: constructor alternatives by name, the default last. Constructor names are
/// distinct, so the order is total and any sort gives Lean's `qsort` result.
fn sort_alts(alts: &LArray<Alt>) -> Vec<Alt> {
    let key = |a: &Alt| -> (u8, Option<lean_types::init::prelude::Name>) {
        match a.view() {
            AltView::Alt { ctor_name, .. } => (0, Some(ctor_name.clone())),
            AltView::CtorAlt { info, .. } => (0, Some(info.name().clone())),
            AltView::Default { .. } => (1, None),
        }
    };
    let mut v: Vec<Alt> = alts.iter().cloned().collect();
    v.sort_by(|a, b| {
        let (ka, kb) = (key(a), key(b));
        match (ka, kb) {
            ((0, Some(x)), (0, Some(y))) => slean_rt::containers::name::cmp(&x, &y),
            ((a, _), (b, _)) => a.cmp(&b),
        }
    });
    v
}

/// `Code.alphaEqv`.
pub(crate) fn code_alpha_eqv(c1: &Code, c2: &Code) -> bool {
    let mut e = Eqv {
        map: Map::Rust(FxHashMap::default()),
    };
    e.code(c1, c2)
}

/// `Lean.Compiler.LCNF.Code.alphaEqv`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Code.alphaEqv", boxed, repr(x0 = u8))]
pub fn code_alpha_eqv_entry(
    _pu: lean_types::lean::compiler::lcnf::basic::Purity,
    c1: Code,
    c2: Code,
) -> bool {
    code_alpha_eqv(&c1, &c2)
}

/// Port entries of the `EqvM` functions, over the `FVarIdMap FVarId` they are called with.
pub mod entries {
    use super::*;

    fn lean(ctx: &Obj) -> Eqv {
        Eqv {
            map: Map::Lean(TreeMap::from_obj(ctx.clone())),
        }
    }

    /// `eqvFVar`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.eqvFVar", boxed)]
    pub fn eqv_fvar(f1: &FVarId, f2: &FVarId, ctx: &Obj) -> u8 {
        lean(ctx).fvar(f1, f2) as u8
    }

    /// `eqvType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.eqvType", boxed)]
    pub fn eqv_type(e1: &Expr, e2: &Expr, ctx: &Obj) -> u8 {
        lean(ctx).ty(e1, e2) as u8
    }

    /// `eqvTypes`: same sizes and pairwise `eqvType`, in order, stopping at the first difference.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.eqvTypes", boxed)]
    pub fn eqv_types(es1: &LArray<Expr>, es2: LArray<Expr>, ctx: &Obj) -> u8 {
        let e = lean(ctx);
        (es1.len() == es2.len() && es1.iter().zip(es2.iter()).all(|(a, b)| e.ty(a, b))) as u8
    }

    /// `eqvArg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.eqvArg", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn eqv_arg(_pu: Purity, a1: &Arg, a2: &Arg, ctx: &Obj) -> u8 {
        lean(ctx).arg(a1, a2) as u8
    }

    /// `eqvArgs`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.eqvArgs", boxed, repr(x0 = u8))]
    pub fn eqv_args(_pu: Purity, as1: &LArray<Arg>, as2: LArray<Arg>, ctx: &Obj) -> u8 {
        lean(ctx).args(as1, &as2) as u8
    }

    /// `eqvLetValue`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.eqvLetValue", boxed, repr(x0 = u8))]
    pub fn eqv_let_value(_pu: Purity, e1: &LetValue, e2: LetValue, ctx: &Obj) -> u8 {
        lean(ctx).let_value(e1, &e2) as u8
    }

    /// `withFVar f1 f2 x`: `x` run on the map with `f2 ↦ f1`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.withFVar", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed), red_arg_boxed)]
    pub fn with_fvar(f1: FVarId, f2: FVarId, x: Obj, ctx: &Obj) -> Obj {
        let m = TreeMap::<FVarId, FVarId>::from_obj(ctx.clone()).insert(fvar_cmp, f2, f1);
        Closure::from_obj(x).into_apply1(m.into_obj())
    }

    /// `withParams ps1 ps2 x`: `false` for different sizes, else its `go 0`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.withParams", boxed, red_arg(x1 borrowed, x2 borrowed, x3, x4 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn with_params(
        pu: Purity,
        ps1: &LArray<Param>,
        ps2: &LArray<Param>,
        x: Obj,
        ctx: &Obj,
    ) -> u8 {
        if ps2.len() != ps1.len() {
            return 0;
        }
        with_params_go(pu, ps1, ps2, x, Nat::from_u64(0), ctx)
    }

    /// `withParams.go i`: the parameters from `i` on pairwise `eqvType`-equivalent, each pair
    /// identified for the rest, then `x`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.AlphaEqv.0.Lean.Compiler.LCNF.AlphaEqv.withParams.go", erased = [4], boxed, red_arg(x1 borrowed, x2 borrowed, x3, x5, x6), red_arg_boxed, repr(x0 = u8))]
    pub fn with_params_go(
        _pu: Purity,
        ps1: &LArray<Param>,
        ps2: &LArray<Param>,
        x: Obj,
        i: Nat,
        ctx: &Obj,
    ) -> u8 {
        let mut m = TreeMap::<FVarId, FVarId>::from_obj(ctx.clone());
        let mut i = i
            .to_u64()
            .and_then(|i| usize::try_from(i).ok())
            .unwrap_or(usize::MAX);
        while let (Some(p1), Some(p2)) = (ps1.get(i), ps2.get(i)) {
            let e = Eqv {
                map: Map::Lean(m.clone()),
            };
            if !e.ty(p1.r#type(), p2.r#type()) {
                return 0;
            }
            m = m.insert(fvar_cmp, p2.fvar_id().clone(), p1.fvar_id().clone());
            i += 1;
        }
        let r = Closure::from_obj(x).into_apply1(m.into_obj());
        (r.unbox() != Some(0)) as u8
    }

    /// `sortAlts`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.sortAlts", boxed, red_arg(x1), repr(x0 = u8))]
    pub fn sort_alts(_pu: Purity, alts: LArray<Alt>) -> LArray<Alt> {
        LArray::from_vec(super::sort_alts(&alts))
    }

    /// `eqvAlts`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.eqvAlts", boxed, repr(x0 = u8))]
    pub fn eqv_alts(_pu: Purity, alts1: LArray<Alt>, alts2: LArray<Alt>, ctx: &Obj) -> u8 {
        lean(ctx).alts(&alts1, &alts2) as u8
    }

    /// `eqv`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.eqv", boxed, repr(x0 = u8))]
    pub fn eqv(_pu: Purity, c1: Code, c2: Code, ctx: Obj) -> u8 {
        lean(&ctx).code(&c1, &c2) as u8
    }
}
