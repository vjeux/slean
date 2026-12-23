//! Port of `Lean.Compiler.LCNF.AlphaEqv` (`src/Lean/Compiler/LCNF/AlphaEqv.lean`): alpha equivalence of LCNF code, in
//! either of its forms ([`CodeForm`]). `EqvM`'s reader map (`FVarIdMap FVarId`, only looked up) is a Rust map, over Lean's
//! own one for the exported `EqvM` entries, which are called with it.

use crate::compiler::lcnf::arena::{Arena, C};
use crate::compiler::lcnf::code_form::{
    AltNode, ArgNode, CodeForm, LeanCode, Node, Value as ValueNode,
};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, Code, CodeView, LetValue, LetValueView, Param, Purity,
};
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_rt::containers::key::Key;
use slean_rt::containers::name::fvar_cmp;
use slean_rt::containers::tree_map::TreeMapExt;

fn same_ctor(
    a: &lean_types::lean::compiler::lcnf::basic::CtorInfo,
    b: &lean_types::lean::compiler::lcnf::basic::CtorInfo,
) -> bool {
    ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_ctor_info_beq::<
        crate::data::derive_rt::Rt,
    >(a, b)
}

/// A variable, the same as each other one of its name.
#[derive(Clone, Copy)]
struct ById<'a>(&'a FVarId);

impl PartialEq for ById<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0.key_eq(other.0)
    }
}

impl Eq for ById<'_> {}

impl std::hash::Hash for ById<'_> {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.0.key_hash().hash(h);
    }
}

/// `EqvM`: its context maps the second code's binders to the first's.
#[derive(Default)]
struct Eqv<'a> {
    /// The binders met so far.
    map: FxHashMap<ById<'a>, &'a FVarId>,
    /// What `map` had for each of them before, the last one last.
    before: Vec<(ById<'a>, Option<&'a FVarId>)>,
    /// The map that Lean code called with.
    outer: Option<&'a TreeMap<FVarId, FVarId>>,
}

impl<'a> Eqv<'a> {
    /// `eqvFVar`.
    fn fvar(&self, f1: &FVarId, f2: &FVarId) -> bool {
        let map: &FxHashMap<ById<'_>, &FVarId> = &self.map;
        let of = map.get(&ById(f2)).copied();
        let of = of.or_else(|| self.outer?.get(fvar_cmp, f2));
        f1.key_eq(of.unwrap_or(f2))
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
    fn arg(&self, a1: ArgNode<'_>, a2: ArgNode<'_>) -> bool {
        match (a1, a2) {
            (ArgNode::Type(e1), ArgNode::Type(e2)) => self.ty(e1, e2),
            (ArgNode::Var(x1), ArgNode::Var(x2)) => self.fvar(x1, x2),
            (ArgNode::Erased, ArgNode::Erased) => true,
            _ => false,
        }
    }

    /// `eqvArgs`.
    fn args<F: CodeForm<'a>>(&self, form: F, args1: F::Args, args2: F::Args) -> bool {
        all_pairs(form.args(args1), form.args(args2), |a, b| self.arg(a, b))
    }

    /// `eqvLetValue`.
    fn value<F: CodeForm<'a>>(
        &self,
        form: F,
        v1: &ValueNode<'a, F>,
        v2: &ValueNode<'a, F>,
    ) -> bool {
        use ValueNode as V;
        match (v1, v2) {
            (V::Lit(v1), V::Lit(v2)) => {
                ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_lit_value_beq::<
                    crate::data::derive_rt::Rt,
                >(v1, v2)
            }
            (V::Erased, V::Erased) => true,
            (V::Proj(s1, i1, x1), V::Proj(s2, i2, x2)) => {
                s1.key_eq(s2) && i1 == i2 && self.fvar(x1, x2)
            }
            (V::Const(n1, us1, as1), V::Const(n2, us2, as2)) => {
                n1.key_eq(n2)
                    && all_pairs(us1.iter(), us2.iter(), |a, b| a.key_eq(b))
                    && self.args(form, *as1, *as2)
            }
            (V::Var(f1, as1), V::Var(f2, as2)) => self.fvar(f1, f2) && self.args(form, *as1, *as2),
            (V::Impure(v1), V::Impure(v2)) => self.impure_value(v1, v2),
            _ => false,
        }
    }

    /// `eqvLetValue` of the values that only impure code has.
    fn impure_value(&self, v1: &LetValue, v2: &LetValue) -> bool {
        use LetValueView as V;
        let args = |as1, as2| self.args(LeanCode, as1, as2);
        match (v1.view(), v2.view()) {
            (V::Ctor { i: i1, args: as1 }, V::Ctor { i: i2, args: as2 }) => {
                same_ctor(i1, i2) && args(as1, as2)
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
            ) => f1.key_eq(f2) && args(as1, as2),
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
            ) => same_ctor(i1, i2) && u1 == u2 && self.fvar(v1, v2) && args(as1, as2),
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

    /// `withFVar f1 f2`, until [`Eqv::back_to`].
    fn bind(&mut self, f1: &'a FVarId, f2: &'a FVarId) {
        let old = self.map.insert(ById(f2), f1);
        self.before.push((ById(f2), old));
    }

    /// The map as it was when `before` had `n` entries.
    fn back_to(&mut self, n: usize) {
        while self.before.len() > n {
            let Some((key, old)) = self.before.pop() else {
                return;
            };
            match old {
                Some(f1) => self.map.insert(key, f1),
                None => self.map.remove(&key),
            };
        }
    }

    /// `withParams ps1 ps2 (eqv c1 c2)`: the parameters' types pairwise equivalent, then the code with the
    /// parameters identified.
    fn under<F: CodeForm<'a>>(
        &mut self,
        form: F,
        (ps1, c1): (F::Params, F::Code),
        (ps2, c2): (F::Params, F::Code),
    ) -> bool {
        let n = self.before.len();
        let params = all_pairs(form.params(ps1), form.params(ps2), |(x1, t1), (x2, t2)| {
            let same = self.ty(t1, t2);
            self.bind(x1, x2);
            same
        });
        let same = params && self.code(form, c1, c2);
        self.back_to(n);
        same
    }

    /// `eqvAlts`.
    fn alts<F: CodeForm<'a>>(&mut self, form: F, alts1: F::Alts, alts2: F::Alts) -> bool {
        let sorted = |alts| {
            let mut v: Vec<AltNode<'a, F>> = form.alts(alts).collect();
            sort_alts(&mut v, |a| match a {
                AltNode::Alt(ctor, ..) => AltKey::Alt(ctor),
                AltNode::CtorAlt(info, _) => AltKey::CtorAlt(info.name()),
                AltNode::Default(_) => AltKey::Default,
            });
            v.into_iter()
        };
        all_pairs(sorted(alts1), sorted(alts2), |a1, a2| match (a1, a2) {
            (AltNode::Alt(c1, ps1, k1), AltNode::Alt(c2, ps2, k2)) => {
                c1.key_eq(c2) && self.under(form, (ps1, k1), (ps2, k2))
            }
            (AltNode::CtorAlt(i1, k1), AltNode::CtorAlt(i2, k2)) => {
                same_ctor(i1, i2) && self.code(form, k1, k2)
            }
            (AltNode::Default(k1), AltNode::Default(k2)) => self.code(form, k1, k2),
            _ => false,
        })
    }

    /// `eqv`.
    fn code<F: CodeForm<'a>>(&mut self, form: F, mut c1: F::Code, mut c2: F::Code) -> bool {
        let n = self.before.len();
        let same = loop {
            let (k1, k2, same) = match (form.node(c1), form.node(c2)) {
                (
                    Node::Let {
                        x: x1,
                        ty: t1,
                        value: v1,
                        k: k1,
                    },
                    Node::Let {
                        x: x2,
                        ty: t2,
                        value: v2,
                        k: k2,
                    },
                ) => {
                    let same = self.ty(t1, t2) && self.value(form, &v1, &v2);
                    self.bind(x1, x2);
                    (k1, k2, same)
                }
                (
                    Node::Fun {
                        jp: jp1,
                        f: f1,
                        ty: t1,
                        params: ps1,
                        body: b1,
                        k: k1,
                    },
                    Node::Fun {
                        jp: jp2,
                        f: f2,
                        ty: t2,
                        params: ps2,
                        body: b2,
                        k: k2,
                    },
                ) => {
                    let same = jp1 == jp2 && self.ty(t1, t2);
                    let same = same && self.under(form, (ps1, b1), (ps2, b2));
                    self.bind(f1, f2);
                    (k1, k2, same)
                }
                (Node::Return(x1), Node::Return(x2)) => break self.fvar(x1, x2),
                (Node::Unreach(t1), Node::Unreach(t2)) => break self.ty(t1, t2),
                (Node::Jmp(j1, as1), Node::Jmp(j2, as2)) => {
                    break self.fvar(j1, j2) && self.args(form, as1, as2);
                }
                (
                    Node::Cases {
                        x: x1,
                        ty: t1,
                        alts: alts1,
                    },
                    Node::Cases {
                        x: x2,
                        ty: t2,
                        alts: alts2,
                    },
                ) => {
                    break self.fvar(x1, x2) && self.ty(t1, t2) && self.alts(form, alts1, alts2);
                }
                (Node::Do(i1, k1), Node::Do(i2, k2)) => (k1, k2, self.instruction(i1, i2)),
                _ => break false,
            };
            if !same {
                break false;
            }
            (c1, c2) = (k1, k2);
        };
        self.back_to(n);
        same
    }

    /// `eqv` of an instruction that only impure code has, without what follows it.
    fn instruction(&self, c1: &Code, c2: &Code) -> bool {
        use CodeView as C;
        match (c1.view(), c2.view()) {
            (
                C::Oset {
                    fvar_id: f1,
                    i: i1,
                    y: y1,
                    ..
                },
                C::Oset {
                    fvar_id: f2,
                    i: i2,
                    y: y2,
                    ..
                },
            ) => i1 == i2 && self.fvar(f1, f2) && self.arg(y1.into(), y2.into()),
            (
                C::Sset {
                    fvar_id: f1,
                    i: i1,
                    offset: o1,
                    y: y1,
                    ty: t1,
                    ..
                },
                C::Sset {
                    fvar_id: f2,
                    i: i2,
                    offset: o2,
                    y: y2,
                    ty: t2,
                    ..
                },
            ) => i1 == i2 && o1 == o2 && self.fvar(f1, f2) && self.fvar(y1, y2) && self.ty(t1, t2),
            (
                C::Uset {
                    fvar_id: f1,
                    i: i1,
                    y: y1,
                    ..
                },
                C::Uset {
                    fvar_id: f2,
                    i: i2,
                    y: y2,
                    ..
                },
            ) => i1 == i2 && self.fvar(f1, f2) && self.fvar(y1, y2),
            (
                C::SetTag {
                    fvar_id: f1,
                    cidx: i1,
                    ..
                },
                C::SetTag {
                    fvar_id: f2,
                    cidx: i2,
                    ..
                },
            ) => i1 == i2 && self.fvar(f1, f2),
            (
                C::Inc {
                    fvar_id: f1,
                    n: n1,
                    check: c1,
                    persistent: p1,
                    ..
                },
                C::Inc {
                    fvar_id: f2,
                    n: n2,
                    check: c2,
                    persistent: p2,
                    ..
                },
            ) => n1 == n2 && c1 == c2 && p1 == p2 && self.fvar(f1, f2),
            (
                C::Dec {
                    fvar_id: f1,
                    n: n1,
                    check: c1,
                    persistent: p1,
                    objs_q: o1,
                    ..
                },
                C::Dec {
                    fvar_id: f2,
                    n: n2,
                    check: c2,
                    persistent: p2,
                    objs_q: o2,
                    ..
                },
            ) => n1 == n2 && c1 == c2 && p1 == p2 && o1.get() == o2.get() && self.fvar(f1, f2),
            (C::Del { fvar_id: f1, .. }, C::Del { fvar_id: f2, .. }) => self.fvar(f1, f2),
            _ => false,
        }
    }
}

/// Whether `a` and `b` have as many items and `same` holds of each two of them, in order, up to the first that it
/// doesn't hold of.
fn all_pairs<A, B>(
    a: impl IntoIterator<Item = A>,
    b: impl IntoIterator<Item = B>,
    mut same: impl FnMut(A, B) -> bool,
) -> bool {
    let (mut a, mut b) = (a.into_iter(), b.into_iter());
    loop {
        match (a.next(), b.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) => {
                if !same(x, y) {
                    return false;
                }
            }
            _ => return false,
        }
    }
}

/// What `sortAlts` goes by.
enum AltKey<'a> {
    Alt(&'a Name),
    CtorAlt(&'a Name),
    Default,
}

/// `sortAlts`: constructor alternatives by name, the default last (with `Array.qsort`, whose order
/// for alternatives that the comparison doesn't tell apart is its own).
fn sort_alts<T>(alts: &mut [T], key: impl Fn(&T) -> AltKey<'_>) {
    slean_base::sort::qsort(alts, |a, b| match (key(a), key(b)) {
        (AltKey::Alt(_) | AltKey::CtorAlt(_), AltKey::Default) => true,
        (AltKey::Alt(x), AltKey::Alt(y)) | (AltKey::CtorAlt(x), AltKey::CtorAlt(y)) => {
            slean_leanobj::form::name_cmp(x, y).is_lt()
        }
        _ => false,
    });
}

/// `Code.alphaEqv`.
pub(crate) fn code_alpha_eqv(c1: &Code, c2: &Code) -> bool {
    Eqv::default().code(LeanCode, c1, c2)
}

impl Arena {
    /// `Code.alphaEqv c1 c2`.
    pub fn alpha_eqv(&self, c1: C, c2: C) -> bool {
        Eqv::default().code(self, c1, c2)
    }
}

/// `Lean.Compiler.LCNF.Code.alphaEqv`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Code.alphaEqv", boxed, repr(x0 = u8))]
pub fn code_alpha_eqv_entry(_pu: Purity, c1: Code, c2: Code) -> bool {
    code_alpha_eqv(&c1, &c2)
}

/// Port entries of the `EqvM` functions, over the `FVarIdMap FVarId` they are called with.
pub mod entries {
    use super::*;

    fn lean(ctx: &Obj) -> Eqv<'_> {
        Eqv {
            outer: Some(TreeMap::cast_ref(ctx)),
            ..Eqv::default()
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
        lean(ctx).arg(a1.into(), a2.into()) as u8
    }

    /// `eqvArgs`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.eqvArgs", boxed, repr(x0 = u8))]
    pub fn eqv_args(_pu: Purity, as1: &LArray<Arg>, as2: LArray<Arg>, ctx: &Obj) -> u8 {
        lean(ctx).args(LeanCode, as1, &as2) as u8
    }

    /// `eqvLetValue`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.eqvLetValue", boxed, repr(x0 = u8))]
    pub fn eqv_let_value(_pu: Purity, e1: &LetValue, e2: LetValue, ctx: &Obj) -> u8 {
        lean(ctx).value(LeanCode, &LeanCode.value(e1), &LeanCode.value(&e2)) as u8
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
                outer: Some(&m),
                ..Eqv::default()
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
        let mut alts: Vec<Alt> = alts.iter().cloned().collect();
        super::sort_alts(&mut alts, |a| match a.view() {
            AltView::Alt { ctor_name, .. } => AltKey::Alt(ctor_name),
            AltView::CtorAlt { info, .. } => AltKey::CtorAlt(info.name()),
            AltView::Default { .. } => AltKey::Default,
        });
        LArray::from_vec(alts)
    }

    /// `eqvAlts`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.eqvAlts", boxed, repr(x0 = u8))]
    pub fn eqv_alts(_pu: Purity, alts1: LArray<Alt>, alts2: LArray<Alt>, ctx: &Obj) -> u8 {
        lean(ctx).alts(LeanCode, &alts1, &alts2) as u8
    }

    /// `eqv`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.AlphaEqv.eqv", boxed, repr(x0 = u8))]
    pub fn eqv(_pu: Purity, c1: Code, c2: Code, ctx: Obj) -> u8 {
        lean(&ctx).code(LeanCode, &c1, &c2) as u8
    }
}
