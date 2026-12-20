//! Port of `Lean.Compiler.IR.NormIds` (`src/Lean/Compiler/IR/NormIds.lean`): unique and
//! normalized variable/join point indices, and variable renaming.

use crate::compiler_ir::compiler::ir::basic::{
    alt_body_ref, alt_modify_body_with, decl_update_body_bang, fn_body_body_ref,
    fn_body_is_terminal, index_cmp, jp_idx, var_id_beq, var_idx,
};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::compiler::ir::basic::{
    Arg, ArgApi, ArgView, Decl, DeclView, Expr, ExprApi, ExprView, FnBody, FnBodyApi, FnBodyView,
    JoinPointId, JoinPointIdApi, Param, ParamApi, VarId, VarIdApi,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use slean_rt::containers::{TreeMapExt, TreeSetExt};

// ----- UniqueIds -----

/// `Lean.IR.UniqueIds.checkId`: `false` if `id` was seen, else records it.
fn unique_ids_check_id(id: &Nat, s: &mut TreeSet<Nat>) -> bool {
    if s.contains(index_cmp, id) {
        false
    } else {
        let set = std::mem::replace(s, TreeSet::empty());
        *s = set.insert(index_cmp, id.clone());
        true
    }
}

/// `Lean.IR.UniqueIds.checkParams`.
fn unique_ids_check_params(ps: &LArray<Param>, s: &mut TreeSet<Nat>) -> bool {
    ps.iter().all(|p| unique_ids_check_id(var_idx(p.x()), s))
}

/// `Lean.IR.UniqueIds.checkFnBody`.
fn unique_ids_check_fn_body(b: &FnBody, s: &mut TreeSet<Nat>) -> bool {
    match b.view() {
        FnBodyView::Vdecl { x, b, .. } => {
            unique_ids_check_id(var_idx(x), s) && unique_ids_check_fn_body(b, s)
        }
        FnBodyView::Jdecl { j, xs, b, .. } => {
            unique_ids_check_id(jp_idx(j), s)
                && unique_ids_check_params(xs, s)
                && unique_ids_check_fn_body(b, s)
        }
        FnBodyView::Case { cs, .. } => cs
            .iter()
            .all(|alt| unique_ids_check_fn_body(alt_body_ref(alt), s)),
        _ => {
            if fn_body_is_terminal(b) {
                true
            } else {
                unique_ids_check_fn_body(fn_body_body_ref(b), s)
            }
        }
    }
}

/// `Lean.IR.UniqueIds.checkDecl`.
fn unique_ids_check_decl(d: &Decl, s: &mut TreeSet<Nat>) -> bool {
    match d.view() {
        DeclView::Fdecl { xs, body, .. } => {
            unique_ids_check_params(xs, s) && unique_ids_check_fn_body(body, s)
        }
        DeclView::Extern { xs, .. } => unique_ids_check_params(xs, s),
        DeclView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.Decl.uniqueIds`: whether variable, parameter and join point ids are unique.
#[lean_obj::lean_export("Lean.IR.Decl.uniqueIds", boxed)]
pub fn decl_unique_ids(d: Decl) -> bool {
    let mut s = TreeSet::<Nat>::empty();
    unique_ids_check_decl(&d, &mut s)
}

// ----- NormalizeIds -----

/// `Lean.IR.IndexRenaming`.
type Renaming = TreeMap<Nat, Nat>;

/// `Lean.IR.NormalizeIds.normIndex`.
#[lean_obj::lean_export("Lean.IR.NormalizeIds.normIndex", boxed)]
pub fn normalize_ids_norm_index(x: &Nat, m: &Renaming) -> Nat {
    match m.get(index_cmp, x) {
        Some(y) => y.clone(),
        None => x.clone(),
    }
}

/// `Lean.IR.NormalizeIds.normVar`.
#[lean_obj::lean_export("Lean.IR.NormalizeIds.normVar", boxed)]
pub fn normalize_ids_norm_var(x: &VarId, m: &Renaming) -> VarId {
    VarId::mk(normalize_ids_norm_index(var_idx(x), m))
}

/// `Lean.IR.NormalizeIds.normJP`.
#[lean_obj::lean_export("Lean.IR.NormalizeIds.normJP", boxed)]
pub fn normalize_ids_norm_jp(x: &JoinPointId, m: &Renaming) -> JoinPointId {
    JoinPointId::mk(normalize_ids_norm_index(jp_idx(x), m))
}

/// `Lean.IR.NormalizeIds.normArg`.
pub fn normalize_ids_norm_arg(a: &Arg, m: &Renaming) -> Arg {
    match a.view() {
        ArgView::Var { id } => Arg::var(normalize_ids_norm_var(id, m)),
        _ => Arg::erased(),
    }
}

/// `Lean.IR.NormalizeIds.normArgs`.
pub fn normalize_ids_norm_args(as_: &LArray<Arg>, m: &Renaming) -> LArray<Arg> {
    LArray::from_vec(as_.iter().map(|a| normalize_ids_norm_arg(a, m)).collect())
}

/// `Lean.IR.NormalizeIds.normArg` (owned argument).
#[lean_obj::lean_export("Lean.IR.NormalizeIds.normArg", boxed)]
pub fn normalize_ids_norm_arg_entry(a: Arg, m: &Renaming) -> Arg {
    normalize_ids_norm_arg(&a, m)
}

/// `Lean.IR.NormalizeIds.normArgs` (owned arguments).
#[lean_obj::lean_export("Lean.IR.NormalizeIds.normArgs", boxed)]
pub fn normalize_ids_norm_args_entry(as_: LArray<Arg>, m: &Renaming) -> LArray<Arg> {
    normalize_ids_norm_args(&as_, m)
}

/// `Lean.IR.NormalizeIds.normExpr`.
#[lean_obj::lean_export("Lean.IR.NormalizeIds.normExpr", boxed)]
pub fn normalize_ids_norm_expr(e: Expr, m: &Renaming) -> Expr {
    let v = |x: &VarId| normalize_ids_norm_var(x, m);
    let a = |ys: &LArray<Arg>| normalize_ids_norm_args(ys, m);
    match e.view() {
        ExprView::Ctor { i, ys } => Expr::ctor(i.clone(), a(ys)),
        ExprView::Reset { n, x } => Expr::reset(n.clone(), v(x)),
        ExprView::Reuse {
            x,
            i,
            updt_header,
            ys,
        } => Expr::reuse(v(x), i.clone(), updt_header, a(ys)),
        ExprView::Proj { i, x } => Expr::proj(i.clone(), v(x)),
        ExprView::Uproj { i, x } => Expr::uproj(i.clone(), v(x)),
        ExprView::Sproj { n, offset, x } => Expr::sproj(n.clone(), offset.clone(), v(x)),
        ExprView::Fap { c, ys, r#mod } => Expr::fap(c.clone(), a(ys), r#mod.clone()),
        ExprView::Pap { c, ys, r#mod } => Expr::pap(c.clone(), a(ys), r#mod.clone()),
        ExprView::Ap { x, ys } => Expr::ap(v(x), a(ys)),
        ExprView::Box { ty, x } => Expr::r#box(ty.clone(), v(x)),
        ExprView::Unbox { x } => Expr::unbox(v(x)),
        ExprView::IsShared { x } => Expr::is_shared(v(x)),
        ExprView::Lit { .. } => e,
        ExprView::_Phantom(..) => unreachable!(),
    }
}

/// `getModify (· + 1)`: the counter's value, then incremented.
fn next(n: &mut Nat) -> Nat {
    let old = n.clone();
    *n = n.add(&Nat::small(1));
    old
}

/// `Lean.IR.NormalizeIds.withParams`: fresh indices for `ps`, the parameters renamed.
fn normalize_ids_with_params(
    ps: &LArray<Param>,
    m: &Renaming,
    n: &mut Nat,
) -> (LArray<Param>, Renaming) {
    let mut m = m.clone();
    for p in ps.iter() {
        let i = next(n);
        m = m.insert(index_cmp, var_idx(p.x()).clone(), i);
    }
    let ps = LArray::from_vec(
        ps.iter()
            .map(|p| p.clone().with_x(normalize_ids_norm_var(p.x(), &m)))
            .collect(),
    );
    (ps, m)
}

/// `Lean.IR.NormalizeIds.normFnBody`.
fn normalize_ids_norm_fn_body(b: &FnBody, m: &Renaming, n: &mut Nat) -> FnBody {
    let v = |x: &VarId| normalize_ids_norm_var(x, m);
    match b.view() {
        FnBodyView::Vdecl { x, ty, e, b } => {
            let e = normalize_ids_norm_expr(e.clone(), m);
            let i = next(n);
            let m2 = m.clone().insert(index_cmp, var_idx(x).clone(), i.clone());
            let body = normalize_ids_norm_fn_body(b, &m2, n);
            FnBody::vdecl(VarId::mk(i), ty.clone(), e, body)
        }
        FnBodyView::Jdecl { j, xs, v: jv, b } => {
            let (ys, m1) = normalize_ids_with_params(xs, m, n);
            let jv = normalize_ids_norm_fn_body(jv, &m1, n);
            let i = next(n);
            let m2 = m.clone().insert(index_cmp, jp_idx(j).clone(), i.clone());
            let body = normalize_ids_norm_fn_body(b, &m2, n);
            FnBody::jdecl(JoinPointId::mk(i), ys, jv, body)
        }
        FnBodyView::Set { x, i, y, b } => {
            let (x, y) = (v(x), normalize_ids_norm_arg(y, m));
            FnBody::set(x, i.clone(), y, normalize_ids_norm_fn_body(b, m, n))
        }
        FnBodyView::Uset { x, i, y, b } => {
            let (x, y) = (v(x), v(y));
            FnBody::uset(x, i.clone(), y, normalize_ids_norm_fn_body(b, m, n))
        }
        FnBodyView::Sset {
            x,
            i,
            offset,
            y,
            ty,
            b,
        } => {
            let (x, y) = (v(x), v(y));
            FnBody::sset(
                x,
                i.clone(),
                offset.clone(),
                y,
                ty.clone(),
                normalize_ids_norm_fn_body(b, m, n),
            )
        }
        FnBodyView::SetTag { x, cidx, b } => {
            let x = v(x);
            FnBody::set_tag(x, cidx.clone(), normalize_ids_norm_fn_body(b, m, n))
        }
        FnBodyView::Inc {
            x,
            n: k,
            c,
            persistent,
            b,
        } => {
            let x = v(x);
            FnBody::inc(
                x,
                k.clone(),
                c,
                persistent,
                normalize_ids_norm_fn_body(b, m, n),
            )
        }
        FnBodyView::Dec {
            x,
            n: k,
            c,
            persistent,
            b,
        } => {
            let x = v(x);
            FnBody::dec(
                x,
                k.clone(),
                c,
                persistent,
                normalize_ids_norm_fn_body(b, m, n),
            )
        }
        FnBodyView::Del { x, b } => {
            let x = v(x);
            FnBody::del(x, normalize_ids_norm_fn_body(b, m, n))
        }
        FnBodyView::Case { tid, x, x_type, cs } => {
            let x = v(x);
            let alts = LArray::from_vec(
                cs.iter()
                    .map(|alt| alt_modify_body_with(alt, |b| normalize_ids_norm_fn_body(b, m, n)))
                    .collect(),
            );
            FnBody::case(tid.clone(), x, x_type.clone(), alts)
        }
        FnBodyView::Jmp { j, ys } => {
            FnBody::jmp(normalize_ids_norm_jp(j, m), normalize_ids_norm_args(ys, m))
        }
        FnBodyView::Ret { x } => FnBody::ret(normalize_ids_norm_arg(x, m)),
        FnBodyView::Unreachable => FnBody::unreachable(),
        FnBodyView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.NormalizeIds.normDecl`: the body renamed (the declaration keeps its parameters).
fn normalize_ids_norm_decl(d: Decl, m: &Renaming, n: &mut Nat) -> Decl {
    let body = match d.view() {
        DeclView::Fdecl { xs, body, .. } => {
            let (_, m1) = normalize_ids_with_params(xs, m, n);
            Some(normalize_ids_norm_fn_body(body, &m1, n))
        }
        _ => None,
    };
    match body {
        Some(b) => decl_update_body_bang(d, b),
        None => d,
    }
}

/// `Lean.IR.Decl.normalizeIds`: an equivalent declaration whose indices are unique (from 1).
#[lean_obj::lean_export("Lean.IR.Decl.normalizeIds")]
pub fn decl_normalize_ids(d: Decl) -> Decl {
    let mut n = Nat::small(1);
    normalize_ids_norm_decl(d, &Renaming::empty(), &mut n)
}

// ----- MapVars -----

/// `Lean.IR.MapVars.mapArg` with a Rust function.
pub fn map_vars_map_arg_with(f: &impl Fn(&VarId) -> VarId, a: &Arg) -> Arg {
    match a.view() {
        ArgView::Var { id } => Arg::var(f(id)),
        _ => Arg::erased(),
    }
}

/// `Lean.IR.MapVars.mapArgs` with a Rust function.
pub fn map_vars_map_args_with(f: &impl Fn(&VarId) -> VarId, as_: &LArray<Arg>) -> LArray<Arg> {
    LArray::from_vec(as_.iter().map(|a| map_vars_map_arg_with(f, a)).collect())
}

/// `Lean.IR.MapVars.mapExpr` with a Rust function.
pub fn map_vars_map_expr_with(f: &impl Fn(&VarId) -> VarId, e: Expr) -> Expr {
    let a = |ys: &LArray<Arg>| map_vars_map_args_with(f, ys);
    match e.view() {
        ExprView::Ctor { i, ys } => Expr::ctor(i.clone(), a(ys)),
        ExprView::Reset { n, x } => Expr::reset(n.clone(), f(x)),
        ExprView::Reuse {
            x,
            i,
            updt_header,
            ys,
        } => Expr::reuse(f(x), i.clone(), updt_header, a(ys)),
        ExprView::Proj { i, x } => Expr::proj(i.clone(), f(x)),
        ExprView::Uproj { i, x } => Expr::uproj(i.clone(), f(x)),
        ExprView::Sproj { n, offset, x } => Expr::sproj(n.clone(), offset.clone(), f(x)),
        ExprView::Fap { c, ys, r#mod } => Expr::fap(c.clone(), a(ys), r#mod.clone()),
        ExprView::Pap { c, ys, r#mod } => Expr::pap(c.clone(), a(ys), r#mod.clone()),
        ExprView::Ap { x, ys } => Expr::ap(f(x), a(ys)),
        ExprView::Box { ty, x } => Expr::r#box(ty.clone(), f(x)),
        ExprView::Unbox { x } => Expr::unbox(f(x)),
        ExprView::IsShared { x } => Expr::is_shared(f(x)),
        ExprView::Lit { .. } => e,
        ExprView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.MapVars.mapFnBody` with a Rust function.
pub fn map_vars_map_fn_body_with(f: &impl Fn(&VarId) -> VarId, b: &FnBody) -> FnBody {
    let mb = |b: &FnBody| map_vars_map_fn_body_with(f, b);
    match b.view() {
        FnBodyView::Vdecl { x, ty, e, b } => FnBody::vdecl(
            x.clone(),
            ty.clone(),
            map_vars_map_expr_with(f, e.clone()),
            mb(b),
        ),
        FnBodyView::Jdecl { j, xs, v, b } => FnBody::jdecl(j.clone(), xs.clone(), mb(v), mb(b)),
        FnBodyView::Set { x, i, y, b } => {
            FnBody::set(f(x), i.clone(), map_vars_map_arg_with(f, y), mb(b))
        }
        FnBodyView::SetTag { x, cidx, b } => FnBody::set_tag(f(x), cidx.clone(), mb(b)),
        FnBodyView::Uset { x, i, y, b } => FnBody::uset(f(x), i.clone(), f(y), mb(b)),
        FnBodyView::Sset {
            x,
            i,
            offset,
            y,
            ty,
            b,
        } => FnBody::sset(f(x), i.clone(), offset.clone(), f(y), ty.clone(), mb(b)),
        FnBodyView::Inc {
            x,
            n,
            c,
            persistent,
            b,
        } => FnBody::inc(f(x), n.clone(), c, persistent, mb(b)),
        FnBodyView::Dec {
            x,
            n,
            c,
            persistent,
            b,
        } => FnBody::dec(f(x), n.clone(), c, persistent, mb(b)),
        FnBodyView::Del { x, b } => FnBody::del(f(x), mb(b)),
        FnBodyView::Case { tid, x, x_type, cs } => FnBody::case(
            tid.clone(),
            f(x),
            x_type.clone(),
            LArray::from_vec(cs.iter().map(|alt| alt_modify_body_with(alt, mb)).collect()),
        ),
        FnBodyView::Jmp { j, ys } => FnBody::jmp(j.clone(), map_vars_map_args_with(f, ys)),
        FnBodyView::Ret { x } => FnBody::ret(map_vars_map_arg_with(f, x)),
        FnBodyView::Unreachable => FnBody::unreachable(),
        FnBodyView::_Phantom(..) => unreachable!(),
    }
}

/// A Lean closure `VarId → VarId` as a Rust function.
fn lean_var_fn(f: &Obj) -> impl Fn(&VarId) -> VarId + '_ {
    move |x: &VarId| VarId::from_obj(Closure::cast_ref(f).apply1(x.clone().into_obj()))
}

/// `Lean.IR.MapVars.mapArg`.
#[lean_obj::lean_export("Lean.IR.MapVars.mapArg")]
pub fn map_vars_map_arg(f: Obj, a: Arg) -> Arg {
    map_vars_map_arg_with(&lean_var_fn(&f), &a)
}

/// `Lean.IR.MapVars.mapArgs`.
#[lean_obj::lean_export("Lean.IR.MapVars.mapArgs")]
pub fn map_vars_map_args(f: Obj, as_: LArray<Arg>) -> LArray<Arg> {
    map_vars_map_args_with(&lean_var_fn(&f), &as_)
}

/// `Lean.IR.MapVars.mapExpr`.
#[lean_obj::lean_export("Lean.IR.MapVars.mapExpr")]
pub fn map_vars_map_expr(f: Obj, e: Expr) -> Expr {
    map_vars_map_expr_with(&lean_var_fn(&f), e)
}

/// `Lean.IR.MapVars.mapFnBody`.
#[lean_obj::lean_export("Lean.IR.MapVars.mapFnBody")]
pub fn map_vars_map_fn_body(f: Obj, b: FnBody) -> FnBody {
    map_vars_map_fn_body_with(&lean_var_fn(&f), &b)
}

/// `Lean.IR.FnBody.mapVars`.
#[lean_obj::lean_export("Lean.IR.FnBody.mapVars")]
pub fn fn_body_map_vars(f: Obj, b: FnBody) -> FnBody {
    map_vars_map_fn_body(f, b)
}

/// `Lean.IR.FnBody.replaceVar`: `y` for `x` in `b` (no shadowing of `x` in `b`).
#[lean_obj::lean_export("Lean.IR.FnBody.replaceVar")]
pub fn fn_body_replace_var(x: VarId, y: VarId, b: FnBody) -> FnBody {
    map_vars_map_fn_body_with(
        &|z: &VarId| {
            if var_id_beq(&x, z) {
                y.clone()
            } else {
                z.clone()
            }
        },
        &b,
    )
}

/// `instance : MonadLift M N := ⟨fun x m => return x m⟩`: its function (`N`'s state passed
/// through).
#[lean_obj::lean_export("Lean.IR.NormalizeIds.instMonadLiftMN._lam_0", erased = [0])]
pub fn inst_monad_lift_mn_lam_0(
    x: lean_obj::Obj,
    m: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::{Prod, ProdApi as _};
    let r = lean_obj::closure::Closure::from_obj(x).apply1(m);
    lean_obj::Value::into_obj(Prod::<lean_obj::Obj, lean_obj::Obj>::new(r, s))
}

/// `instMonadLiftMN` (own constant, spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.IR.NormalizeIds.instMonadLiftMN",
    module = "Lean.Compiler.IR.NormIds"
)]
pub fn inst_monad_lift_mn() -> lean_obj::Obj {
    static I: lean_obj::LeanLazy<lean_obj::Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_monad_lift_mn_pap()));
    I.get().clone()
}

lean_obj::import! {
    pap fn inst_monad_lift_mn_pap() -> lean_obj::closure::Closure = "l_Lean_IR_NormalizeIds_instMonadLiftMN___lam__0" / 4;
}
