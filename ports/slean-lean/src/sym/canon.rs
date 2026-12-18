//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Canon.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the type-directed canonicalizer (`Sym.canon`): types and instances
//! normalized, instances re-synthesized, targeted reductions (projections, `match`/`ite`/`cond`,
//! `Nat` arithmetic, numerals of wrapping types) applied.
//!
//! `CanonM`'s context is one `Bool` (`insideType`), passed here as a plain argument: every
//! `CanonM` function is ported and none escapes (PORT-DESIGN: data that never escapes). Safe
//! code over lean-types handles; its C entries are
//! generated (by its `#[lean_export]` attributes).

use crate::name;
use crate::sym::arith::eval_num::{eval_nat_q, is_offset_q};
use crate::sym::eta::eta_reduce;
use crate::sym::expr_match::safe::{app_of, spine};
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::sym_m::{is_def_eq_i, report_issue_if_verbose};
use crate::sym::synth_instance::synth_instance_q;
use lean_obj::{LArray, Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::meta::basic::ParamInfo;
use lean_types::lean::meta::sym::sym_m::CanonState;
use lean_types::lean::meta::whnf::ReduceMatcherResultView;
use slean_rt::containers::HashMapExt;

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::views::ExprExt;
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

name! {
    OF_NAT = "OfNat.ofNat",
    NAT = "Nat",
    INT = "Int",
    BITVEC = "BitVec",
    BITVEC_OF_NAT = "BitVec.ofNat",
    BITVEC_OF_NAT_LT = "BitVec.ofNatLT",
    FIN = "Fin",
    FIN_OF_NAT = "Fin.ofNat",
    CHAR_OF_NAT = "Char.ofNat",
    TRUE = "True",
    FALSE = "False",
    EQ = "Eq",
    NAT_ZERO = "Nat.zero",
    NAT_SUCC = "Nat.succ",
    HADD = "HAdd.hAdd",
    HMUL = "HMul.hMul",
    HSUB = "HSub.hSub",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    DECIDABLE = "Decidable",
    NESTED_PROOF = "Lean.Grind.nestedProof",
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable",
    ITE = "ite",
    COND = "cond",
    SYM_DEBUG_CANON = "sym.debug.canon",
}

/// The `MetaM` layer of a `SymM` handle.
fn meta<'b, 'a>(s: &'b mut SymM<'a>) -> &'b mut MetaM<'a> {
    s.inner_mut()
}

/// `normOfNatArgs? args`: the arguments of an `OfNat.ofNat` application, its literal made raw
/// and its type `Nat`/`Int` when the instance is `Nat`'s/`Int`'s.
/// `getNestedNatValue? e` (new in v4.37): the value of a `Nat` numeral argument of
/// `OfNat.ofNat`, which may nest `OfNat.ofNat` at any depth.
fn get_nested_nat_value_q(e: &Expr) -> Option<Nat> {
    let e = crate::data::vocab::expr::consume_mdata(e);
    if let ExprView::Lit { a0 } = e.view()
        && let lean_types::lean::expr::LiteralView::NatVal { val } = a0.view()
    {
        return Some(val.clone());
    }
    if !is_const_of(e.get_app_fn(), OF_NAT.get()) || e.get_app_num_args() != 3 {
        return None;
    }
    get_nested_nat_value_q(&e.get_app_args()[1])
}

pub fn norm_of_nat_args_q(m: &mut MetaM<'_>, args: &[Expr]) -> Res<Option<Vec<Expr>>> {
    if args.len() != 3 {
        return Ok(None);
    }
    let mut args = args.to_vec();
    let mut modified = false;
    if is_const_of(args[1].get_app_fn(), OF_NAT.get()) {
        // v4.37: the numeral may nest `OfNat.ofNat` at any depth (`getNestedNatValue?`).
        if let Some(val) = get_nested_nat_value_q(&args[1]) {
            args[1] = crate::data::vocab::expr::mk_raw_nat_lit(val);
            modified = true;
        }
    }
    let inst = args[2].clone();
    if crate::meta::inst_testers::exports::nat_s_is_inst_of_nat_nat(m, inst.clone())?
        && !is_const_of(&args[0], NAT.get())
    {
        args[0] = crate::lean_globals::lean::expr::NAT_MK_TYPE.get().clone();
        return Ok(Some(args));
    }
    if crate::meta::inst_testers::exports::int_s_is_inst_of_nat_int(m, inst)?
        && !is_const_of(&args[0], INT.get())
    {
        args[0] = crate::lean_globals::lean::expr::INT_MK_TYPE.get().clone();
        return Ok(Some(args));
    }
    if modified {
        return Ok(Some(args));
    }
    Ok(None)
}

/// `normNumLit? e`: a numeral of a wrapping type in its canonical `OfNat.ofNat` form (or a
/// character literal).
pub fn norm_num_lit_q(m: &mut MetaM<'_>, e: &Expr) -> Res<Option<Expr>> {
    let (f, args) = spine(e);
    if let Some([w, a]) = app_of(&f, &args, BITVEC_OF_NAT.get(), 2) {
        if let Some(r) = bit_vec_of_nat_form(m, e)? {
            return Ok(Some(r));
        }
        let Some(v) = crate::meta::lit_values::exports::get_nat_value_q(m, a)?
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        let ty = Expr::app(mk_const0(BITVEC.get()), w.clone());
        return Ok(Some(crate::meta::app_builder::exports::mk_numeral(
            m, ty, v,
        )?));
    }
    if app_of(&f, &args, BITVEC_OF_NAT_LT.get(), 3).is_some() {
        return bit_vec_of_nat_form(m, e);
    }
    if let Some([n, _, a]) = app_of(&f, &args, FIN_OF_NAT.get(), 3) {
        let Some(n) = crate::meta::lit_values::exports::get_nat_value_q(m, n)?
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        let Some(a) = crate::meta::lit_values::exports::get_nat_value_q(m, a)?
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        if n.is_zero() {
            return Ok(None);
        }
        let ty = Expr::app(
            mk_const0(FIN.get()),
            crate::data::vocab::expr::mk_nat_lit(n.clone()),
        );
        return Ok(Some(crate::meta::app_builder::exports::mk_numeral(
            m,
            ty,
            a.modulo(&n),
        )?));
    }
    if let Some([alpha, n, _]) = app_of(&f, &args, OF_NAT.get(), 3) {
        let Some(md) = crate::meta::lit_values::exports::get_lit_value_modulus_q(m, alpha.clone())?
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        let Some(v) = crate::meta::lit_values::exports::get_nat_value_q(m, n)?
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        if md.is_zero() || v < md {
            return Ok(None);
        }
        return Ok(Some(crate::meta::app_builder::exports::mk_numeral(
            m,
            alpha.clone(),
            v.modulo(&md),
        )?));
    }
    if let Some([n]) = app_of(&f, &args, CHAR_OF_NAT.get(), 1) {
        if crate::data::vocab::expr::is_char_lit(e) {
            return Ok(None);
        }
        let Some(v) = crate::meta::lit_values::exports::get_nat_value_q(m, n)?
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        return Ok(Some(char_to_expr(&v)));
    }
    Ok(None)
}

/// `toExpr (Char.ofNat v)`: `Char.ofNat (nat_lit c)` for the character `Char.ofNat v`.
fn char_to_expr(v: &Nat) -> Expr {
    // `Char.ofNat n` is `n` when it is a valid scalar value, else `'\0'`.
    let c = match v.to_u64() {
        Some(n) if n < 0xd800 || (0xdfff < n && n < 0x110000) => n,
        _ => 0,
    };
    Expr::app(
        mk_const0(CHAR_OF_NAT.get()),
        crate::data::vocab::expr::mk_raw_nat_lit(Nat::from_u64(c)),
    )
}

/// `normNumLit?.bitVecOfNatForm e`.
fn bit_vec_of_nat_form(m: &mut MetaM<'_>, e: &Expr) -> Res<Option<Expr>> {
    let r = crate::meta::lit_values::exports::get_bit_vec_value_q_e(m, e.clone())?;
    let Some(sig) = r.get() else {
        return Ok(None);
    };
    let w = sig.fst().clone();
    // A `BitVec w` is its `Nat` at run time.
    let v = Nat::from_obj(sig.snd().clone());
    let ty = Expr::app(
        mk_const0(BITVEC.get()),
        crate::data::vocab::expr::mk_nat_lit(w),
    );
    Ok(Some(crate::meta::app_builder::exports::mk_numeral(
        m, ty, v,
    )?))
}

/// `mkConst n` (no universe levels).
fn mk_const0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

/// Object-field indices (as the generated `with_*` setters number them): `Sym.State.canon`, and
/// `Canon.State`'s two caches.
const SYM_STATE_CANON: usize = 11;
const CANON_CACHE: usize = 0;
const CANON_CACHE_IN_TYPE: usize = 1;

/// `withCaching e k`: `k`'s result, cached by `e` (structurally) in the cache of the context.
fn with_caching(
    s: &mut SymM<'_>,
    inside_type: bool,
    e: &Expr,
    k: impl FnOnce(&mut SymM<'_>) -> Res<Expr>,
) -> Res<Expr> {
    let hit = s.with_state(|st| {
        let c = st.canon();
        let cache = if inside_type {
            c.cache_in_type()
        } else {
            c.cache()
        };
        cache.get(e).cloned()
    });
    if let Some(r) = hit {
        return Ok(r);
    }
    let r = k(s)?;
    // `modify fun s => { s with canon.cache := s.canon.cache.insert e r }`: the canonicalizer's
    // state and its `Std.HashMap` taken out of the (exclusive) state, so the insert happens in
    // place instead of copying the whole map.
    s.state().update(|st| {
        use crate::core::rt::fields::modify_field;
        modify_field(
            st,
            SYM_STATE_CANON,
            |st| st.canon().as_obj(),
            |c| {
                let (i, accessor): (usize, fn(&CanonState) -> &lean_obj::Obj) = if inside_type {
                    (CANON_CACHE_IN_TYPE, |c| c.cache_in_type().as_obj())
                } else {
                    (CANON_CACHE, |c| c.cache().as_obj())
                };
                modify_field(CanonState::from_obj(c), i, accessor, |m| {
                    lean_types::lean_std::data::hash_map::basic::HashMap::<Expr, Expr>::from_obj(m)
                        .insert(e.clone(), r.clone())
                        .into_obj()
                })
                .into_obj()
            },
        )
    });
    Ok(r)
}

/// `isTrueCond e`: `True` or `true = true`.
pub fn is_true_cond(e: &Expr) -> bool {
    let (f, args) = spine(e);
    if app_of(&f, &args, TRUE.get(), 0).is_some() {
        return true;
    }
    if let Some([_, a, b]) = app_of(&f, &args, EQ.get(), 3) {
        return crate::data::vocab::expr2::is_bool_true(a.clone())
            && crate::data::vocab::expr2::is_bool_true(b.clone());
    }
    false
}

/// `isFalseCond e`: `False` or `false = true`.
pub fn is_false_cond(e: &Expr) -> bool {
    let (f, args) = spine(e);
    if app_of(&f, &args, FALSE.get(), 0).is_some() {
        return true;
    }
    if let Some([_, a, b]) = app_of(&f, &args, EQ.get(), 3) {
        return crate::data::vocab::expr2::is_bool_false(a.clone())
            && crate::data::vocab::expr2::is_bool_true(b.clone());
    }
    false
}

/// `ShouldCanonResult`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum ShouldCanonResult {
    CanonType,
    CanonInst,
    CanonImplicit,
    Visit,
}

impl ShouldCanonResult {
    /// `repr`.
    fn repr(self) -> &'static str {
        match self {
            ShouldCanonResult::CanonType => "canonType",
            ShouldCanonResult::CanonInst => "canonInst",
            ShouldCanonResult::CanonImplicit => "canonImplicit",
            ShouldCanonResult::Visit => "visit",
        }
    }
}

/// `shouldCanon pinfos i arg`.
pub fn should_canon(
    m: &mut MetaM<'_>,
    pinfos: &LArray<ParamInfo>,
    i: usize,
    arg: &Expr,
) -> Res<ShouldCanonResult> {
    if let Some(pinfo) = pinfos.get(i) {
        if pinfo.is_instance() {
            return Ok(ShouldCanonResult::CanonInst);
        } else if pinfo.is_prop() {
            return Ok(ShouldCanonResult::Visit);
        } else if pinfo.binder_info() == BinderInfo::Implicit {
            return Ok(
                if crate::meta::infer_type::exports::is_type_former(m, arg.clone())? {
                    ShouldCanonResult::CanonType
                } else {
                    ShouldCanonResult::CanonImplicit
                },
            );
        }
    }
    if crate::meta::infer_type::is_prop(m, arg)? {
        Ok(ShouldCanonResult::Visit)
    } else if crate::meta::infer_type::exports::is_type_former(m, arg.clone())? {
        Ok(ShouldCanonResult::CanonType)
    } else {
        Ok(ShouldCanonResult::Visit)
    }
}

/// `mkOffset e offset`.
fn mk_offset(e: Expr, offset: &Nat) -> Expr {
    if offset.is_zero() {
        e
    } else {
        crate::data::vocab::expr3::mk_nat_add(
            e,
            crate::data::vocab::expr::mk_nat_lit(offset.clone()),
        )
    }
}

/// `reduceProjFn? info e`: a structure projection function applied to a constructor reduced
/// (not a class projection).
fn reduce_proj_fn_q(
    s: &mut SymM<'_>,
    info: &lean_types::lean::proj_fns::ProjectionFunctionInfo,
    e: &Expr,
) -> Res<Option<Expr>> {
    if info.from_class() {
        return Ok(None);
    }
    let Some(e) = crate::meta::whnf::exports::unfold_definition_q(meta(s), e.clone(), false)?
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let f = e.get_app_fn().clone();
    match crate::meta::whnf::exports::reduce_proj_q(meta(s), f)?.get() {
        Some(f) => Ok(Some(crate::meta::imports::mk_app_n(
            f.clone(),
            &LArray::from_vec(e.get_app_args().to_vec()),
        ))),
        None => Ok(None),
    }
}

/// `isNat e`.
fn is_nat(e: &Expr) -> bool {
    is_const_of(e, NAT.get())
}

/// `isNatArithApp e`: a `Nat` arithmetic expression to normalize (the spine walked once, borrowed).
fn is_nat_arith_app(e: &Expr) -> bool {
    let s = crate::meta::expr_match::safe::SpineRef::of(e);
    if s.app_of(NAT_ZERO.get(), 0).is_some() || s.app_of(NAT_SUCC.get(), 1).is_some() {
        return true;
    }
    for op in [HADD.get(), HMUL.get(), HSUB.get(), HDIV.get(), HMOD.get()] {
        if let Some([alpha, _, _, _, _, _]) = s.app_of(op, 6) {
            return is_nat(alpha);
        }
    }
    false
}

/// `checkDefEqInst e inst`: `inst` when definitionally equal to `e` at instance transparency,
/// otherwise `e` with an issue reported.
fn check_def_eq_inst(s: &mut SymM<'_>, e: &Expr, inst: &Expr) -> Res<Expr> {
    if !is_def_eq_i(s, e.clone(), inst.clone())? {
        let msg = crate::m!(
            "failed to canonicalize instance",
            crate::core::rt::message::indent_expr(e),
            "\nsynthesized instance is not definitionally equal",
            crate::core::rt::message::indent_expr(inst)
        );
        report_issue_if_verbose(s, msg)?;
        return Ok(e.clone());
    }
    Ok(inst.clone())
}

/// `canon e` in `CanonM` with context `insideType`.
pub fn canon(s: &mut SymM<'_>, it: bool, e: &Expr) -> Res<Expr> {
    match e.view() {
        ExprView::ForallE { .. } => with_caching(s, it, e, |s| canon_forall(s, it, Vec::new(), e)),
        ExprView::Lam { .. } => with_caching(s, it, e, |s| canon_lambda(s, it, e)),
        ExprView::LetE { .. } => with_caching(s, it, e, |s| canon_let(s, it, Vec::new(), e)),
        ExprView::App { .. } => with_caching(s, it, e, |s| canon_app(s, it, e)),
        ExprView::Proj { .. } => with_caching(s, it, e, |s| canon_proj(s, it, e)),
        ExprView::Mdata { expr, .. } => {
            let b = canon(s, it, expr)?;
            Ok(crate::data::vocab::expr_odb::more_entries::update_mdata_bang_impl(e.clone(), b))
        }
        _ => Ok(e.clone()),
    }
}

/// `canon.canonInsideType e`.
fn canon_inside_type(s: &mut SymM<'_>, it: bool, e: &Expr) -> Res<Expr> {
    if it {
        canon(s, it, e)
    } else if crate::meta::infer_type::is_prop(meta(s), e)? {
        canon(s, it, e)
    } else {
        canon(s, true, e)
    }
}

/// `canon.canonInsideType' e`: `canonInsideType` without the `isProp` check.
fn canon_inside_type_prime(s: &mut SymM<'_>, it: bool, e: &Expr) -> Res<Expr> {
    if it {
        canon(s, it, e)
    } else {
        canon(s, true, e)
    }
}

/// `canon.canonInstCore e type report`.
fn canon_inst_core(s: &mut SymM<'_>, it: bool, e: &Expr, ty: &Expr, report: bool) -> Res<Expr> {
    if let Some(inst) = synth_instance_q(s, ty.clone())?.get().cloned() {
        return check_def_eq_inst(s, e, &inst);
    }
    if let ExprView::Const { decl_name, .. } = e.get_app_fn().view() {
        let env = meta(s).inner().env();
        if let Some(info) =
            crate::core::proj_fns::get_projection_fn_info_q(env, decl_name.clone()).get()
        {
            if is_app(e) && info.from_class() {
                return canon_app_default(s, it, e);
            }
        }
    }
    if report {
        let msg = crate::m!(
            "failed to canonicalize instance",
            crate::core::rt::message::indent_expr(e),
            "\nfailed to synthesize",
            crate::core::rt::message::indent_expr(ty)
        );
        report_issue_if_verbose(s, msg)?;
    }
    Ok(e.clone())
}

/// `e.isApp`.
fn is_app(e: &Expr) -> bool {
    matches!(e.view(), ExprView::App { .. })
}

/// `canon.canonInst' e report`: an instance re-synthesized, without the cache.
fn canon_inst_prime(s: &mut SymM<'_>, it: bool, e: &Expr, report: bool) -> Res<Expr> {
    let ty = crate::meta::imports::infer_type(meta(s), e.clone())?;
    if !it && crate::meta::infer_type::is_prop(meta(s), &ty)? {
        return Ok(e.clone());
    }
    let ty2 = canon_inside_type_prime(s, it, &ty)?;
    canon_inst_core(s, it, e, &ty2, report)
}

/// `canon.canonInst e report`.
fn canon_inst(s: &mut SymM<'_>, it: bool, e: &Expr, report: bool) -> Res<Expr> {
    with_caching(s, it, e, |s| canon_inst_prime(s, it, e, report))
}

/// `canon.canonInstProp g prop h e`: `Grind.nestedProof prop h` with `prop` canonicalized and
/// the proof re-synthesized when possible.
fn canon_inst_prop(
    s: &mut SymM<'_>,
    it: bool,
    g: &Expr,
    prop: &Expr,
    h: &Expr,
    e: &Expr,
) -> Res<Expr> {
    with_caching(s, it, e, |s| {
        let prop2 = canon(s, it, prop)?;
        if it {
            return canon_inst_core(s, it, h, &prop2, false);
        }
        let h2 = synth_instance_q(s, prop2.clone())?
            .get()
            .cloned()
            .unwrap_or_else(|| h.clone());
        Ok(if is_same_expr(prop, &prop2) && is_same_expr(h, &h2) {
            e.clone()
        } else {
            Expr::app(Expr::app(g.clone(), prop2), h2)
        })
    })
}

/// `canon.canonInstDec' g prop inst e`: `Grind.nestedDecidable prop inst` with `prop`
/// canonicalized and the instance re-synthesized when possible.
fn canon_inst_dec_prime(
    s: &mut SymM<'_>,
    it: bool,
    g: &Expr,
    prop: &Expr,
    inst: &Expr,
    e: &Expr,
) -> Res<Expr> {
    let prop2 = canon(s, it, prop)?;
    let ty = Expr::app(mk_const0(DECIDABLE.get()), prop2.clone());
    if it {
        return canon_inst_core(s, it, inst, &ty, false);
    }
    let inst2 = synth_instance_q(s, ty)?
        .get()
        .cloned()
        .unwrap_or_else(|| inst.clone());
    let inst2 = check_def_eq_inst(s, inst, &inst2)?;
    Ok(
        if is_same_expr(prop, &prop2) && is_same_expr(inst, &inst2) {
            e.clone()
        } else {
            Expr::app(Expr::app(g.clone(), prop2), inst2)
        },
    )
}

/// `canon.canonInstDec g prop h e`.
fn canon_inst_dec(
    s: &mut SymM<'_>,
    it: bool,
    g: &Expr,
    prop: &Expr,
    h: &Expr,
    e: &Expr,
) -> Res<Expr> {
    with_caching(s, it, e, |s| canon_inst_dec_prime(s, it, g, prop, h, e))
}

/// The head `g` and arguments of `Grind.nestedDecidable prop inst` (`g@Grind.nestedDecidable
/// prop inst` in `match_expr`).
fn nested_app(e: &Expr, n: &Name) -> Option<(Expr, Expr, Expr)> {
    let (f, args) = spine(e);
    match app_of(&f, &args, n, 2) {
        Some([a, b]) => Some((f.clone(), a.clone(), b.clone())),
        _ => None,
    }
}

/// `canon.canonInstDecCore e`.
fn canon_inst_dec_core(s: &mut SymM<'_>, it: bool, e: &Expr) -> Res<Expr> {
    match nested_app(e, NESTED_DECIDABLE.get()) {
        Some((g, prop, inst)) => canon_inst_dec(s, it, &g, &prop, &inst, e),
        None => canon_inst(s, it, e, false),
    }
}

/// `canon.canonLambda e`.
fn canon_lambda(s: &mut SymM<'_>, it: bool, e: &Expr) -> Res<Expr> {
    if it {
        canon_lambda_loop(s, it, Vec::new(), &eta_reduce(e))
    } else {
        canon_lambda_loop(s, it, Vec::new(), e)
    }
}

/// `canon.canonLambdaLoop fvars e`.
fn canon_lambda_loop(s: &mut SymM<'_>, it: bool, fvars: Vec<Expr>, e: &Expr) -> Res<Expr> {
    match e.view() {
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let d = slean_leanobj::instantiate::instantiate_rev(
                binder_type,
                &LArray::from_vec(fvars.clone()),
            );
            let d = canon_inside_type(s, it, &d)?;
            let b = body.clone();
            crate::sym::sym_m::with_local_decl_sym(
                s,
                binder_name.clone(),
                binder_info,
                d,
                |s, x| {
                    let mut fvars = fvars;
                    fvars.push(x);
                    canon_lambda_loop(s, it, fvars, &b)
                },
            )
        }
        _ => {
            let xs = LArray::from_vec(fvars);
            let b = slean_leanobj::instantiate::instantiate_rev(e, &xs);
            let b = canon(s, it, &b)?;
            crate::sym::simp::lambda::mk_lambda_fvars(meta(s), &xs, b)
        }
    }
}

/// `canon.canonForall fvars e`.
fn canon_forall(s: &mut SymM<'_>, it: bool, fvars: Vec<Expr>, e: &Expr) -> Res<Expr> {
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let d = slean_leanobj::instantiate::instantiate_rev(
                binder_type,
                &LArray::from_vec(fvars.clone()),
            );
            let d = canon_inside_type(s, it, &d)?;
            let b = body.clone();
            crate::sym::sym_m::with_local_decl_sym(
                s,
                binder_name.clone(),
                binder_info,
                d,
                |s, x| {
                    let mut fvars = fvars;
                    fvars.push(x);
                    canon_forall(s, it, fvars, &b)
                },
            )
        }
        _ => {
            let xs = LArray::from_vec(fvars);
            let b = slean_leanobj::instantiate::instantiate_rev(e, &xs);
            let b = canon_inside_type(s, it, &b)?;
            crate::sym::simp::lambda::mk_forall_fvars(meta(s), &xs, b)
        }
    }
}

/// `canon.canonLet fvars e`.
fn canon_let(s: &mut SymM<'_>, it: bool, fvars: Vec<Expr>, e: &Expr) -> Res<Expr> {
    match e.view() {
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            let subst = LArray::from_vec(fvars.clone());
            let t = slean_leanobj::instantiate::instantiate_rev(r#type, &subst);
            let t = canon_inside_type(s, it, &t)?;
            let v = slean_leanobj::instantiate::instantiate_rev(value, &subst);
            let v = canon(s, it, &v)?;
            let b = body.clone();
            crate::sym::sym_m::with_let_decl_sym(s, decl_name.clone(), t, v, nondep, |s, x| {
                let mut fvars = fvars;
                fvars.push(x);
                canon_let(s, it, fvars, &b)
            })
        }
        _ => {
            let xs = LArray::from_vec(fvars);
            let b = slean_leanobj::instantiate::instantiate_rev(e, &xs);
            let b = canon(s, it, &b)?;
            crate::meta::binding::exports::mk_let_fvars(
                meta(s),
                &xs,
                b,
                true,
                false,
                lean_types::lean::expr::BinderInfo::from_repr(1),
            )
        }
    }
}

/// `canon.canonAppDefault e`.
fn canon_app_default(s: &mut SymM<'_>, it: bool, e: &Expr) -> Res<Expr> {
    let f0 = e.get_app_fn().clone();
    let args0: Vec<Expr> = e.get_app_args().to_vec();
    if args0.len() == 2 {
        if is_const_of(&f0, NESTED_PROOF.get()) {
            let prop = &args0[0];
            let prop2 = canon(s, it, prop)?;
            return Ok(if is_same_expr(prop, &prop2) {
                e.clone()
            } else {
                Expr::app(Expr::app(f0.clone(), prop2), args0[1].clone())
            });
        } else if is_const_of(&f0, NESTED_DECIDABLE.get()) {
            return canon_inst_dec_prime(s, it, &f0, &args0[0], &args0[1], e);
        }
    }
    let mut modified = false;
    let mut args = args0;
    if is_const_of(&f0, OF_NAT.get())
        && let Some(a) = norm_of_nat_args_q(meta(s), &args)?
    {
        args = a;
        modified = true;
    }
    let mut f = f0;
    let f2 = canon(s, it, &f)?;
    if !is_same_expr(&f, &f2) {
        f = f2;
        modified = true;
    }
    let info =
        crate::meta::fun_info::exports::get_fun_info_ported(meta(s), f.clone(), LOption::none())?;
    let pinfos = info.param_info().clone();
    for i in 0..args.len() {
        let arg = args[i].clone();
        if crate::core::rt::trace::is_tracing_enabled_for(meta(s).inner(), SYM_DEBUG_CANON.get()) {
            let k = should_canon(meta(s), &pinfos, i, &arg)?;
            let ty = crate::meta::imports::infer_type(meta(s), arg.clone())?;
            let msg = crate::m!(
                "[",
                crate::core::rt::message::of_text(k.repr()),
                "]: ",
                arg.clone(),
                " : ",
                ty
            );
            crate::core::rt::trace::add_trace(meta(s), SYM_DEBUG_CANON.get(), msg)?;
        }
        let arg2 = match should_canon(meta(s), &pinfos, i, &arg)? {
            ShouldCanonResult::CanonType => canon_inside_type_prime(s, it, &arg)?,
            ShouldCanonResult::CanonImplicit | ShouldCanonResult::Visit => canon(s, it, &arg)?,
            ShouldCanonResult::CanonInst => {
                if let Some((g, prop, h)) = nested_app(&arg, NESTED_DECIDABLE.get()) {
                    canon_inst_dec(s, it, &g, &prop, &h, &arg)?
                } else if let Some((g, prop, h)) = nested_app(&arg, NESTED_PROOF.get()) {
                    canon_inst_prop(s, it, &g, &prop, &h, &arg)?
                } else if i == 2 && is_const_of(&f, OF_NAT.get()) {
                    // v4.37's `canonOfNatInst`: the instance resynthesized for `OfNat α n`
                    // (`α`, `n` already canonicalized), not for its own type; not cached on the
                    // instance alone.
                    let ExprView::Const { us, .. } = f.view() else {
                        unreachable!("an `OfNat.ofNat` head is a constant")
                    };
                    let ty = crate::data::vocab::expr::mk_app2(
                        Expr::r#const(crate::sym::names::make("OfNat"), us.clone()),
                        args[0].clone(),
                        args[1].clone(),
                    );
                    canon_inst_core(s, it, &arg, &ty, true)?
                } else {
                    canon_inst(s, it, &arg, true)?
                }
            }
        };
        if !is_same_expr(&arg, &arg2) {
            args[i] = arg2;
            modified = true;
        }
    }
    Ok(if modified {
        crate::meta::imports::mk_app_n(f, &LArray::from_vec(args))
    } else {
        e.clone()
    })
}

/// `canon.canonIte f α c inst a b`.
#[allow(clippy::too_many_arguments)]
fn canon_ite(
    s: &mut SymM<'_>,
    it: bool,
    f: &Expr,
    alpha: &Expr,
    c: &Expr,
    inst: &Expr,
    a: &Expr,
    b: &Expr,
) -> Res<Expr> {
    let c = canon(s, it, c)?;
    if is_true_cond(&c) {
        canon(s, it, a)
    } else if is_false_cond(&c) {
        canon(s, it, b)
    } else {
        let alpha = canon_inside_type(s, it, alpha)?;
        let inst = canon_inst_dec_core(s, it, inst)?;
        let a = canon(s, it, a)?;
        let b = canon(s, it, b)?;
        Ok(crate::meta::imports::mk_app_n(
            f.clone(),
            &LArray::from_vec(vec![alpha, c, inst, a, b]),
        ))
    }
}

/// `canon.canonCond f α c a b`.
fn canon_cond(
    s: &mut SymM<'_>,
    it: bool,
    f: &Expr,
    alpha: &Expr,
    c: &Expr,
    a: &Expr,
    b: &Expr,
) -> Res<Expr> {
    let c = canon(s, it, c)?;
    if crate::data::vocab::expr2::is_bool_true(c.clone()) {
        canon(s, it, a)
    } else if crate::data::vocab::expr2::is_bool_false(c.clone()) {
        canon(s, it, b)
    } else {
        let alpha = canon_inside_type(s, it, alpha)?;
        let a = canon(s, it, a)?;
        let b = canon(s, it, b)?;
        Ok(crate::meta::imports::mk_app_n(
            f.clone(),
            &LArray::from_vec(vec![alpha, c, a, b]),
        ))
    }
}

/// `canon.postReduce e`.
fn post_reduce(s: &mut SymM<'_>, it: bool, e: Expr) -> Res<Expr> {
    if is_nat_arith_app(&e) {
        if let Some(v) = eval_nat_q(s, &e)? {
            return Ok(crate::data::vocab::expr::mk_nat_lit(v));
        } else if let Some((t, k)) = is_offset_q(s, &e)? {
            return Ok(mk_offset(t, &k));
        } else {
            return Ok(e);
        }
    }
    let f = e.get_app_fn().clone();
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(e);
    };
    if decl_name == BITVEC_OF_NAT.get()
        || decl_name == BITVEC_OF_NAT_LT.get()
        || decl_name == FIN_OF_NAT.get()
        || decl_name == OF_NAT.get()
        || decl_name == CHAR_OF_NAT.get()
    {
        return match norm_num_lit_q(meta(s), &e)? {
            Some(e2) => canon(s, it, &e2),
            None => Ok(e),
        };
    }
    let env = meta(s).inner().env();
    if let Some(info) = crate::core::proj_fns::get_projection_fn_info_q(env, decl_name.clone())
        .get()
        .cloned()
    {
        return Ok(reduce_proj_fn_q(s, &info, &e)?.unwrap_or(e));
    }
    Ok(e)
}

/// `canon.canonAppAndPost e`.
fn canon_app_and_post(s: &mut SymM<'_>, it: bool, e: &Expr) -> Res<Expr> {
    let e = canon_app_default(s, it, e)?;
    post_reduce(s, it, e)
}

/// `canon.canonMatch e`.
fn canon_match(s: &mut SymM<'_>, it: bool, e: &Expr) -> Res<Expr> {
    if let ReduceMatcherResultView::Reduced { val } =
        crate::meta::whnf::exports::reduce_matcher_q(meta(s), e)?.view()
    {
        let v = val.clone();
        return canon(s, it, &v);
    }
    let e = canon_app_default(s, it, e)?;
    if let ReduceMatcherResultView::Reduced { val } =
        crate::meta::whnf::exports::reduce_matcher_q(meta(s), &e)?.view()
    {
        let v = val.clone();
        return canon(s, it, &v);
    }
    Ok(e)
}

/// `canon.canonApp e`.
fn canon_app(s: &mut SymM<'_>, it: bool, e: &Expr) -> Res<Expr> {
    let (f, args) = spine(e);
    if let Some([alpha, c, i, a, b]) = app_of(&f, &args, ITE.get(), 5) {
        let (alpha, c, i, a, b) = (alpha.clone(), c.clone(), i.clone(), a.clone(), b.clone());
        return canon_ite(s, it, &f, &alpha, &c, &i, &a, &b);
    }
    if let Some([alpha, c, a, b]) = app_of(&f, &args, COND.get(), 4) {
        let (alpha, c, a, b) = (alpha.clone(), c.clone(), a.clone(), b.clone());
        return canon_cond(s, it, &f, &alpha, &c, &a, &b);
    }
    let f = e.get_app_fn().clone();
    if matches!(f.view(), ExprView::Lam { .. }) && it {
        return canon(s, it, &crate::data::vocab::expr2::head_beta(e.clone()));
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return canon_app_and_post(s, it, e);
    };
    let env = meta(s).inner().env();
    if crate::meta_match::match_::matcher_info::exports::is_matcher_core(env, decl_name.clone()) {
        canon_match(s, it, e)
    } else {
        canon_app_and_post(s, it, e)
    }
}

/// `canon.canonProj e`.
fn canon_proj(s: &mut SymM<'_>, it: bool, e: &Expr) -> Res<Expr> {
    let pe = crate::data::vocab::expr::proj_expr_bang(e);
    let pe2 = canon(s, it, &pe)?;
    let e = crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(e.clone(), pe2);
    Ok(
        crate::meta::whnf::exports::reduce_proj_q(meta(s), e.clone())?
            .get()
            .cloned()
            .unwrap_or(e),
    )
}

/// `isSupport pinfos i arg`: `shouldCanon` is not `.visit`.
pub fn is_support(
    m: &mut MetaM<'_>,
    pinfos: &LArray<ParamInfo>,
    i: usize,
    arg: &Expr,
) -> Res<bool> {
    Ok(should_canon(m, pinfos, i, arg)? != ShouldCanonResult::Visit)
}

/// `Sym.canon e`: `e` canonicalized at reducible transparency (under the profiler's
/// `sym canon` category when it is on).
#[allow(unreachable_code)]
#[lean_obj::lean_export("Lean.Meta.Sym.canon", boxed)]
pub fn sym_canon(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    // v4.37 changed `canon`'s helpers (ports-compat.txt holds it): Rust callers reach the compiled
    // original (spec 036 FR4).

    let run = |s: &mut SymM<'_>, e: &Expr| -> Res<Expr> {
        use crate::meta::basic::MetaOps;
        if meta(s).transparency() == crate::meta::basic::TRANSPARENCY_REDUCIBLE {
            return canon(s, false, e);
        }
        let ctx2 = reducible_ctx(meta(s).ctx().clone());
        crate::sym::sym_m::with_meta_ctx_sym(s, &ctx2, |s| canon(s, false, e))
    };
    let opts = meta(s).inner().options().clone();
    if !crate::meta::imports::get_profiler(&opts) {
        return run(s, &e);
    }
    // The expression crosses into the profiler's closure marked multi-threaded (spec 003 FR13).
    let e = lean_obj::Shared::new(e);
    crate::sym::sym_m::profileit_sym(s, "sym canon", &opts, Name::anonymous(), move |s| {
        run(s, e.get())
    })
}

/// `withReducible`'s context: the transparency set to `reducible`.
fn reducible_ctx(
    ctx: lean_types::lean::meta::basic::Context,
) -> lean_types::lean::meta::basic::Context {
    let keyed = crate::meta::imports::config_with_key_set_transparency(
        crate::meta::basic::TRANSPARENCY_REDUCIBLE as u8,
        ctx.keyed_config().clone(),
    );
    ctx.with_keyed_config(keyed)
}

// ----- C entries (the compiled signatures' argument forms)

/// `isSupport pinfos i arg`.
#[lean_obj::lean_export("Lean.Meta.Sym.Canon.isSupport", boxed)]
pub fn entry_is_support(
    m: &mut MetaM<'_>,
    pinfos: &LArray<ParamInfo>,
    i: &Nat,
    arg: Expr,
) -> Res<bool> {
    is_support(
        m,
        pinfos,
        i.to_u64().map_or(usize::MAX, |v| v as usize),
        &arg,
    )
}

/// `e.isConstOf n`.
fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `normNumLit? e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Canon.normNumLit?", boxed)]
pub fn entry_norm_num_lit_q(m: &mut MetaM<'_>, e: Expr) -> Res<LOption<Expr>> {
    norm_num_lit_q(m, &e).map(LOption::from_option)
}

/// `normOfNatArgs? args`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Canon.0.Lean.Meta.Sym.Canon.normOfNatArgs?",
    boxed,
    red_arg(x0, x2 borrowed, void),
    red_arg_boxed
)]
pub fn entry_norm_of_nat_args_q(
    m: &mut MetaM<'_>,
    args: LArray<Expr>,
) -> Res<LOption<LArray<Expr>>> {
    let v: Vec<Expr> = args.iter().cloned().collect();
    Ok(LOption::from_option(
        norm_of_nat_args_q(m, &v)?.map(LArray::from_vec),
    ))
}

/// `isTrueCond e`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Canon.0.Lean.Meta.Sym.Canon.isTrueCond", boxed)]
pub fn entry_is_true_cond(e: &Expr) -> bool {
    is_true_cond(e)
}

/// `isFalseCond e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Canon.0.Lean.Meta.Sym.Canon.isFalseCond",
    boxed
)]
pub fn entry_is_false_cond(e: &Expr) -> bool {
    is_false_cond(e)
}

// ----- `instReprShouldCanonResult` (private): `⟨fun r _ => r's name⟩`, a closure of its exported
// lambda.

/// `instReprShouldCanonResult._lam_0 r prec`: the constructor's name as a `Format.text`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Canon.0.Lean.Meta.Sym.Canon.instReprShouldCanonResult._lam_0",
    boxed
)]
pub fn entry_inst_repr_should_canon_result_lam_0(
    r: u8,
    _prec: &lean_obj::Obj,
) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let r = match r {
        0 => ShouldCanonResult::CanonType,
        1 => ShouldCanonResult::CanonInst,
        2 => ShouldCanonResult::CanonImplicit,
        _ => ShouldCanonResult::Visit,
    };
    Format::text(lean_obj::LString::new(r.repr()))
}

lean_obj::import! {
    pap fn repr_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___boxed" / 2;
}

/// `instReprShouldCanonResult`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Canon.0.Lean.Meta.Sym.Canon.instReprShouldCanonResult",
    module = "Lean.Meta.Sym.Canon"
)]
pub fn inst_repr_should_canon_result() -> lean_obj::Obj {
    lean_obj::Value::into_obj(repr_pap())
}
