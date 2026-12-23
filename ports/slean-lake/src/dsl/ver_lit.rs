//! Port of Lake's `Lake.DSL.VerLit` (`src/lake/Lake/DSL/VerLit.lean`): version literals'
//! `ToExpr` functions (`SemVerCore`, `StdVer`, `ComparatorOp`, `VerComparator`, `VerRange`,
//! `InputVer`), the `eval_ver%` elaborator, the `v!` macro and `toResultExpr`. The `ToExpr`
//! instances are referenced nowhere (spec 040). Lake code is not under a heartbeat budget.
//!
//! Layouts: `SemVerCore`: major, minor, patch; `StdVer`: the `SemVerCore`, specialDescr;
//! `VerComparator`: ver, then the bytes op and includeSuffixes; `VerRange`: toString, clauses (an
//! `Array (Array VerComparator)`); `InputVer`: 0 `none`, 1 `git rev`, 2 `ver range`.

#![forbid(unsafe_code)]
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::lean::expr::Expr;
use lean_types::lean::level::{Level, LevelApi};
use lean_types::{List, ListApi};
use slean_base::names::NameLit;

/// `mkConst c []`.
fn konst(c: NameLit) -> Expr {
    slean_lean::data::vocab::expr::mk_const(slean_lean::data::names::of(c), List::nil())
}

/// `mkConst c [levelZero]`.
fn konst0(c: NameLit) -> Expr {
    slean_lean::data::vocab::expr::mk_const(
        slean_lean::data::names::of(c),
        List::from_vec(vec![Level::zero()]),
    )
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `Lake.DSL.SemVerCore.toExpr`: `SemVerCore.mk major minor patch`.
#[lean_obj::lean_export("Lake.DSL.SemVerCore.toExpr")]
pub fn semver_core_to_expr(v: Obj) -> Expr {
    let lit =
        |i: usize| slean_lean::data::vocab::expr::mk_nat_lit(Nat::cast_ref(field(&v, i)).clone());
    slean_lean::data::vocab::expr::mk_app3(
        konst(name!("Lake.SemVerCore.mk")),
        lit(0),
        lit(1),
        lit(2),
    )
}

/// `Lake.DSL.StdVer.toExpr`: `StdVer.mk core specialDescr`.
#[lean_obj::lean_export("Lake.DSL.StdVer.toExpr")]
pub fn std_ver_to_expr(v: Obj) -> Expr {
    let core = semver_core_to_expr(field(&v, 0).clone());
    let descr = slean_lean::data::vocab::expr::mk_str_lit(LString::cast_ref(field(&v, 1)).clone());
    slean_lean::data::vocab::expr::mk_app_b(konst(name!("Lake.StdVer.mk")), core, descr)
}

/// `Lake.DSL.ComparatorOp.toExpr`: the operator's constructor.
#[lean_obj::lean_export("Lake.DSL.ComparatorOp.toExpr", boxed)]
pub fn comparator_op_to_expr(op: u8) -> Expr {
    konst(match op {
        0 => name!("Lake.ComparatorOp.lt"),
        1 => name!("Lake.ComparatorOp.le"),
        2 => name!("Lake.ComparatorOp.gt"),
        3 => name!("Lake.ComparatorOp.ge"),
        4 => name!("Lake.ComparatorOp.eq"),
        _ => name!("Lake.ComparatorOp.ne"),
    })
}

/// `Lake.DSL.VerComparator.toExpr`: `VerComparator.mk ver op includeSuffixes`.
#[lean_obj::lean_export("Lake.DSL.VerComparator.toExpr")]
pub fn ver_comparator_to_expr(v: Obj) -> Expr {
    let c = v.ctor().expect("a VerComparator");
    let ver = std_ver_to_expr(c.field(0).clone());
    let op = comparator_op_to_expr(c.u8(0));
    let suffixes = konst(if c.u8(1) != 0 {
        name!("Bool.true")
    } else {
        name!("Bool.false")
    });
    slean_lean::data::vocab::expr::mk_app3(konst(name!("Lake.VerComparator.mk")), ver, op, suffixes)
}

/// `List.toExprAux nil cons xs` (`ToExpr (List α)`): `cons x₁ (cons x₂ … nil)`.
fn list_to_expr(nil: &Expr, cons: &Expr, xs: &[Obj], f: &impl Fn(Obj) -> Expr) -> Expr {
    xs.iter().rev().fold(nil.clone(), |rest, x| {
        slean_lean::data::vocab::expr::mk_app_b(cons.clone(), f(x.clone()), rest)
    })
}

/// `ToExpr (Array α)`: `List.toArray (α) (toExpr a.toList)`.
fn array_to_expr(ty: Expr, xs: &[Obj], f: &impl Fn(Obj) -> Expr) -> Expr {
    let nil = slean_lean::data::vocab::expr::mk_app(konst0(name!("List.nil")), ty.clone());
    let cons = slean_lean::data::vocab::expr::mk_app(konst0(name!("List.cons")), ty.clone());
    slean_lean::data::vocab::expr::mk_app_b(
        konst0(name!("List.toArray")),
        ty,
        list_to_expr(&nil, &cons, xs, f),
    )
}

/// `Lake.DSL.VerRange.toExpr`: `VerRange.mk toString clauses`.
#[lean_obj::lean_export("Lake.DSL.VerRange.toExpr")]
pub fn ver_range_to_expr(v: Obj) -> Expr {
    let s = slean_lean::data::vocab::expr::mk_str_lit(LString::cast_ref(field(&v, 0)).clone());
    let comparator = konst(name!("Lake.VerComparator"));
    let clause_ty =
        slean_lean::data::vocab::expr::mk_app(konst0(name!("Array")), comparator.clone());
    let clauses: Vec<Obj> = LArray::<Obj>::cast_ref(field(&v, 1))
        .iter()
        .cloned()
        .collect();
    let clause = |c: Obj| {
        let cs: Vec<Obj> = LArray::<Obj>::cast_ref(&c).iter().cloned().collect();
        array_to_expr(comparator.clone(), &cs, &ver_comparator_to_expr)
    };
    let clauses = array_to_expr(clause_ty, &clauses, &clause);
    slean_lean::data::vocab::expr::mk_app_b(konst(name!("Lake.VerRange.mk")), s, clauses)
}

/// `Lake.DSL.InputVer.toExpr`: `InputVer.none`, `InputVer.git rev` or `InputVer.ver range`.
#[lean_obj::lean_export("Lake.DSL.InputVer.toExpr")]
pub fn input_ver_to_expr(v: Obj) -> Expr {
    match v.ctor() {
        None => konst(name!("Lake.InputVer.none")),
        Some(c) if c.tag() == 1 => slean_lean::data::vocab::expr::mk_app(
            konst(name!("Lake.InputVer.git")),
            slean_lean::data::vocab::expr::mk_str_lit(LString::cast_ref(c.field(0)).clone()),
        ),
        Some(c) => slean_lean::data::vocab::expr::mk_app(
            konst(name!("Lake.InputVer.ver")),
            ver_range_to_expr(c.field(0).clone()),
        ),
    }
}

lean_obj::import! {}

type TermR<T> = Result<T, lean_types::lean::exception::Exception>;

/// `MessageData.ofFormat (.text s)`.
fn text_msg(s: LString) -> lean_types::lean::message::MessageData {
    let fmt = lean_types::init::data::format::basic::Format::from_obj(
        Obj::new_ctor(3, [s.into_obj()], 0).finish(),
    );
    slean_lean::data::vocab::message::message_of_format(fmt)
}

/// `_private.Lake.DSL.VerLit.0.Lake.DSL.evalDecodeVersion stx expectedType`: the version
/// `decodeVersion $stx` evaluates to, as an expression of `expectedType`.
#[lean_obj::lean_export("_private.Lake.DSL.VerLit.0.Lake.DSL.evalDecodeVersion", boxed)]
pub fn eval_decode_version(
    m: &mut lean_types::monad::TermM<'_>,
    stx: lean_types::init::prelude::TSyntax,
    expected_type: Expr,
) -> TermR<Expr> {
    use lean_types::containers::OptionApi;
    let of_ver_t = slean_lean::meta::app_builder::exports::mk_app_m(
        m.inner_mut(),
        lean_name!("Except"),
        LArray::from_vec(vec![konst(name!("String")), expected_type]),
    )?;
    // ``(decodeVersion $stx)``
    let q = super::config::term_quot(m);
    let f = q.ident(
        "decodeVersion",
        &lean_name!("decodeVersion"),
        super::quote::decl(name!("Lake.DecodeVersion.decodeVersion")),
    );
    let stx = lean_types::init::prelude::Syntax::from_obj(stx.into_obj());
    let app = q.node(
        &lean_name!("Lean.Parser.Term.app"),
        vec![f, q.null(vec![stx])],
    );
    let of_ver_e = slean_lean::elab::term::term_elab_m::elab_term_ensuring_type(
        m,
        app,
        lean_types::Option::some(of_ver_t),
        true,
        true,
        lean_types::Option::none(),
    )?;
    let res_t = slean_lean::meta::app_builder::exports::mk_app_m(
        m.inner_mut(),
        lean_name!("Except"),
        LArray::from_vec(vec![konst(name!("String")), konst(name!("Lean.Expr"))]),
    )?;
    let res_e = slean_lean::meta::app_builder::exports::mk_app_m(
        m.inner_mut(),
        lean_name!("Lake.DSL.toResultExpr"),
        LArray::from_vec(vec![of_ver_e]),
    )?;
    // `unsafe evalExpr (Except String Expr) resT resE`
    let r: Obj = slean_lean::meta::eval::exports::eval_expr(
        m.inner_mut(),
        res_t,
        res_e,
        lean_types::lean::declaration::DefinitionSafety::from_repr(1),
        true,
    )?;
    let c = r.ctor().expect("an Except");
    if c.tag() == 1 {
        Ok(Expr::cast_ref(c.field(0)).clone())
    } else {
        slean_lean::core::rt::monad_env::throw_error(
            m,
            text_msg(LString::cast_ref(c.field(0)).clone()),
        )
    }
}

/// `_private.Lake.DSL.VerLit.0.Lake.DSL.elabEvalVersion` (`@[builtin_term_elab evalVer]`):
/// `eval_ver% $v` as the version `v` decodes to, of the expected type.
#[lean_obj::builtin_term_elab(
    "Lake.DSL.evalVer",
    decl = "_private.Lake.DSL.VerLit.0.Lake.DSL.elabEvalVersion",
    lean_src = "Lake/DSL/VerLit.lean:90"
)]
#[lean_obj::lean_export("_private.Lake.DSL.VerLit.0.Lake.DSL.elabEvalVersion", boxed)]
pub fn elab_eval_version(
    m: &mut lean_types::monad::TermM<'_>,
    stx: lean_types::init::prelude::Syntax,
    expected: lean_types::Option<Expr>,
) -> TermR<Expr> {
    use lean_types::containers::OptionApi;
    if !super::quote::is_of_kind(&stx, &lean_name!("Lake.DSL.evalVer")) {
        return slean_lean::core::rt::monad_env::throw_error(
            m,
            super::decl_util::msg("ill-formed `eval_ver%` syntax"),
        );
    }
    let v = super::quote::arg(&stx, 1);
    super::config::try_postpone_if_none_or_mvar(m, expected.clone().into_obj())?;
    match expected.get() {
        Some(t) => eval_decode_version(
            m,
            lean_types::init::prelude::TSyntax::from_obj(v.into_obj()),
            t.clone(),
        ),
        None => slean_lean::core::rt::monad_env::throw_error(
            m,
            super::decl_util::msg("expected type is not known"),
        ),
    }
}

/// `_private.Lake.DSL.VerLit.0.Lake.DSL.expandVerLit` (`@[builtin_macro verLit]`): `v!$v` as
/// `eval_ver% s!$v`.
#[lean_obj::builtin_macro(
    "Lake.DSL.verLit",
    decl = "_private.Lake.DSL.VerLit.0.Lake.DSL.expandVerLit",
    lean_src = "Lake/DSL/VerLit.lean:99"
)]
#[lean_obj::lean_export("_private.Lake.DSL.VerLit.0.Lake.DSL.expandVerLit", boxed)]
pub fn expand_ver_lit(
    stx: lean_types::init::prelude::Syntax,
    ctx: &super::script::MacroContext,
    state: super::script::MacroState,
) -> super::script::MacroResult {
    use lean_types::init::prelude::SyntaxApi;
    let mctx = super::script::MacroCtx(ctx.as_obj());
    if !super::quote::is_of_kind(&stx, &lean_name!("Lake.DSL.verLit")) {
        return super::script::MacroResult::from_obj(macro_throw_error(
            LString::new("ill-formed version literal"),
            ctx.as_obj(),
            state.into_obj(),
        ));
    }
    let v = super::quote::arg(&stx, 1);
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&mctx.r#ref(), false);
    let atom = |s: &str| lean_types::init::prelude::Syntax::atom(info.clone(), LString::new(s));
    let s = lean_types::init::prelude::Syntax::node(
        info.clone(),
        lean_name!("termS!_"),
        LArray::from_vec(vec![atom("s!"), v]),
    );
    let out = lean_types::init::prelude::Syntax::node(
        info.clone(),
        lean_name!("Lake.DSL.evalVer"),
        LArray::from_vec(vec![atom("eval_ver%"), s]),
    );
    super::script::MacroResult::from_obj(
        Obj::new_ctor(0, [out.into_obj(), state.into_obj()], 0).finish(),
    )
}

lean_obj::import! {
    /// `Macro.throwError msg`
    fn macro_throw_error(msg: LString, ctx: &Obj, state: Obj) -> Obj = "l_Lean_Macro_throwError___redArg";
}

/// `Lake.DSL.toResultExpr x`: `Functor.map toExpr x` over `Except String` (version literals'
/// decoders, run by `evalExpr`).
#[lean_obj::lean_export("Lake.DSL.toResultExpr", erased = [0], red_arg(x1, x2))]
pub fn to_result_expr(
    inst: lean_types::lean::to_expr::ToExpr<Obj>,
    x: lean_types::init::prelude::Except<LString, Obj>,
) -> lean_types::init::prelude::Except<LString, lean_types::lean::expr::Expr> {
    use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
    use lean_types::lean::to_expr::ToExprApi;
    match x.view() {
        ExceptView::Error { a0 } => Except::error(a0.clone()),
        ExceptView::Ok { a0 } => Except::ok(lean_types::lean::expr::Expr::from_obj(
            lean_obj::closure::Closure::cast_ref(inst.to_expr()).apply1(a0.clone()),
        )),
        ExceptView::_Phantom(..) => unreachable!(),
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkconst(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkConst";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        pap fn p_l_lake_dsl_comparatorop_toexpr_boxed_0() -> lean_obj::closure::Closure = "l_Lake_DSL_ComparatorOp_toExpr___boxed" / 1;
        pap fn p_l_lake_dsl_inputver_toexpr_0() -> lean_obj::closure::Closure = "l_Lake_DSL_InputVer_toExpr" / 1;
        pap fn p_l_lake_dsl_semvercore_toexpr_0() -> lean_obj::closure::Closure = "l_Lake_DSL_SemVerCore_toExpr" / 1;
        pap fn p_l_lake_dsl_stdver_toexpr_0() -> lean_obj::closure::Closure = "l_Lake_DSL_StdVer_toExpr" / 1;
        pap fn p_l_lake_dsl_vercomparator_toexpr_0() -> lean_obj::closure::Closure = "l_Lake_DSL_VerComparator_toExpr" / 1;
        pap fn p_l_lake_dsl_verrange_toexpr_0() -> lean_obj::closure::Closure = "l_Lake_DSL_VerRange_toExpr" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instToExprComparatorOp", module = "Lake.DSL.VerLit")] pub c_l_lake_dsl_insttoexprcomparatorop "Lake.DSL.instToExprComparatorOp" = {
        let v115_x_1 = boxed(0);
        let v114_x_1 = s("ComparatorOp");
        let v114_x_2 = c_l_lake_dsl_semvercore_toexpr_closed_0();
        let v115_x_2 = f_l_lean_name_mkstr2(v114_x_2.clone(), v114_x_1.clone());
        let v116_x_1 = f_l_lean_mkconst(v115_x_2.clone(), v115_x_1.clone());
        let v116_x_2 = obj(p_l_lake_dsl_comparatorop_toexpr_boxed_0());
        ctor(0, [v116_x_2.clone(), v116_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instToExprInputVer", module = "Lake.DSL.VerLit")] pub c_l_lake_dsl_insttoexprinputver "Lake.DSL.instToExprInputVer" = {
        let v119_x_1 = boxed(0);
        let v118_x_1 = s("InputVer");
        let v118_x_2 = c_l_lake_dsl_semvercore_toexpr_closed_0();
        let v119_x_2 = f_l_lean_name_mkstr2(v118_x_2.clone(), v118_x_1.clone());
        let v120_x_1 = f_l_lean_mkconst(v119_x_2.clone(), v119_x_1.clone());
        let v120_x_2 = obj(p_l_lake_dsl_inputver_toexpr_0());
        ctor(0, [v120_x_2.clone(), v120_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instToExprSemVerCore", module = "Lake.DSL.VerLit")] pub c_l_lake_dsl_insttoexprsemvercore "Lake.DSL.instToExprSemVerCore" = {
        let v123_x_1 = boxed(0);
        let v122_x_1 = s("SemVerCore");
        let v122_x_2 = c_l_lake_dsl_semvercore_toexpr_closed_0();
        let v123_x_2 = f_l_lean_name_mkstr2(v122_x_2.clone(), v122_x_1.clone());
        let v124_x_1 = f_l_lean_mkconst(v123_x_2.clone(), v123_x_1.clone());
        let v124_x_2 = obj(p_l_lake_dsl_semvercore_toexpr_0());
        ctor(0, [v124_x_2.clone(), v124_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instToExprStdVer", module = "Lake.DSL.VerLit")] pub c_l_lake_dsl_insttoexprstdver "Lake.DSL.instToExprStdVer" = {
        let v127_x_1 = boxed(0);
        let v126_x_1 = s("StdVer");
        let v126_x_2 = c_l_lake_dsl_semvercore_toexpr_closed_0();
        let v127_x_2 = f_l_lean_name_mkstr2(v126_x_2.clone(), v126_x_1.clone());
        let v128_x_1 = f_l_lean_mkconst(v127_x_2.clone(), v127_x_1.clone());
        let v128_x_2 = obj(p_l_lake_dsl_stdver_toexpr_0());
        ctor(0, [v128_x_2.clone(), v128_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instToExprVerComparator", module = "Lake.DSL.VerLit")] pub c_l_lake_dsl_insttoexprvercomparator "Lake.DSL.instToExprVerComparator" = {
        let v131_x_1 = boxed(0);
        let v130_x_1 = s("VerComparator");
        let v130_x_2 = c_l_lake_dsl_semvercore_toexpr_closed_0();
        let v131_x_2 = f_l_lean_name_mkstr2(v130_x_2.clone(), v130_x_1.clone());
        let v132_x_1 = f_l_lean_mkconst(v131_x_2.clone(), v131_x_1.clone());
        let v132_x_2 = obj(p_l_lake_dsl_vercomparator_toexpr_0());
        ctor(0, [v132_x_2.clone(), v132_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instToExprVerRange", module = "Lake.DSL.VerLit")] pub c_l_lake_dsl_insttoexprverrange "Lake.DSL.instToExprVerRange" = {
        let v135_x_1 = boxed(0);
        let v134_x_1 = s("VerRange");
        let v134_x_2 = c_l_lake_dsl_semvercore_toexpr_closed_0();
        let v135_x_2 = f_l_lean_name_mkstr2(v134_x_2.clone(), v134_x_1.clone());
        let v136_x_1 = f_l_lean_mkconst(v135_x_2.clone(), v135_x_1.clone());
        let v136_x_2 = obj(p_l_lake_dsl_verrange_toexpr_0());
        ctor(0, [v136_x_2.clone(), v136_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_dsl_semvercore_toexpr_closed_0 "Lake.DSL.SemVerCore.toExpr._closed_0" = { s("Lake") } }
}
