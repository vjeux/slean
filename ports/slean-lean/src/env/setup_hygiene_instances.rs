//! The lambdas of the hand-written instances of `Lean.Setup` (`src/Lean/Setup.lean`: `Coe Name
//! Import`, `ToString Import`, `ToJson`/`FromJson ImportArtifacts`) and `Lean.Hygiene`
//! (`src/Lean/Hygiene.lean`: `MonadQuotation Unhygienic`), as exported entries (spec 002 FR26).
//! Ported by kernel perf for olean/db (the all-Rust finish line's unresolved symbols).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::json::from_to_json::basic::{FromJson, ToJson};
use lean_types::lean::hygiene::{Context, ContextApi as _};
use lean_types::lean::setup::{Import, ImportApi as _};

/// `instance : Coe Name Import := ⟨({module := ·})⟩` (`_lam_0`): the other fields their defaults
/// (`importAll := false`, `isExported := true`, `isMeta := false`).
#[lean_obj::lean_export("Lean.instCoeNameImport._lam_0")]
pub fn inst_coe_name_import_lam_0(module: Obj) -> Obj {
    Import::mk(Name::from_obj(module), false, true, false).into_obj()
}

/// `instance : ToString Import` (`_lam_0`): `s!"{if imp.isExported then "public " else ""}{if
/// imp.isMeta then "meta " else ""}import {if imp.importAll then "all " else ""}{imp.module}"`.
#[lean_obj::lean_export("Lean.instToStringImport._lam_0")]
pub fn inst_to_string_import_lam_0(imp: Obj) -> Obj {
    let imp = Import::from_obj(imp);
    let mut s = String::new();
    if imp.is_exported() {
        s.push_str("public ");
    }
    if imp.is_meta() {
        s.push_str("meta ");
    }
    s.push_str("import ");
    if imp.import_all() {
        s.push_str("all ");
    }
    let module = slean_init::core_data::init::data::to_string::name::name_to_string(
        imp.module().clone(),
        true,
    );
    s.push_str(module.as_str());
    LString::new(&s).into_obj()
}

/// `instance : ToJson ImportArtifacts := ⟨(toJson ·.toArrays)⟩` (`_lam_0`, over the arrays'
/// element instance; `ImportArtifacts` is its arrays).
#[lean_obj::lean_export("Lean.instToJsonImportArtifacts._lam_0")]
pub fn inst_to_json_import_artifacts_lam_0(inst: Obj, arts: Obj) -> Obj {
    crate::data::data::json_from_to::array_to_json(ToJson::from_obj(inst), LArray::from_obj(arts))
        .into_obj()
}

/// `instance : FromJson ImportArtifacts := ⟨(.ofArrays <$> fromJson? ·)⟩` (`_lam_0`, over the
/// arrays' element instance; `.ofArrays` is the identity on the arrays).
#[lean_obj::lean_export("Lean.instFromJsonImportArtifacts._lam_0")]
pub fn inst_from_json_import_artifacts_lam_0(inst: Obj, j: Obj) -> Obj {
    crate::data::data::json_from_to::array_from_json_q(FromJson::from_obj(inst), Json::from_obj(j))
        .into_obj()
}

/// `(a, s)`: an `Unhygienic` (`ReaderT Context (StateM MacroScope)`) result.
fn pair(a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(0, [a, s], 0).finish()
}

/// `getRef := return (← read).ref` (`MonadQuotation Unhygienic`'s `_lam_0`): over the context
/// read.
#[lean_obj::lean_export("Lean.Unhygienic.instMonadQuotation._lam_0", boxed)]
pub fn unhygienic_get_ref(ctx: Obj, _x_2: &Obj, s: Obj) -> Obj {
    pair(Context::from_obj(ctx).r#ref().clone().into_obj(), s)
}

/// `withRef := fun ref => withReader ({ · with ref := ref })` (`_lam_1`): `x` run under the
/// context with the new reference.
#[lean_obj::lean_export("Lean.Unhygienic.instMonadQuotation._lam_1", erased = [0], boxed)]
pub fn unhygienic_with_ref(r: Obj, x: Obj, ctx: &Obj, s: Obj) -> Obj {
    let ctx = Context::cast_ref(ctx);
    let ctx = Context::mk(Syntax::from_obj(r), ctx.scope().clone());
    Closure::from_obj(x).into_apply2(ctx.into_obj(), s)
}

/// `getCurrMacroScope := return (← read).scope` (`_lam_2`): over the context read.
#[lean_obj::lean_export("Lean.Unhygienic.instMonadQuotation._lam_2", boxed)]
pub fn unhygienic_get_curr_macro_scope(ctx: Obj, _x_2: &Obj, s: Obj) -> Obj {
    pair(Context::from_obj(ctx).scope().clone().into_obj(), s)
}

/// `withFreshMacroScope := fun x => do let fresh ← modifyGet fun n => (n, n + 1); withReader ({ ·
/// with scope := fresh }) x` (`_lam_3`).
#[lean_obj::lean_export("Lean.Unhygienic.instMonadQuotation._lam_3", erased = [0], boxed)]
pub fn unhygienic_with_fresh_macro_scope(x: Obj, ctx: &Obj, s: Obj) -> Obj {
    let fresh = Nat::from_obj(s);
    let next = fresh.add(&Nat::small(1));
    let ctx = Context::mk(Context::cast_ref(ctx).r#ref().clone(), fresh);
    Closure::from_obj(x).into_apply2(ctx.into_obj(), next.into_obj())
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_id_instmonad_lam_0_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__0" / 4;
        pap fn p_l_id_instmonad_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__1___boxed" / 4;
        pap fn p_l_id_instmonad_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__2___boxed" / 2;
        pap fn p_l_id_instmonad_lam_3_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__3" / 4;
        pap fn p_l_id_instmonad_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__4___boxed" / 4;
        pap fn p_l_id_instmonad_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__5___boxed" / 4;
        pap fn p_l_id_instmonad_lam_6_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__6" / 4;
        pap fn p_l_lean_unhygienic_instmonadquotation_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Unhygienic_instMonadQuotation___lam__0___boxed" / 3;
        pap fn p_l_lean_unhygienic_instmonadquotation_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Unhygienic_instMonadQuotation___lam__1___boxed" / 5;
        pap fn p_l_lean_unhygienic_instmonadquotation_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Unhygienic_instMonadQuotation___lam__2___boxed" / 3;
        pap fn p_l_lean_unhygienic_instmonadquotation_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Unhygienic_instMonadQuotation___lam__3___boxed" / 4;
        pap fn p_l_readert_bind_boxed_7(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_bind___boxed" / 8;
        pap fn p_l_readert_pure_boxed_5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_pure___boxed" / 6;
        pap fn p_l_readert_read_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_read___boxed" / 4;
        pap fn p_l_statet_bind_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_bind" / 8;
        pap fn p_l_statet_instmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_instMonad___redArg___lam__1" / 6;
        pap fn p_l_statet_instmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_instMonad___redArg___lam__4" / 6;
        pap fn p_l_statet_instmonad_redarg_lam_7_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_instMonad___redArg___lam__7" / 6;
        pap fn p_l_statet_instmonad_redarg_lam_9_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_instMonad___redArg___lam__9" / 6;
        pap fn p_l_statet_map_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_map" / 8;
        pap fn p_l_statet_pure_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_pure" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Unhygienic.instMonadQuotation", module = "Lean.Hygiene")] pub c_l_lean_unhygienic_instmonadquotation "Lean.Unhygienic.instMonadQuotation" = {
        let v1787_x_1 = obj(p_l_lean_unhygienic_instmonadquotation_lam_3_boxed_0());
        let v1784_x_1 = s("UnhygienicMain");
        let v1786_x_1 = f_l_lean_name_mkstr1(v1784_x_1.clone());
        let v1786_x_2 = c_l_lean_unhygienic_instmonadquotation_closed_23();
        let v1787_x_2 = obj(p_l_readert_pure_boxed_5(boxed(0), boxed(0), v1786_x_2.clone(), boxed(0), v1786_x_1.clone()));
        let v1782_x_1 = obj(p_l_lean_unhygienic_instmonadquotation_lam_2_boxed_0());
        let v1782_x_2 = c_l_lean_unhygienic_instmonadquotation_closed_24();
        let v1782_x_3 = c_l_lean_unhygienic_instmonadquotation_closed_23();
        let v1787_x_3 = obj(p_l_readert_bind_boxed_7(boxed(0), boxed(0), v1782_x_3.clone(), boxed(0), boxed(0), v1782_x_2.clone(), v1782_x_1.clone()));
        let v1781_x_1 = obj(p_l_lean_unhygienic_instmonadquotation_lam_1_boxed_0());
        let v1780_x_1 = obj(p_l_lean_unhygienic_instmonadquotation_lam_0_boxed_0());
        let v1780_x_2 = c_l_lean_unhygienic_instmonadquotation_closed_24();
        let v1780_x_3 = c_l_lean_unhygienic_instmonadquotation_closed_23();
        let v1781_x_2 = obj(p_l_readert_bind_boxed_7(boxed(0), boxed(0), v1780_x_3.clone(), boxed(0), boxed(0), v1780_x_2.clone(), v1780_x_1.clone()));
        let v1787_x_4 = ctor(0, [v1781_x_2.clone(), v1781_x_1.clone()], 0).finish();
        ctor(0, [v1787_x_4.clone(), v1787_x_3.clone(), v1787_x_2.clone(), v1787_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unhygienic_instmonadquotation_closed_13 "Lean.Unhygienic.instMonadQuotation._closed_13" = {
        let x_1 = obj(p_l_id_instmonad_lam_6_0());
        let v1769_x_1 = obj(p_l_id_instmonad_lam_5_boxed_0());
        let v1769_x_2 = obj(p_l_id_instmonad_lam_4_boxed_0());
        let v1769_x_3 = obj(p_l_id_instmonad_lam_3_0());
        let v1769_x_4 = obj(p_l_id_instmonad_lam_2_boxed_0());
        let v1768_x_1 = obj(p_l_id_instmonad_lam_1_boxed_0());
        let v1768_x_2 = obj(p_l_id_instmonad_lam_0_0());
        let v1769_x_5 = ctor(0, [v1768_x_2.clone(), v1768_x_1.clone()], 0).finish();
        let x_2 = ctor(0, [v1769_x_5.clone(), v1769_x_4.clone(), v1769_x_3.clone(), v1769_x_2.clone(), v1769_x_1.clone()], 0).finish();
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unhygienic_instmonadquotation_closed_23 "Lean.Unhygienic.instMonadQuotation._closed_23" = {
        let v1779_x_1 = c_l_lean_unhygienic_instmonadquotation_closed_13();
        let x_1 = obj(p_l_statet_bind_3(boxed(0), boxed(0), v1779_x_1.clone()));
        let v1773_x_1 = c_l_lean_unhygienic_instmonadquotation_closed_13();
        let v1778_x_1 = obj(p_l_statet_instmonad_redarg_lam_9_1(v1773_x_1.clone()));
        let v1772_x_1 = c_l_lean_unhygienic_instmonadquotation_closed_13();
        let v1778_x_2 = obj(p_l_statet_instmonad_redarg_lam_7_1(v1772_x_1.clone()));
        let v1771_x_1 = c_l_lean_unhygienic_instmonadquotation_closed_13();
        let v1778_x_3 = obj(p_l_statet_instmonad_redarg_lam_4_1(v1771_x_1.clone()));
        let v1777_x_1 = c_l_lean_unhygienic_instmonadquotation_closed_13();
        let v1778_x_4 = obj(p_l_statet_pure_3(boxed(0), boxed(0), v1777_x_1.clone()));
        let v1770_x_1 = c_l_lean_unhygienic_instmonadquotation_closed_13();
        let v1775_x_1 = obj(p_l_statet_instmonad_redarg_lam_1_1(v1770_x_1.clone()));
        let v1774_x_1 = c_l_lean_unhygienic_instmonadquotation_closed_13();
        let v1775_x_2 = obj(p_l_statet_map_3(boxed(0), boxed(0), v1774_x_1.clone()));
        let v1778_x_5 = ctor(0, [v1775_x_2.clone(), v1775_x_1.clone()], 0).finish();
        let x_2 = ctor(0, [v1778_x_5.clone(), v1778_x_4.clone(), v1778_x_3.clone(), v1778_x_2.clone(), v1778_x_1.clone()], 0).finish();
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unhygienic_instmonadquotation_closed_24 "Lean.Unhygienic.instMonadQuotation._closed_24" = {
        let x_1 = c_l_lean_unhygienic_instmonadquotation_closed_23();
        obj(p_l_readert_read_boxed_3(boxed(0), boxed(0), x_1.clone()))
    } }
}
