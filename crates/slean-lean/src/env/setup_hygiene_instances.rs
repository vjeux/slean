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
pub fn inst_coe_name_import_lam_0(module: Obj) -> Obj {
    Import::mk(Name::from_obj(module), false, true, false).into_obj()
}

/// `instance : ToString Import` (`_lam_0`): `s!"{if imp.isExported then "public " else ""}{if
/// imp.isMeta then "meta " else ""}import {if imp.importAll then "all " else ""}{imp.module}"`.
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
pub fn inst_to_json_import_artifacts_lam_0(inst: Obj, arts: Obj) -> Obj {
    crate::data::data::json_from_to::array_to_json(ToJson::from_obj(inst), LArray::from_obj(arts))
        .into_obj()
}

/// `instance : FromJson ImportArtifacts := ⟨(.ofArrays <$> fromJson? ·)⟩` (`_lam_0`, over the
/// arrays' element instance; `.ofArrays` is the identity on the arrays).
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
pub fn unhygienic_get_ref(ctx: Obj, _x_2: &Obj, s: Obj) -> Obj {
    pair(Context::from_obj(ctx).r#ref().clone().into_obj(), s)
}

/// `withRef := fun ref => withReader ({ · with ref := ref })` (`_lam_1`): `x` run under the
/// context with the new reference.
pub fn unhygienic_with_ref(r: Obj, x: Obj, ctx: &Obj, s: Obj) -> Obj {
    let ctx = Context::cast_ref(ctx);
    let ctx = Context::mk(Syntax::from_obj(r), ctx.scope().clone());
    Closure::from_obj(x).apply2(ctx.into_obj(), s)
}

/// `getCurrMacroScope := return (← read).scope` (`_lam_2`): over the context read.
pub fn unhygienic_get_curr_macro_scope(ctx: Obj, _x_2: &Obj, s: Obj) -> Obj {
    pair(Context::from_obj(ctx).scope().clone().into_obj(), s)
}

/// `withFreshMacroScope := fun x => do let fresh ← modifyGet fun n => (n, n + 1); withReader ({ ·
/// with scope := fresh }) x` (`_lam_3`).
pub fn unhygienic_with_fresh_macro_scope(x: Obj, ctx: &Obj, s: Obj) -> Obj {
    let fresh = Nat::from_obj(s);
    let next = fresh.add(&Nat::small(1));
    let ctx = Context::mk(Context::cast_ref(ctx).r#ref().clone(), fresh);
    Closure::from_obj(x).apply2(ctx.into_obj(), next.into_obj())
}
