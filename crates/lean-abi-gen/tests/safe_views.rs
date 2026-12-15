//! The safe views' glue, generated from the toolchain's .olean files (`LEAN_SYSROOT`).

use lean_abi_gen::types::TypeDb;

/// spec 026 FR7: a computed-field type lean-types does not build itself (Std's `BVExpr`) gets its
/// constructors through Lean's `_override`s, functions imported by lean-glue; `Name`'s, `Level`'s and
/// `Expr`'s are lean-types' own (`lean_types::computed`), with no glue at all, a nullary
/// constructor (`Name.anonymous`, `Level.zero`) and its computed field's accessor included.
#[test]
fn nullary_overrides_are_globals_and_the_others_functions() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let lib = std::path::Path::new(&sysroot).join("lib").join("lean");
    let tdb = TypeDb::load(&lib).expect("the toolchain's .olean files load");
    let lines = tdb.override_glue_lines(&|m: &str| {
        m == "Init.Prelude" || m == "Lean.Level" || m == "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic"
    });
    let find = |sym: &str| {
        lines
            .iter()
            .find(|(_, l)| l.contains(&format!("\"{sym}\"")))
            .unwrap_or_else(|| panic!("no glue for {sym}"))
            .0
    };
    assert!(
        !find("l_Std_Tactic_BVDecide_BVExpr_var___override"),
        "BVExpr.var is a function"
    );
    let has = |sym: &str| lines.iter().any(|(_, l)| l.contains(&format!("\"{sym}\"")));
    for sym in [
        "l_Lean_Name_anonymous___override",
        "l_Lean_Name_str___override",
        "l_Lean_Name_num___override",
        "l_Lean_Level_zero___override",
        "l_Lean_Level_succ___override",
    ] {
        assert!(!has(sym), "{sym} is built in lean-types");
        assert!(lean_abi_gen::safe_views::native_computed(sym).is_some());
    }
}

/// spec 026 FR7: the computed fields of a type with boxed nullary constructors (`Name.anonymous`,
/// `Level.zero`) are lean-types' own accessors (`lean_types::computed`), which answer for the boxed
/// scalar, so no `<T>.<field>._override` is imported; types without nullary constructors (`Expr`)
/// read the stored field.
#[test]
fn computed_fields_of_boxed_constructors_use_lean_accessors() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let lib = std::path::Path::new(&sysroot).join("lib").join("lean");
    let tdb = TypeDb::load(&lib).expect("the toolchain's .olean files load");
    let lines = tdb.override_glue_lines(&|m: &str| {
        m == "Init.Prelude" || m == "Lean.Level" || m == "Lean.Expr"
    });
    let has = |sym: &str| lines.iter().any(|(_, l)| l.contains(&format!("\"{sym}\"")));
    for sym in [
        "l_Lean_Name_hash___override",
        "l_Lean_Level_data___override",
        "l_Lean_Expr_data___override",
    ] {
        assert!(!has(sym), "{sym} is not imported (spec 026 FR7)");
    }
}

/// spec 016 FR45: the hot inductives' `Kind::view` (Expr here; Level and Name too) is
/// `#[inline]`, so a caller's `match e.view()` fuses with it; a cold one (Literal, in the same
/// module) stays a call. The computed-field accessors (Expr's `data` here) are `#[inline]` too.
#[test]
fn hot_views_are_inline() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let lib = std::path::Path::new(&sysroot).join("lib").join("lean");
    let mut tdb = TypeDb::load(&lib).expect("the toolchain's .olean files load");
    let (views, _) = tdb.emit_safe_views(&|m: &str| m == "Lean.Expr");
    let code: String = views.files.values().cloned().collect();
    let inline_view = |ty: &str| {
        code.contains(&format!(
            "#[inline(always)]\n    #[allow(unreachable_code)]\n    fn view(o: &lean_obj::Obj) -> {ty}View<'_>"
        ))
    };
    assert!(inline_view("Expr"), "Expr's view is inline");
    assert!(!inline_view("Literal"), "Literal's view is a call");
    assert!(
        code.contains("#[inline]\n    fn data(&self) -> u64 {"),
        "Expr's computed `data` accessor is inline"
    );
}

/// spec 016 FR49: a structure's object field gets an in-place `update_<field>` only when asked
/// for (Core.Cache's instLevelType here, not its sibling instLevelValue).
#[test]
fn in_place_updates_on_request() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let lib = std::path::Path::new(&sysroot).join("lib").join("lean");
    let mut tdb = TypeDb::load(&lib).expect("the toolchain's .olean files load");
    tdb.updates = ["Lean.Core.Cache.instLevelType".to_string()]
        .into_iter()
        .collect();
    let (views, _) = tdb.emit_safe_views(&|m: &str| m == "Lean.CoreM");
    let code: String = views.files.values().cloned().collect();
    assert!(
        code.contains("fn update_inst_level_type(self, f: impl FnOnce("),
        "instLevelType's update"
    );
    assert!(code.contains(".take("), "the field is taken out");
    assert!(
        !code.contains("fn update_inst_level_value("),
        "not asked for"
    );
    assert!(
        tdb.updates_emitted
            .lock()
            .unwrap()
            .contains("Lean.Core.Cache.instLevelType")
    );
}
