//! The safe views' glue, generated from the toolchain's .olean files (`LEAN_SYSROOT`).

use lean_abi_gen::types::TypeDb;

/// spec 026 FR7: a computed-field type's constructors build through Lean's `_override`; a
/// nullary constructor's `_override` is a data global of the compiled code (Name.anonymous,
/// Level.zero), read through `global!`, never called.
#[test]
fn nullary_overrides_are_globals_and_the_others_functions() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let lib = std::path::Path::new(&sysroot).join("lib").join("lean");
    let tdb = TypeDb::load(&lib).expect("the toolchain's .olean files load");
    let lines = tdb.override_glue_lines(&|m: &str| m == "Init.Prelude" || m == "Lean.Level");
    let find = |sym: &str| {
        lines
            .iter()
            .find(|(_, l)| l.contains(&format!("\"{sym}\"")))
            .unwrap_or_else(|| panic!("no glue for {sym}"))
            .0
    };
    assert!(
        find("l_Lean_Name_anonymous___override"),
        "Name.anonymous is a global"
    );
    assert!(
        !find("l_Lean_Name_str___override"),
        "Name.str is a function"
    );
    // A ported module's computed-field constructors are lean-types' own: no glue at all.
    let has = |sym: &str| lines.iter().any(|(_, l)| l.contains(&format!("\"{sym}\"")));
    for sym in [
        "l_Lean_Level_zero___override",
        "l_Lean_Level_succ___override",
    ] {
        assert!(!has(sym), "{sym} is built in lean-types");
        assert!(lean_abi_gen::safe_views::native_computed(sym).is_some());
    }
}

/// spec 026 FR7: the computed fields of a type with boxed nullary constructors (Name.anonymous,
/// Level.zero) are read through Lean's accessor `<T>.<field>._override`, which answers for the
/// boxed scalar; types without nullary constructors (Expr) read the stored field and import no
/// accessor.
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
    assert!(has("l_Lean_Name_hash___override"));
    assert!(
        !has("l_Lean_Level_data___override"),
        "Level.zero's data is lean-types' own (spec 026 FR7)"
    );
    assert!(!has("l_Lean_Expr_data___override"));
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
