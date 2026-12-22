//! The safe views' glue, generated from the toolchain's .olean files (`LEAN_SYSROOT`).

use crate::abi::types::TypeDb;

/// spec 016: the hot inductives' `Kind::view` (Expr here; Level and Name too) is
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

/// spec 002 FR17: a derived instance over a field whose type is a definition with an instance of its
/// own takes that one: lean-types has `SubExpr.Pos`'s JSON, which is not `Nat`'s, and a class it does not
/// have for it is not derived over it. (`abi-verify` holds each item to it.)
#[test]
fn a_derive_takes_a_definition_s_own_instance() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let lib = std::path::Path::new(&sysroot).join("lib").join("lean");
    // A function's IR is decoded by recursion over its cases, too deep for a test's own thread.
    let read = move || {
        let mut tdb = TypeDb::load(&lib).expect("the toolchain's .olean files load");
        tdb.find_derived(&[lib]).expect("the derived instances");
        tdb
    };
    let big_stack = std::thread::Builder::new().stack_size(256 << 20);
    let tdb = big_stack.spawn(read).unwrap().join().unwrap();
    let unreached = |c: &str| tdb.own_inst(c, "Lean.SubExpr.Pos");
    assert!(!unreached("ToJson") && !unreached("FromJson"));
    assert!(unreached("Repr") && unreached("Ord") && unreached("DecidableEq"));
    assert!(!unreached("Hashable"), "Lean has none");
    assert!(!tdb.own_inst("ToJson", "Lean.Name"), "no definition");
}

/// spec 016: a structure's object field gets an in-place `update_<field>` only when asked
/// for — both on the declarative `lean_structure!` macro path (`Core.Cache.instLevelType` here,
/// not its sibling `instLevelValue`) and on the expanded `safe_structure` path
/// (`Core.Context.currRecDepth` here, not its sibling `ref`).
#[test]
fn in_place_updates_on_request() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let lib = std::path::Path::new(&sysroot).join("lib").join("lean");
    let mut tdb = TypeDb::load(&lib).expect("the toolchain's .olean files load");
    tdb.updates = [
        "Lean.Core.Cache.instLevelType".to_string(),
        "Lean.Core.Context.currRecDepth".to_string(),
    ]
    .into_iter()
    .collect();
    let (views, _) = tdb.emit_safe_views(&|m: &str| m == "Lean.CoreM");
    let code: String = views.files.values().cloned().collect();
    // Macro path (`lean_structure!`): emits `update update_<field> <idx>;` only for requested fields.
    assert!(
        code.contains(" update update_inst_level_type 0;"),
        "instLevelType's macro update"
    );
    assert!(
        !code.contains("update_inst_level_value"),
        "instLevelValue not asked for"
    );
    // Expanded path (`Lean.Core.Context`): emits `fn update_<field>(self, f: impl FnOnce(...)` with `.take(`.
    assert!(
        code.contains("fn update_curr_rec_depth(self, f: impl FnOnce("),
        "currRecDepth's expanded update"
    );
    assert!(code.contains(".take("), "the field is taken out");
    assert!(!code.contains("fn update_ref("), "ref not asked for");
    let emitted = tdb.updates_emitted.lock().unwrap();
    assert!(emitted.contains("Lean.Core.Cache.instLevelType"));
    assert!(emitted.contains("Lean.Core.Context.currRecDepth"));
    assert!(!emitted.contains("Lean.Core.Cache.instLevelValue"));
    assert!(!emitted.contains("Lean.Core.Context.ref"));
}

/// spec 036 FR5: `Prop` inductives (`Sort 0`) never emit Rust views even on Lean releases
/// (<= v4.35.0) whose `ToImpureType` still emitted constructor layouts for predicates.
#[test]
fn prop_inductives_get_no_views() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the target Lean toolchain");
    let lib = std::path::Path::new(&sysroot).join("lib").join("lean");
    let mut tdb = TypeDb::load(&lib).expect("the toolchain's .olean files load");
    for name in ["Eq", "Or", "True", "Nonempty", "Acc", "Std.DHashMap.Raw.WF"] {
        assert!(
            tdb.is_prop_inductive(name),
            "{name} should be recognized as a Prop inductive"
        );
    }
    assert!(
        !tdb.is_prop_inductive("Lean.Expr"),
        "Lean.Expr is a Type inductive, not Prop"
    );
    let (views, _) = tdb.emit_safe_views(&|m: &str| m == "Init.Prelude" || m == "Init.WF");
    let code: String = views.files.values().cloned().collect();
    for forbidden in ["\"Eq\"", "\"Or\"", "\"True\"", "\"Nonempty\"", "\"Acc\""] {
        assert!(
            !code.contains(forbidden),
            "Prop inductive {forbidden} must not get a view"
        );
    }
}
