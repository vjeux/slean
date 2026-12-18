//! Structures whose layout changed in Lean v4.37 (perf-corpus-lake's layout table), built by
//! hand-written Rust: each must have v4.37's layout, which lean-types' views check.

use lean_obj::Obj;

/// spec 016 FR12: the derived `Inhabited (ScopedEnvExtension α β σ)` (src/Lean/ScopedEnvExtension.lean,
/// `deriving Inhabited`: `instInhabitedScopedEnvExtension`, its `default` and `default._redArg`)
/// builds its descriptor in v4.37's layout. That means ten object fields, `addImportedEntry` and
/// `importGlobals` included, and the two `Bool`s, so that `Descr`'s view reads it (spec 016 FR2).
/// v4.36's compiled code built eight.
#[test]
fn derived_scoped_env_extension_default_has_v4_37_s_descriptor() {
    use lean_types::lean::scoped_env_extension::{
        ScopedEnvExtensionDescr, ScopedEnvExtensionDescrApi as _,
    };
    use slean_lean::env::scoped_env_extension::derived as d;
    for ext in [
        d::lean_inst_inhabited_scoped_env_extension(Obj::boxed(0)),
        d::lean_inst_inhabited_scoped_env_extension_default(Obj::boxed(0)),
        d::lean_inst_inhabited_scoped_env_extension_default_red_arg(Obj::boxed(0)),
    ] {
        let c = ext.ctor().expect("a ScopedEnvExtension");
        assert!(
            c.has_shape(2, 0),
            "ScopedEnvExtension: {} objects",
            c.num_objs()
        );
        let descr = c.field(0).ctor().expect("a Descr");
        assert!(
            descr.has_shape(10, 2),
            "Descr: {} objects, {} scalar bytes",
            descr.num_objs(),
            descr.scalar_size()
        );
        let v = <ScopedEnvExtensionDescr<Obj, Obj, Obj> as lean_obj::Value>::cast_ref(c.field(0));
        assert!(!v.track_gen() && !v.log_writes());
        // `addImportedEntry := addEntry` and `importGlobals`' default: closures, not v4.36's
        // `entryDecl?` (`none`, a scalar) read at a shifted index.
        assert!(!v.add_imported_entry().is_scalar() && !v.import_globals().is_scalar());
    }
}
