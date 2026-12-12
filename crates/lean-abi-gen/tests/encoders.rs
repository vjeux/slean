//! spec 016 FR50: Lake's configuration encoders generated from their elaborated definitions.

use lean_abi_gen::types::TypeDb;

#[test]
fn lake_encoders_follow_the_elaborated_chains() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let lib = std::path::Path::new(&sysroot).join("lib").join("lean");
    let tdb = TypeDb::load(&lib).expect("the toolchain's .olean files load");
    // Lake.CLI's modules are imported only from LakeMain.
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &["Init", "Std", "Lean", "Lake", "LakeMain"].map(slean_ir::name::Name::from_dotted),
        std::slice::from_ref(&lib),
    )
    .expect("the toolchain's IR loads");
    let enc = tdb.lake_encoders(&env).expect("every encoder is generated");
    assert_eq!(enc.fns.len(), 14);
    let code = |rust: &str| {
        enc.fns
            .iter()
            .find(|(_, r, _)| r == rust)
            .map(|(_, _, c)| c.clone())
            .unwrap_or_else(|| panic!("no {rust}"))
    };
    // InputDirConfig's fields in declaration order: `path` and `text` against their defaults,
    // `filter` through `ToLean?`.
    let lean = code("input_dir_config_mk_decl_fields");
    let steps: Vec<&str> = lean
        .lines()
        .filter_map(|l| l.trim().strip_prefix("let acc = rt::"))
        .collect();
    assert_eq!(steps.len(), 3, "{lean}");
    assert!(
        steps[0].starts_with("add_decl_field_d(acc, \"path\""),
        "{lean}"
    );
    assert!(
        steps[1].starts_with("add_decl_field_d(acc, \"text\""),
        "{lean}"
    );
    assert!(
        steps[2].starts_with("add_decl_field_to_lean_q(acc, \"filter\""),
        "{lean}"
    );
    // A named configuration's table starts with its name.
    let toml = code("input_dir_config_to_toml");
    assert!(toml.contains("rt::insert_value(acc, \"name\""), "{toml}");
    assert!(toml.contains("rt::smart_insert(acc, \"filter\""), "{toml}");
    // A parent's field is read through the parent's projection.
    let lib_cfg = code("lean_lib_config_mk_decl_fields");
    assert!(
        lib_cfg.contains("\"buildType\", rt::scalar_u8(&(rt::field(&cfg, "),
        "{lib_cfg}"
    );
    // A parent with one relevant field is that field at runtime: PackageConfig's WorkspaceConfig
    // is its `packagesDir` (Dec 11: reading it as a constructor aborted every package test).
    let pkg = code("package_config_to_toml");
    assert!(
        pkg.contains("\"packagesDir\", (rt::field(&cfg, 0)).clone()"),
        "{pkg}"
    );
}

/// spec 016 FR51: Lake's configuration TOML decoders generated from their elaborated
/// `ConfigTomlInfo` chains: PackageConfig decodes `srcDir` with its `DecodeToml` instance and sets
/// it through its `ConfigField`, and hands `versionTags` to its custom `DecodeField`.
#[test]
fn lake_decoders_follow_the_elaborated_chains() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let lib = std::path::Path::new(&sysroot).join("lib").join("lean");
    let tdb = TypeDb::load(&lib).expect("the toolchain's .olean files load");
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &["Init", "Std", "Lean", "Lake", "LakeMain"].map(slean_ir::name::Name::from_dotted),
        std::slice::from_ref(&lib),
    )
    .expect("the toolchain's IR loads");
    let dec = tdb.lake_decoders(&env).expect("every decoder is generated");
    assert_eq!(dec.fns.len(), 10);
    let pkg = dec
        .fns
        .iter()
        .find(|(_, r, _)| r == "package_config_decode_toml")
        .map(|(_, _, c)| c.clone())
        .expect("PackageConfig's decoder");
    assert!(pkg.contains("Some(\"srcDir\") => rt::decode_set("), "{pkg}");
    assert!(
        pkg.contains("Some(\"versionTags\") => rt::decode_custom("),
        "{pkg}"
    );
    assert!(pkg.contains("for (k, v) in rt::items(&t)"), "{pkg}");
}
