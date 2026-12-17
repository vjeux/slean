fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let features = [
        ("CARGO_FEATURE_LEAN_4_33", "33", "4.33.1"),
        ("CARGO_FEATURE_LEAN_4_34", "34", "4.34.1"),
        ("CARGO_FEATURE_LEAN_4_35", "35", "4.35.0"),
        ("CARGO_FEATURE_LEAN_4_36", "36", "4.36.0"),
        ("CARGO_FEATURE_LEAN_4_37", "37", "4.37.0"),
    ];
    for (env_key, _, _) in features {
        println!("cargo:rerun-if-env-changed={env_key}");
    }
    let selected: Vec<(&str, &str, &str)> = features
        .into_iter()
        .filter(|(env_key, _, _)| std::env::var_os(env_key).is_some())
        .collect();

    if selected.len() > 1 {
        // Let src/lib.rs emit the clear compile_error! rather than a raw panic here, while still
        // emitting deterministic metadata.
        println!("cargo:lean_minor=conflict");
        println!("cargo:lean_version=conflict");
        return;
    }

    let (_, minor, version) = selected
        .first()
        .copied()
        .unwrap_or(("DEFAULT", "36", "4.36.0"));
    println!("cargo:lean_minor={minor}");
    println!("cargo:lean_version={version}");
}
