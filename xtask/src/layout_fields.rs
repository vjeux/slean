//! `cargo xtask layout-fields TYPE...`: from porting/layouts (the fixed-layout inventory), per
//! constructor and field of each named type, which modules build it, match on it and read each
//! field, split into Lean's own modules (Init, Std, Lean, Lake) and downstream libraries. A field
//! only Lean's own modules read can become Rust-private once those modules are ported; a field
//! downstream compiled code reads keeps its layout (PORT-DESIGN.md 2).

use serde_json::Value;

pub const USAGE: &str = "  layout-fields TYPE...
      Per constructor and field of each type (e.g. Lean.Environment), the modules that build it,
      match on it and read each field, from porting/layouts: Lean's own modules vs downstream.
";

fn is_core(m: &str) -> bool {
    ["Init", "Std", "Lean", "Lake"]
        .iter()
        .any(|p| m == *p || m.starts_with(&format!("{p}.")))
}

fn split(v: &Value, own: &str) -> String {
    let Some(o) = v.as_object() else {
        return "-".into();
    };
    let (mut core, mut down): (Vec<&str>, Vec<&str>) = (Vec::new(), Vec::new());
    for m in o.keys() {
        if m == own {
            continue;
        }
        if is_core(m) {
            core.push(m)
        } else {
            down.push(m)
        }
    }
    let self_note = if o.contains_key(own) { "self + " } else { "" };
    let show = |v: &[&str]| {
        if v.len() <= 4 {
            v.join(", ")
        } else {
            format!("{}, … ({} modules)", v[..4].join(", "), v.len())
        }
    };
    format!(
        "{self_note}core {} [{}]; downstream {} [{}]",
        core.len(),
        show(&core),
        down.len(),
        show(&down)
    )
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let types: Vec<String> = args.collect();
    if types.is_empty() {
        return Err(format!("usage:\n{USAGE}"));
    }
    let dir = std::path::Path::new("porting/layouts");
    for ty in &types {
        // The type's defining module is the longest prefix with a file.
        let parts: Vec<&str> = ty.split('.').collect();
        // The type's defining module: the longest prefix with a file that has the type, else any
        // file that has it (`Lean.Kernel.Environment` is defined in `Lean.Environment`).
        let has = |p: &std::path::Path| {
            std::fs::read_to_string(p).is_ok_and(|s| s.contains(&format!("\"type\":\"{ty}\"")))
        };
        let mut file = (1..=parts.len())
            .rev()
            .map(|i| dir.join(format!("{}.json", parts[..i].join("."))))
            .find(|p| p.exists() && has(p));
        if file.is_none() {
            for e in std::fs::read_dir(dir).map_err(|e| e.to_string())?.flatten() {
                if has(&e.path()) {
                    file = Some(e.path());
                    break;
                }
            }
        }
        let file = file.ok_or_else(|| format!("{ty}: not in porting/layouts"))?;
        let json: Value =
            serde_json::from_str(&std::fs::read_to_string(&file).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
        let own = json["module"].as_str().unwrap_or("").to_string();
        let Some(t) = json["types"]
            .as_array()
            .and_then(|ts| ts.iter().find(|t| t["type"] == ty.as_str()))
        else {
            return Err(format!("{ty}: not in {}", file.display()));
        };
        println!("{ty} (defined in {own})");
        for c in t["ctors"].as_array().into_iter().flatten() {
            println!("  {}:", c["ctor"].as_str().unwrap_or(""));
            println!("    built by: {}", split(&c["built_by"], &own));
            println!("    matched by: {}", split(&c["matched_by"], &own));
            let reads = &c["field_reads"];
            for f in c["fields"].as_array().into_iter().flatten() {
                let name = f.as_str().or_else(|| f["name"].as_str()).unwrap_or("?");
                println!("    .{name}: {}", split(&reads[name], &own));
            }
        }
    }
    Ok(())
}
