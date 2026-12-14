//! Stock Lake only, in an empty, owned package with no external dependencies. Compare four valid proof terms and both ordinary and all imports.
use serde_json::{Value, json};
use std::{env, fs, path::Path, process::Command};
fn mix(h: u64, k: u64) -> u64 {
    let m = 0xc6a4a7935bd1e995u64;
    let k = k.wrapping_mul(m);
    let k = k ^ (k >> 47) ^ m;
    (h ^ k).wrapping_mul(m)
}
fn pair<'a>(v: &'a Value, k: &str) -> Option<&'a Value> {
    let a = v.as_array()?;
    if a.first().and_then(Value::as_str) == Some(k) {
        a.get(1)
    } else {
        a.iter().find_map(|x| pair(x, k))
    }
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let label = env::args().nth(1).ok_or("fresh label required")?;
    assert!(
        !label.is_empty()
            && label.len() < 50
            && label
                .bytes()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-')
    );
    let base = env::current_dir()?
        .join("book-tools/.build/referee/stock-lake-traces")
        .join(label);
    fs::create_dir_all(&base)?;
    let mut reports = vec![];
    for (profile, imp) in [
        ("normal", "public import Demo.A"),
        ("wide", "import all Demo.A"),
    ] {
        let wd = base.join(profile);
        fs::create_dir(&wd)?;
        fs::create_dir(wd.join("Demo"))?;
        fs::write(
            wd.join("lakefile.toml"),
            "name = \"demo\"\ndefaultTargets = [\"Demo\"]\n\n[[lean_lib]]\nname = \"Demo\"\n",
        )?;
        fs::write(wd.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(wd.join("Demo.lean"), "module\n\npublic import Demo.B\n")?;
        fs::write(
            wd.join("Demo/B.lean"),
            format!("module\n\n{imp}\n\npublic theorem four : 2 + 2 = 4 := by rw [← two]\n"),
        )?;
        for (i, term) in ["rfl", "Eq.refl 2", "by rfl", "by decide"]
            .into_iter()
            .enumerate()
        {
            fs::write(
                wd.join("Demo/A.lean"),
                format!("module\n\npublic theorem two : 1 + 1 = 2 := {term}\n"),
            )?;
            let output = Command::new("elan")
                .current_dir(&wd)
                .args([
                    "run",
                    "leanprover/lean4:v4.36.0",
                    "lake",
                    "--no-cache",
                    "build",
                ])
                .env("LEAN_NUM_THREADS", "2")
                .env("LAKE_CACHE_DIR", wd.join("private-lake-cache"))
                .env_remove("LEAN_PATH")
                .output()?;
            let text = format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            if !output.status.success() {
                return Err(format!("{profile}/{term}: {text}").into());
            }
            let build = wd.join(".lake/build/lib/lean");
            let trace = |s: &str| -> Result<Value, Box<dyn std::error::Error>> {
                Ok(serde_json::from_slice(&fs::read(build.join(s))?)?)
            };
            let a = trace("Demo/A.trace")?;
            let b = trace("Demo/B.trace")?;
            let hash = a["outputs"]["o"][0]
                .as_str()
                .ok_or("no public olean")?
                .strip_suffix(".olean")
                .ok_or("not an olean")?;
            let own = u64::from_str_radix(hash, 16)?;
            let mixed = format!("{:016x}", mix(1723, own));
            let inputs = &b["inputs"];
            let actual = pair(inputs, "Demo.A:importArts").and_then(Value::as_str);
            if profile == "normal" {
                assert_eq!(actual, Some(mixed.as_str()));
                assert_eq!(
                    hash,
                    if i == 0 {
                        "2120eeb2e874dacc"
                    } else {
                        "87670c0858999d90"
                    }
                );
                if i > 0 {
                    assert_eq!(b["depHash"], "f43a88700c4b3e89");
                }
                assert_eq!(
                    pair(inputs, "Demo.A transitive imports (public)").and_then(Value::as_str),
                    Some("00000000000006bb")
                );
            } else {
                assert!(pair(inputs, "Demo.A:importAllArts").is_some());
            }
            let root_trace = trace("Demo.trace")?;
            fs::copy(
                build.join("Demo.trace"),
                wd.join(format!("root-{i}.trace.json")),
            )?;
            let row = json!({"scope":profile,"term":term,"public":hash,"private":a["outputs"]["o"][2],"bDepHash":b["depHash"],"bPublic":b["outputs"]["o"][0],"rootDepHash":root_trace["depHash"],"rootTrans":pair(&root_trace["inputs"],"Demo.B transitive imports (public)"),"rootOwn":pair(&root_trace["inputs"],"Demo.B:importArts"),"nilMixedWithPublic":mixed,"inputTree":inputs,"output":text});
            println!(
                "{profile}/{term}: public={hash}; B.depHash={}; {text}",
                b["depHash"]
            );
            reports.push(row);
            fs::copy(
                build.join("Demo/B.trace"),
                wd.join(format!("B-{i}.trace.json")),
            )?;
        }
    }
    fs::write(
        Path::new(&base).join("observations.json"),
        serde_json::to_vec_pretty(&reports)?,
    )?;
    Ok(())
}
