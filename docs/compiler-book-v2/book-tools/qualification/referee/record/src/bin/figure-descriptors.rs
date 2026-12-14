use serde_json::{Value, json};
use std::{collections::BTreeMap, env, fs, path::Path};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let id = env::args().nth(1).ok_or("chapter id required")?;
    let root = Path::new("book-tools");
    let p = root.join(".build/fragments").join(&id);
    let m: Value = serde_json::from_slice(&fs::read(p.join("chapter.json"))?)?;
    let mut out = BTreeMap::new();
    for page in m["pages"].as_array().unwrap() {
        let e: Value = serde_json::from_slice(&fs::read(
            p.join(format!("{}.expected.json", page["slug"].as_str().unwrap())),
        )?)?;
        for f in e["figure_specs"].as_array().unwrap() {
            let v = &f["visible"];
            let id = f["id"].as_str().unwrap();
            let kind = v["format"].as_str().ok_or("missing authored figure kind")?;
            let kind = match kind {
                "interactive" | "static" => kind,
                k if k.starts_with("interactive (") && k.ends_with(')') => "interactive",
                k => return Err(format!("unknown figure kind {k}").into()),
            };
            out.insert(id.to_owned(),json!({"title":v["title"],"caption":v["caption"],"format":kind,"max_controls":v["max_controls"].as_u64().unwrap_or(if kind=="interactive"{1}else{0})}));
        }
    }
    let d = root.join("figures").join(id);
    fs::create_dir_all(&d)?;
    fs::write(d.join("captions.json"), serde_json::to_vec_pretty(&out)?)?;
    println!("{} author-supplied numbered captions bound", out.len());
    Ok(())
}
