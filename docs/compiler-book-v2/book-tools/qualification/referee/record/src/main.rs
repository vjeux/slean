//! Encode an explicit reviewer verdict; never decide or approve an unreviewed chapter.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let a = env::args().skip(1).collect::<Vec<_>>();
    if a.len() != 4 {
        return Err("id review receipt exact_index_sha required".into());
    }
    let (id, report, receipt, idx) = (&a[0], &a[1], &a[2], &a[3]);
    let txt = fs::read_to_string(report)?;
    let rb = fs::read(receipt)?;
    let v: Value = serde_json::from_slice(&rb)?;
    assert!(txt.trim_end().ends_with("**Verdict: PASS**"));
    assert_eq!(&v["chapter"], id);
    assert_eq!(v["status"], "pass");
    assert_eq!(&v["source_hashes"]["index"], idx);
    let hash = |b: &[u8]| format!("{:x}", Sha256::digest(b));
    let mut pp = vec![];
    let mut slugs = v["source_hashes"]
        .as_object()
        .unwrap()
        .keys()
        .cloned()
        .collect::<Vec<_>>();
    slugs.sort_by_key(|s| (s != "index", s.clone()));
    for s in slugs {
        let b = fs::read(format!("chapters/{id}/{s}.md"))?;
        let pin = hash(&b);
        assert!(txt.contains(&pin));
        assert_eq!(v["source_hashes"][&s], pin);
        pp.push(json!({"slug":s,"sha256":pin}));
    }
    let f = Path::new("book-tools/approved").join(format!("{id}.json"));
    let out = json!({"chapter":id.split('-').next().unwrap().parse::<u32>()?,"id":id,"source_dir":id,"source_revision":v["slean_pin"],"verdict":"PASS","literal_headings":"PASS","timeless_prose":"PASS","paragraph_review":"PASS","engineering_endings":"PASS","technical_prose":"PASS","review":report,"review_sha256":hash(txt.as_bytes()),"sources_receipt":receipt,"link_receipt_sha256":hash(&rb),"pages":pp});
    let tmp = f.with_extension("writing");
    fs::write(&tmp, serde_json::to_vec_pretty(&out)?)?;
    fs::rename(tmp, &f)?;
    println!("Recorded explicit reviewed {}: {} pages", id, pp.len());
    Ok(())
}
