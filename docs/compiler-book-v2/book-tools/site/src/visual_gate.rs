//! Validate the actual screenshot roster against release subjects. A matching SHA alone cannot certify a *complete* visual review or tell which chapter a picture belongs to.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::collections::BTreeMap;
#[derive(Debug)]
struct Expected<'a> {
    page: &'a str,
    html: &'a str,
    w: u64,
    h: u64,
    theme: &'static str,
    subject: &'a str,
    figure: bool,
}
pub fn matrix(release: &Value, report: &Value, images: &Value, review: &Value) -> Result<()> {
    let ch = report["chapter"].as_u64().context("no QA chapter")?;
    let mut wanted = BTreeMap::new();
    for p in release["pages"]
        .as_array()
        .context("no routes")?
        .iter()
        .filter(|p| p["chapter"] == ch)
    {
        let key = p["key"].as_str().context("no route")?;
        let href = p["href"].as_str().context("no href")?;
        let html = release["files"][href]["sha256"]
            .as_str()
            .context("no page file hash")?;
        for (w, h) in [(390, 844), (1440, 1000)] {
            for theme in ["light", "dark"] {
                let prefix = format!("{w}-{theme}/");
                wanted.insert(
                    format!("pages/{prefix}{key}.png"),
                    Expected {
                        page: key,
                        html,
                        w,
                        h,
                        theme,
                        subject: p["title"].as_str().context("no H1")?,
                        figure: false,
                    },
                );
                for f in p["figures"].as_array().context("no figures")? {
                    let id = f["id"].as_str().context("figure number")?;
                    ensure!(
                        wanted
                            .insert(
                                format!("figures/{prefix}figure-{id}.png"),
                                Expected {
                                    page: key,
                                    html,
                                    w,
                                    h,
                                    theme,
                                    subject: id,
                                    figure: true
                                }
                            )
                            .is_none(),
                        "duplicate figure {id}"
                    );
                }
            }
        }
    }
    let len = wanted.len();
    let shots = images["captures"]
        .as_array()
        .context("missing screenshot captures")?;
    ensure!(
        len > 0
            && len == shots.len()
            && images["count"] == len
            && images["chapter"] == ch
            && review["chapter"] == ch
            && review["capturesInspected"] == len
            && review["releaseFingerprint"] == release["fingerprint"],
        "{ch}: wrong subject inventory, review scope or fingerprint"
    );
    ensure!(
        report["checks"]
            .as_array()
            .is_some_and(|c| c.iter().all(|x| x["result"] == "pass")
                && c.iter()
                    .any(|r| r["case"] == "capture-matrix" && r["evidence"] == len)),
        "{ch}: matrix differs from browser PASS"
    );
    for shot in shots {
        let file = shot["file"].as_str().context("missing capture")?;
        let g = wanted
            .remove(file)
            .with_context(|| format!("{ch}: duplicate or unrelated screenshot {file}"))?;
        let subject = &shot["subject"][if g.figure { "figure" } else { "title" }];
        ensure!(
            shot["page"] == g.page
                && shot["pageSha256"] == g.html
                && shot["pixels"]["w"] == g.w
                && shot["pixels"]["h"] == g.h
                && shot["theme"] == g.theme
                && subject == g.subject,
            "{file}: width/theme/subject/release page identity mismatch"
        );
    }
    ensure!(wanted.is_empty(), "missing expected screenshot");
    if ch == 0
        && release["pages"]
            .as_array()
            .unwrap()
            .iter()
            .any(|p| p["key"] == "09-workbench/index")
    {
        final_intro(release, report)?;
    }
    Ok(())
}
/// The book-opening links must work inside prose, irrespective of the sidebar reaching the same four pages.
fn final_intro(m: &Value, b: &Value) -> Result<()> {
    let pages = m["pages"].as_array().context("no pages")?;
    let checks = b["checks"].as_array().context("no checks")?;
    for w in [390, 1440] {
        let name = format!("intro-authored-final-links/{w}");
        let rows = checks
            .iter()
            .filter(|r| r["case"] == name)
            .collect::<Vec<_>>();
        ensure!(
            rows.len() == 1 && rows[0]["result"] == "pass",
            "missing live inline-link sweep {w}"
        );
        let mut need = std::collections::BTreeSet::new();
        for from in ["index.html", "00-introduction/index.html"] {
            for opaque in [false, true] {
                for (label, key) in [
                    ("Chapter 6", "06-kernel/index"),
                    ("Chapter 7", "07-execution/index"),
                    ("7", "07-execution/index"),
                    ("8", "08-storage/index"),
                    ("Chapter 9", "09-workbench/index"),
                ] {
                    need.insert((from, opaque, label, key));
                }
            }
        }
        for e in rows[0]["evidence"]
            .as_array()
            .context("no inline destinations")?
        {
            let k = e["key"].as_str().context("no destination")?;
            ensure!(
                pages
                    .iter()
                    .any(|p| p["key"] == k && p["title"] == e["title"])
                    && need.remove(&(
                        e["from"].as_str().context("no document")?,
                        e["opaque"].as_bool().context("no route mode")?,
                        e["label"].as_str().context("no inline label")?,
                        k
                    )),
                "incorrect/repeated inline destination"
            );
        }
        ensure!(
            need.is_empty(),
            "one or more of the five authored links not clicked"
        );
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn detects_duplicate_other_page_and_stale_review() {
        let m = json!({"pages":[{"chapter":0,"key":"00-introduction/index","href":"00-introduction/index.html","title":"Introduction","figures":[]}],"files":{"00-introduction/index.html":{"sha256":"H"}},"fingerprint":"F"});
        let b =
            json!({"chapter":0,"checks":[{"case":"capture-matrix","result":"pass","evidence":4}]});
        let v = json!({"chapter":0,"releaseFingerprint":"F","capturesInspected":4});
        let mut rows = vec![];
        for (w, h) in [(390, 844), (1440, 1000)] {
            for t in ["light", "dark"] {
                rows.push(json!({"file":format!("pages/{w}-{t}/00-introduction/index.png"),"page":"00-introduction/index","pageSha256":"H","subject":{"title":"Introduction"},"theme":t,"pixels":{"w":w,"h":h}}));
            }
        }
        let shots = json!({"chapter":0,"count":4,"captures":rows});
        assert!(matrix(&m, &b, &shots, &v).is_ok());
        let mut bad = shots.clone();
        bad["captures"][0] = bad["captures"][1].clone();
        assert!(matrix(&m, &b, &bad, &v).is_err());
        let mut bad = shots.clone();
        bad["captures"][2]["pageSha256"] = json!("other");
        assert!(matrix(&m, &b, &bad, &v).is_err());
        let mut bad = v.clone();
        bad["releaseFingerprint"] = json!("old");
        assert!(matrix(&m, &b, &shots, &bad).is_err());
    }
}
