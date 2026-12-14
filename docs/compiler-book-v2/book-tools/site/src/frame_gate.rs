//! Independent evidence for the two auxiliary files and the no-script / opaque source-fidelity gate. Do not infer either from chapter screenshots.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
fn val<'a>(v: &'a Value, key: &str) -> Result<&'a str> {
    v[key].as_str().with_context(|| format!("no string {key}"))
}
pub fn auxiliary(m: &Value, b: &Value, sm: &Value, vr: &Value) -> Result<()> {
    ensure!(
        b["scope"] == "physical root alias and glossary openings"
            && b["nativeAndOpaqueViews"] == 16
            && b["screens"] == 16
            && sm["auxiliary"] == true
            && sm["count"] == 16
            && vr["releaseFingerprint"] == m["fingerprint"]
            && vr["capturesInspected"] == 16,
        "incomplete or stale auxiliary evidence"
    );
    let intro = m["pages"]
        .as_array()
        .context("no pages")?
        .iter()
        .find(|r| r["key"] == m["entry"])
        .context("entry not in release")?;
    let mut expected = BTreeSet::new();
    let mut scriptless = BTreeSet::new();
    for (w, h) in [(390, 844), (1440, 1000)] {
        for theme in ["light", "dark"] {
            for (name, title) in [("index", val(intro, "title")?), ("glossary", "Glossary")] {
                scriptless.insert((w, theme.to_owned(), format!("{name}.html")));
                for rel in [
                    format!("pages/{w}-{theme}/auxiliary/{name}.png"),
                    format!("pages/{w}-{theme}/scriptless/{name}-noscript.png"),
                ] {
                    expected.insert((
                        rel,
                        format!("{name}.html"),
                        w,
                        h,
                        theme.to_owned(),
                        title.to_owned(),
                    ));
                }
            }
        }
    }
    let terms = m["auxiliary"]
        .as_array()
        .context("no auxiliaries")?
        .iter()
        .find(|a| a["key"] == "glossary")
        .and_then(|a| a["term_count"].as_u64())
        .context("no glossary term count")?;
    for r in b["no_script"]
        .as_array()
        .context("no scriptless opening proofs")?
    {
        let w = r["width"].as_u64().context("no width")?;
        let theme = val(r, "theme")?;
        let page = val(r, "page")?;
        let h = if w == 390 { 844. } else { 1000. };
        let (paper, ink) = if theme == "dark" {
            ("rgb(27, 30, 30)", "rgb(234, 233, 223)")
        } else {
            ("rgb(250, 248, 245)", "rgb(28, 27, 24)")
        };
        ensure!(
            scriptless.remove(&(w, theme.into(), page.into()))
                && fits_width(r, w)
                && r["paper"] == paper
                && r["ink"] == ink
                && r["h1_top"]
                    .as_f64()
                    .zip(r["h1_bottom"].as_f64())
                    .is_some_and(|(top, bottom)| top >= 0. && top < bottom && bottom < h),
            "missing/incorrect scriptless opening: {r}"
        );
        if page == "glossary.html" {
            ensure!(
                r["terms"] == terms
                    && r["first_definition"]
                        .as_f64()
                        .is_some_and(|y| y >= 0. && y < h - 30.),
                "scriptless glossary hides the definitions"
            );
        }
        if w == 390 {
            ensure!(
                r["native_jumps"] == serde_json::json!(["chapter-rail", "section-rail"]),
                "scriptless rail links did not navigate"
            );
        }
    }
    ensure!(
        scriptless.is_empty(),
        "missing scriptless route, width or theme"
    );
    for s in sm["captures"].as_array().context("no auxiliary screens")? {
        let page = val(s, "page")?;
        ensure!(
            s["pageSha256"] == m["files"][page]["sha256"]
                && s["pageSha256"].is_string()
                && expected.remove(&(
                    val(s, "file")?.into(),
                    page.into(),
                    s["pixels"]["w"].as_u64().context("no width")?,
                    s["pixels"]["h"].as_u64().context("no height")?,
                    val(s, "theme")?.into(),
                    val(&s["subject"], "title")?.into()
                )),
            "unexpected, repeated or stale auxiliary screenshot"
        );
    }
    ensure!(expected.is_empty(), "missing auxiliary screenshot");
    Ok(())
}
fn fits_width(row: &Value, w: u64) -> bool {
    row["client_width"]
        .as_f64()
        .zip(row["content_width"].as_f64())
        .is_some_and(|(v, c)| v > 0. && v <= w as f64 && c >= v - 1. && c <= v + 1.)
}
pub fn frames(m: &Value, ch: &str, r: &Value) -> Result<()> {
    let pages = m["pages"].as_array().context("no release pages")?;
    let entry = pages
        .iter()
        .find(|p| p["key"] == m["entry"])
        .context("no entry")?;
    let selected = pages
        .iter()
        .filter(|p| p["chapter_id"] == ch)
        .collect::<Vec<_>>();
    ensure!(
        !selected.is_empty()
            && r["schema"] == 1
            && r["status"] == "pass"
            && r["stage"] == "release"
            && r["chapter_id"] == ch
            && r["fingerprint"] == m["fingerprint"]
            && r["figure_source"].is_string()
            && r["figure_source"] == m["figure_sources"][ch],
        "{ch}: missing, stale or non-release frame verification"
    );
    let fig = |p: &Value| -> Result<BTreeSet<String>> {
        p["figures"]
            .as_array()
            .context("no figures")?
            .iter()
            .map(|f| Ok(val(f, "id")?.to_owned()))
            .collect()
    };
    let mut render = BTreeMap::new();
    let mut no_script = BTreeMap::new();
    let mut opaque = BTreeMap::new();
    for w in [390u64, 1440] {
        let mut op = BTreeMap::new();
        for p in &selected {
            let figs = fig(p)?;
            render.insert((w, val(p, "href")?), figs.len());
            for theme in ["light", "dark"] {
                no_script.insert((w, val(p, "href")?, theme), figs.clone());
            }
            op.insert(val(p, "key")?.to_owned(), figs.len());
        }
        let ef = fig(entry)?;
        render.insert((w, "index.html"), ef.len());
        for theme in ["light", "dark"] {
            no_script.insert((w, "index.html", theme), ef.clone());
        }
        opaque.insert(w, op);
    }
    for row in r["rows"].as_array().context("no frame rows")? {
        let w = row["width"].as_u64().context("no frame width")?;
        if let Some(collection) = row.get("opaque") {
            let mut need = opaque.remove(&w).context("unexpected opaque width")?;
            for v in collection.as_array().context("no opaque routes")? {
                let n = need
                    .remove(val(v, "key")?)
                    .context("wrong/duplicate opaque route")?;
                ensure!(
                    v["proof"]["figures"] == n
                        && v["proof"]["blocks"].as_u64().is_some_and(|b| b > 0),
                    "incomplete opaque route proof"
                );
            }
            ensure!(need.is_empty(), "missing opaque route");
        } else {
            let href = val(row, "route")?;
            if let Some(live) = row.get("fidelity") {
                let n = render
                    .remove(&(w, href))
                    .context("unexpected native route/width")?;
                ensure!(
                    live["figures"] == n && live["blocks"].as_u64().is_some_and(|b| b > 0),
                    "incomplete native fidelity"
                );
            } else {
                let still = &row["no_script"];
                let theme = val(still, "theme")?;
                let mut ids = no_script
                    .remove(&(w, href, theme))
                    .context("unexpected no-script route, width or theme")?;
                let (paper, ink) = if theme == "dark" {
                    ("rgb(27, 30, 30)", "rgb(234, 233, 223)")
                } else {
                    ("rgb(250, 248, 245)", "rgb(28, 27, 24)")
                };
                ensure!(
                    still["paper"] == paper
                        && still["ink"] == ink
                        && fits_width(still, w)
                        && still["h1_top"].as_f64().is_some_and(|y| (0.0..if w == 390 {
                            784.
                        } else {
                            940.
                        })
                            .contains(&y)),
                    "{href}: no-script first screen did not show the article and system theme"
                );
                ensure!(
                    still["figures"] == ids.len(),
                    "wrong no-script figure count"
                );
                for p in still["painted"]
                    .as_array()
                    .context("no rendered no-script frames")?
                {
                    ensure!(
                        p[0].as_str().is_some_and(|id| ids.remove(id))
                            && p[1].as_f64().is_some_and(|v| v > 0.)
                            && p[2].as_f64().is_some_and(|v| v > 0.),
                        "incorrect still frame"
                    );
                }
                ensure!(ids.is_empty(), "missing no-script figure");
            }
        }
    }
    ensure!(
        render.is_empty() && no_script.is_empty() && opaque.is_empty(),
        "{ch}: missing actual native/no-script/opaque view"
    );
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn no_script_and_opaque_are_independent() {
        let m = json!({"entry":"c/index","pages":[{"chapter_id":"c","key":"c/index","href":"c/index.html","figures":[{"id":"1.1"}]}],"figure_sources":{"c":"S"},"fingerprint":"F"});
        let mut rows = vec![];
        for w in [390, 1440] {
            for f in ["c/index.html", "index.html"] {
                rows.push(json!({"width":w,"route":f,"fidelity":{"figures":1,"blocks":10}}));
                for (theme, paper, ink) in [
                    ("light", "rgb(250, 248, 245)", "rgb(28, 27, 24)"),
                    ("dark", "rgb(27, 30, 30)", "rgb(234, 233, 223)"),
                ] {
                    rows.push(json!({"width":w,"route":f,"no_script":{"theme":theme,"paper":paper,"ink":ink,"h1_top":100.,"client_width":w-15,"content_width":w-15,"figures":1,"painted":[["1.1",40,30]]}}));
                }
            }
            rows.push(
                json!({"width":w,"opaque":[{"key":"c/index","proof":{"figures":1,"blocks":10}}]}),
            );
        }
        let r = json!({"rows":rows,"schema":1,"status":"pass","stage":"release","chapter_id":"c","figure_source":"S","fingerprint":"F"});
        assert!(frames(&m, "c", &r).is_ok());
        let mut bad = r.clone();
        bad["rows"][1]["no_script"]["painted"] = json!([]);
        assert!(frames(&m, "c", &bad).is_err());
        let mut bad = r.clone();
        bad["rows"][2]["no_script"]["paper"] = json!("rgb(250, 248, 245)");
        assert!(frames(&m, "c", &bad).is_err());
        let mut bad = r.clone();
        bad["rows"][1]["no_script"]["h1_top"] = json!(907.);
        assert!(frames(&m, "c", &bad).is_err());
        let mut bad = r.clone();
        bad["rows"][1]["no_script"]["content_width"] = json!(396.);
        assert!(frames(&m, "c", &bad).is_err());
        let mut bad = r;
        bad["rows"][6]["opaque"] = json!([]);
        assert!(frames(&m, "c", &bad).is_err());
    }
}
