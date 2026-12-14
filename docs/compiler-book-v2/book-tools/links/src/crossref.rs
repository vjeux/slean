//! A Crossref work is bibliographic metadata, not the publisher's article or a full-text GET. Parse only single-record responses. Never use the record's links as requests.
use serde_json::Value;
pub const HOST: &str = "api.crossref.org";
pub fn id(path: &str) -> Option<&str> {
    let doi = path.strip_prefix("/works/")?;
    let (prefix, suffix) = doi.strip_prefix("10.")?.split_once('/')?;
    ((4..=9).contains(&prefix.len())
        && prefix.bytes().all(|c| c.is_ascii_digit())
        && !suffix.is_empty()
        && suffix.len() <= 200
        && suffix
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"._-();:".contains(&c)))
    .then_some(doi)
}
pub fn record(raw: &[u8], doi: &str) -> Result<(String, Option<String>), String> {
    let v: Value =
        serde_json::from_slice(raw).map_err(|_| "not a complete Crossref JSON object")?;
    let m = &v["message"];
    if v["status"] != "ok"
        || v["message-type"] != "work"
        || !m["DOI"]
            .as_str()
            .is_some_and(|s| s.eq_ignore_ascii_case(doi))
    {
        return Err("Crossref record or returned DOI does not match the cited work".into());
    }
    let txt = |p: &Value| {
        p.as_str()
            .filter(|s| !s.trim().is_empty())
            .map(str::to_owned)
    };
    let title = txt(&m["title"][0]).ok_or("missing record title")?;
    let venue = txt(&m["container-title"][0]).ok_or("missing publication venue")?;
    let author = m["author"]
        .as_array()
        .ok_or("missing published authors")?
        .iter()
        .map(|a| {
            txt(&a["family"])
                .or_else(|| txt(&a["name"]))
                .ok_or("author missing a name")
        })
        .collect::<Result<Vec<_>, _>>()?;
    let year = m["issued"]["date-parts"][0][0]
        .as_i64()
        .ok_or("missing publication year")?;
    if author.is_empty() || !(1400..=3000).contains(&year) {
        return Err("incomplete bibliographic identity".into());
    }
    let meta = ["volume", "issue", "page"]
        .iter()
        .filter_map(|k| txt(&m[*k]).map(|s| format!("{k}={s}")))
        .collect::<Vec<_>>()
        .join(", ");
    Ok((
        format!(
            "Crossref bibliographic record (not article access); DOI {doi}; {}; {venue}, {year}; {meta}",
            author.join(", ")
        ),
        Some(title),
    ))
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn bounds() {
        for p in [
            "/works/10.1007/s10990-007-9018-9",
            "/works/10.1007/978-3-642-25379-9_26",
        ] {
            assert!(id(p).is_some())
        }
        for bad in [
            "/works/",
            "/works",
            "/works/10.1007/",
            "/works/10.1007/any/more",
            "/members/123",
            "/works/10.00/a",
            "/works/10.1007/a%2Fb",
        ] {
            assert!(id(bad).is_none())
        }
    }
    #[test]
    fn identity() {
        let mut w = serde_json::json!({"status":"ok","message-type":"work","message":{"DOI":"10.1000/ABC","title":["One paper"],"container-title":["One journal"],"author":[{"family":"Author"}],"issued":{"date-parts":[[2007]]},"page":"1–20"}});
        let read = |x: &Value, d| record(&serde_json::to_vec(x).unwrap(), d);
        assert!(
            read(&w, "10.1000/abc")
                .unwrap()
                .0
                .contains("not article access")
        );
        assert!(read(&w, "10.1000/other").is_err());
        w["message"]["author"] = serde_json::json!([]);
        assert!(read(&w, "10.1000/abc").is_err());
    }
}
