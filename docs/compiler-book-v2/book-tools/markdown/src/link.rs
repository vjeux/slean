//! Book URI policy. Local hrefs are logical routes, never filesystem lookups.
use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use std::fmt::Write;

pub const ROOT_TOKEN: &str = "__BOOK_ROOT__";
pub fn component(s: &str) -> bool {
    !s.is_empty()
        && s.as_bytes()[0].is_ascii_alphanumeric()
        && s.bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'-' | b'_'))
}
pub fn chapter_id(s: &str) -> bool {
    s.split_once('-').is_some_and(|(n, name)| {
        n.len() >= 2 && n.bytes().all(|b| b.is_ascii_digit()) && component(name)
    })
}
pub fn canonical(s: &str) -> &str {
    match s {
        "07-compiler" => "07-execution",
        "08-formats" => "08-storage",
        "09-builds" => "09-workbench",
        _ => s,
    }
}
#[derive(Debug, Clone, Default, PartialEq, Serialize)]
pub struct Attrs {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub href: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rel: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub book_page: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub citation: Option<String>,
}
pub fn resolve(dst: &str, title: Option<&str>, chapter: &str, sources: bool) -> Result<Attrs> {
    ensure!(
        !dst.is_empty()
            && !dst
                .chars()
                .any(|c| c.is_control() || c == '\\' || c.is_whitespace())
            && !dst.contains(ROOT_TOKEN),
        "invalid link {dst:?}"
    );
    let mut a = Attrs {
        title: title.filter(|s| !s.is_empty()).map(str::to_owned),
        ..Default::default()
    };
    let href = if dst
        .get(..8)
        .is_some_and(|s| s.eq_ignore_ascii_case("https://"))
    {
        let u = url::Url::parse(dst).context("invalid HTTPS link")?;
        ensure!(
            u.scheme() == "https"
                && u.host().is_some()
                && !dst[8..].starts_with('/')
                && u.username().is_empty()
                && u.password().is_none(),
            "invalid HTTPS authority"
        );
        a.target = Some("_blank".into());
        a.rel = Some("noopener".into());
        if sources {
            a.citation = Some("true".into());
        }
        dst.to_owned()
    } else if dst.starts_with('#') {
        dst.to_owned()
    } else {
        let (path, fragment) = dst.split_at(dst.find('#').unwrap_or(dst.len()));
        ensure!(
            !path.starts_with('/') && !path.contains([':', '?', '%']),
            "not a book-page URL: {dst}"
        );
        let mut parts = vec![chapter];
        for part in path.split('/') {
            match part {
                "." => (),
                ".." => {
                    ensure!(parts.pop().is_some(), "URL escapes book root: {dst}");
                }
                "" => bail!("empty book-path segment: {dst}"),
                _ => parts.push(part),
            }
        }
        let [dir, file] = parts.as_slice() else {
            bail!("expected chapter/page, got {dst}")
        };
        let slug = file
            .strip_suffix(".html")
            .or_else(|| file.strip_suffix(".md"))
            .context("book page needs .md or .html extension")?;
        ensure!(
            chapter_id(dir) && component(slug),
            "invalid book page {dst:?}"
        );
        let route = format!("{}/{slug}", canonical(dir));
        a.book_page = Some(route.clone());
        format!("{ROOT_TOKEN}{route}.html{fragment}")
    };
    a.href = Some(href);
    Ok(a)
}
impl Attrs {
    pub fn html(&self) -> String {
        let mut out = String::from("<a");
        for (name, value) in [
            ("href", &self.href),
            ("title", &self.title),
            ("data-book-page", &self.book_page),
            ("target", &self.target),
            ("rel", &self.rel),
            ("data-citation", &self.citation),
        ] {
            if let Some(value) = value {
                write!(out, " {name}=\"{}\"", escape(value)).unwrap();
            }
        }
        out.push('>');
        out
    }
}
fn escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('"', "&quot;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}
