//! Narrow, declarative frame vocabulary. Unfamiliar elements/references fail closed rather than
//! silently becoming executable or fetching assets when pasted into another folio.
use anyhow::{Result, ensure};
use scraper::{Html, Selector};
use std::collections::BTreeSet;
const TAGS: &str = "svg g title desc rect line circle ellipse path polyline polygon text tspan defs marker pattern linearGradient radialGradient stop clipPath mask use symbol div p span small strong em b i code figure figcaption ul ol li dl dt dd";
const ATTRS: &str = "xmlns viewBox preserveAspectRatio role id class style x y x1 y1 x2 y2 dx dy cx cy r rx ry d points width height fill stroke color fill-opacity stroke-opacity opacity fill-rule clip-rule stroke-width stroke-dasharray stroke-dashoffset stroke-linecap stroke-linejoin font-size font-family font-style font-weight text-anchor dominant-baseline alignment-baseline letter-spacing transform vector-effect patternUnits patternContentUnits patternTransform markerUnits markerWidth markerHeight refX refY orient offset stop-color stop-opacity gradientUnits gradientTransform clip-path clipPathUnits mask marker-start marker-mid marker-end href";
fn idword(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"-_:.".contains(&c))
}
pub fn validate(markup: &str) -> Result<()> {
    let tree = Html::parse_fragment(markup);
    let all = Selector::parse("*").unwrap();
    let mut ids = BTreeSet::new();
    let mut refs = Vec::new();
    let mut svg = 0;
    for e in tree.select(&all) {
        let tag = e.value().name();
        if tag == "html" {
            continue;
        }
        ensure!(
            TAGS.split_whitespace().any(|x| x == tag),
            "unsupported frame element {tag}"
        );
        if tag == "svg" {
            svg += 1;
        }
        for (k, v) in e.value().attrs() {
            ensure!(
                ATTRS.split_whitespace().any(|x| x == k)
                    || k.starts_with("aria-")
                    || k.starts_with("data-"),
                "unsupported frame attribute {k}"
            );
            ensure!(
                !k.starts_with("data-act") && k != "data-word",
                "live action in static frame"
            );
            match k {
                "id" => ensure!(idword(v) && ids.insert(v), "bad/duplicate frame id"),
                "href" => {
                    ensure!(
                        tag == "use" && v.starts_with('#'),
                        "only same-drawing use allowed"
                    );
                    refs.push(v[1..].to_owned());
                }
                "aria-labelledby" | "aria-describedby" => {
                    refs.extend(v.split_whitespace().map(str::to_owned))
                }
                "role" => ensure!(
                    !matches!(
                        v,
                        "button" | "slider" | "tab" | "checkbox" | "radio" | "switch"
                    ),
                    "interactive role in still frame"
                ),
                "style" => {
                    for decl in v.split(';').filter(|s| !s.trim().is_empty()) {
                        let (key, _) = decl
                            .split_once(':')
                            .ok_or_else(|| anyhow::anyhow!("bad inline style"))?;
                        ensure!(
                            matches!(
                                key.trim(),
                                "fill"
                                    | "stroke"
                                    | "stroke-width"
                                    | "opacity"
                                    | "color"
                                    | "font-size"
                                    | "font-family"
                                    | "font-weight"
                                    | "font-style"
                                    | "text-anchor"
                                    | "display"
                                    | "width"
                                    | "height"
                                    | "max-width"
                                    | "min-width"
                                    | "margin"
                                    | "transform"
                                    | "transform-origin"
                                    | "transition"
                                    | "background-color"
                                    | "border-color"
                                    | "overflow"
                            ),
                            "unsupported frame inline style: {key}"
                        );
                    }
                }
                _ => {}
            }
            if k == "style"
                || matches!(
                    k,
                    "fill"
                        | "stroke"
                        | "filter"
                        | "mask"
                        | "clip-path"
                        | "marker-end"
                        | "marker-start"
                        | "marker-mid"
                        | "color"
                )
            {
                let mut value = v.to_ascii_lowercase();
                ensure!(
                    !value.contains(['\\', '<', '>', '@'])
                        && !value.contains("/*")
                        && !value.contains("://")
                        && !value.contains("data:")
                        && !value.contains("image("),
                    "nonlocal paint/style"
                );
                while let Some(i) = value.find("url(") {
                    let end = value[i + 4..]
                        .find(')')
                        .ok_or_else(|| anyhow::anyhow!("malformed paint reference"))?
                        + i
                        + 4;
                    let orig = v[i + 4..end].trim().trim_matches(['\'', '"']);
                    let id = orig
                        .strip_prefix('#')
                        .filter(|s| idword(s))
                        .ok_or_else(|| anyhow::anyhow!("nonlocal paint reference"))?;
                    refs.push(id.to_string());
                    value.replace_range(i..end + 1, &" ".repeat(end + 1 - i));
                }
            }
        }
    }
    ensure!(
        svg > 0 && refs.iter().all(|id| ids.contains(id.as_str())),
        "missing SVG or dangling diagram reference"
    );
    Ok(())
}
pub fn normalized(s: &str) -> String {
    Html::parse_fragment(s).root_element().inner_html()
}
