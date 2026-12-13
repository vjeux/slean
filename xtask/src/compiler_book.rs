//! Typeset the static compiler book. The source has one copy of each chapter.
//! Every output is an independently openable, network-free entry into the book.
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

pub const USAGE: &str = "  compiler-book [--check]\n      Typeset the offline compiler textbook in website/, or check the committed edition.\n";

struct Chapter {
    slug: &'static str,
    title: &'static str,
    short: &'static str,
    question: &'static str,
    answer: &'static str,
}
const fn ch(
    slug: &'static str,
    title: &'static str,
    short: &'static str,
    question: &'static str,
    answer: &'static str,
) -> Chapter {
    Chapter {
        slug,
        title,
        short,
        question,
        answer,
    }
}
const BOOK: [Chapter; 10] = [
    ch(
        "introduction",
        "Lean 4 compiler architecture",
        "Introduction",
        "Proof erasure",
        "The compiler removes ordinary proofs from executable code. An imported module can still provide the theorem statement. An independent kernel needs the proof term to check that statement.",
    ),
    ch(
        "objects",
        "Object representation and reference counting",
        "Object memory",
        "Array ownership",
        "A borrow does not increase the reference count. If another owner retains the original array, an update must preserve its contents for that owner.",
    ),
    ch(
        "syntax",
        "Parsing and macro expansion",
        "Parsing and macros",
        "Identifiers in a macro expansion",
        "An identifier from the caller retains its original scope. A macro scope distinguishes that identifier from a binder that the macro introduces.",
    ),
    ch(
        "environment",
        "Environments and module imports",
        "Environments and imports",
        "State before a command",
        "A command can add a declaration, install notation, or register an instance. An editor can restore the environment and command state from before the command.",
    ),
    ch(
        "elaboration",
        "Elaboration and metavariables",
        "Elaboration",
        "Scope of a metavariable",
        "An assignment can have the correct type and still fail the scope check. Its value must use only local variables available to the metavariable.",
    ),
    ch(
        "search",
        "Type class resolution and proof search",
        "Proof search",
        "Search limits",
        "A higher heartbeat limit permits more computation. Reaching that limit does not determine whether the statement is true. The kernel must check the resulting proof term.",
    ),
    ch(
        "kernel",
        "Kernel checking and normalization",
        "Kernel checking",
        "Variable indices in a closure",
        "The kernel can replace an unused value with a placeholder. The placeholder preserves the indices of the remaining values in the closure.",
    ),
    ch(
        "execution",
        "Compilation and execution",
        "Compilation and execution",
        "Native evaluation and kernel checking",
        "The kernel can check the proof of bump_zero without executing machine code for bump. A tactic that uses native evaluation can introduce an additional trust requirement.",
    ),
    ch(
        "storage",
        "Module files and pointer-free storage",
        "Module files and storage",
        "Base store for a delta",
        "The delta uses the object identifiers from a specific base store. The decoder must reject a different base store even if it contains similar declarations.",
    ),
    ch(
        "workbench",
        "Project builds and interactive tools",
        "Builds and interactive tools",
        "Data for each operation",
        "Lake uses module outputs and build traces. The editor uses source positions and proof states. The kernel uses declarations and proof terms.",
    ),
];
struct Plate(usize, &'static str, &'static str);
const PLATES: &[Plate] = &[
    Plate(0, "pipeline", "Lean compiler stages"),
    Plate(1, "owners", "Array updates and reference counts"),
    Plate(2, "parse", "Operator precedence in the Pratt parser"),
    Plate(2, "hygiene", "Identifier binding in a macro expansion"),
    Plate(3, "names", "Constant lookup by name"),
    Plate(3, "imports", "Initialization of imported extension states"),
    Plate(4, "unify", "Metavariable assignment checks"),
    Plate(4, "whnf", "Weak head reduction and closure evaluation"),
    Plate(5, "search", "Type class instance selection"),
    Plate(
        6,
        "closure",
        "Closure environment and variable support mask",
    ),
    Plate(6, "workers", "Cache resets for forward references"),
    Plate(7, "borrow", "Borrowing and list cell reuse"),
    Plate(7, "backends", "Execution backends"),
    Plate(8, "store", "Stored graphs and mapped regions"),
    Plate(8, "refcode", "Child reference encoding"),
    Plate(9, "dag", "Module dependencies and worker processes"),
    Plate(9, "branches", "Independent tactics on a proof snapshot"),
    Plate(9, "replay", "Kernel checking of a cached proof term"),
];
#[derive(Deserialize)]
struct Preview {
    svg: String,
    steps: Vec<(String, String)>,
}

fn read(name: &str) -> Result<String, String> {
    fs::read_to_string(Path::new("book-src").join(name))
        .map_err(|e| format!("book-src/{name}: {e}"))
}
fn esc(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}
fn file(i: usize) -> String {
    if i == 0 {
        "index.html".into()
    } else {
        format!("{}.html", BOOK[i].slug)
    }
}
fn number(i: usize) -> String {
    if i == 0 {
        "·".into()
    } else {
        format!("{i:02}")
    }
}
fn folio(i: usize) -> String {
    if i == 0 {
        "Introduction".into()
    } else {
        format!("Chapter {i}")
    }
}
fn previews(js: &str) -> Result<BTreeMap<String, Preview>, String> {
    // Exercise every transition while producing first frames. A missing pipe,
    // invalid coordinate or silently empty mode must fail the build, not a page.
    let test = r#"
const out={};
for(const [id,d] of plates){if(d.modes.length<2||!(d.height>0))throw Error(id+': empty comparison');
for(const [m,mode] of d.modes.entries()){if(!mode.name||mode.steps.length<2)throw Error(id+': not a trace');
for(const [s,step] of mode.steps.entries()){if(step.length!==2||!step[0]||!step[1])throw Error(id+': incomplete step');const svg=svgFor(d,s,m);if(!svg.includes('<text')||/NaN|undefined|Infinity|<script|<foreignObject/.test(svg))throw Error(id+': invalid diagram at '+m+'/'+s);}}
out[id]={svg:svgFor(d,0,0),steps:d.modes[0].steps};}process.stdout.write(JSON.stringify(out));"#;
    let mut child = Command::new("node")
        .arg("-")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("node (typesetting diagrams): {e}"))?;
    let mut stdin = child.stdin.take().unwrap();
    stdin
        .write_all(js.as_bytes())
        .and_then(|_| stdin.write_all(test.as_bytes()))
        .map_err(|e| e.to_string())?;
    drop(stdin);
    let o = child.wait_with_output().map_err(|e| e.to_string())?;
    if !o.status.success() {
        return Err(String::from_utf8_lossy(&o.stderr).into_owned());
    }
    serde_json::from_slice(&o.stdout).map_err(|e| format!("diagram inventory: {e}"))
}
fn plate_html(num: &str, id: &str, title: &str, p: &Preview) -> String {
    let mut transcript = String::new();
    for (t, n) in &p.steps {
        write!(transcript, "<li><b>{}.</b> {}</li>", esc(t), esc(n)).unwrap();
    }
    format!(
        r#"<figure class="plate" data-figure="{id}" data-step="0" data-mode="0" id="fig-{id}"><figcaption><span class="fig-no">Figure {num}</span><span class="fig-name">{title}</span></figcaption><div class="diagram">{svg}</div><div class="plate-controls"></div><div class="plate-readout" aria-live="polite" aria-atomic="true"><strong>{first}</strong><span class="progress">Step 1 of {count}</span><p>{note}</p></div><details class="transcript"><summary>Read the steps as text</summary><ol>{transcript}</ol></details></figure>"#,
        svg = p.svg,
        first = esc(&p.steps[0].0),
        note = esc(&p.steps[0].1),
        count = p.steps.len()
    )
}
#[derive(Debug)]
struct Section {
    level: u8,
    id: String,
    label: String,
    implementation: bool,
}

fn named_sections(html: &str, slug: &str) -> Result<(String, Vec<Section>), String> {
    let mut result = String::new();
    let mut tail = html;
    let mut sections: Vec<Section> = Vec::new();
    let mut implementation = false;
    loop {
        let next = [(2u8, "<h2>"), (3, "<h3>")]
            .into_iter()
            .filter_map(|(l, tag)| tail.find(tag).map(|n| (n, l)))
            .min();
        let Some((n, level)) = next else { break };
        result.push_str(&tail[..n]);
        let close = format!("</h{level}>");
        let (title, after) = tail[n + 4..]
            .split_once(&close)
            .ok_or_else(|| format!("{slug} has an unclosed h{level}"))?;
        let title = if title == "Alternative designs" {
            "Design alternatives and trade-offs"
        } else {
            title
        };
        let label = title
            .replace("<code>", "")
            .replace("</code>", "")
            .replace("<em>", "")
            .replace("</em>", "");
        if level == 2 {
            implementation = label == "slean implementation";
        }
        let stem = label
            .to_lowercase()
            .split(|c: char| !c.is_ascii_alphanumeric())
            .filter(|s| !s.is_empty())
            .collect::<Vec<_>>()
            .join("-");
        let id = if slug == "introduction"
            && matches!(stem.as_str(), "implementation-index" | "figure-index")
        {
            stem
        } else {
            format!("{slug}--{stem}")
        };
        if sections.iter().any(|s| s.id == id) {
            return Err(format!("duplicate heading in {slug}: {label}"));
        }
        write!(result, "<h{level} id=\"{id}\">{title}</h{level}>").unwrap();
        sections.push(Section {
            level,
            id,
            label,
            implementation,
        });
        tail = after;
    }
    result.push_str(tail);
    Ok((result, sections))
}

fn section_links(i: usize, sections: &[Section]) -> String {
    sections
        .iter()
        .map(|s| {
            format!(
                "<a data-heading=\"{}\" href=\"{}#{}\">{}</a>",
                s.level,
                file(i),
                s.id,
                s.label
            )
        })
        .collect()
}

fn implementation_index(chapters: &[Vec<Section>]) -> String {
    let mut s = String::from("<p>Select a chapter to list its implementation details.</p>");
    for (i, secs) in chapters.iter().enumerate() {
        let entries: Vec<_> = secs
            .iter()
            .filter(|s| s.level == 3 && s.implementation)
            .collect();
        write!(
            s,
            "<details><summary><span>{i:02}</span> {}</summary><ul>",
            BOOK[i].short
        )
        .unwrap();
        for part in entries {
            write!(
                s,
                "<li><a href=\"{}#{}\">{}</a></li>",
                file(i),
                part.id,
                part.label
            )
            .unwrap();
        }
        s.push_str("</ul></details>");
    }
    s
}
fn fig_index() -> String {
    let mut s = String::from(
        "<section class=\"figure-index\"><p class=\"index-intro\">Select a figure to inspect its data and compare implementations.</p><dl>",
    );
    for (i, c) in BOOK.iter().enumerate() {
        write!(s, "<dt>{} · {}</dt><dd>", folio(i), c.short).unwrap();
        for Plate(_, id, title) in PLATES.iter().filter(|p| p.0 == i) {
            write!(s, "<a href=\"{}#fig-{id}\">{title}</a>", file(i)).unwrap();
        }
        s.push_str("</dd>");
    }
    s.push_str("</dl></section>");
    s
}
fn pager(i: usize) -> String {
    let mut s = String::from("<nav class=\"pager\" aria-label=\"Chapter navigation\">");
    if i > 0 {
        write!(
            s,
            "<a rel=\"prev\" href=\"{}\"><small>← Previous</small><span>{}</span></a>",
            file(i - 1),
            BOOK[i - 1].short
        )
        .unwrap();
    }
    if i + 1 < BOOK.len() {
        write!(
            s,
            "<a class=\"next\" rel=\"next\" href=\"{}\"><small>Next →</small><span>{}</span></a>",
            file(i + 1),
            BOOK[i + 1].short
        )
        .unwrap();
    } else {
        s.push_str("<a class=\"next\" href=\"index.html#figure-index\"><small>Back to index ↗</small><span>Figures</span></a>");
    }
    s.push_str("</nav>");
    s
}
pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<_> = args.collect();
    let check = match args.as_slice() {
        [] => false,
        [a] if a == "--check" => true,
        _ => return Err(USAGE.into()),
    };
    let core = read("plate-core.js")?;
    let front = read("front-plates.js")?;
    let back = read("back-plates.js")?;
    let project = read("project-plates.js")?;
    let reader = read("reader.js")?;
    let pre = previews(&[&*core, &front, &back, &project].join("\n"))?;
    if pre.len() + 1 != PLATES.len() {
        return Err("registered diagram count does not match the index".into());
    }
    let nav_tpl = read("astryx/nav-item.html")?;
    let callout = read("astryx/callout.html")?;
    let pipeline = read("pipeline.html")?;
    let layout = read("layout.html")?
        .replace("§AXCSS§", &read("astryx/tokens.css")?)
        .replace(
            "§CSS§",
            &[read("book.css")?, read("sections.css")?].join("\n"),
        )
        .replace(
            "§CONTROLS§",
            &read("astryx/controls.html")?.replace("BOOK_OPTIONS", ""),
        )
        .replace("§CORE§", &core)
        .replace("§FRONT§", &front)
        .replace("§BACK§", &back)
        .replace("§WORK§", &project)
        .replace("§READER§", &reader);
    let mut articles = Vec::new();
    let mut locals = Vec::new();
    let mut outlines = Vec::new();
    for (i, c) in BOOK.iter().enumerate() {
        let body = read(&format!("{i:02}.html"))?;
        let body = if body.contains("<!--project-implementation-->") {
            body.replace(
                "<!--project-implementation-->",
                &read("project-implementation.html")?,
            )
        } else {
            body
        };
        let body = body
            .replace(
                "<!--implementation-index-->",
                "<section class=\"method-index\"><h2>Implementation index</h2>§DIRECTORY§</section>",
            )
            .replace(
                "<!--figure-index-->",
                "<h2>Figure index</h2>§ILLUSTRATIONS§",
            );
        let (mut b, sections) = named_sections(&body, c.slug)?;
        for (j, Plate(_, id, title)) in PLATES.iter().filter(|p| p.0 == i).enumerate() {
            let mark = format!("<!--figure:{id}-->");
            if b.matches(&mark).count() != 1 {
                return Err(format!("chapter {i} must have exactly one {mark}"));
            }
            let fig = if *id == "pipeline" {
                pipeline.clone()
            } else {
                plate_html(
                    &format!("{i}.{}", j + 1),
                    id,
                    title,
                    pre.get(*id).ok_or_else(|| format!("missing {id}"))?,
                )
            };
            b = b.replace(&mark, &fig);
        }
        if i == 0 {
            b = b.replace("§ILLUSTRATIONS§", &fig_index());
        }
        let ex = format!(
            "<details class=\"exercise\"><summary>{}</summary>{}</details>",
            c.question,
            callout.replace("BOOK_NOTE", &esc(c.answer))
        );
        let src = "<details class=\"sources\">";
        if !b.contains(src) {
            return Err(format!("missing source notes for chapter {i}"));
        }
        b = b.replacen(src, &format!("{ex}\n{src}"), 1);
        for heading in [
            "Stock Lean 4",
            "Design alternatives and trade-offs",
            "slean implementation",
        ] {
            if !sections.iter().any(|s| s.level == 2 && s.label == heading) {
                return Err(format!("missing section {heading} in {}", c.slug));
            }
        }
        let imp = sections
            .iter()
            .find(|s| s.label == "slean implementation")
            .unwrap();
        if !sections.iter().any(|s| s.level == 3 && s.implementation) {
            return Err(format!("no indexed implementation in {}", c.slug));
        }
        let sec = section_links(i, &sections);
        let inline = format!(
            "<details class=\"inline-contents\"><summary>Chapter sections</summary><nav aria-label=\"Chapter sections\">{sec}</nav></details>"
        );
        let direct = if i == 0 {
            "<a href=\"index.html#implementation-index\">Implementation index</a>".into()
        } else {
            format!(
                "<a href=\"{}#{}\">slean implementation</a><span aria-hidden=\"true\"> · </span><a href=\"index.html#implementation-index\">Implementation index</a>",
                file(i),
                imp.id
            )
        };
        let guide = format!("<div class=\"chapter-tools\"><div>{direct}</div>{inline}</div>");
        locals.push(sec);
        outlines.push(sections);
        articles.push(format!("<article data-chapter=\"{}\"><header><p class=\"folio\">{}</p><h1 tabindex=\"-1\">{}</h1></header>{guide}<div class=\"chapter-body\">{b}</div>{}</article>",c.slug,folio(i),c.title,pager(i)));
    }
    articles[0] = articles[0].replace("§DIRECTORY§", &implementation_index(&outlines));
    if !check {
        fs::create_dir_all("website").map_err(|e| e.to_string())?;
    }
    for (i, c) in BOOK.iter().enumerate() {
        let mut nav = String::new();
        for (j, d) in BOOK.iter().enumerate() {
            let mut item = nav_tpl
                .replace("BOOK_HREF", &file(j))
                .replace("BOOK_SLUG", d.slug)
                .replace("BOOK_NUM", &number(j))
                .replace("BOOK_LABEL", d.short);
            if i == j {
                item = item.replacen("<a ", "<a aria-current=\"page\" ", 1);
            }
            write!(nav, "<li>{}</li>", item.trim()).unwrap();
        }
        let leaves = articles
            .iter()
            .enumerate()
            .filter(|(j, _)| *j != i)
            .map(|(_, x)| x.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        let s = layout
            .replace("§SLUG§", c.slug)
            .replace("§TITLE§", c.title)
            .replace("§NAV§", &nav)
            .replace("§ARTICLE§", &articles[i])
            .replace("§SECTIONS§", &locals[i])
            .replace("§LEAVES§", &leaves);
        let out = Path::new("website").join(file(i));
        if s.contains('§') || s.contains("<!--figure:") {
            return Err(format!("unfilled slot in {}", out.display()));
        }
        if check {
            if fs::read(&out).ok().as_deref() != Some(s.as_bytes()) {
                return Err(format!(
                    "{} is stale; run cargo xtask compiler-book",
                    out.display()
                ));
            }
        } else {
            fs::write(&out, s).map_err(|e| e.to_string())?;
        }
    }
    println!(
        "{} {} folios and {} interactive plates",
        if check { "Verified" } else { "Typeset" },
        BOOK.len(),
        PLATES.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn subsection_links_preserve_hierarchy_and_technical_names() {
        let body = "<h2>Alternative designs</h2><h3>Separate processes</h3><h2>slean implementation</h2><h3>Cache in <code>FileWorker</code></h3>";
        let (text, outline) = named_sections(body, "workbench").unwrap();
        assert_eq!(outline.len(), 4);
        assert!(!outline[1].implementation);
        assert!(outline[3].implementation);
        assert_eq!(outline[3].label, "Cache in FileWorker");
        assert!(text.contains(
            "<h3 id=\"workbench--cache-in-fileworker\">Cache in <code>FileWorker</code></h3>"
        ));
        assert!(
            section_links(9, &outline).contains(
                "data-heading=\"3\" href=\"workbench.html#workbench--cache-in-fileworker\""
            )
        );
        assert!(text.contains("Design alternatives and trade-offs"));
    }

    #[test]
    fn chapter_routes_reject_duplicate_fragments() {
        assert!(named_sections("<h2>Types</h2><h3>types</h3>", "kernel").is_err());
        assert!(named_sections("<h3>Missing end", "syntax").is_err());
    }

    #[test]
    fn book_indexes_have_stable_entry_points() {
        let (_, outline) = named_sections(
            "<h2>Implementation index</h2><h2>Figure index</h2>",
            "introduction",
        )
        .unwrap();
        assert_eq!(outline[0].id, "implementation-index");
        assert_eq!(outline[1].id, "figure-index");
    }
}
