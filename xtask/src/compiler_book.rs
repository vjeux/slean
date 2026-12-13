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
        "Inside the Lean compiler",
        "Introduction",
        "What survives when you erase the proof?",
        "The compiled body of bump can still run. The theorem's statement and proof belong to a different product: an environment or artifact that another checker can use.",
    ),
    ch(
        "objects",
        "Objects in memory",
        "Objects in memory",
        "Does a borrow require copying the array?",
        "No. A borrow that ends before the mutation is not another owner. An old array that must still be observable after the push is a different matter: its length and data cannot be overwritten.",
    ),
    ch(
        "syntax",
        "From text to syntax",
        "Text and syntax",
        "Would fresh spelling alone make a macro hygienic?",
        "It might avoid one collision, not all of them. Scope information distinguishes inserted identifiers from introduced ones even when both print as n.",
    ),
    ch(
        "environment",
        "Environments and modules",
        "Environments and modules",
        "Can an editor undo a declaration by deleting the name from a global table?",
        "Not in general. A command can also install notation, change open scopes, or register an instance. Keeping the previous environment and command state restores these together.",
    ),
    ch(
        "elaboration",
        "Elaborating a term",
        "Elaboration",
        "When is a failed assignment not a type mismatch?",
        "Two values can have the same type while one mentions a binder unavailable where the hole was created. Filling the hole with it would let a local variable escape.",
    ),
    ch(
        "search",
        "Finding a proof",
        "Proof search",
        "Does doubling the heartbeat budget change the logic?",
        "No. It can change which searches finish. A timeout is not a proof of falsehood, and a candidate found with a larger budget must still have the requested type.",
    ),
    ch(
        "kernel",
        "The trusted core",
        "The trusted core",
        "Why not remove the unused middle slot altogether?",
        "A de Bruijn index is a distance, not a name. Preserving the position while dropping the unnecessary captured value keeps later lookups meaningful.",
    ),
    ch(
        "execution",
        "Compiling and running Lean",
        "Compilation and execution",
        "Could a different backend make a correct proof invalid?",
        "Ordinary proof checking does not run the compiled implementation of bump. A backend must nevertheless preserve executable behavior. Facilities that explicitly trust native evaluation make a different trust choice.",
    ),
    ch(
        "storage",
        "Artifacts on disk",
        "Artifacts on disk",
        "If two files disagree about object numbers, can they share a delta?",
        "Not merely because they contain similar declarations. The delta's references mean something only in the numbering of its named base. A mismatched base must be rejected.",
    ),
    ch(
        "workbench",
        "A compiler at project scale",
        "Whole-project tooling",
        "Which result should be saved for the next reader?",
        "It depends on the reader: a build needs artifacts and traces, an editor needs positioned command and proof states, and an independent checker needs declarations and proof terms. None of these objects is a substitute for all of the others.",
    ),
];
struct Plate(usize, &'static str, &'static str);
const PLATES: &[Plate] = &[
    Plate(0, "pipeline", "The life of a declaration"),
    Plate(1, "owners", "The owner that changed a push"),
    Plate(2, "parse", "Which operator gets the next operand?"),
    Plate(2, "hygiene", "Two letters, two binders"),
    Plate(3, "names", "Two ways to index a name"),
    Plate(3, "imports", "When an imported index comes to life"),
    Plate(4, "unify", "What may fill the hole?"),
    Plate(4, "whnf", "Reduce only what is needed"),
    Plate(5, "search", "An index hit is not an answer"),
    Plate(6, "closure", "Which slots does a closure read?"),
    Plate(6, "workers", "When a checker must forget"),
    Plate(7, "borrow", "A borrowed head and an owned cell"),
    Plate(7, "backends", "Four routes to a running function"),
    Plate(8, "store", "One graph, three representations"),
    Plate(8, "refcode", "Predicting the next child"),
    Plate(9, "dag", "One prerequisite, two importers"),
    Plate(9, "branches", "A proof state with two futures"),
    Plate(9, "replay", "Check an old term in today's environment"),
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
fn named_sections(html: &str, slug: &str) -> (String, Vec<(String, String)>) {
    let mut result = String::new();
    let mut tail = html;
    let mut sections = Vec::new();
    while let Some(n) = tail.find("<h2>") {
        result.push_str(&tail[..n]);
        let (label, after) = tail[n + 4..]
            .split_once("</h2>")
            .expect("end of section title");
        let id = format!(
            "{slug}--{}",
            label
                .to_lowercase()
                .split(|c: char| !c.is_ascii_alphanumeric())
                .filter(|s| !s.is_empty())
                .collect::<Vec<_>>()
                .join("-")
        );
        write!(result, "<h2 id=\"{id}\">{label}</h2>").unwrap();
        sections.push((id, label.to_owned()));
        tail = after;
    }
    result.push_str(tail);
    (result, sections)
}
fn fig_index() -> String {
    let mut s = String::from(
        "<section class=\"figure-index\"><h2 id=\"figure-index\">Index of figures</h2><p class=\"index-intro\">Follow a particular mechanism through the book, or compare two implementations side by side.</p><dl>",
    );
    for (i, c) in BOOK.iter().enumerate() {
        write!(s, "<dt>{} · {}</dt><dd>", folio(i), c.short).unwrap();
        for (_, Plate(_, id, title)) in PLATES.iter().filter(|p| p.0 == i).enumerate() {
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
        .replace("§CSS§", &read("book.css")?)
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
    for (i, c) in BOOK.iter().enumerate() {
        let body = read(&format!("{i:02}.html"))?;
        let (mut b, mut sections) = named_sections(&body, c.slug);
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
            b = b.replace("<!--figure-index-->", &fig_index());
            sections.push(("figure-index".into(), "Index of figures".into()));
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
        let sec = sections
            .iter()
            .map(|(id, name)| format!("<a href=\"{}#{id}\">{name}</a>", file(i)))
            .collect::<String>();
        locals.push(sec);
        articles.push(format!("<article data-chapter=\"{}\"><header><p class=\"folio\">{}</p><h1 tabindex=\"-1\">{}</h1></header><div class=\"chapter-body\">{b}</div>{}</article>",c.slug,folio(i),c.title,pager(i)));
    }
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
