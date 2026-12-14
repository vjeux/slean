//! Real Chromium positive and negative controls. Fixture runs never use or modify
//! release html. Each invocation gets a new temporary directory inside target/.
use super::*;
mod ux;
use book::href_from;
const P: [(&str, &str, u32); 4] = [
    ("08-storage/index", "What an import file remembers", 8),
    ("08-storage/01-layout", "Offsets from a mapped base", 8),
    ("09-workbench/index", "A build with nothing to do", 9),
    ("09-workbench/01-layout", "The shape of a build trace", 9),
];
const URL: &str = "https://example.org/lean/reference";
const LABEL: &str = "Object layout reference";
fn markup(i: usize, from: &str) -> String {
    let (k, title, chapter) = P[i];
    let mut side = String::from("<nav id='chapter-nav'>");
    for ch in [8, 9] {
        side += &format!(
            "<details {}><summary>Chapter {ch}</summary><ol>",
            if ch == chapter { "open" } else { "" }
        );
        for (j, (key, t, _)) in P.iter().enumerate().filter(|(_, p)| p.2 == ch) {
            side += &format!(
                "<li><a data-book-page='{key}' href='{}' {}><span data-nav-title>{t}</span></a></li>",
                href_from(from, &format!("{key}.html")),
                if i == j { "aria-current='page'" } else { "" }
            )
        }
        side += "</ol></details>"
    }
    side += "<p>Not yet published: execution</p></nav>";
    let mut pager = "<nav id='pager'>".to_string();
    for (dir, j) in [
        ("Previous", i.checked_sub(1)),
        ("Next", (i + 1 < P.len()).then_some(i + 1)),
    ] {
        if let Some(j) = j {
            let (key, t, _) = P[j];
            pager += &format!(
                "<a data-book-page='{key}' href='{}'><small>{dir}</small><span>{t}</span></a>",
                href_from(from, &format!("{key}.html"))
            )
        }
    }
    pager += "</nav>";
    format!(
        "<header><button id='theme-toggle'>Appearance</button><button id='chapters-toggle' aria-expanded='false'>Contents</button><button id='sections-toggle' aria-expanded='false'>On this page</button></header><aside>{side}</aside><main><article id='reader-article' data-page='{k}'><h1>{title}</h1><h2 tabindex='-1' id='example'>A worked example</h2><p>Keep a reference to the original value and compare the two tables. The stored offset identifies the field within this example, not the title of the chapter.</p><h2 tabindex='-1' id='sources'>Sources</h2><ul><li><a href='{URL}' target='_blank' rel='noopener noreferrer'>{LABEL}</a></li></ul></article>{pager}</main><nav id='section-nav'><a href='#example'>A worked example</a><a href='#sources'>Sources</a></nav>"
    )
}
fn file(i: usize, from: &str) -> String {
    let archive = P
        .iter()
        .enumerate()
        .map(|(j, p)| {
            format!(
                "<template data-key='{}'>{}</template>",
                p.0,
                markup(j, &format!("{}.html", p.0))
            )
        })
        .collect::<String>();
    format!(
        "<!doctype html><html lang='en' data-theme='light'><meta charset='utf-8'><title>{}</title><style>{}</style><body><div id='shell'>{}</div>{archive}<script>{}</script></body></html>",
        P[i].1,
        r#"*{box-sizing:border-box}body{background:#fafafe;color:#15202b;font:18px/1.4 serif;margin:15px}html[data-theme=dark] body{background:#192229;color:#eef2f5}a{color:inherit}header{position:sticky;top:0;background:inherit;z-index:2}h2{scroll-margin-top:60px}a,button,summary{padding:4px;display:inline-block}main{max-width:750px;margin:15px auto}#pager a span{display:block}#section-nav{position:absolute;right:15px;top:70px}#shell{padding-bottom:90vh}#chapters-toggle,#sections-toggle{display:none}@media(max-width:700px){#chapters-toggle,#sections-toggle{display:inline-block}#section-nav,#chapter-nav{display:none}#section-nav.on,#chapter-nav.on{display:block;position:fixed;top:50px;left:15px;right:15px;background:#596c78;color:white;z-index:1}}"#,
        markup(i, from),
        r#"document.addEventListener('click',e=>{const b=e.target.closest('button');if(b){if(b.id==='theme-toggle'){document.documentElement.dataset.theme=document.documentElement.dataset.theme==='dark'?'light':'dark';return}const rail=document.querySelector(b.id==='chapters-toggle'?'#chapter-nav':'#section-nav');b.setAttribute('aria-expanded',String(rail.classList.toggle('on')));return}const a=e.target.closest('a');if(!a)return;const key=a.dataset.bookPage;if(key&&self!==top){e.preventDefault();const t=[...document.querySelectorAll('template')].find(t=>t.dataset.key===key);document.querySelector('#shell').replaceChildren(t.content.cloneNode(true));scrollTo(0,0);return}const href=a.getAttribute('href');if(href.startsWith('#')){e.preventDefault();for(const n of document.querySelectorAll('.on'))n.classList.remove('on');for(const n of document.querySelectorAll('[aria-expanded]'))n.setAttribute('aria-expanded','false');const el=document.getElementById(href.slice(1));el.focus();el.scrollIntoView();}});"#
    )
}
pub fn test(figures_only: bool) -> R<()> {
    let root = Path::new(WORK).join("target/fixtures").join(format!(
        "{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_millis()
    ));
    let site = root.join("book-site");
    let build = root.join("book-tools/.build");
    fs::create_dir_all(&build)?;
    let mut pages = vec![];
    for (i, (key, t, ch)) in P.iter().enumerate() {
        let href = format!("{key}.html");
        let md = format!(
            "# {t}\n\n## A worked example\n\nKeep a reference.\n\n```rust\nlet pages = 2;\n```\n\n## Sources\n\n- [{LABEL}]({URL})\n"
        );
        let path = root.join("chapters").join(format!("{key}.md"));
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(path, &md)?;
        let p = site.join(&href);
        fs::create_dir_all(p.parent().unwrap())?;
        fs::write(p, ux::add(file(i, &href), i, &href))?;
        pages.push(json!({"key":key,"slug":key.split('/').next_back(),"title":t,"href":href,"chapter":ch,"figures":[],"sha256":digest(md.as_bytes())}));
    }
    fs::write(
        site.join("index.html"),
        ux::add(file(0, "index.html"), 0, "index.html"),
    )?;
    let glossary = ux::glossary("glossary.html");
    fs::create_dir_all(build.join("glossary"))?;
    json_file(
        &build.join("glossary/glossary.json"),
        &json!([{"id":"reference","definition":"A handle that keeps a value alive."}]),
    )?;
    fs::write(site.join("glossary.html"), &glossary)?;
    let manifest = build.join("manifest.json");
    json_file(
        &manifest,
        &json!({"entry":P[0].0,"pages":pages,"auxiliary":{"glossary":{"href":"glossary.html","title":"Glossary"}}}),
    )?;
    let fixture_approvals = root.join("book-tools/approved");
    fs::create_dir_all(&fixture_approvals)?;
    fs::create_dir_all(root.join("review"))?;
    for chapter in [8, 9] {
        let related: Vec<_> = pages.iter().filter(|p| p["chapter"] == chapter).collect();
        let chapter_id = related[0]["key"]
            .as_str()
            .unwrap()
            .split('/')
            .next()
            .unwrap();
        let mut hashes = BTreeMap::new();
        let mut links = vec![];
        for p in &related {
            let slug = text(&p["slug"])?;
            hashes.insert(slug.clone(), p["sha256"].clone());
            links.push(json!({"page":format!("{slug}.md"),"in_sources":true,"destination":URL}));
            let g = build
                .join("fragments")
                .join(format!("{}.expected.json", text(&p["key"])?));
            fs::create_dir_all(g.parent().unwrap())?;
            json_file(
                &g,
                &json!({"fixtureOnly":true,"version":2,"source_sha256":p["sha256"],"annotations":[{"attribute":"data-callout","value":"invariant"}],"blocks":ux::blocks(&p["title"]),"source_links":[{"source_lines":[13,13],"label":LABEL,"href":URL}]}),
            )?;
        }
        let rel = format!("review/fixture-{chapter}.json");
        json_file(
            &root.join(&rel),
            &json!({"fixtureOnly":true,"chapter":chapter_id,"source_hashes":hashes,"status":"pass","links":links}),
        )?;
        json_file(
            &fixture_approvals.join(format!("{chapter_id}.json")),
            &json!({"fixtureOnly":true,"source_dir":chapter_id,"sources_receipt":rel,"link_receipt_sha256":digest(&fs::read(root.join(&rel))?)}),
        )?;
    }
    if !figures_only {
        run(&site, &manifest, Some(8), &root.join("book-site-qa/valid"))?;
    }
    let book = Book::load(&site, &manifest)?;
    let q = Qa {
        b: Driver::start(&Path::new(WORK).join("target/browser-private"))?,
        site: site.clone(),
        book,
        chapter: 8,
        out: root.join("negative"),
        rows: vec![],
        fail: vec![],
        shots: vec![],
        alt: None,
        trace: vec![],
        request_count: 0,
    };
    let mut checks = vec![];
    q.b.viewport(1440)?;
    let from = "08-storage/01-layout.html";
    let path = site.join(from);
    let baseline = fs::read_to_string(&path)?;
    for (name, a, b, needle) in [
        (
            "sidebar topic alias",
            "<span data-nav-title>Offsets from a mapped base</span>",
            "<span data-nav-title>01-layout</span>",
            "sidebar label",
        ),
        (
            "footer topic alias",
            "<small>Next</small><span>A build with nothing to do</span>",
            "<small>Next</small><span>Workbench</span>",
            "footer label",
        ),
        (
            "same-slug collision",
            "data-book-page='09-workbench/01-layout' href='../09-workbench/01-layout.html'",
            "data-book-page='09-workbench/01-layout' href='01-layout.html'",
            "canonical href mismatch",
        ),
        (
            "Sources wrong URL",
            "href='https://example.org/lean/reference'",
            "href='https://example.org/different'",
            "source href/text mismatch",
        ),
        (
            "Sources missing noopener",
            "rel='noopener noreferrer'",
            "rel='noreferrer'",
            "source anchor",
        ),
        (
            "Sources label changed",
            ">Object layout reference</a>",
            ">Wrong label</a>",
            "source href/text mismatch",
        ),
    ] {
        ensure(
            baseline.contains(a),
            format!("mutation selector absent: {name}"),
        )?;
        fs::write(&path, baseline.replacen(a, b, 1))?;
        q.open(1, "")?;
        let err = nav::audit(&q, 1, from, &nav::snapshot(&q)?, 1440)
            .expect_err("negative fixture accepted")
            .to_string();
        ensure(
            err.contains(needle),
            format!("{name} failed for wrong reason: {err}"),
        )?;
        checks.push(json!({"case":name,"detected":err}));
    }
    for (case, a, b, needle) in [
        (
            "missing stage",
            "data-stage-chapter='1'",
            "data-missing-stage='1'",
            "stages",
        ),
        (
            "generic listing label",
            ">slean (Rust)</div>",
            ">Listing</div>",
            "listing provenance",
        ),
        (
            "code whitespace drift",
            "let pages = 2;",
            "let pages  = 2;",
            "exact pre text mismatch",
        ),
        (
            "unreviewed term",
            "data-glossary-term='reference'",
            "data-glossary-term='invented'",
            "unreviewed",
        ),
        (
            "callout no longer muted",
            "data-variant='muted'",
            "data-variant='alert'",
            "named note/card",
        ),
    ] {
        ensure(
            baseline.contains(a),
            format!("missing fixture mutation {case}"),
        )?;
        fs::write(&path, baseline.replacen(a, b, 1))?;
        q.open(1, "")?;
        let error = reader::inspect(&q, 1, from)
            .expect_err("reader regression accepted")
            .to_string();
        ensure(
            error.contains(needle),
            format!("{case} failed for wrong reason: {error}"),
        )?;
        checks.push(json!({"case":case,"detected":error}));
    }
    fs::write(&path, &baseline)?;
    ensure(
        figures::unregistered("99.999").is_err(),
        "unregistered oracle accepted",
    )?;
    let mut q = q;
    checks.extend(figures::fixture_controls(&mut q)?);
    let isolated = figures::fixture_components(&mut q)?;
    json_file(
        &root.join("isolated-plate-fixtures.json"),
        &json!({"fixtureOnly":true,"plates":isolated}),
    )?;
    json_file(
        &root.join("negative-controls.json"),
        &json!({"fixtureOnly":true,"controls":checks,"unregisteredFigureRejected":true}),
    )?;
    println!(
        "FIXTURE PASS (not a manuscript or site release): {}",
        root.display()
    );
    Ok(())
}
