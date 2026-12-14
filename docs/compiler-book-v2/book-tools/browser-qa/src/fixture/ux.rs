//! Only synthetic markup for testing reader features; never used to build the book.
use super::*;
const DEF: &str = "A handle that keeps a value alive.";
const LIB:&str="<script id='folio-library' type='application/json'>{\"glossary\":[{\"id\":\"reference\",\"definition\":\"A handle that keeps a value alive.\"}]}</script>";
fn strip(file: &str, active: usize) -> String {
    let mut s = "<nav id='stage-strip' style='display:flex;gap:4px;font-size:12px'>".to_string();
    for n in 1..=9 {
        if n < 8 {
            s += &format!("<span data-stage-chapter='{n}'>{n}</span>")
        } else {
            let key = if n == 8 { P[0].0 } else { P[2].0 };
            s += &format!(
                "<a data-stage-chapter='{n}' href='{}' {}>{n}</a>",
                href_from(file, &format!("{key}.html")),
                if n == active {
                    "aria-current='step'"
                } else {
                    ""
                }
            )
        }
    }
    s + "</nav>"
}
pub fn add(html: String, i: usize, from: &str) -> String {
    let home = href_from(from, "glossary.html");
    let feature = format!("{}<script>{}</script>", LIB, script());
    html.replacen("</header>",&format!(" <a href='{home}'>Glossary</a></header>{}",strip(from,P[i].2 as usize)),1).replacen("<p>Keep a reference to the original value and compare the two tables. The stored offset identifies the field within this example, not the title of the chapter.</p>",&format!("<div role='note' data-callout='invariant' class='astryx-card' data-variant='muted' data-elevation='none'><strong data-ui>Core invariant</strong><p>Keep a <button data-glossary-term='reference' style='font:inherit;text-decoration:underline dotted;padding:0;border:0;background:transparent;color:inherit'>reference</button>.</p></div><div class='code-frame'><div class='code-bar' data-ui>slean (Rust)</div><pre><code class='language-rust'>let pages = 2;\n</code></pre></div><div data-ui data-glossary-popup role='dialog' hidden style='background:#fff;color:#111;padding:8px;border:1px solid;max-width:92vw;position:fixed;left:2%;top:22%;z-index:10'><span>{DEF}</span> <a href='{home}#reference'>Glossary entry</a></div>"),1).replace("</body>",&format!("{feature}</body>"))
}
fn script() -> &'static str {
    r#"(()=>{let saved,anchor;const t=()=>document.querySelector('[data-glossary-term]'),p=()=>document.querySelector('[data-glossary-popup]');document.addEventListener('pointerover',e=>{if(e.pointerType==='mouse'&&e.target.closest('[data-glossary-term]'))p().hidden=false});document.addEventListener('click',e=>{if(e.target.closest('[data-glossary-term]')){e.stopImmediatePropagation();p().hidden=!p().hidden;t().focus();return}if(e.target.closest('[data-glossary-back]')){e.stopImmediatePropagation();document.getElementById('shell').innerHTML=saved;t().focus();return}const a=e.target.closest('a[href]');if(a&&a.getAttribute('href').includes('glossary.html#')&&self!==top){e.preventDefault();e.stopImmediatePropagation();p().hidden=true;saved=document.getElementById('shell').innerHTML;const strip=document.getElementById('stage-strip').cloneNode(true);strip.querySelector('[aria-current]')?.removeAttribute('aria-current');document.getElementById('shell').innerHTML=strip.outerHTML+'<main><article id=reader-article><h1>Glossary</h1><h2 id=reference tabindex=-1>Reference</h2><p>A handle that keeps a value alive.</p><button data-glossary-back>Back to article</button></article></main>';document.getElementById('reference').focus();}},true);document.addEventListener('keydown',e=>{if(e.key==='Escape'&&p()&&!p().hidden){p().hidden=true;t().focus()}})})();"#
}
pub fn glossary(from: &str) -> String {
    format!("<!doctype html><meta charset='utf-8'><header><a href='glossary.html'>Glossary</a></header>{}<main><article id='reader-article'><h1>Glossary</h1><h2 id='reference'>Reference</h2><p>{DEF}</p></article></main>{LIB}",strip(from,0))
}
pub fn blocks(title: &Value) -> Value {
    json!([{"path":"h1","text":title,"source_lines":[1,1]},{"path":"h2","text":"A worked example","source_lines":[3,3]},{"path":"p","text":"Keep a reference.","source_lines":[5,5]},{"path":"pre","text":"let pages = 2;\n","language":"rust","source_lines":[7,9]},{"path":"h2","text":"Sources","source_lines":[11,11]},{"path":"ul/li","text":LABEL,"source_lines":[13,13]}])
}
