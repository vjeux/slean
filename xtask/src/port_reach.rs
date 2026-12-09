//! `cargo xtask port-reach <Module> <symbol>... [--lean-build <stage1>]`: the functions of a Lean
//! module's compiled C that reach the given functions through the module's own code.
//!
//! A module swapped whole by `export!` keeps its original code for every symbol it does not port,
//! and that code calls the module's own originals: the swap renames the references inside the
//! module's object along with the definitions (xtask/src/stdlib.rs). So a port whose behavior
//! must hold on every path, such as a recording hook, also needs every exported caller that
//! reaches it inside the module ported. This prints those callers (`LEAN_EXPORT` functions; other
//! modules and the interpreter call them by name), each with one path to a target.
//!
//! The C is Lean's own output (stage1/lib/temp/<Module>.c): a definition is a line starting with
//! `LEAN_EXPORT ` or `static ` that ends with `){`, its body runs until those braces close, and
//! a reference is any module-defined identifier in the body. A global initialized by an `_init_`
//! function (a closed term, a closure) leads to that function's references.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::PathBuf;

struct Def {
    exported: bool,
    body: String,
}

/// The definitions of a compiled module: name → (exported, body).
fn definitions(src: &str) -> BTreeMap<String, Def> {
    let mut defs = BTreeMap::new();
    let mut lines = src.lines();
    while let Some(line) = lines.next() {
        let exported = line.starts_with("LEAN_EXPORT ");
        if !(exported || line.starts_with("static ")) || !line.ends_with("){") {
            continue;
        }
        let Some(open) = line.find('(') else { continue };
        let name: String = line[..open]
            .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .next()
            .unwrap_or("")
            .to_string();
        // The body runs until the braces opened by the signature line close.
        let mut body = String::new();
        let mut depth = 1i64;
        for l in lines.by_ref() {
            depth += l.matches('{').count() as i64 - l.matches('}').count() as i64;
            if depth <= 0 {
                break;
            }
            body.push_str(l);
            body.push('\n');
        }
        if !name.is_empty() {
            defs.insert(name, Def { exported, body });
        }
    }
    defs
}

/// The identifiers of `body` (C identifiers: letters, digits and `_`).
fn identifiers(body: &str) -> BTreeSet<&str> {
    body.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|w| w.starts_with("l_") || w.starts_with("lean_") || w.starts_with("_init_"))
        .collect()
}

pub fn run(args: &[String]) -> Result<(), String> {
    let mut lean_build = PathBuf::from("target/lean4/build/release/stage1");
    let mut rest = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--lean-build" {
            lean_build = PathBuf::from(args.get(i + 1).ok_or("--lean-build needs a directory")?);
            i += 2;
            continue;
        }
        rest.push(args[i].clone());
        i += 1;
    }
    let (module, targets) = rest
        .split_first()
        .ok_or("usage: cargo xtask port-reach <Module> <symbol>... [--lean-build <stage1>]")?;
    let path = lean_build
        .join("lib")
        .join("temp")
        .join(format!("{}.c", module.replace('.', "/")));
    let src = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    // Literals and comments blanked, so that braces count only code.
    let defs = definitions(&crate::c_scan::strip_comments(&src));
    // Edges: a function to the module's functions it references, through `_init_` functions of
    // the globals it reads.
    let mut callees: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (name, def) in &defs {
        let mut out = BTreeSet::new();
        for id in identifiers(&def.body) {
            if id == name {
                continue;
            }
            if defs.contains_key(id) {
                out.insert(id);
            }
            let init = format!("_init_{id}");
            if let Some((k, _)) = defs.get_key_value(&init) {
                out.insert(k.as_str());
            }
        }
        callees.insert(name.as_str(), out);
    }
    for t in targets {
        if !defs.contains_key(t) {
            return Err(format!("{t}: not a function of {module}"));
        }
    }
    // Backward search from the targets: `next[f]` is f's next step towards a target.
    let mut callers: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (f, outs) in &callees {
        for g in outs {
            callers.entry(g).or_default().push(f);
        }
    }
    let mut next: BTreeMap<&str, Option<&str>> = BTreeMap::new();
    let mut queue: VecDeque<&str> = VecDeque::new();
    for t in targets {
        next.insert(t.as_str(), None);
        queue.push_back(t.as_str());
    }
    while let Some(g) = queue.pop_front() {
        for f in callers.get(g).into_iter().flatten() {
            if !next.contains_key(f) {
                next.insert(f, Some(g));
                queue.push_back(f);
            }
        }
    }
    let mut reaching: Vec<&str> = next
        .keys()
        .copied()
        .filter(|f| defs[*f].exported && !targets.iter().any(|t| t == f))
        .collect();
    reaching.sort();
    for f in &reaching {
        let mut path = vec![*f];
        let mut cur = *f;
        while let Some(Some(n)) = next.get(cur) {
            path.push(n);
            cur = n;
        }
        println!("{}", path.join(" -> "));
    }
    eprintln!(
        "port-reach: {} of {}'s {} exported functions reach {}",
        reaching.len(),
        module,
        defs.values().filter(|d| d.exported).count(),
        targets.join(", ")
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The callers that reach a function inside a module are found through nested blocks,
    /// closures and the `_init_` functions of closed terms.
    #[test]
    fn finds_callers_through_blocks_closures_and_closed_terms() {
        let src = r#"
LEAN_EXPORT lean_object* l_target(lean_object* x){
_start:
{
return x;
}
}
LEAN_EXPORT lean_object* l_direct(lean_object* x){
_start:
{
lean_object* y;
}
block_1:
{
y = l_target(x);
return y;
}
}
static lean_object* _init_l_closed__0(void){
_start:
{
return lean_alloc_closure((void*)(l_direct), 1, 0);
}
}
LEAN_EXPORT lean_object* l_via_closed(lean_object* x){
_start:
{
return lean_apply_1(l_closed__0, x);
}
}
LEAN_EXPORT lean_object* l_unrelated(lean_object* x){
_start:
{
return x;
}
}
"#;
        let defs = definitions(&crate::c_scan::strip_comments(src));
        assert!(identifiers(&defs["l_direct"].body).contains("l_target"));
        assert!(identifiers(&defs["l_via_closed"].body).contains("l_closed__0"));
        assert!(defs.contains_key("_init_l_closed__0"));
        assert!(!defs["_init_l_closed__0"].exported);
        assert!(!identifiers(&defs["l_unrelated"].body).contains("l_target"));
    }
}
