//! `cargo xtask port-reach <Module> <symbol>... [--lean-c <dir>]`: the functions of a Lean
//! module's compiled C that reach the given functions through the module's own code.
//! `cargo xtask port-reach --check`: every swapped module's own calls bind to its ports, and the
//! copies of ported functions Lean's C compiler inlined, which still run the original.
//!
//! A module swapped whole by `export!` keeps its original code for every symbol it does not port,
//! and that code calls the module's own originals: the swap renames the references inside the
//! module's object along with the definitions (xtask/src/stdlib.rs). So a port whose behavior
//! must hold on every path, such as a recording hook, also needs every exported caller that
//! reaches it inside the module ported. This prints those callers (`LEAN_EXPORT` functions; other
//! modules and the interpreter call them by name), each with one path to a target.
//!
//! The C is Lean's own output (the stock toolchain's `lean --c`, `target/slean/lean-c/<Module>.c`): a definition is a line starting with
//! `LEAN_EXPORT ` or `static ` that ends with `){`, its body runs until those braces close, and
//! a reference is any module-defined identifier in the body. A global initialized by an `_init_`
//! function (a closed term, a closure) leads to that function's references.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};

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

/// The relocation targets of each function of an object file: function symbol → the symbols
/// its section's relocations name (Lean's objects put each function in its own section).
fn relocation_targets(path: &Path) -> Result<BTreeMap<String, BTreeSet<String>>, String> {
    use object::{
        Object, ObjectSection, ObjectSymbol, RelocationTarget, SymbolKind, SymbolSection,
    };
    let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let file = object::File::parse(&*data).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut by_section: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for s in file.symbols() {
        if let (SymbolKind::Text, SymbolSection::Section(i), Ok(name)) =
            (s.kind(), s.section(), s.name())
            && s.is_definition()
        {
            by_section.entry(i.0).or_default().push(name.to_string());
        }
    }
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for sec in file.sections() {
        let Some(fns) = by_section.get(&sec.index().0) else {
            continue;
        };
        let mut targets = BTreeSet::new();
        for (_, r) in sec.relocations() {
            if let RelocationTarget::Symbol(i) = r.target()
                && let Ok(sym) = file.symbol_by_index(i)
                && let Ok(name) = sym.name()
            {
                targets.insert(name.to_string());
            }
        }
        for f in fns {
            out.entry(f.clone())
                .or_default()
                .extend(targets.iter().cloned());
        }
    }
    Ok(out)
}

/// `--check`: for every module swapped whole (target/slean/ported.txt), the original's object
/// (target/slean/lib/orig) must reference no `slean_lean_` alias of a ported function: the
/// module's own calls bind to the Rust definitions (spec 002 FR9). Reports the copies of ported
/// functions that Lean's C compiler inlined into the module's other functions, which still run
/// the original's code: a function whose C calls a ported function while its object code has
/// no relocation to it.
fn check(lean_c: &Path, slean: &Path) -> Result<(), String> {
    let list = std::fs::read_to_string(slean.join("ported.txt"))
        .map_err(|e| format!("{}: {e}", slean.join("ported.txt").display()))?;
    let modules: Vec<&str> = list.lines().filter_map(|l| l.strip_suffix("\t1")).collect();
    let mut bound = 0usize;
    let mut violations = Vec::new();
    let mut inlined_total = 0usize;
    for m in &modules {
        let rel = m.replace('.', "/");
        let orig = slean.join("lib").join("orig").join(format!("{m}.o"));
        let obj = slean.join("obj").join(format!("{rel}.o"));
        let c = lean_c.join(format!("{rel}.c"));
        let locations = crate::symbols::object_symbol_locations(&orig)?;
        // The ported functions: those whose original is kept under an alias.
        let ported: BTreeSet<&str> = locations
            .iter()
            .filter(|(_, (_, _, function))| *function)
            .filter_map(|(s, _)| s.strip_prefix("slean_lean_"))
            .collect();
        for (f, targets) in relocation_targets(&orig)? {
            for t in &targets {
                if let Some(p) = t.strip_prefix("slean_lean_")
                    && ported.contains(p)
                {
                    violations.push(format!("{m}: {f} references {t}"));
                }
                if ported.contains(t.as_str()) {
                    bound += 1;
                }
            }
        }
        let src = std::fs::read_to_string(&c).map_err(|e| format!("{}: {e}", c.display()))?;
        let defs = definitions(&crate::c_scan::strip_comments(&src));
        let relocs = relocation_targets(&obj)?;
        let mut inlined = Vec::new();
        for (f, def) in &defs {
            // A ported function's own original runs only through its alias.
            if ported.contains(f.as_str()) {
                continue;
            }
            let Some(targets) = relocs.get(f) else {
                continue;
            };
            for id in identifiers(&def.body) {
                if id != f && ported.contains(id) && !targets.contains(id) {
                    inlined.push(format!("{f} <- {id}"));
                }
            }
        }
        if !inlined.is_empty() {
            println!("{m}: {} inlined copies of ported functions", inlined.len());
            for i in &inlined {
                println!("  {i}");
            }
        }
        inlined_total += inlined.len();
    }
    println!(
        "port-reach --check: {} swapped modules, {bound} references to ported functions bound to Rust, {inlined_total} inlined copies (they run the original)",
        modules.len()
    );
    if violations.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "port-reach --check: {} references to ported originals (spec 002 FR9):\n{}",
            violations.len(),
            violations.join("\n")
        ))
    }
}
pub fn run(args: &[String]) -> Result<(), String> {
    // The C the stock toolchain's `lean --c` generated (spec 004 FR30), as `xtask slean` leaves it.
    let mut lean_c = PathBuf::from("target/slean/lean-c");
    let mut rest = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--lean-c" {
            lean_c = PathBuf::from(args.get(i + 1).ok_or("--lean-c needs a directory")?);
            i += 2;
            continue;
        }
        rest.push(args[i].clone());
        i += 1;
    }
    if rest.first().is_some_and(|a| a == "--check") {
        return check(&lean_c, Path::new("target/slean"));
    }
    let (module, targets) = rest
        .split_first()
        .ok_or("usage: cargo xtask port-reach <Module> <symbol>... | --check [--lean-c <dir>]")?;
    let path = lean_c.join(format!("{}.c", module.replace('.', "/")));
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
