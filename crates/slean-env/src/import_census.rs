//! `SLEAN_LOG=import-census`: where an import's memory is, printed when it finishes (the lazy
//! import work's measure, olean/db Dec 14): the process's resident pages by kind of mapping
//! (`/proc/self/smaps`: the module regions, import images and stores mapped from files, the code,
//! the heap), and the heap objects the new environment reaches, by part (the constant maps, each
//! environment extension's state, the header), objects mapped from files left out (a module
//! region's objects are paid for by its file's pages, not the heap).

use lean_obj::graph::{Node, node};
use lean_obj::{Obj, Value as _};
use lean_types::lean::environment::LeanEnvironment;
use std::collections::HashSet;
use std::fmt::Write as _;

/// The resident memory of one kind of mapping, in bytes.
#[derive(Default, Clone, Copy)]
struct Resident {
    rss: u64,
    pss: u64,
    private: u64,
}

/// What a mapping holds, by its path.
fn kind(path: &str) -> &'static str {
    if path.contains("/slean/regions/") {
        "module regions (region cache)"
    } else if path.contains("/slean/images/") {
        "import images"
    } else if path.ends_with(".slean") {
        "stores (.slean)"
    } else if [
        ".olean",
        ".olean.server",
        ".olean.private",
        ".ir",
        ".ir.sig",
    ]
    .iter()
    .any(|s| path.ends_with(s))
    {
        "module regions (.olean files)"
    } else if path == "[heap]" || path.is_empty() || path.starts_with("[anon") {
        "heap and anonymous"
    } else if path.starts_with('[') {
        "other (stacks, vdso)"
    } else if path.contains(".so") || !path.contains('.') {
        "code (executable, libraries)"
    } else {
        "other files"
    }
}

/// `/proc/self/smaps` summed by [`kind`], and the address ranges mapped from files.
fn mappings() -> (Vec<(&'static str, Resident)>, Vec<(usize, usize)>) {
    let text = std::fs::read_to_string("/proc/self/smaps").unwrap_or_default();
    let mut by_kind: Vec<(&'static str, Resident)> = Vec::new();
    let mut files = Vec::new();
    let mut current: Option<&'static str> = None;
    for line in text.lines() {
        let mut words = line.split_whitespace();
        let first = words.next().unwrap_or("");
        if let Some((lo, hi)) = first.split_once('-')
            && let (Ok(lo), Ok(hi)) = (usize::from_str_radix(lo, 16), usize::from_str_radix(hi, 16))
        {
            // `lo-hi perms offset dev inode path`
            let path = words.nth(4).unwrap_or("");
            let k = kind(path);
            if !path.is_empty() && !path.starts_with('[') {
                files.push((lo, hi));
            }
            if !by_kind.iter().any(|(n, _)| *n == k) {
                by_kind.push((k, Resident::default()));
            }
            current = Some(k);
            continue;
        }
        let Some(k) = current else { continue };
        let kb = |w: Option<&str>| w.and_then(|v| v.parse::<u64>().ok()).unwrap_or(0) * 1024;
        let r = &mut by_kind.iter_mut().find(|(n, _)| *n == k).expect("added").1;
        match first {
            "Rss:" => r.rss += kb(words.next()),
            "Pss:" => r.pss += kb(words.next()),
            "Private_Clean:" | "Private_Dirty:" => r.private += kb(words.next()),
            _ => {}
        }
    }
    files.sort_unstable();
    (by_kind, files)
}

/// Counts the heap objects reachable from roots, each object once (the first root to reach it
/// pays for it), not entering objects mapped from files.
struct Census {
    files: Vec<(usize, usize)>,
    seen: HashSet<usize>,
}

impl Census {
    fn mapped(&self, addr: usize) -> bool {
        let i = self.files.partition_point(|&(lo, _)| lo <= addr);
        i > 0 && addr < self.files[i - 1].1
    }

    /// The bytes and objects first reached from `root`.
    fn walk(&mut self, root: &Obj) -> (u64, u64) {
        let (mut bytes, mut objects) = (0u64, 0u64);
        let mut todo = vec![root.clone()];
        while let Some(o) = todo.pop() {
            if o.tag().is_none() || self.mapped(o.addr()) || !self.seen.insert(o.addr()) {
                continue;
            }
            let n = node(&o);
            bytes += byte_size(&n);
            objects += 1;
            match n {
                Node::Ctor { fields, .. } | Node::Array(fields) => {
                    todo.extend(fields.iter().cloned())
                }
                Node::Closure { fixed, .. } => todo.extend(fixed.iter().cloned()),
                Node::Thunk(Some(v)) | Node::Ref(v) => todo.push(v.clone()),
                _ => {}
            }
        }
        (bytes, objects)
    }
}

/// The bytes `n`'s object takes: its header, fields and data (an array's elements up to its size, not
/// its capacity), rounded up to a word.
fn byte_size(n: &Node<'_>) -> u64 {
    let b = match n {
        Node::Scalar(_) => 0,
        Node::Ctor {
            fields, scalars, ..
        } => 8 + 8 * fields.len() + scalars.len(),
        Node::Array(fields) => 24 + 8 * fields.len(),
        Node::ScalarArray { data, .. } => 24 + data.len(),
        Node::String(bytes) => 32 + bytes.len(),
        Node::Closure { fixed, .. } => 24 + 8 * fixed.len(),
        Node::Thunk(_) => 24,
        Node::Ref(_) | Node::Opaque(_) => 16,
    };
    (b as u64).next_multiple_of(8)
}

fn mb(b: u64) -> String {
    format!("{:.1} MB", b as f64 / 1e6)
}

/// The report of [`report`]'s census of `env`.
pub fn census(env: &LeanEnvironment) -> String {
    use lean_types::lean::environment::{
        KernelEnvironmentApi as _, LeanEnvironmentApi as _, VisibilityMapApi as _,
    };
    let (by_kind, files) = mappings();
    let mut out = String::new();
    let total: Resident = by_kind
        .iter()
        .fold(Resident::default(), |a, (_, r)| Resident {
            rss: a.rss + r.rss,
            pss: a.pss + r.pss,
            private: a.private + r.private,
        });
    let _ = writeln!(
        out,
        "import census: resident {} (proportional {}, private {})",
        mb(total.rss),
        mb(total.pss),
        mb(total.private)
    );
    let mut kinds = by_kind.clone();
    kinds.sort_by_key(|(_, r)| std::cmp::Reverse(r.rss));
    for (k, r) in &kinds {
        let _ = writeln!(
            out,
            "  mapped {k}: resident {}, proportional {}, private {}",
            mb(r.rss),
            mb(r.pss),
            mb(r.private)
        );
    }
    let kenv = env.base().private();
    let mut c = Census {
        files,
        seen: HashSet::new(),
    };
    let mut parts: Vec<(String, (u64, u64))> = Vec::new();
    let consts = kenv.constants();
    parts.push(("constants (map\u{2081})".into(), c.walk(consts.as_obj())));
    // v4.37 keeps the imports' constant index in the constants' map (`ConstMap.map₁`).
    slean_version::if_lt_4_37! {
        parts.push((
            "const2ModIdx".into(),
            c.walk(kenv.const2_mod_idx().as_obj()),
        ));
    }
    let header = kenv.header();
    parts.push(("header".into(), c.walk(header.as_obj())));
    // Each extension's state, named by its persistent extension when it is one.
    let mut names: Vec<Option<String>> = Vec::new();
    for d in crate::module_data::persistent_env_extensions().iter() {
        use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
        let i = d
            .to_env_extension()
            .idx()
            .to_u64()
            .map_or(usize::MAX, |x| x as usize);
        if i >= names.len() && i < 1 << 20 {
            names.resize(i + 1, None);
        }
        if let Some(slot) = names.get_mut(i) {
            *slot = Some(crate::module_data::name_string(d.name()));
        }
    }
    let mut exts: Vec<(String, (u64, u64))> = Vec::new();
    for (i, s) in kenv.extensions().iter().enumerate() {
        let name = names
            .get(i)
            .cloned()
            .flatten()
            .unwrap_or_else(|| format!("extension #{i}"));
        exts.push((name, c.walk(s)));
    }
    let ext_total = exts
        .iter()
        .fold((0, 0), |a, (_, (b, o))| (a.0 + b, a.1 + o));
    parts.push(("the rest of the environment".into(), c.walk(env.as_obj())));
    let heap_total = parts
        .iter()
        .fold(ext_total, |a, (_, (b, o))| (a.0 + b, a.1 + o));
    let _ = writeln!(
        out,
        "  heap objects the environment reaches: {} in {} objects",
        mb(heap_total.0),
        heap_total.1
    );
    for (n, (b, o)) in &parts {
        let _ = writeln!(out, "    {n}: {} ({o} objects)", mb(*b));
    }
    let _ = writeln!(
        out,
        "    extensions: {} ({} objects) over {} states; the largest:",
        mb(ext_total.0),
        ext_total.1,
        exts.len()
    );
    exts.sort_by_key(|(_, (b, _))| std::cmp::Reverse(*b));
    for (n, (b, o)) in exts.iter().take(25) {
        let _ = writeln!(out, "      {n}: {} ({o} objects)", mb(*b));
    }
    out
}

/// Prints [`census`] of `env` to the `import-census` log, when it is on.
pub fn report(env: &LeanEnvironment) {
    if slean_config::log("import-census").is_some() {
        slean_config::logln!("import-census", "{}", census(env));
    }
}
