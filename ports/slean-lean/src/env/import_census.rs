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
                // A finished task's value (a snapshot's children, an environment's checked
                // declarations); one still running is not waited for.
                Node::Opaque(t) if t == slean_rt::lean::LeanTask as u8 => {
                    if let Some(v) = lean_obj::LTask::<Obj>::cast_ref(&o).try_get() {
                        todo.push(v.clone());
                    }
                }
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
    // The imports' constant index is in the constants' map (`ConstMap.map₁`); the code generator's
    // extra constants are in their own merged trees.
    parts.push((
        "importedExtraConsts".into(),
        c.walk(kenv.imported_extra_consts().as_obj()),
    ));

    let header = kenv.header();
    parts.push(("header".into(), c.walk(header.as_obj())));
    // Each extension's state, named by its persistent extension when it is one.
    let mut names: Vec<Option<String>> = Vec::new();
    for d in crate::env::module_data::persistent_env_extensions().iter() {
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
            *slot = Some(crate::env::module_data::name_string(d.name()));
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
    // slean's own maps of the files it read (olean/db's).
    let (logs, maps) = slean_olean::summary::footprint();
    let _ = writeln!(
        out,
        "  slean's maps: module summary logs {} and their maps {}, the validated record's maps {}, \
         the files' identities {}",
        mb(logs as u64),
        mb(maps as u64),
        mb(slean_olean::valid_cache::footprint() as u64),
        mb(slean_olean::archive::identities_footprint() as u64)
    );
    // The allocators' own census (spec 010 FR34): the heap the environment does not reach, live
    // blocks against free memory per thread heap.
    for l in slean_rt::alloc::heap_stats().to_string().lines() {
        let _ = writeln!(out, "  {l}");
    }
    out
}

/// Prints [`census`] of `env` to the `import-census` log, when it is on.
pub fn report(env: &LeanEnvironment) {
    if slean_base::log("import-census").is_some() {
        slean_base::logln!("import-census", "{}", census(env));
    }
}

/// `SLEAN_LOG=import-census` at the end of a module's elaboration (before its files are written):
/// the process's resident memory by kind, and the heap its elaboration's results reach, by what
/// reaches it first: the environment, the snapshot tree's info trees, its messages, its traces, and
/// the rest of the tree. The heap no Lean object of these reaches is the runtime's and Rust's own
/// state (caches, the interpreter's), and the allocator's free pages.
pub fn report_module(env: &LeanEnvironment, snapshots: &Obj) {
    if slean_base::log("import-census").is_some() {
        slean_base::logln!("import-census", "{}", module_census(env, snapshots));
    }
}

/// [`report_module`]'s report.
pub fn module_census(env: &LeanEnvironment, snapshots: &Obj) -> String {
    let (by_kind, files) = mappings();
    let mut out = String::new();
    let heap = by_kind
        .iter()
        .find(|(k, _)| k.starts_with("heap"))
        .map_or(0, |(_, r)| r.rss);
    let total: u64 = by_kind.iter().map(|(_, r)| r.rss).sum();
    let _ = writeln!(
        out,
        "module census: resident {}, of it heap and anonymous {}",
        mb(total),
        mb(heap)
    );
    let mut c = Census {
        files,
        seen: HashSet::new(),
    };
    let environment = c.walk(env.as_obj());
    // `Lean.Language.SnapshotTree`: `element : Snapshot` (`desc`, `diagnostics`, `infoTree?`,
    // `traces`, then the scalar `isFatal`), `children : Array (SnapshotTask SnapshotTree)`, each
    // task's value a tree.
    let (mut info, mut messages, mut traces, mut nodes) = ((0, 0), (0, 0), (0, 0), 0u64);
    let add = |a: &mut (u64, u64), b: (u64, u64)| *a = (a.0 + b.0, a.1 + b.1);
    let mut todo = vec![snapshots.clone()];
    let mut visited = HashSet::new();
    while let Some(t) = todo.pop() {
        if !visited.insert(t.addr()) {
            continue;
        }
        let Node::Ctor { fields: tree, .. } = node(&t) else {
            continue;
        };
        nodes += 1;
        if let Some(Node::Ctor { fields: el, .. }) = tree.first().map(node) {
            if let Some(d) = el.get(1) {
                add(&mut messages, c.walk(d));
            }
            if let Some(i) = el.get(2) {
                add(&mut info, c.walk(i));
            }
            if let Some(tr) = el.get(3) {
                add(&mut traces, c.walk(tr));
            }
        }
        if let Some(Node::Array(children)) = tree.get(1).map(node) {
            for task in children {
                if let Node::Ctor { fields, .. } = node(task) {
                    for f in fields {
                        if f.tag() == Some(slean_rt::lean::LeanTask as u8)
                            && let Some(v) = lean_obj::LTask::<Obj>::cast_ref(f).try_get()
                        {
                            todo.push(v.clone());
                        }
                    }
                }
            }
        }
    }
    let rest = c.walk(snapshots);
    let parts = [
        ("the environment".to_string(), environment),
        (format!("info trees ({nodes} snapshots)"), info),
        ("messages".to_string(), messages),
        ("traces".to_string(), traces),
        ("the rest of the snapshot tree".to_string(), rest),
    ];
    let reached = parts.iter().map(|(_, (b, _))| b).sum::<u64>();
    let _ = writeln!(
        out,
        "  heap objects the elaboration's results reach: {} in {} objects",
        mb(reached),
        parts.iter().map(|(_, (_, o))| o).sum::<u64>()
    );
    for (n, (b, o)) in &parts {
        let _ = writeln!(out, "    {n}: {} ({o} objects)", mb(*b));
    }
    let _ = writeln!(
        out,
        "  heap and anonymous memory they do not reach: {} (the runtime's and Rust's own state, \
         caches, free pages)",
        mb(heap.saturating_sub(reached))
    );
    // The free pages among it: what the allocators give back when asked (glibc's `malloc_trim`,
    // Rust's allocations and large blocks; the object allocator's pages free long enough).
    slean_rt::alloc::trim_system_heap();
    slean_rt::alloc::collect();
    let after = mappings()
        .0
        .iter()
        .find(|(k, _)| k.starts_with("heap"))
        .map_or(0, |(_, r)| r.rss);
    let _ = writeln!(
        out,
        "    of it free pages the allocators give back when asked on this thread: {} (heap and \
         anonymous {} after; the object allocator holds {} segments, its worker threads' free \
         pages among them)",
        mb(heap.saturating_sub(after)),
        mb(after),
        slean_rt::alloc::segment_count()
    );
    // The object allocator's and glibc's own census (spec 010 FR34): live blocks against free
    // memory, per thread heap.
    for l in slean_rt::alloc::heap_stats().to_string().lines() {
        let _ = writeln!(out, "    {l}");
    }
    out
}
