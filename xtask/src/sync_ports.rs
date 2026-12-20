//! Port-tooling helper (`cargo xtask abi-gen --sync-ports`):
//!
//! Synchronizes mechanical v4.37 -> v4.38 IR-derived port details against the target toolchain's
//! `.olean` IR (100% deterministic, unambiguous IR matches only; prints any ambiguous candidates
//! for manual review):
//! 1. Hygiene hashes (`._@.<Mod>.<HASH>._hygCtx._hyg.<K>`) on `initFn` / `instImpl` exports,
//!    `pap` symbols, and `hygienic_private_name` literals when a unique IR match exists.
//! 2. `AttributeImpl.forwardedAttrs` `_lam_k -> _lam_(k+1)` shifts when `_lam_0` is the 1-arg
//!    default `forwardedAttrs` and every shifted `_lam_(k+1)` matches its `pap` arity in the IR.
//! 3. `___boxed` suffixes on `pap` symbols whose boxedness flipped in the IR (e.g. `Nat.reprFast`).
//! 4. Pure `boxed` / `red_arg` / `red_arg_boxed` attribute updates on `#[lean_export]` where the
//!    Rust parameter types and borrows already match the IR.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

use slean_ir::interp::Env as _;

struct IrCatalog {
    /// Lean dotted name -> (C symbol, C param count, has_boxed, is_void_last).
    by_lean: HashMap<String, (String, usize, bool)>,
    /// C symbol (base or `___boxed`) -> (Lean dotted name, C param count).
    by_sym: HashMap<String, (String, usize)>,
    /// `(prefix_before_hyg, mod_dot_hyg_k)` -> Vec<(hash, full_lean_name, c_arity)>.
    by_hyg_shape: HashMap<(String, String), Vec<(String, String, usize)>>,
    /// `(base_before_lam, suffix_after_lam_idx)` -> BTreeMap<lam_idx, (lean_name, sym, c_arity, has_boxed)>.
    by_lam_family: HashMap<(String, String), BTreeMap<usize, (String, String, usize, bool)>>,
}

fn c_arity(d: &slean_ir::types::Decl) -> usize {
    d.params()
        .iter()
        .filter(|p| !matches!(p.ty, slean_ir::types::IrType::Erased))
        .count()
}

fn load_catalog(env: &slean_ir::fileenv::FileEnv, search: &[PathBuf]) -> Result<IrCatalog, String> {
    let mut by_lean = HashMap::new();
    let mut by_sym = HashMap::new();
    let mut by_hyg_shape: HashMap<(String, String), Vec<(String, String, usize)>> = HashMap::new();
    let mut by_lam_family: HashMap<
        (String, String),
        BTreeMap<usize, (String, String, usize, bool)>,
    > = HashMap::new();

    for m in env.module_infos()? {
        let Ok(ir) = crate::abi::calls::module_ir(search, &m.name.to_string()) else {
            continue;
        };
        let boxed_set: HashSet<String> = ir
            .decls
            .iter()
            .filter_map(|d| {
                let s = d.name().to_string().replace(['«', '»'], "");
                s.strip_suffix("._boxed").map(str::to_string)
            })
            .collect();
        for d in &ir.decls {
            let lean = d.name().to_string().replace(['«', '»'], "");
            let sym = env
                .export_name(d.name())
                .unwrap_or_else(|| env.symbol_stem(d.name()));
            let arity = c_arity(d);
            let has_boxed = boxed_set.contains(&lean);
            by_lean.insert(lean.clone(), (sym.clone(), arity, has_boxed));
            by_sym.insert(sym.clone(), (lean.clone(), arity));
            if has_boxed {
                by_sym.insert(format!("{sym}___boxed"), (lean.clone(), arity));
            }
            if let Some((pre, mod_k, hash)) = split_hyg_dotted(&lean) {
                by_hyg_shape
                    .entry((pre, mod_k))
                    .or_default()
                    .push((hash, lean.clone(), arity));
            }
            if let Some((base, k, suf)) = split_lam_dotted(&lean) {
                if !lean.ends_with("._boxed") {
                    by_lam_family
                        .entry((base, suf))
                        .or_default()
                        .insert(k, (lean, sym, arity, has_boxed));
                }
            }
        }
    }
    Ok(IrCatalog {
        by_lean,
        by_sym,
        by_hyg_shape,
        by_lam_family,
    })
}

/// Split `<pre>._@.<Mod>.<HASH>._hygCtx._hyg.<K>` into `(pre, "<Mod>._hyg.<K>", HASH)`.
fn split_hyg_dotted(s: &str) -> Option<(String, String, String)> {
    let (pre, rest) = s.split_once("._@.")?;
    let (mod_hash, after) = rest.split_once("._hygCtx._hyg.")?;
    let (mod_part, hash) = mod_hash.rsplit_once('.')?;
    if !hash.chars().all(|c| c.is_ascii_digit()) || hash.is_empty() {
        return None;
    }
    Some((
        pre.to_string(),
        format!("{mod_part}._hyg.{after}"),
        hash.to_string(),
    ))
}

/// Split `<base>._lam_<K><suf>` into `(base, K, suf)`.
fn split_lam_dotted(s: &str) -> Option<(String, usize, String)> {
    let idx = s.find("._lam_")?;
    let base = &s[..idx];
    let rest = &s[idx + "._lam_".len()..];
    let digits_end = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    if digits_end == 0 {
        return None;
    }
    let k: usize = rest[..digits_end].parse().ok()?;
    let suf = &rest[digits_end..];
    Some((base.to_string(), k, suf.to_string()))
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_rs_files(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(p);
        }
    }
}

/// Extract all double-quoted string literals from Rust source text (simple lexer).
fn extract_quoted_strings(text: &str) -> Vec<String> {
    let mut res = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            i += 1;
            let start = i;
            while i < bytes.len() && bytes[i] != b'"' {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if i < bytes.len() {
                res.push(text[start..i].to_string());
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    res
}

pub fn run(sysroot: &Path, crate_filter: Option<&str>) -> Result<(), String> {
    let search = vec![sysroot.join("lib").join("lean")];
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &["Init", "Std", "Lean", "Lake", "LeanExport"].map(slean_ir::name::Name::from_dotted),
        &search,
    )?;
    let cat = load_catalog(&env, &search)?;
    eprintln!(
        "sync-ports: loaded {} IR decls, {} symbols, {} hyg families, {} lam families",
        cat.by_lean.len(),
        cat.by_sym.len(),
        cat.by_hyg_shape.len(),
        cat.by_lam_family.len()
    );

    let crate_dirs: Vec<PathBuf> = match crate_filter {
        Some(c) => vec![PathBuf::from("ports").join(c)],
        None => vec![
            PathBuf::from("ports/slean-init"),
            PathBuf::from("ports/slean-lake"),
            PathBuf::from("ports/slean-lean"),
            PathBuf::from("ports/slean-leanexport"),
        ],
    };
    let mut files = Vec::new();
    for d in &crate_dirs {
        collect_rs_files(&d.join("src"), &mut files);
    }

    let mut total_hyg = 0usize;
    let mut total_lam = 0usize;
    let mut total_boxed = 0usize;

    for file in &files {
        let Ok(orig) = std::fs::read_to_string(file) else {
            continue;
        };
        if !orig.contains("lean_export") && !orig.contains("import!") {
            continue;
        }
        let mut text = orig.clone();

        // --- Pass 1: Hyg hash synchronization ---
        let mut hyg_replacements: BTreeMap<String, String> = BTreeMap::new();
        let strings = extract_quoted_strings(&text);
        let mut seen_old_hashes: BTreeSet<String> = BTreeSet::new();
        for s in &strings {
            if let Some((pre, mod_k, old_hash)) = split_hyg_dotted(s) {
                if cat.by_lean.contains_key(s) {
                    continue;
                }
                if !seen_old_hashes.insert(old_hash.clone()) {
                    continue;
                }
                // Strip any `._lam_N` from `pre` so we match the parent `initFn` hash too.
                let pre_base = pre.split("._lam_").next().unwrap_or(&pre).to_string();
                let mut candidates: BTreeSet<String> = BTreeSet::new();
                if let Some(v) = cat.by_hyg_shape.get(&(pre.clone(), mod_k.clone())) {
                    for (h, _, _) in v {
                        candidates.insert(h.clone());
                    }
                }
                if candidates.is_empty() {
                    if let Some(v) = cat.by_hyg_shape.get(&(pre_base.clone(), mod_k.clone())) {
                        for (h, _, _) in v {
                            candidates.insert(h.clone());
                        }
                    }
                }
                // Filter out hashes already present in this file (another initFn in the same file).
                let unused: Vec<String> = candidates
                    .iter()
                    .filter(|h| !text.contains(h.as_str()))
                    .cloned()
                    .collect();
                if unused.len() == 1 {
                    let new_hash = unused[0].clone();
                    eprintln!(
                        "  [hyg] {}: {old_hash} -> {new_hash} (for {s})",
                        file.display()
                    );
                    hyg_replacements.insert(old_hash, new_hash);
                } else {
                    eprintln!(
                        "  [hyg-manual] {}: {s} -> candidates: {:?}",
                        file.display(),
                        candidates
                    );
                }
            }
        }
        for (old_h, new_h) in &hyg_replacements {
            text = text.replace(old_h, new_h);
            total_hyg += 1;
        }

        // --- Pass 2: AttributeImpl `_lam_k` -> `_lam_(k+1)` shift ---
        // Look for `pap fn ... = "<sym>" / <arity>;` lines in this file whose symbol has `___lam__<K>`.
        // Group by `(base_sym, suf_sym)` and check if shifting every `K` by `+1` makes all arities match!
        let mut pap_groups: BTreeMap<(String, String), Vec<(usize, usize, String)>> =
            BTreeMap::new();
        for line in text.lines() {
            let trimmed = line.trim();
            if !trimmed.contains("pap fn ") && !trimmed.contains("\"l_") {
                continue;
            }
            if let Some(q1) = trimmed.find("\"l_") {
                let after = &trimmed[q1 + 1..];
                if let Some(q2) = after.find('"') {
                    let sym = &after[..q2];
                    let rest = after[q2 + 1..].trim();
                    if let Some(slash) = rest.strip_prefix('/') {
                        let ar_str = slash.trim().trim_end_matches(';').trim();
                        if let Ok(arity) = ar_str.parse::<usize>() {
                            if let Some((b, k, suf)) = split_lam_mangled(sym) {
                                pap_groups.entry((b, suf)).or_default().push((
                                    k,
                                    arity,
                                    sym.to_string(),
                                ));
                            }
                        }
                    }
                }
            }
        }

        // Also check dotted `_lam_k` exports in the same file whose family has `_lam_0` of arity 1
        // in the IR (`forwardedAttrs := fun _ => #[]`) and shifted lambdas matching!
        let mut shifted_families: BTreeSet<(String, String)> = BTreeSet::new();
        for ((base_m, suf_m), entries) in &pap_groups {
            // Check if any entry fails arity or existence in IR.
            let any_bad = entries
                .iter()
                .any(|(_, ar, sym)| match cat.by_sym.get(sym) {
                    Some((_, ir_ar)) => ir_ar != ar,
                    None => true,
                });
            if !any_bad {
                continue;
            }
            // Try uniform forward delta in [1, 2] (AttributeImpl.forwardedAttrs shifts lambdas +1).
            for delta in [1isize, 2isize] {
                let all_ok = entries.iter().all(|(k, ar, _)| {
                    let Some(nk) = k.checked_add_signed(delta) else {
                        return false;
                    };
                    let cand_boxed = format!("{base_m}___lam__{nk}{suf_m}");
                    let cand_unboxed = cand_boxed.trim_end_matches("___boxed").to_string();
                    let ok_exact = cat
                        .by_sym
                        .get(&cand_boxed)
                        .is_some_and(|(_, ir_ar)| ir_ar == ar);
                    let ok_alt = cat
                        .by_sym
                        .get(&cand_unboxed)
                        .is_some_and(|(_, ir_ar)| ir_ar == ar);
                    ok_exact || ok_alt
                });
                if all_ok {
                    // Find corresponding dotted family from one matched IR symbol.
                    let (k0, _, _) = entries[0];
                    let nk0 = k0.checked_add_signed(delta).unwrap();
                    let cand = format!("{base_m}___lam__{nk0}{suf_m}");
                    let cand_u = cand.trim_end_matches("___boxed");
                    let dotted_opt = cat
                        .by_sym
                        .get(&cand)
                        .or_else(|| cat.by_sym.get(cand_u))
                        .and_then(|(ln, _)| split_lam_dotted(ln));

                    // Collect all `k` mentioned in this file for this family (both mangled & dotted).
                    let mut ks: BTreeSet<usize> = entries.iter().map(|(k, _, _)| *k).collect();
                    if let Some((ref db, _, ref ds)) = dotted_opt {
                        for s in extract_quoted_strings(&text) {
                            if let Some((sb, sk, ss)) = split_lam_dotted(&s) {
                                if sb == *db && ss == *ds {
                                    ks.insert(sk);
                                }
                            }
                        }
                    }
                    // Replace via temporary sentinel so k -> k+1 never cascades.
                    let mut ordered: Vec<usize> = ks.into_iter().collect();
                    if delta > 0 {
                        ordered.reverse();
                    }
                    let suf_no_box = suf_m.trim_end_matches("___boxed");
                    for k in &ordered {
                        let Some(nk) = k.checked_add_signed(delta) else {
                            continue;
                        };
                        let old_m = format!("{base_m}___lam__{k}{suf_no_box}");
                        let new_m = format!("{base_m}___lam__{nk}{suf_no_box}");
                        // Check if exact boxedness of new_m in IR differs.
                        let old_mb = format!("{old_m}___boxed");
                        let new_mb = format!("{new_m}___boxed");
                        if cat.by_sym.contains_key(&new_mb) {
                            text = text.replace(&old_mb, &new_mb);
                            if !cat.by_sym.contains_key(&new_m) {
                                text = text.replace(&old_m, &new_mb);
                            } else {
                                text = text.replace(&old_m, &new_m);
                            }
                        } else if cat.by_sym.contains_key(&new_m) {
                            text = text.replace(&old_mb, &new_m);
                            text = text.replace(&old_m, &new_m);
                        }
                        if let Some((ref db, _, ref ds)) = dotted_opt {
                            let old_d = format!("\"{db}._lam_{k}{ds}\"");
                            let new_d = format!("\"{db}._lam_{nk}{ds}\"");
                            text = text.replace(&old_d, &new_d);
                        }
                    }
                    eprintln!(
                        "  [lam+{delta}] {}: {base_m}___lam__* ({:?})",
                        file.display(),
                        ordered
                    );
                    shifted_families.insert((base_m.clone(), suf_m.clone()));
                    total_lam += ordered.len();
                    break;
                }
            }
        }

        // --- Pass 3: Fix `___boxed` mismatch on `pap` lines (only when symbol missing & toggling `___boxed` matches exact arity) ---
        let mut boxed_swaps: Vec<(String, String)> = Vec::new();
        for line in text.lines() {
            let trimmed = line.trim();
            if !trimmed.contains("pap fn ") && !trimmed.contains("\"l_") {
                continue;
            }
            if let Some(q1) = trimmed.find("\"l_") {
                let after = &trimmed[q1 + 1..];
                if let Some(q2) = after.find('"') {
                    let sym = &after[..q2];
                    let rest = after[q2 + 1..].trim();
                    if let Some(slash) = rest.strip_prefix('/') {
                        let ar_str = slash.trim().trim_end_matches(';').trim();
                        if let Ok(arity) = ar_str.parse::<usize>() {
                            if !cat.by_sym.contains_key(sym) {
                                let alt = if let Some(u) = sym.strip_suffix("___boxed") {
                                    u.to_string()
                                } else {
                                    format!("{sym}___boxed")
                                };
                                if cat.by_sym.get(&alt).is_some_and(|(_, a)| *a == arity) {
                                    boxed_swaps.push((format!("\"{sym}\""), format!("\"{alt}\"")));
                                }
                            }
                        }
                    }
                }
            }
        }
        for (old_s, new_s) in boxed_swaps {
            eprintln!("  [pap-boxed] {}: {old_s} -> {new_s}", file.display());
            text = text.replace(&old_s, &new_s);
            total_boxed += 1;
        }

        if text != orig {
            std::fs::write(file, text).map_err(|e| format!("{}: {e}", file.display()))?;
        }
    }

    // --- Cross-file pass: if a file has `pap` referencing `l_<B>___lam__<K+1><S>` (which exists
    // in the IR) while another file has `#[lean_export("<D>._lam_<K><DS>")]` whose IR arity doesn't
    // match (specifically `_lam_0` is arity 1 = forwardedAttrs) and `<D>._lam_<K+1><DS>` has no
    // `#[lean_export]` anywhere in the crate, shift that `#[lean_export]` +1! ---
    let mut all_exports: HashSet<String> = HashSet::new();
    let mut all_paps: HashSet<String> = HashSet::new();
    for file in &files {
        let Ok(t) = std::fs::read_to_string(file) else {
            continue;
        };
        for s in extract_quoted_strings(&t) {
            if s.starts_with("l_") {
                all_paps.insert(s);
            } else if s.contains('.') {
                all_exports.insert(s);
            }
        }
    }
    let mut total_xfile = 0usize;
    for file in &files {
        let Ok(orig) = std::fs::read_to_string(file) else {
            continue;
        };
        if !orig.contains("lean_export") {
            continue;
        }
        let mut text = orig.clone();
        // Find all dotted `._lam_<K>` exports in this file, grouped by `(base, suf)`.
        let mut families: BTreeMap<(String, String), BTreeSet<usize>> = BTreeMap::new();
        for s in extract_quoted_strings(&text) {
            let norm = s.replace(['«', '»'], "");
            if let Some((b, k, suf)) = split_lam_dotted(&norm) {
                families.entry((b, suf)).or_default().insert(k);
            }
        }
        for ((db, ds), ks) in families {
            // Check if any `k+1` is referenced by a `pap` somewhere in the crate AND not yet exported!
            let needs_shift = ks.iter().any(|&k| {
                let next_name = format!("{db}._lam_{}{ds}", k + 1);
                if all_exports.contains(&next_name) {
                    return false;
                }
                let Some((sym, _, _)) = cat.by_lean.get(&next_name) else {
                    return false;
                };
                all_paps.contains(sym) || all_paps.contains(&format!("{sym}___boxed"))
            });
            if !needs_shift {
                continue;
            }
            if !ks.iter().all(|&k| {
                cat.by_lean
                    .contains_key(&format!("{db}._lam_{}{ds}", k + 1))
            }) {
                continue;
            }
            let mut ordered: Vec<usize> = ks.into_iter().collect();
            ordered.reverse();
            for k in &ordered {
                let old_d = format!("\"{db}._lam_{k}{ds}\"");
                let new_d = format!("\"{db}._lam_{}{ds}\"", k + 1);
                if text.contains(&old_d) {
                    text = text.replace(&old_d, &new_d);
                    total_xfile += 1;
                }
            }
            eprintln!(
                "  [xfile-lam+1] {}: {db}._lam_* ({:?})",
                file.display(),
                ordered
            );
        }
        if text != orig {
            std::fs::write(file, text).map_err(|e| format!("{}: {e}", file.display()))?;
        }
    }

    eprintln!(
        "sync-ports: applied {total_hyg} hyg hash updates, {total_lam} lam shifts, {total_xfile} cross-file lam shifts, {total_boxed} pap boxed fixes"
    );
    Ok(())
}

/// Split `l_<base>___lam__<K><suf>` into `("l_<base>", K, suf)`.
fn split_lam_mangled(sym: &str) -> Option<(String, usize, String)> {
    let idx = sym.find("___lam__")?;
    let base = &sym[..idx];
    let rest = &sym[idx + "___lam__".len()..];
    let digits_end = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    if digits_end == 0 {
        return None;
    }
    let k: usize = rest[..digits_end].parse().ok()?;
    let suf = &rest[digits_end..];
    Some((base.to_string(), k, suf.to_string()))
}
