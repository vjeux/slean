//! Running a corpus: prepare it, set up the two sides of its script items, check every item
//! on all cores, and collect a report.

use crate::corpora::{Corpus, Options, ScriptTree, lean_tests};
use crate::corpus::{self, Ctx, Mode, ScriptSide, ScriptSides};
use crate::fetch;
use crate::hash::KeyBuilder;
use crate::pool::{self, Job};
use crate::report::Report;
use std::path::Path;
use std::time::Instant;

/// Copies the script tree for one side and writes the configured copy of Lean's
/// `tests/with_env.sh.in` (CMake's `configure_file`; the variables come from the
/// environment instead of the `export ${TEST_VARS}` line).
fn make_tree(tree: &ScriptTree, dest: &Path) -> Result<(), String> {
    fetch::remove_tree(dest)?;
    for sub in &tree.copy {
        fetch::copy_tree(&tree.src.join(sub), &dest.join(sub), &[".git", ".lake"])?;
    }
    for sub in &tree.link {
        fetch::symlink_any(&tree.src.join(sub), &dest.join(sub))
            .map_err(|e| format!("{}: {e}", dest.join(sub).display()))?;
    }
    lean_tests::give_time(dest)?;
    let template = dest.join("tests").join("with_env.sh.in");
    let text =
        std::fs::read_to_string(&template).map_err(|e| format!("{}: {e}", template.display()))?;
    if !text.contains("export ${TEST_VARS}") {
        return Err(format!(
            "{} no longer has the line `export ${{TEST_VARS}}`",
            template.display()
        ));
    }
    let configured = text.replace("export ${TEST_VARS}", ":");
    std::fs::write(dest.join("tests").join("with_oracle_env.sh"), configured)
        .map_err(|e| e.to_string())
}

fn make_sides(
    ctx: &Ctx,
    corpus: &str,
    tree: &ScriptTree,
    notes: &mut Vec<String>,
) -> Result<ScriptSides, String> {
    let tools = crate::tools::prepare(ctx)?;
    notes.extend(tools.notes.iter().cloned());
    let runs = ctx.work.join("runs").join(corpus);
    // Equal-length paths for the two trees: Lean writes absolute source paths into some build
    // outputs (Lake's lint log), and the slean side's are compared with its path replaced by the
    // reference's (`corpus::SLEAN_TREE`), which keeps the layout of the bytes.
    let ref_tree = runs.join(corpus::REFERENCE_TREE);
    make_tree(tree, &ref_tree)?;
    let ref_tc = corpus::test_toolchain(ctx, None, tree.toolchain_src.as_deref())?;
    let reference = ScriptSide {
        vars: lean_tests::test_vars(&ref_tree, &tree.src, &ref_tc),
        tree: ref_tree,
        bin: ref_tc.join("bin"),
        tools_bin: tools.bin.clone(),
        shim_bin: None,
        id: ctx.reference_id,
        is_slean: false,
    };
    let slean = match &ctx.slean {
        None => None,
        Some(sl) => {
            let tc = corpus::test_toolchain(ctx, Some(sl), tree.toolchain_src.as_deref())?;
            let slean_tree = runs.join(corpus::SLEAN_TREE);
            make_tree(tree, &slean_tree)?;
            Some(ScriptSide {
                vars: lean_tests::test_vars(&slean_tree, &tree.src, &tc),
                tree: slean_tree,
                bin: tc.join("bin"),
                tools_bin: tools.bin.clone(),
                shim_bin: Some(tools.slean_bin.clone()),
                id: KeyBuilder::new("slean-side")
                    .hash(sl.id)
                    .hash(ctx.reference_id)
                    .u64(corpus::TEST_BIN_LAYOUT)
                    .finish(),
                is_slean: true,
            })
        }
    };
    Ok(ScriptSides {
        src_tree: tree.src.clone(),
        reference,
        slean,
    })
}

/// Prepares `corpus`, checks its items of the given modes (all if empty), and returns the
/// report.
pub fn run(
    ctx: &Ctx,
    corpus: &dyn Corpus,
    opts: &Options,
    modes: &[Mode],
) -> Result<Report, String> {
    let start = Instant::now();
    let started = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    eprintln!("oracle: preparing {}", corpus.name());
    let prepared = corpus.prepare(ctx, opts)?;
    let mut notes = prepared.notes;
    if let Some(sl) = &ctx.slean {
        for (k, v) in crate::slean::inherited_slean_vars() {
            let note = format!(
                "{k}={v} is set in the oracle's environment: slean runs with it, and its results are keyed by it (pass it with --slean-env to make that explicit)"
            );
            eprintln!("oracle: warning: {note}");
            notes.push(note);
        }
        if !sl.traces {
            notes.push(format!(
                "{} is not slean (it does not know --slean-version), so it records no SLEAN_INTERNAL_TRACE: every test counts as running it",
                sl.bin.display()
            ));
        }
    }
    let items: Vec<corpus::Item> = prepared
        .items
        .into_iter()
        .filter(|i| modes.is_empty() || modes.contains(&i.mode()))
        .collect();
    // spec 040 FR91: one shard of the corpus, by a stable hash of each item's id.
    let items: Vec<corpus::Item> = match opts.shard {
        None => items,
        Some((k, n)) => {
            let all = items.len();
            let kept: Vec<corpus::Item> = items
                .into_iter()
                .filter(|i| crate::corpora::shard_of(&i.id, n) == k)
                .collect();
            notes.push(format!(
                "shard {k}/{n}: {} of the {all} selected item(s) (spec 040 FR91)",
                kept.len()
            ));
            kept
        }
    };
    // spec 040 FR42: a run that checks nothing fails, naming what selected nothing (a canary run
    // of the wrong corpus once reported success on 0 items).
    if items.is_empty() {
        return Err(no_items(corpus.name(), opts, modes));
    }
    let asked = opts.seed.map(|_| asked(&items)).transpose()?;
    let has_scripts = items.iter().any(|i| i.mode() == Mode::Elab);
    let sides = match (&prepared.script_tree, has_scripts) {
        (Some(tree), true) => Some(make_sides(ctx, corpus.name(), tree, &mut notes)?),
        _ => None,
    };
    let prepared_in = start.elapsed();
    eprintln!(
        "oracle: checking {} items of {} (prepared in {:.0} s)",
        items.len(),
        corpus.name(),
        prepared_in.as_secs_f64()
    );
    notes.push(format!(
        "prepared in {:.0} s (fetching, building and caching what the items need)",
        prepared_in.as_secs_f64()
    ));
    // spec 040 FR87: `--failed-first`: what did not pass in the latest report starts first.
    let failed_before = if ctx.failed_first {
        failed_in(
            &ctx.work
                .join("reports")
                .join(format!("{}-latest.json", corpus.name())),
        )
    } else {
        Default::default()
    };
    if !failed_before.is_empty() {
        notes.push(format!(
            "--failed-first: {} item(s) that did not pass in the latest report ran first",
            items
                .iter()
                .filter(|i| failed_before.contains(&i.id))
                .count()
        ));
    }
    let jobs: Vec<Job<&corpus::Item>> = items
        .iter()
        .map(|i| Job {
            item: i,
            cost: if failed_before.contains(&i.id) {
                f64::MAX
            } else {
                i.cost
            },
            serial: i.serial,
            long: i.long(),
        })
        .collect();
    // spec 040 FR87: `--fail-fast`: after an item fails, errs or times out, no other item starts.
    let stopped = std::sync::atomic::AtomicBool::new(false);
    let is_over = || (ctx.until).is_some_and(|until| Instant::now() >= until);
    let mut results = pool::run(corpus.name(), jobs, ctx.jobs, |item| {
        if is_over() {
            return not_run(item, OUT_OF_TIME);
        }
        if ctx.fail_fast && stopped.load(std::sync::atomic::Ordering::SeqCst) {
            return not_run(
                item,
                "not run: --fail-fast stopped the run at an earlier failure",
            );
        }
        let r = corpus::check(ctx, item, sides.as_ref());
        if ctx.fail_fast
            && matches!(
                r.status,
                corpus::Status::Fail | corpus::Status::Error | corpus::Status::Timeout
            )
        {
            stopped.store(true, std::sync::atomic::Ordering::SeqCst);
        }
        r
    });
    let late = results.iter().filter(|r| r.detail == OUT_OF_TIME).count();
    if late > 0 {
        notes.push(format!(
            "--minutes: {late} of the {} item(s) didn't run",
            results.len()
        ));
    }
    // spec 040 FR86: no worker outlives the run.
    crate::workers::shutdown();
    // Heartbeat-only differences of listed tests don't block (spec 040 FR8).
    crate::deferred::apply(
        &crate::deferred::parse(crate::deferred::LIST),
        corpus.name(),
        &mut results,
        &mut notes,
    );
    // Documented differences of listed tests don't block (spec 040 FR88).
    crate::differences::apply(
        &crate::deferred::parse(crate::differences::LIST),
        corpus.name(),
        &mut results,
    );
    // What a build with the sanitizer is too slow for (spec 040 FR88).
    let sanitizer = ctx.slean.as_ref().is_some_and(|s| s.sanitizer);
    crate::differences::apply_of_a_sanitizer(sanitizer, corpus.name(), &mut results);
    if corpus.name() == crate::corpora::near_limits::NearLimits.name() {
        let reports = ctx.work.join("reports");
        notes.extend(crate::corpora::near_limits::write_wanted(
            &reports, &results,
        )?);
    }
    ctx.save_file_hashes()?;
    Ok(Report {
        corpus: corpus.name().to_string(),
        started,
        wall_s: start.elapsed().as_secs_f64(),
        reference: ctx.reference.version.clone(),
        slean: ctx.slean.as_ref().map(|s| s.key_description()),
        cache: ["slean", "reference"]
            .iter()
            .map(|side| {
                let (found, computed) = ctx.cache.stats(side);
                (side.to_string(), found, computed)
            })
            .collect(),
        shard: opts.shard.map(|(k, n)| format!("{k}/{n}")),
        notes,
        asked,
        results,
    })
}

/// spec 004 FR93: a digest of what `items` ask, the files that they were given.
fn asked(items: &[corpus::Item]) -> Result<String, String> {
    let mut key = KeyBuilder::new("asked");
    for item in items {
        key.str(&item.id);
        if let corpus::Task::Cmd(task) | corpus::Task::Late(task) = &item.task {
            for input in &task.inputs {
                key.file(input)?;
            }
        }
    }
    Ok(key.finish().hex())
}

/// spec 040 FR87: the ids of the items that did not pass (failed, declined, timed out or erred) in
/// the report at `path`; none when there is no readable report.
pub fn failed_in(path: &Path) -> std::collections::HashSet<String> {
    Report::read(path)
        .map(|r| {
            r.results
                .into_iter()
                .filter(|x| !matches!(x.status, corpus::Status::Pass | corpus::Status::NotRun))
                .map(|x| x.id)
                .collect()
        })
        .unwrap_or_default()
}

/// Why an item didn't run that the time didn't suffice for (spec 040 FR137).
const OUT_OF_TIME: &str = "not run: the time that --minutes gave was over";

/// spec 040 FR87: an item left unrun, and why.
fn not_run(item: &corpus::Item, why: &str) -> corpus::ItemResult {
    corpus::ItemResult {
        detail: why.to_string(),
        ..corpus::ItemResult::new(&item.id, item.mode())
    }
}

/// spec 040 FR42: an error where none of what's there (`what`) has `filter` in its name: a run that asks nothing isn't right.
pub fn some_are_asked(what: &str, found: usize, filter: &str) -> Result<(), String> {
    match found {
        0 => Err(format!(
            "no {what} has `{filter}` in its name: nothing was compared"
        )),
        _ => Ok(()),
    }
}

/// spec 040 FR42: why a run of `corpus` selected no item, and the command that selects some.
pub fn no_items(corpus: &str, opts: &Options, modes: &[Mode]) -> String {
    let mut why = vec![];
    if let Some(first) = opts.filter.first() {
        why.push(format!(
            "--filter/--canary matched none of its items ({} pattern(s), the first {first})",
            opts.filter.len()
        ));
    }
    if !modes.is_empty() {
        let names: Vec<&str> = modes.iter().map(|m| m.name()).collect();
        why.push(format!("it has no item of mode {}", names.join(", ")));
    }
    if why.is_empty() {
        why.push("the corpus prepared no item".to_string());
    }
    let hint = if corpus != "mathlib-modules"
        && opts.filter.iter().any(|f| f.starts_with("Mathlib"))
    {
        "Mathlib modules (the canary's included) are items of the mathlib-modules corpus: `cargo xtask oracle mathlib-modules --canary` or `cargo xtask oracle mathlib-modules --filter <module>`".to_string()
    } else {
        format!("`cargo xtask oracle {corpus}` alone checks every item")
    };
    format!(
        "{corpus}: 0 items to check: {}; {hint} (spec 040 FR42: a run that checks nothing fails)",
        why.join("; ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR42: options that leave nothing to check are named with why and the command that
    /// checks something; the canary on the wrong corpus names mathlib-modules (positive control:
    /// a corpus that prepared nothing says that).
    #[test]
    fn a_run_with_nothing_to_check_names_the_command() {
        let canary = Options {
            filter: vec![
                "Mathlib.Order.Basic".to_string(),
                "Mathlib.Logic.Basic".to_string(),
            ],
            ..Options::default()
        };
        let m = no_items("mathlib", &canary, &[]);
        assert!(m.contains("0 items to check"), "{m}");
        assert!(
            m.contains("cargo xtask oracle mathlib-modules --canary"),
            "{m}"
        );
        assert!(
            m.contains("2 pattern(s), the first Mathlib.Order.Basic"),
            "{m}"
        );
        let m = no_items("lean-tests", &Options::default(), &[Mode::Elab]);
        assert!(m.contains("no item of mode elab"), "{m}");
        assert!(m.contains("`cargo xtask oracle lean-tests` alone"), "{m}");
        let plain = no_items("arena", &Options::default(), &[]);
        assert!(plain.contains("the corpus prepared no item"), "{plain}");
        assert!(!plain.contains("mathlib-modules"), "{plain}");
    }

    /// spec 040 FR87: `--failed-first` reads the items that did not pass from the latest report
    /// (failed, declined, timed out, erred); passing and unrun ones, and a missing report, give none
    /// (positive controls).
    #[test]
    fn failed_first_reads_what_did_not_pass() {
        let dir = std::env::temp_dir().join(format!("slean-oracle-failed-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let item = |id: &str, status: corpus::Status| -> corpus::ItemResult {
            serde_json::from_value(serde_json::json!({
                "id": id,
                "mode": "elab",
                "status": serde_json::to_value(status).unwrap(),
                "reference_ok": true,
            }))
            .unwrap()
        };
        let r = Report {
            corpus: "mathlib-modules".into(),
            started: 0,
            wall_s: 0.0,
            reference: String::new(),
            slean: None,
            cache: vec![],
            shard: None,
            notes: vec![],
            asked: None,
            results: vec![
                item("A", corpus::Status::Pass),
                item("B", corpus::Status::Fail),
                item("C", corpus::Status::Declined),
                item("D", corpus::Status::NotRun),
                item("E", corpus::Status::Timeout),
            ],
        };
        let p = dir.join("latest.json");
        r.write(&p).unwrap();
        let failed = failed_in(&p);
        let mut ids: Vec<&String> = failed.iter().collect();
        ids.sort();
        assert_eq!(ids, ["B", "C", "E"]);
        assert!(failed_in(&dir.join("none.json")).is_empty());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
