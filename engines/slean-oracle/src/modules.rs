//! Lake projects compiled module by module: every module that the reference's Lake built is
//! compiled again by each side exactly as Lake compiled it (the command line recorded in the
//! module's `.trace`, with the same `--setup` file), into fresh output files. The messages
//! (`--json`) and every output (`.olean` and its `.server` and `.private` parts, `.ilean`, the
//! C file) must be equal between the reference and slean, and the reference's own outputs must
//! be those its Lake build wrote (determinism, the positive control).

use crate::corpus::{Ctx, Item, ItemResult, Mode, Status, Task};
use crate::hash::KeyBuilder;
use crate::process::{self, Exit, Spec, Usage};
use crate::slean;
use crate::toolchain;
use serde::{Deserialize, Serialize};
use slean_base::part::Part;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// One module and the command that compiled it.
#[derive(Clone, Debug)]
pub struct ModuleTask {
    pub module: String,
    /// `LEAN_PATH` of the compilation.
    pub lean_path: String,
    /// The arguments after `lean`, outputs included (`-o`, `-i`, `-c`).
    pub args: Vec<String>,
    /// Extra environment (`CI=1` for Mathlib).
    pub env: Vec<(String, String)>,
    /// Files whose contents key the cached results (the source and the setup file).
    pub inputs: Vec<PathBuf>,
    pub timeout: Duration,
}

/// The output flags of a Lean command line, each with the name of its output.
const OUTPUT_FLAGS: [(&str, &str); 3] = [("-o", "olean"), ("-i", "ilean"), ("-c", "c")];

/// The outputs that a Lean command line asks for: the place of each one's path in it, and its name.
fn outputs_of(args: &[String]) -> Vec<(usize, &'static str)> {
    let name = |arg: &String| OUTPUT_FLAGS.into_iter().find(|(flag, _)| flag == arg);
    let flags = args.iter().take(args.len().saturating_sub(1)).enumerate();
    flags
        .filter_map(|(i, arg)| Some((i + 1, name(arg)?.1)))
        .collect()
}

/// The files that Lean can write for the output `name` at `path`, by name.
fn files_of(name: &str, path: &Path) -> Vec<(String, PathBuf)> {
    match name {
        // (spec 001 DEC-9: a module of the module system has its IR beside its `.olean`)
        "olean" => {
            let file = |part: Part| (part.ext().to_string(), part.beside(path));
            Part::LEVELS.map(file).into()
        }
        _ => vec![(name.to_string(), path.to_path_buf())],
    }
}

/// The modules of the Lake project build directory `build` (`.lake/build`) compiled by the
/// command lines their traces record: (module, LEAN_PATH, arguments after `lean`). Traces
/// without a recorded `lean` command (modules restored from a cache) are left out.
pub fn modules_of_build(build: &Path) -> Result<Vec<(String, String, Vec<String>)>, String> {
    let lib = build.join("lib").join("lean");
    let mut files = vec![];
    crate::fetch::files_under(&lib, Path::new(""), &[], &mut files)?;
    let mut out = vec![];
    for f in files {
        if f.extension().is_none_or(|e| e != "trace") {
            continue;
        }
        let module = f.with_extension("").to_string_lossy().replace('/', ".");
        let text = std::fs::read_to_string(lib.join(&f)).map_err(|e| e.to_string())?;
        let v: serde_json::Value =
            serde_json::from_str(&text).map_err(|e| format!("{}: {e}", f.display()))?;
        let Some(cmd) = v["log"]
            .as_array()
            .and_then(|l| l.first())
            .and_then(|m| m["message"].as_str())
            .and_then(|m| m.strip_prefix(".> "))
        else {
            continue;
        };
        let mut words = cmd.split(' ');
        let Some(lean_path) = words.next().and_then(|w| w.strip_prefix("LEAN_PATH=")) else {
            continue;
        };
        let Some(lean) = words.next() else { continue };
        if !lean.ends_with("/lean") {
            continue;
        }
        let args: Vec<String> = words.map(|w| w.to_string()).collect();
        out.push((module, lean_path.to_string(), args));
    }
    out.sort();
    Ok(out)
}

/// Items for every module of `build` (see [`modules_of_build`]).
pub fn module_items(
    build: &Path,
    env: &[(String, String)],
    timeout: Duration,
) -> Result<Vec<Item>, String> {
    let mut items = vec![];
    for (module, lean_path, args) in modules_of_build(build)? {
        let inputs: Vec<PathBuf> = args
            .iter()
            .enumerate()
            .filter(|(i, a)| a.ends_with(".lean") || (*i > 0 && args[i - 1] == "--setup"))
            .map(|(_, a)| PathBuf::from(a))
            .collect();
        items.push(Item {
            id: module.clone(),
            task: Task::Module(ModuleTask {
                module,
                lean_path,
                args,
                env: env.to_vec(),
                inputs,
                timeout,
            }),
            cost: 10.0,
            serial: false,
        });
    }
    Ok(items)
}

/// What one side's compilation produced.
#[derive(Serialize, Deserialize, Clone, Debug)]
struct Compiled {
    exit: Exit,
    /// The `--json` messages, one per line.
    messages: String,
    /// The outputs' contents hashes, by output name (`olean`, `olean.server`, …).
    outputs: Vec<(String, String)>,
    declined: Option<String>,
    usage: Usage,
}

/// The command that compiles `t` on one side with every output redirected into `dir`, and the
/// outputs it writes (name, path). Used by the comparison and by `xtask perf`.
pub fn compile_spec(
    ctx: &Ctx,
    t: &ModuleTask,
    slean_side: bool,
    dir: &Path,
) -> Result<(Spec, Vec<(String, PathBuf)>), String> {
    let lean = match (&ctx.slean, slean_side) {
        (Some(_), true) => ctx.slean_toolchain()?.join("bin").join("lean"),
        _ => ctx.reference.bin("lean"),
    };
    // The arguments with every output redirected into `dir`.
    let mut args = t.args.clone();
    let mut outs: Vec<(String, PathBuf)> = vec![];
    for (i, name) in outputs_of(&t.args) {
        let p = dir.join(format!("out.{name}"));
        args[i] = p.to_string_lossy().to_string();
        outs.extend(files_of(name, &p));
    }
    let mut path = std::ffi::OsString::from(lean.parent().unwrap());
    if let Some(p) = std::env::var_os("PATH") {
        path.push(":");
        path.push(p);
    }
    let mut spec = toolchain::clean_env(Spec::new(&lean, &ctx.work))
        .args(&args)
        .env("LEAN_PATH", &t.lean_path)
        .env("PATH", path)
        .timeout(t.timeout);
    for (k, v) in &t.env {
        spec = spec.env(k, v);
    }
    if let (Some(sl), true) = (&ctx.slean, slean_side) {
        spec = sl.apply(spec);
    } else {
        for (k, v) in crate::corpus::reference_padding(ctx, false) {
            spec = spec.env(k, v);
        }
    }
    Ok((spec, outs))
}

fn compile(ctx: &Ctx, t: &ModuleTask, slean_side: bool) -> Result<Compiled, String> {
    compile_with(ctx, t, slean_side, false)
}

/// [`compile`], from the cache unless `fresh` (spec 040 FR58: a side whose `.olean` parts were not
/// kept runs again).
fn compile_with(
    ctx: &Ctx,
    t: &ModuleTask,
    slean_side: bool,
    fresh: bool,
) -> Result<Compiled, String> {
    let side_id = match (&ctx.slean, slean_side) {
        (Some(sl), true) => KeyBuilder::new("slean-side")
            .hash(sl.id)
            .hash(ctx.reference_id)
            .finish(),
        _ => ctx.reference_id,
    };
    let mut k = KeyBuilder::new("module");
    // 4: a module's `.ir` and `.ir.sig` are recorded and kept (spec 001 DEC-9). 3: both sides
    // padded to slean::ENV_SLOTS variables. spec 040 FR86: a module run in a worker is keyed apart.
    if slean_side && ctx.lake_workers {
        k.str("lake-worker");
    }
    k.u64(4)
        .u64(if slean_side {
            0
        } else {
            crate::corpus::reference_padding_count(ctx)
        })
        .hash(side_id)
        .str(&t.lean_path);
    for a in &t.args {
        k.str(a);
    }
    for (key, v) in &t.env {
        k.str(key).str(v);
    }
    for i in &t.inputs {
        k.str(&i.to_string_lossy()).hash(ctx.file_hash(i)?);
    }
    let key = k.finish().hex();
    let ns = if slean_side {
        "slean-module"
    } else {
        "reference-module"
    };
    if !fresh
        && let Some(c) = ctx.cache.get::<Compiled>(ns, &key)
        && cacheable(slean_side, &c.exit)
    {
        return Ok(c);
    }
    let dir = ctx.work.join("tmp").join("modules").join(&key[..16]);
    crate::fetch::remove_tree(&dir)?;
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let (mut spec, outs) = compile_spec(ctx, t, slean_side, &dir)?;
    // spec 040 FR101: what it costs, whatever else the machine does.
    spec.perf = process::perf_here();
    let out = dir.join("stdout.txt");
    let err = dir.join("stderr.txt");
    // spec 040 FR86: the slean side in a `lean --lake-worker` process, else in a `lean` of its own.
    let in_worker = (slean_side && ctx.lake_workers)
        .then(|| {
            crate::workers::run(
                &spec,
                &out,
                &err,
                ctx.jobs,
                &ctx.logs.join("lake-workers.log"),
            )
        })
        .flatten();
    let o = match in_worker {
        Some(o) => o?,
        None => process::run_split(&spec, &out, &err)?,
    };
    let messages = std::fs::read_to_string(&out).unwrap_or_default();
    let stderr = std::fs::read_to_string(&err).unwrap_or_default();
    let declined = if slean_side {
        slean::decline_reason(o.exit.code(), &format!("{messages}\n{stderr}"), true)
    } else {
        None
    };
    let mut outputs = vec![];
    for (name, p) in &outs {
        if !p.is_file() {
            continue;
        }
        // spec 040 FR58: an `.olean` part is kept under its hash, to be opened as a module; spec 001
        // DEC-9: the `.ir` and `.ir.sig` too, to compare the IR.
        if name.starts_with("olean") || name.starts_with("ir") {
            let bytes = std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()))?;
            let hex = crate::hash::bytes(&bytes).hex();
            crate::olean_store::put(&hex, &bytes);
            outputs.push((name.clone(), hex));
        } else {
            outputs.push((name.clone(), crate::hash::file(p)?.hex()));
        }
    }
    if let Some(keep) = &ctx.keep_outputs {
        keep_outputs(keep, &t.module, slean_side, &outs)?;
    }
    let c = Compiled {
        exit: o.exit,
        messages: if stderr.trim().is_empty() {
            messages
        } else {
            format!("{messages}\n[stderr]\n{stderr}")
        },
        outputs,
        declined,
        usage: o.usage,
    };
    crate::fetch::remove_tree(&dir)?;
    if cacheable(slean_side, &c.exit) {
        ctx.cache.put(ns, &key, &c)?;
    }
    Ok(c)
}

/// spec 040 FR47: whether a compile's result is kept (and reused): not a timeout, and on the
/// reference side only a success. The module is one Lake compiled, so a reference that fails it
/// again failed for its environment (Dec 13: Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.
/// Basic exited 1 on a loaded box shared with other runs), and a kept failure would repeat on
/// every later run.
fn cacheable(slean_side: bool, exit: &Exit) -> bool {
    !exit.limit() && (slean_side || *exit == Exit::Code(0))
}

/// `--keep-outputs DIR`: a compilation's output files copied to `DIR/<module>/<side>/`, for a diff
/// of what differs (spec 040 FR22).
fn keep_outputs(
    keep: &Path,
    module: &str,
    slean_side: bool,
    outs: &[(String, PathBuf)],
) -> Result<(), String> {
    let to = keep
        .join(module)
        .join(if slean_side { "slean" } else { "reference" });
    std::fs::create_dir_all(&to).map_err(|e| e.to_string())?;
    for (name, p) in outs {
        if p.is_file() {
            std::fs::copy(p, to.join(name)).map_err(|e| format!("{}: {e}", p.display()))?;
        }
    }
    Ok(())
}

/// The hashes of the outputs Lake's build wrote for the module (the paths in the arguments).
fn build_outputs(t: &ModuleTask) -> Result<Vec<(String, String)>, String> {
    let mut out = vec![];
    for (i, name) in outputs_of(&t.args) {
        for (name, f) in files_of(name, Path::new(&t.args[i])) {
            if f.is_file() {
                out.push((name, crate::hash::file(&f)?.hex()));
            }
        }
    }
    Ok(out)
}

fn differing_outputs(a: &[(String, String)], b: &[(String, String)]) -> Vec<String> {
    let mut names: Vec<&String> = a.iter().chain(b).map(|(n, _)| n).collect();
    names.sort();
    names.dedup();
    names
        .into_iter()
        .filter(|n| {
            a.iter().find(|(m, _)| m == *n).map(|x| &x.1)
                != b.iter().find(|(m, _)| m == *n).map(|x| &x.1)
        })
        .map(|n| n.to_string())
        .collect()
}

/// The end of a difference whose `.olean` parts were not kept on a side.
const NOT_KEPT: &str = "(no kept copy to compare as a module)";

/// What's said of a module's `.olean` files that aren't the reference's for the reason `why`.
pub(crate) fn not_the_module(why: &str) -> String {
    format!("(not the reference's module: {why})")
}

/// What differs between two compilations of one module.
#[derive(Debug, Default)]
struct Differences {
    /// Its outputs, with why.
    outputs: Vec<String>,
    /// Its theorems with another proof, where that's all that its `.olean` parts differ in.
    proofs: Vec<String>,
    /// What explains the other differences of its `.olean` parts, where there are such alone (spec 028 DEC-9).
    explained: Option<String>,
}

/// The outputs that differ between two compilations of one module (spec 040 FR58, spec 001
/// DEC-8): `.olean` parts whose bytes differ are none when `slean_olean::equiv` finds the same
/// module in the parts kept in `store`, nor an `.ir` or a `.c` whose module's IR differs by the
/// renumbering alone (spec 001 DEC-9); `.ilean` compares byte for byte.
fn module_differences(a: &[(String, String)], b: &[(String, String)], store: &Path) -> Differences {
    module_differences_with(a, b, store, &crate::olean_store::equivalent_parts)
}

fn module_differences_with(
    a: &[(String, String)],
    b: &[(String, String)],
    store: &Path,
    open: crate::olean_store::Compare<'_>,
) -> Differences {
    use crate::olean_store::Verdict;
    let differ = differing_outputs(a, b);
    if !differ
        .iter()
        .any(|n| n.starts_with("olean") || n == "ir" || n == "c")
    {
        return Differences {
            outputs: differ,
            ..Differences::default()
        };
    }
    let as_map = |v: &[(String, String)]| -> std::collections::BTreeMap<String, String> {
        v.iter()
            .filter(|(n, _)| n.starts_with("olean"))
            .map(|(n, h)| (format!("M.{n}"), h.clone()))
            .collect()
    };
    let verdict = differ
        .iter()
        .any(|n| n.starts_with("olean"))
        .then(|| {
            crate::olean_store::compare_modules(&as_map(a), &as_map(b), store, open).remove("M")
        })
        .flatten();
    // spec 001 DEC-9: the module's IR (its `.ir`, or its `.olean`'s IR declarations) compared up to
    // the renumbering, for an `.ir` and a `.c` (emitted from that IR) whose bytes differ.
    let ir = std::cell::OnceCell::new();
    let ir_verdict = || ir.get_or_init(|| ir_differences(a, b, store)).clone();
    let why = |n: &str| {
        if n == "ir" || n == "c" {
            return match ir_verdict() {
                Some(Ok(())) => None,
                Some(Err(why)) => Some(format!("(the module's IR is not the reference's: {why})")),
                None => Some(String::new()),
            };
        }
        match &verdict {
            Some(Verdict::Equivalent(_)) if n.starts_with("olean") => None,
            Some(Verdict::Different(why)) if n.starts_with("olean") => Some(not_the_module(why)),
            Some(Verdict::Unknown) if n.starts_with("olean") => Some(NOT_KEPT.into()),
            _ => Some(String::new()),
        }
    };
    // (the outputs that differ for one reason together, as they come)
    let mut out: Vec<(Vec<String>, String)> = Vec::new();
    for n in differ {
        match (why(&n), out.last_mut()) {
            (None, _) => {}
            (Some(why), Some((of, last))) if why == *last && why != NOT_KEPT => of.push(n),
            (Some(why), _) => out.push((vec![n], why)),
        }
    }
    let line = |(of, why): (Vec<String>, String)| format!("{} {why}", of.join(", "));
    let outputs = out.into_iter().map(|d| line(d).trim_end().to_string());
    let same = match verdict {
        Some(Verdict::Equivalent(same)) => same,
        _ => Default::default(),
    };
    Differences {
        outputs: outputs.collect(),
        proofs: same.proofs,
        explained: same.explained,
    }
}

/// spec 001 DEC-9: whether the two compilations' IR is the same up to the renumbering
/// (`crate::ir_equiv`): `Ok` when it differs only so, `Err` when it differs otherwise or is the
/// reference's byte for byte (C or an `.ir` differing from identical IR is a difference of its
/// own); `None` when a side's IR was not kept. The IR is the module's `.ir` (a module of the module
/// system), else the IR declarations its `.olean` keeps.
fn ir_differences(
    a: &[(String, String)],
    b: &[(String, String)],
    store: &Path,
) -> Option<Result<(), String>> {
    let hash =
        |v: &[(String, String)], n: &str| v.iter().find(|(m, _)| m == n).map(|x| x.1.clone());
    let read = |v: &[(String, String)]| {
        module_ir(&|n| hash(v, n).is_some(), &|n| {
            crate::olean_store::get(store, &hash(v, n)?)
        })
    };
    Some(ir_renumbered(read(a)?, read(b)?))
}

/// The IR of the module whose files, named by extension, `wrote` says a compilation wrote and
/// `file` gives: its `.ir` (a module of the module system), else the IR declarations its `.olean`
/// keeps; `None` when a file it is in is not there.
pub fn module_ir(
    wrote: &dyn Fn(&str) -> bool,
    file: &dyn Fn(&str) -> Option<PathBuf>,
) -> Option<Result<slean_ir::load::ModuleIr, String>> {
    let names: Vec<&str> = if wrote(Part::Ir.ext()) {
        Part::CODE.map(Part::ext).into()
    } else {
        let parts = Part::DATA.into_iter().map(Part::ext);
        parts.filter(|n| wrote(n)).collect()
    };
    if names.is_empty() {
        return None;
    }
    let files: Vec<PathBuf> = names.iter().map(|n| file(n)).collect::<Option<_>>()?;
    Some(
        slean_olean::image::Image::open_chain(&files)
            .map_err(|e| e.to_string())
            .and_then(|img| slean_ir::load::decode_module(&img).map_err(|e| e.to_string())),
    )
}

/// spec 001 DEC-9: `Ok` when the IR of two compilations of a module, whose C or `.ir` differs, is
/// the same up to the renumbering; `Err` when it differs otherwise, or not at all.
pub fn ir_renumbered(
    reference: Result<slean_ir::load::ModuleIr, String>,
    slean: Result<slean_ir::load::ModuleIr, String>,
) -> Result<(), String> {
    let (x, y) = (reference?, slean?);
    if x.decls == y.decls && x.init_decls == y.init_decls {
        return Err("it is the reference's byte for byte".into());
    }
    crate::ir_equiv::equivalent(&x, &y)
}

/// Compiles the module on both sides and compares.
pub fn check(ctx: &Ctx, item: &Item, t: &ModuleTask) -> Result<ItemResult, String> {
    let r = compile(ctx, t, false)?;
    let lake = build_outputs(t)?;
    let mut res = ItemResult {
        reference_ok: Some(true),
        reference_usage: Some(r.usage),
        ..ItemResult::new(&item.id, Mode::Elab)
    };
    let differ = differing_outputs(&r.outputs, &lake);
    if !differ.is_empty() {
        res.reference_ok = Some(false);
        res.reference_detail = format!(
            "compiled again, the reference writes different {} than its Lake build",
            differ.join(", ")
        );
    }
    if ctx.slean.is_none() {
        return Ok(res);
    }
    let s = compile(ctx, t, true)?;
    res.slean_usage = Some(s.usage);
    if let Some(reason) = s.declined {
        res.status = Status::Declined;
        res.decline_reason = Some(reason);
        return Ok(res);
    }
    if s.exit.limit() {
        res.status = Status::Timeout;
        return Ok(res);
    }
    let mut problems = vec![];
    if s.exit != r.exit {
        problems.push(format!("exit: reference {}, slean {}", r.exit, s.exit));
    }
    if !crate::normalize::same_messages(&s.messages, &r.messages) {
        problems.push(format!(
            "messages differ (- reference, + slean):\n{}",
            crate::normalize::line_diff(&r.messages, &s.messages, 30)
        ));
    }
    let store = ctx.work.join("olean-store");
    let mut differ = module_differences(&r.outputs, &s.outputs, &store);
    if differ.outputs.iter().any(|d| d.ends_with(NOT_KEPT)) {
        // spec 040 FR58: a side ran before its parts were kept: both run again, once.
        let r2 = compile_with(ctx, t, false, true)?;
        let s2 = compile_with(ctx, t, true, true)?;
        differ = module_differences(&r2.outputs, &s2.outputs, &store);
    }
    if !differ.outputs.is_empty() {
        let outputs = differ.outputs.join(", ");
        problems.push(format!("outputs differ: {outputs}"));
    }
    res.other_proofs = differ.proofs;
    if problems.is_empty() {
        res.status = Status::Pass;
        // spec 028 DEC-9: the module's explained differences, named.
        res.explained = differ.explained;
    } else {
        res.status = Status::Fail;
        res.detail = slean::truncate(&problems.join("\n"), 3000);
    }
    Ok(res)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::olean_store::Same;

    /// spec 040 FR47: a reference failure is not kept (the next run compiles again), a slean
    /// failure and any success are, a timeout never is (positive control: the reference's
    /// success is kept).
    #[test]
    fn reference_failures_are_compiled_again() {
        assert!(cacheable(false, &Exit::Code(0)));
        assert!(!cacheable(false, &Exit::Code(1)));
        assert!(cacheable(true, &Exit::Code(1)));
        assert!(cacheable(true, &Exit::Code(0)));
        assert!(!cacheable(true, &Exit::Timeout));
        assert!(!cacheable(false, &Exit::Timeout));
    }

    /// spec 040 FR22: `--keep-outputs` keeps each side's output files under
    /// `<dir>/<module>/<side>/`, named by output kind, skipping the ones not written.
    #[test]
    fn kept_outputs_land_under_the_module_and_side() {
        let d = std::env::temp_dir().join(format!("keep-outputs-{}", std::process::id()));
        let src = d.join("src");
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(src.join("A.olean"), b"olean").unwrap();
        let outs = vec![
            ("olean".to_string(), src.join("A.olean")),
            ("ilean".to_string(), src.join("A.ilean")),
        ];
        keep_outputs(&d.join("keep"), "M.A", true, &outs).unwrap();
        let kept = d.join("keep").join("M.A").join("slean");
        assert_eq!(std::fs::read(kept.join("olean")).unwrap(), b"olean");
        assert!(!kept.join("ilean").exists());
        keep_outputs(&d.join("keep"), "M.A", false, &outs).unwrap();
        assert!(
            d.join("keep")
                .join("M.A")
                .join("reference")
                .join("olean")
                .is_file()
        );
        std::fs::remove_dir_all(&d).unwrap();
    }

    fn outs(v: &[(&str, &str)]) -> Vec<(String, String)> {
        v.iter()
            .map(|(a, b)| (a.to_string(), b.to_string()))
            .collect()
    }

    /// spec 040 FR58 (spec 001 DEC-8): a module's `.olean` parts whose bytes differ are no
    /// difference when they open as the same module, one naming why when not, and one asking
    /// for another run when a side's parts were not kept; `.ilean` still compares byte for byte
    /// (positive control: identical outputs differ nowhere). What differs for one reason is said once. The theorems with
    /// another proof are no difference, and named.
    #[test]
    fn module_olean_parts_compare_as_modules() {
        let store =
            std::env::temp_dir().join(format!("slean-oracle-modules-store-{}", std::process::id()));
        crate::olean_store::set_dir(store.clone());
        let store = crate::olean_store::dir()
            .map(Path::to_path_buf)
            .unwrap_or(store);
        for h in ["b01", "b02", "b03", "b04"] {
            crate::olean_store::put(h, h.as_bytes());
        }
        let r = outs(&[("olean", "b01"), ("olean.private", "b03"), ("ilean", "1")]);
        let s = outs(&[("olean", "b02"), ("olean.private", "b04"), ("ilean", "2")]);
        let same = |_: &[(Part, PathBuf)], _: &[(Part, PathBuf)]| {
            Ok(Same {
                proofs: vec!["t".into()],
                explained: Some("certificates".into()),
            })
        };
        let other = |_: &[(Part, PathBuf)], _: &[(Part, PathBuf)]| Err("decl x".to_string());
        let d = module_differences_with(&r, &s, &store, &same);
        assert_eq!(
            (d.outputs, d.proofs, d.explained.as_deref()),
            (vec!["ilean".into()], vec!["t".into()], Some("certificates"))
        );
        let d = module_differences_with(&r, &s, &store, &other);
        assert_eq!(
            d.outputs,
            [
                "ilean",
                "olean, olean.private (not the reference's module: decl x)"
            ]
        );
        assert!(d.proofs.is_empty());
        let unkept = outs(&[("olean", "ffff"), ("olean.private", "b03"), ("ilean", "1")]);
        let d = module_differences_with(&r, &unkept, &store, &same);
        assert_eq!(d.outputs, [format!("olean {NOT_KEPT}")]);
        let d = module_differences_with(&r, &r, &store, &other);
        assert!(d.outputs.is_empty() && d.proofs.is_empty() && d.explained.is_none());
    }

    /// spec 001 DEC-9: a module's C (or `.ir`) whose bytes differ is no difference only when the
    /// module's IR differs from the reference's by the renumbering alone (tests/pkg/float, Mathlib's
    /// Algebra.Order.Field.Power under native SynthInstance): C differing from IR that is the
    /// reference's byte for byte stays a difference (positive control: stock Lean's own
    /// `Init.Prelude` on both sides, its C differing), and so does C whose module's IR was not kept.
    #[test]
    fn c_differs_only_with_its_ir() {
        let Some(sysroot) = slean_test_env::stock_lean() else {
            return;
        };
        let olean = std::fs::read(sysroot.join("lib/lean/Init/Prelude.olean")).unwrap();
        let store =
            std::env::temp_dir().join(format!("slean-oracle-modules-c-{}", std::process::id()));
        crate::olean_store::set_dir(store.clone());
        let store = crate::olean_store::dir()
            .map(Path::to_path_buf)
            .unwrap_or(store);
        let h = crate::hash::bytes(&olean).hex();
        crate::olean_store::put(&h, &olean);
        let same = |_: &[(Part, PathBuf)], _: &[(Part, PathBuf)]| Ok(Same::default());
        let r = outs(&[("olean", &h), ("c", "c01")]);
        let s = outs(&[("olean", &h), ("c", "c02")]);
        let d = module_differences_with(&r, &s, &store, &same).outputs;
        assert_eq!(d.len(), 1, "{d:?}");
        assert!(
            d[0].starts_with("c (") && d[0].contains("byte for byte"),
            "{d:?}"
        );
        let unkept = outs(&[("olean", "ffff"), ("c", "c02")]);
        let d = module_differences_with(&r, &unkept, &store, &same).outputs;
        assert!(d.contains(&"c".to_string()), "{d:?}");
    }

    /// spec 040 FR58: of what Lake's build of a module wrote, every file is held against what the reference writes when it
    /// compiles the module again, its IR beside its `.olean` too. (Until Dec 24, 2026 the IR was left out there, and the
    /// reference counted as another one than itself in each of Mathlib's modules.)
    #[test]
    fn lake_s_files_of_a_module_are_those_of_a_compilation() {
        let dir = std::env::temp_dir().join(format!("slean-modules-files-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let at = |name: &str| dir.join(format!("A.{name}")).to_string_lossy().to_string();
        let args = [
            "A.lean",
            "-o",
            &at("olean"),
            "-i",
            &at("ilean"),
            "-c",
            &at("c"),
        ];
        let t = ModuleTask {
            module: "A".into(),
            lean_path: String::new(),
            args: args.map(String::from).into(),
            env: vec![],
            inputs: vec![],
            timeout: Duration::ZERO,
        };
        let parts = Part::LEVELS.map(Part::ext);
        let written: Vec<&str> = parts.into_iter().chain(["ilean", "c"]).collect();
        for name in &written {
            std::fs::write(at(name), name).unwrap();
        }
        let names = |files: Vec<(String, String)>| files.into_iter().map(|(name, _)| name);
        let found: Vec<String> = names(build_outputs(&t).unwrap()).collect();
        assert_eq!(found, written);
        std::fs::remove_file(at("ir")).unwrap();
        assert!(!names(build_outputs(&t).unwrap()).any(|name| name == "ir"));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn outputs_compare_by_name_and_hash() {
        let a = outs(&[("olean", "1"), ("ilean", "2"), ("c", "3")]);
        assert!(differing_outputs(&a, &a).is_empty());
        let b = outs(&[("olean", "1"), ("ilean", "9"), ("olean.private", "4")]);
        assert_eq!(
            differing_outputs(&a, &b),
            vec![
                "c".to_string(),
                "ilean".to_string(),
                "olean.private".to_string()
            ]
        );
    }

    #[test]
    fn trace_commands_are_parsed() {
        let dir = std::env::temp_dir().join(format!("slean-modules-test-{}", std::process::id()));
        let lib = dir.join("lib").join("lean").join("A");
        std::fs::create_dir_all(&lib).unwrap();
        std::fs::write(
            lib.join("B.trace"),
            r#"{"log":[{"message":".> LEAN_PATH=/x:/y /t/bin/lean /p/A/B.lean -o /b/A/B.olean -i /b/A/B.ilean -c /b/ir/A/B.c --setup /b/ir/A/B.setup.json --json","level":"trace"}]}"#,
        )
        .unwrap();
        std::fs::write(lib.join("C.trace"), r#"{"log":[]}"#).unwrap();
        let m = modules_of_build(&dir).unwrap();
        assert_eq!(m.len(), 1);
        assert_eq!(m[0].0, "A.B");
        assert_eq!(m[0].1, "/x:/y");
        assert_eq!(m[0].2[0], "/p/A/B.lean");
        assert_eq!(m[0].2.last().unwrap(), "--json");
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
