//! `cargo xtask lake-plan-check --fuzz N` (spec 031 FR109): the plan cache of slean's
//! `lake build` (FR106, FR108, FR112) held to stock Lake over N random changes. The changes go to
//! a workspace this check writes, and to a copy of it stock Lake builds:
//! - value and comment edits, and imports added or removed;
//! - a module that fails to elaborate, and its fix;
//! - a module deleted, restored or added;
//! - a file reverted to an earlier version, or only touched;
//! - a build output deleted;
//! - an edit of a path dependency's module, and of the lakefile;
//! - an edit built in the same second.
//!
//! After each change, slean's `lake build` and stock's must have the same exit code and output.
//! When both builds succeed, `lake env lean` of a probe that evaluates every module's value must
//! print the same: a module the plan answered from a stale record would print another value. Some
//! changes are followed by a second, unchanged build, held to stock's in the same way.

use crate::lake_plan_check::{Ctx, Run, lake, normalized, settle};
use std::path::{Path, PathBuf};
use std::process::Command;

/// A xorshift64* generator: the change sequence of a seed, printed so a failure is replayed by
/// its seed.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

/// A module of the workspace: `Fz/M<k>.lean`.
#[derive(Clone, PartialEq)]
struct Module {
    /// Earlier modules it imports (by number), and whether it imports the dependency's module.
    imports: Vec<usize>,
    dep: bool,
    value: u32,
    comments: u32,
    /// It holds a theorem that does not elaborate.
    error: bool,
}

struct Model {
    mods: Vec<Module>,
    /// The modules deleted (their files gone, still imported).
    deleted: Vec<bool>,
    /// Each module's earlier versions.
    history: Vec<Vec<Module>>,
    dep_value: u32,
    lakefile_comments: u32,
}

impl Model {
    fn render(&self, k: usize) -> String {
        let m = &self.mods[k];
        let mut s = String::new();
        for i in &m.imports {
            s.push_str(&format!("import Fz.M{i}\n"));
        }
        if m.dep {
            s.push_str("import Dep.X\n");
        }
        s.push_str("namespace Fz\n");
        let mut sum = format!("{}", m.value);
        for i in &m.imports {
            sum.push_str(&format!(" + v{i}"));
        }
        if m.dep {
            sum.push_str(" + Dep.dx");
        }
        s.push_str(&format!("def v{k} : Nat := {sum}\n"));
        s.push_str(&format!("theorem t{k} : v{k} = v{k} := rfl\n"));
        if m.error {
            s.push_str(&format!("theorem bad{k} : (1 : Nat) = 2 := rfl\n"));
        }
        s.push_str("end Fz\n");
        for c in 0..m.comments {
            s.push_str(&format!("-- fuzz comment {c}\n"));
        }
        s
    }

    fn root(&self) -> String {
        (0..self.mods.len())
            .map(|k| format!("import Fz.M{k}\n"))
            .collect()
    }

    fn probe(&self) -> String {
        let live: Vec<String> = (0..self.mods.len())
            .filter(|k| !self.deleted[*k])
            .map(|k| format!("Fz.v{k}"))
            .collect();
        format!("import Fz\n#eval [{}]\n", live.join(", "))
    }

    fn lakefile(&self) -> String {
        let mut s = String::from(
            "import Lake\nopen Lake DSL\n\npackage fz\n\nrequire dep from \"./vendor/dep\"\n\n@[default_target]\nlean_lib Fz\n",
        );
        for c in 0..self.lakefile_comments {
            s.push_str(&format!("-- fuzz comment {c}\n"));
        }
        s
    }

    /// Writes the model's files into the copy `dir`, each only when its contents changed (an
    /// unchanged file keeps its stamp, as an editor that saves nothing leaves it).
    fn write(&self, dir: &Path) -> Result<(), String> {
        let put = |rel: &str, text: &str| -> Result<(), String> {
            let p = dir.join(rel);
            if std::fs::read_to_string(&p).ok().as_deref() == Some(text) {
                return Ok(());
            }
            if let Some(d) = p.parent() {
                std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
            }
            std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))
        };
        put("lakefile.lean", &self.lakefile())?;
        put("lean-toolchain", "leanprover/lean4:v4.36.0\n")?;
        put("Fz.lean", &self.root())?;
        put("Probe.lean", &self.probe())?;
        put(
            "vendor/dep/lakefile.lean",
            "import Lake\nopen Lake DSL\n\npackage dep\n\n@[default_target]\nlean_lib Dep\n",
        )?;
        put("vendor/dep/lean-toolchain", "leanprover/lean4:v4.36.0\n")?;
        put("vendor/dep/Dep.lean", "import Dep.X\n")?;
        put(
            "vendor/dep/Dep/X.lean",
            &format!(
                "namespace Dep\ndef dx : Nat := {}\nend Dep\n",
                self.dep_value
            ),
        )?;
        for k in 0..self.mods.len() {
            let rel = format!("Fz/M{k}.lean");
            if self.deleted[k] {
                let p = dir.join(&rel);
                if p.exists() {
                    std::fs::remove_file(&p).map_err(|e| format!("{}: {e}", p.display()))?;
                }
            } else {
                put(&rel, &self.render(k))?;
            }
        }
        Ok(())
    }

    fn add(&mut self, rng: &mut Rng) {
        let k = self.mods.len();
        let imports: Vec<usize> = (0..k).filter(|_| rng.below(3) == 0).collect();
        let m = Module {
            imports,
            dep: rng.below(4) == 0,
            value: rng.below(10) as u32,
            comments: 0,
            error: false,
        };
        self.mods.push(m.clone());
        self.deleted.push(false);
        self.history.push(vec![m]);
    }
}

/// One random change of the model (its name printed), or a file touched or an output deleted
/// (`touch`/`outputs`: the module whose source or outputs the step changes on disk).
struct Change {
    name: String,
    touch: Option<usize>,
    outputs: Option<usize>,
    hurried: bool,
}

fn change(model: &mut Model, rng: &mut Rng) -> Change {
    let n = model.mods.len();
    let mut c = Change {
        name: String::new(),
        touch: None,
        outputs: None,
        hurried: false,
    };
    let live: Vec<usize> = (0..n).filter(|k| !model.deleted[*k]).collect();
    let pick = |rng: &mut Rng, v: &[usize]| v[rng.below(v.len())];
    // A broken workspace (a module failing or deleted) is mostly repaired next, so that most
    // builds succeed and reuse their plans.
    if rng.below(5) < 3 {
        if let Some(k) = (0..n).find(|k| model.deleted[*k]) {
            model.deleted[k] = false;
            c.name = format!("M{k} restored");
            return c;
        }
        if let Some(k) = (0..n).find(|k| model.mods[*k].error) {
            model.mods[k].error = false;
            model.history[k].push(model.mods[k].clone());
            c.name = format!("M{k} fixed");
            return c;
        }
    }
    loop {
        let k = pick(rng, &live);
        let before = model.mods[k].clone();
        match rng.below(16) {
            0..=3 => {
                model.mods[k].value += 1;
                c.name = format!("value of M{k}");
            }
            4 => {
                model.mods[k].comments += 1;
                c.name = format!("comment in M{k}");
            }
            5 if k > 0 => {
                let j = rng.below(k);
                if model.mods[k].imports.contains(&j) {
                    continue;
                }
                model.mods[k].imports.push(j);
                model.mods[k].imports.sort_unstable();
                c.name = format!("M{k} imports M{j}");
            }
            6 if !model.mods[k].imports.is_empty() => {
                let at = rng.below(model.mods[k].imports.len());
                let j = model.mods[k].imports.remove(at);
                c.name = format!("M{k} no longer imports M{j}");
            }
            7 => {
                model.mods[k].error = !model.mods[k].error;
                c.name = format!(
                    "M{k} {}",
                    if model.mods[k].error {
                        "fails"
                    } else {
                        "fixed"
                    }
                );
            }
            8 if live.len() > 2 => {
                model.deleted[k] = true;
                c.name = format!("M{k} deleted");
                return c;
            }
            9 => {
                let Some(d) = (0..n).find(|j| model.deleted[*j]) else {
                    continue;
                };
                model.deleted[d] = false;
                c.name = format!("M{d} restored");
                return c;
            }
            10 => {
                c.touch = Some(k);
                c.name = format!("M{k} touched");
                return c;
            }
            11 => {
                c.outputs = Some(k);
                c.name = format!("M{k}'s outputs deleted");
                return c;
            }
            12 => {
                model.dep_value += 1;
                c.name = "the dependency's value".into();
                return c;
            }
            13 => {
                if rng.below(2) == 0 {
                    model.lakefile_comments += 1;
                    c.name = "the lakefile's comment".into();
                } else {
                    model.add(rng);
                    c.name = format!("M{n} added");
                }
                return c;
            }
            14 => {
                let h = &model.history[k];
                let Some(old) = h.iter().rev().find(|m| **m != before).cloned() else {
                    continue;
                };
                model.mods[k] = old;
                c.name = format!("M{k} reverted");
            }
            15 => {
                model.mods[k].value += 1;
                c.hurried = true;
                c.name = format!("value of M{k}, built in the same second");
            }
            _ => continue,
        }
        if model.mods[k] != before {
            model.history[k].push(model.mods[k].clone());
        }
        return c;
    }
}

/// `lake env lean Probe.lean` in the copy of slean or stock.
fn probe(ctx: &Ctx, slean: bool) -> Run {
    let (bin, dir) = if slean {
        (&ctx.slean_lake, &ctx.s)
    } else {
        (&ctx.stock_lake, &ctx.t)
    };
    let mut c = Command::new(bin);
    c.args(["env", "lean", "Probe.lean"]).current_dir(dir);
    if let Some(d) = bin.parent() {
        let path = std::env::var_os("PATH").unwrap_or_default();
        let mut paths = vec![d.to_path_buf()];
        paths.extend(std::env::split_paths(&path));
        if let Ok(p) = std::env::join_paths(paths) {
            c.env("PATH", p);
        }
    }
    c.env("CI", "1");
    match c.output() {
        Ok(o) => Run {
            code: o.status.code().unwrap_or(-1),
            out: o.stdout,
            err: o.stderr,
            plan: Vec::new(),
        },
        Err(e) => Run {
            code: -1,
            out: Vec::new(),
            err: e.to_string().into_bytes(),
            plan: Vec::new(),
        },
    }
}

/// The differences of slean's run from stock's, by what they are. A job that succeeded without
/// messages (`✔ [n/N] Built M`) is left out: slean's Lake keeps a module that read nothing a
/// change made (spec 043 FR16, DIFFERENCES.md), where stock builds it again; the probe reads its
/// value back.
fn compare(what: &str, ctx: &Ctx, s: &Run, t: &Run) -> Option<String> {
    if s.code != t.code {
        return Some(format!("{what}: exit code {} (stock {})", s.code, t.code));
    }
    let lines = |b: &[u8], ws: &Path| -> Vec<String> {
        normalized(b, ws)
            .into_iter()
            .filter(|l| !l.starts_with("✔ "))
            .collect()
    };
    if lines(&s.out, &ctx.s) != lines(&t.out, &ctx.t)
        || lines(&s.err, &ctx.s) != lines(&t.err, &ctx.t)
    {
        return Some(format!(
            "{what}: output differs from stock's:\n--- slean\n{}{}--- stock\n{}{}",
            String::from_utf8_lossy(&s.out),
            String::from_utf8_lossy(&s.err),
            String::from_utf8_lossy(&t.out),
            String::from_utf8_lossy(&t.err)
        ));
    }
    None
}

/// The fuzz run: `steps` changes of the seed `seed`'s sequence, in a workspace under `scratch`.
pub fn fuzz(slean: &Path, stock: &Path, steps: usize, seed: u64, scratch: &Path) -> Vec<String> {
    let ctx = Ctx {
        slean_lake: slean.join("bin").join("lake"),
        stock_lake: stock.join("bin").join("lake"),
        s: scratch.join("slean"),
        t: scratch.join("stock"),
        file: String::new(),
        log: scratch.join("plan.log"),
    };
    let mut fails = Vec::new();
    let mut rng = Rng(seed.max(1));
    let mut model = Model {
        mods: Vec::new(),
        deleted: Vec::new(),
        history: Vec::new(),
        dep_value: 5,
        lakefile_comments: 0,
    };
    for _ in 0..6 {
        model.add(&mut rng);
    }
    for dir in [&ctx.s, &ctx.t] {
        if let Err(e) = model.write(dir) {
            return vec![format!("writing the workspace: {e}")];
        }
    }
    let first = (lake(&ctx, true, &[]), lake(&ctx, false, &[]));
    if let Some(d) = compare("the first build", &ctx, &first.0, &first.1) {
        fails.push(d);
    }
    settle();
    for step in 0..steps {
        let c = change(&mut model, &mut rng);
        for dir in [&ctx.s, &ctx.t] {
            let r = model.write(dir).and_then(|()| {
                if let Some(k) = c.touch {
                    let p = dir.join(format!("Fz/M{k}.lean"));
                    let f = std::fs::File::options()
                        .append(true)
                        .open(&p)
                        .map_err(|e| format!("{}: {e}", p.display()))?;
                    f.set_modified(std::time::SystemTime::now())
                        .map_err(|e| format!("{}: {e}", p.display()))?;
                }
                if let Some(k) = c.outputs {
                    remove_outputs(dir, k)?;
                }
                Ok(())
            });
            if let Err(e) = r {
                fails.push(format!("step {step} ({}): applying it: {e}", c.name));
            }
        }
        if !c.hurried {
            settle();
        }
        let s = lake(&ctx, true, &[]);
        let t = lake(&ctx, false, &[]);
        println!(
            "  {step:>3} {:<44} exit {} (stock {}), plan: {}",
            c.name,
            s.code,
            t.code,
            s.plan.join("; ")
        );
        let what = format!("step {step} ({})", c.name);
        if let Some(d) = compare(&what, &ctx, &s, &t) {
            fails.push(d);
        }
        if s.code == 0 && t.code == 0 {
            let (ps, pt) = (probe(&ctx, true), probe(&ctx, false));
            if let Some(d) = compare(&format!("{what}, the probe"), &ctx, &ps, &pt) {
                fails.push(d);
            }
        }
        // Now and then the next build changes nothing: a replay, held to stock's no-op build.
        if rng.below(3) == 0 {
            settle();
            let s = lake(&ctx, true, &[]);
            let t = lake(&ctx, false, &[]);
            if let Some(d) = compare(&format!("{what}, built again"), &ctx, &s, &t) {
                fails.push(d);
            }
        }
        settle();
    }
    fails
}

/// Deletes the build outputs of the module `Fz.M<k>` in the copy `dir` (whatever their
/// extensions: stock's `.olean`, slean's `.slean`, `.ilean`, `.trace`, the IR's files).
fn remove_outputs(dir: &Path, k: usize) -> Result<(), String> {
    let stem = format!("M{k}");
    for sub in ["lib/lean/Fz", "ir/Fz"] {
        let d: PathBuf = dir.join(".lake").join("build").join(sub);
        let Ok(entries) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in entries.filter_map(Result::ok) {
            let name = e.file_name().to_string_lossy().into_owned();
            if name.split('.').next() == Some(stem.as_str()) {
                std::fs::remove_file(e.path())
                    .map_err(|x| format!("{}: {x}", e.path().display()))?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR109: a seed makes the same change sequence, and every change it makes keeps
    /// the model's imports acyclic (a module imports only earlier ones).
    #[test]
    fn a_seed_makes_the_same_acyclic_changes() {
        let run = |seed| {
            let mut rng = Rng(seed);
            let mut model = Model {
                mods: Vec::new(),
                deleted: Vec::new(),
                history: Vec::new(),
                dep_value: 5,
                lakefile_comments: 0,
            };
            for _ in 0..6 {
                model.add(&mut rng);
            }
            let names: Vec<String> = (0..200)
                .map(|_| change(&mut model, &mut rng).name)
                .collect();
            for (k, m) in model.mods.iter().enumerate() {
                assert!(m.imports.iter().all(|i| *i < k));
            }
            (
                names,
                (0..model.mods.len())
                    .map(|k| model.render(k))
                    .collect::<Vec<_>>(),
            )
        };
        assert!(run(7) == run(7));
        assert!(run(7) != run(8));
    }
}
