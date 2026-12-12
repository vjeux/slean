//! `cargo xtask builtin-attrs`: the registration attributes of spec 016 FR44 for a crate's ported
//! simprocs, cbv simprocs and grind propagators, read from the original. For each hygienic
//! `<…>._regBuiltin.<decl>.declare_N._@…` init entry of the crate's modules, the original's IR
//! gives what the entry registers: the keys term it passes (evaluated: its closed terms build
//! `DiscrTree.Key`s from names and literals), whether it is a dsimproc, the simp sets and the
//! `post` flag its attribute entries pass, a cbv simproc's phase, a propagator's direction and the
//! function symbol it is registered under (not its own name). The module's Lean source gives the
//! declaration's line, and the crate's ports.txt the Rust function, above which `--write` puts the
//! attribute (`#[lean_obj::builtin_simproc]`, `builtin_dsimproc`, `builtin_cbv_simproc`,
//! `builtin_grind_propagator`). `SLEAN_BUILTIN_CHECK=1` then compares what each registers with
//! what the original does.

use slean_ir::name::{Comp, Name};
use slean_ir::types::{Arg, Decl, Expr, FnBody, Instr, LitVal, Nat, Terminal};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  builtin-attrs --crate C [--module M]... [--propagators] [--write]
      The simproc and cbv simproc registration attributes (spec 016 FR44) for the crate's ported
      declarations whose hygienic declare_N init entries register them: keys, dsimproc, simp sets,
      pre/post and cbv phase from the original's IR, the line from the Lean source, the function
      from ports.txt. Prints them; --write puts each above its Rust function (skipping functions
      that already carry one). --module limits it to the named modules; --propagators does the
      grind propagators instead, each keyed by the function symbol it is registered under.
      --fr19 does spec 002 FR19's keyed attributes (term_elab, tactic, command_elab, macro, …), doc
      strings and declaration ranges for the crate's unregistered builtin init steps (link-check
      --startup-gap's list): one attribute per declaration, from its _regBuiltin entries' IR.
      --fr19 --owner O without --crate runs every crate on the modules O owns (porting's owner
      table); each run lists the steps whose declaration has no port.
";

/// A value of a closed term, as far as keys need.
#[derive(Clone, Debug, PartialEq)]
enum V {
    Nat(u64),
    Str(String),
    Name(Vec<Comp>),
    Ctor(String, Vec<V>),
    Array(Vec<V>),
    Erased,
}

/// Evaluates the IR's closed terms (parameterless declarations) of one module.
struct Eval<'a> {
    decls: &'a HashMap<Name, &'a Decl>,
    memo: HashMap<Name, Result<V, String>>,
}

impl<'a> Eval<'a> {
    fn closed(&mut self, n: &Name) -> Result<V, String> {
        if let Some(v) = self.memo.get(n) {
            return v.clone();
        }
        let r = match self.decls.get(n) {
            Some(Decl::Fdecl { params, body, .. }) if params.is_empty() => self.body(body, &[]),
            Some(_) => Err(format!("{n} is not a closed term")),
            None => Err(format!("{n} is not in the module's IR")),
        };
        self.memo.insert(n.clone(), r.clone());
        r
    }

    /// Runs a straight-line body; `stop_at` names callees whose call ends the run (`Err` carries
    /// nothing then: the caller reads the call's arguments instead).
    fn body(&mut self, b: &FnBody, _stop_at: &[&str]) -> Result<V, String> {
        let mut env: HashMap<u32, V> = HashMap::new();
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, _, e) => {
                    let v = self.expr(e, &env)?;
                    env.insert(*x, v);
                }
                Instr::Inc { .. } | Instr::Dec { .. } => {}
                other => return Err(format!("unsupported instruction {other:?}")),
            }
        }
        match &b.term {
            Terminal::Ret(Arg::Var(x)) => env.get(x).cloned().ok_or("unbound result".into()),
            other => Err(format!("unsupported terminal {other:?}")),
        }
    }

    fn arg(&self, a: &Arg, env: &HashMap<u32, V>) -> Result<V, String> {
        match a {
            Arg::Var(x) => env.get(x).cloned().ok_or_else(|| format!("unbound x_{x}")),
            Arg::Erased => Ok(V::Erased),
        }
    }

    fn expr(&mut self, e: &Expr, env: &HashMap<u32, V>) -> Result<V, String> {
        let args = |s: &mut Self, xs: &[Arg]| -> Result<Vec<V>, String> {
            xs.iter().map(|a| s.arg(a, env)).collect()
        };
        Ok(match e {
            Expr::Lit(LitVal::Num(Nat::Small(n)), _) => V::Nat(*n),
            Expr::Lit(LitVal::Str(s), _) => V::Str(s.clone()),
            Expr::Lit(other, _) => return Err(format!("unsupported literal {other:?}")),
            Expr::Box(_, x) | Expr::Unbox(x) => env
                .get(x)
                .cloned()
                .ok_or_else(|| format!("unbound x_{x}"))?,
            Expr::Ctor(info, xs) => {
                let c = info.name.to_string();
                if c == "Lean.Name.anonymous._impl" || c == "Lean.Name.anonymous" {
                    V::Name(Vec::new())
                } else {
                    V::Ctor(c, args(self, xs)?)
                }
            }
            Expr::Fap(f, xs) => {
                let vs = args(self, xs)?;
                let f = f.to_string();
                if let Some(k) = f.strip_prefix("Lean.Name.mkStr")
                    && k.parse::<u32>().is_ok()
                {
                    let mut comps = Vec::new();
                    for v in vs {
                        match v {
                            V::Str(s) => comps.push(Comp::Str(s.into())),
                            other => return Err(format!("{f}: a component {other:?}")),
                        }
                    }
                    return Ok(V::Name(comps));
                }
                match (f.as_str(), vs.as_slice()) {
                    ("Lean.Name.str._override" | "Lean.Name.mkStr", [V::Name(p), V::Str(s)]) => {
                        let mut p = p.clone();
                        p.push(Comp::Str(s.as_str().into()));
                        V::Name(p)
                    }
                    ("Lean.Name.num._override" | "Lean.Name.mkNum", [V::Name(p), V::Nat(n)]) => {
                        let mut p = p.clone();
                        p.push(Comp::Num(*n));
                        V::Name(p)
                    }
                    ("Array.mkEmpty" | "Array.emptyWithCapacity", _) => V::Array(Vec::new()),
                    ("Array.push", [_, V::Array(a), v]) => {
                        let mut a = a.clone();
                        a.push(v.clone());
                        V::Array(a)
                    }
                    (_, []) => self.closed(&Name::parse_escaped(&f))?,
                    _ => return Err(format!("unsupported call {f}")),
                }
            }
            other => return Err(format!("unsupported expression {other:?}")),
        })
    }
}

/// A name as the registry's attributes write it: components joined by `.` (spec 016 FR44's
/// runtime parser reads a numeric component as `Name.num`).
fn dotted(comps: &[Comp]) -> Result<String, String> {
    let mut parts = Vec::new();
    for c in comps {
        match c {
            Comp::Str(s) => {
                if s.contains('.') || s.contains(' ') || (!s.is_empty() && s.parse::<u64>().is_ok())
                {
                    return Err(format!("name component `{s}` has no dotted form"));
                }
                parts.push(s.to_string());
            }
            Comp::Num(n) => parts.push(n.to_string()),
        }
    }
    Ok(parts.join("."))
}

/// A `DiscrTree.Key` in the attributes' syntax.
fn key(v: &V) -> Result<String, String> {
    let nat = |v: &V| match v {
        V::Nat(n) => Ok(*n),
        other => Err(format!("a key's number {other:?}")),
    };
    let name = |v: &V| match v {
        V::Name(c) => dotted(c),
        other => Err(format!("a key's name {other:?}")),
    };
    let V::Ctor(c, fs) = v else {
        return Err(format!("a key {v:?}"));
    };
    Ok(
        match (c.strip_prefix("Lean.Meta.DiscrTree.Key."), fs.as_slice()) {
            (Some("star"), []) => "*".into(),
            (Some("other"), []) => "o".into(),
            (Some("arrow"), []) => "->".into(),
            (Some("const"), [n, a]) => format!("c:{}:{}", name(n)?, nat(a)?),
            (Some("proj"), [n, i, a]) => format!("p:{}:{}:{}", name(n)?, nat(i)?, nat(a)?),
            (Some("lit"), [V::Ctor(l, xs)]) => match (l.as_str(), xs.as_slice()) {
                ("Lean.Literal.natVal", [V::Nat(n)]) => format!("n:{n}"),
                ("Lean.Literal.strVal", [V::Str(s)]) if !s.contains(' ') && !s.is_empty() => {
                    format!("s:{s}")
                }
                _ => return Err(format!("a literal key {l} {xs:?}")),
            },
            _ => return Err(format!("a key {c} {fs:?}")),
        },
    )
}

/// What a declaration's `declare_N` entries register.
#[derive(Default, Debug)]
struct Reg {
    decl: String,
    keys: Option<Result<Vec<String>, String>>,
    dsimproc: bool,
    cbv: bool,
    sets: Vec<&'static str>,
    post: Option<bool>,
    phase: Option<&'static str>,
    /// A grind propagator's key (the function symbol it is registered under, not its own name)
    /// and directions.
    propagator: Option<Result<String, String>>,
    up: bool,
    down: bool,
}

/// The registration call of an init entry's body: callee and argument values.
fn registration_call(ev: &mut Eval<'_>, body: &FnBody) -> Option<(String, Vec<Result<V, String>>)> {
    let mut env: HashMap<u32, Result<V, String>> = HashMap::new();
    for i in &body.instrs {
        let Instr::Vdecl(x, _, e) = i else { continue };
        if let Expr::Fap(f, xs) = e {
            let f = f.to_string();
            if KINDS.iter().any(|(c, _)| *c == f) {
                let vals = xs
                    .iter()
                    .map(|a| match a {
                        Arg::Var(x) => env
                            .get(x)
                            .cloned()
                            .unwrap_or_else(|| Err(format!("unbound x_{x}"))),
                        Arg::Erased => Ok(V::Erased),
                    })
                    .collect();
                return Some((f, vals));
            }
        }
        let plain: HashMap<u32, V> = env
            .iter()
            .filter_map(|(k, v)| v.as_ref().ok().map(|v| (*k, v.clone())))
            .collect();
        env.insert(*x, ev.expr(e, &plain));
    }
    None
}

/// The registration functions read here, by kind.
const KINDS: &[(&str, &str)] = &[
    ("Lean.Meta.Simp.registerBuiltinSimproc", "SimprocDecl"),
    ("Lean.Meta.Simp.registerBuiltinDSimproc", "DSimprocDecl"),
    ("Lean.Meta.Simp.addSimprocBuiltinAttr", "SimprocAttr"),
    ("Lean.Meta.Simp.addSEvalprocBuiltinAttr", "SEvalprocAttr"),
    (
        "Lean.Meta.Tactic.Cbv.registerBuiltinCbvSimproc",
        "CbvSimprocDecl",
    ),
    (
        "Lean.Meta.Tactic.Cbv.addCbvSimprocBuiltinAttr",
        "CbvSimprocAttr",
    ),
    (
        "Lean.Meta.Grind.registerBuiltinUpwardPropagator",
        "GrindUpPropagator",
    ),
    (
        "Lean.Meta.Grind.registerBuiltinDownwardPropagator",
        "GrindDownPropagator",
    ),
];

/// The declaration a hygienic registration entry is for: `<…>._regBuiltin.<decl>.declare_N._@…`.
fn registered_decl(entry: &str) -> Option<String> {
    let (_, rest) = entry.split_once("._regBuiltin.")?;
    let (decl, after) = rest.split_once(".declare_")?;
    let (n, _) = after.split_once("._@.")?;
    (!decl.is_empty() && n.bytes().all(|b| b.is_ascii_digit())).then(|| decl.to_string())
}

fn registrations(module_ir: &[Decl]) -> BTreeMap<String, Reg> {
    let by_name: HashMap<Name, &Decl> = module_ir.iter().map(|d| (d.name().clone(), d)).collect();
    let mut ev = Eval {
        decls: &by_name,
        memo: HashMap::new(),
    };
    let mut out: BTreeMap<String, Reg> = BTreeMap::new();
    for d in module_ir {
        let Decl::Fdecl { name, body, .. } = d else {
            continue;
        };
        let Some(decl) = registered_decl(&name.to_string()) else {
            continue;
        };
        let Some((callee, vals)) = registration_call(&mut ev, body) else {
            continue;
        };
        let kind = KINDS.iter().find(|(c, _)| *c == callee).map(|(_, k)| *k);
        let r = out.entry(decl.clone()).or_insert_with(|| Reg {
            decl: decl.clone(),
            ..Reg::default()
        });
        let bool_arg = |v: Option<&Result<V, String>>| match v {
            Some(Ok(V::Nat(b))) => Some(*b != 0),
            _ => None,
        };
        match kind {
            Some(k @ ("SimprocDecl" | "DSimprocDecl" | "CbvSimprocDecl")) => {
                r.dsimproc = k == "DSimprocDecl";
                r.cbv = k == "CbvSimprocDecl";
                r.keys = Some(match vals.get(1) {
                    Some(Ok(V::Array(ks))) => ks.iter().map(key).collect(),
                    Some(Ok(other)) => Err(format!("keys {other:?}")),
                    Some(Err(e)) => Err(e.clone()),
                    None => Err("no keys argument".into()),
                });
            }
            Some(k @ ("SimprocAttr" | "SEvalprocAttr")) => {
                r.sets
                    .push(if k == "SimprocAttr" { "simp" } else { "seval" });
                // the sets as the attribute names them (`[simp, seval]`)
                r.sets.sort_unstable_by_key(|s| *s != "simp");
                r.post = bool_arg(vals.get(1)).or(r.post);
            }
            Some(k @ ("GrindUpPropagator" | "GrindDownPropagator")) => {
                if k == "GrindUpPropagator" {
                    r.up = true;
                } else {
                    r.down = true;
                }
                r.propagator = Some(match vals.first() {
                    Some(Ok(V::Name(c))) => dotted(c),
                    Some(Ok(other)) => Err(format!("propagator key {other:?}")),
                    Some(Err(e)) => Err(e.clone()),
                    None => Err("no key argument".into()),
                });
            }
            Some("CbvSimprocAttr") => {
                r.cbv = true;
                r.phase = match vals.get(1) {
                    Some(Ok(V::Nat(0))) => Some("pre"),
                    Some(Ok(V::Nat(1))) => Some("eval"),
                    Some(Ok(V::Nat(2))) => Some("post"),
                    _ => None,
                };
            }
            _ => {}
        }
    }
    out
}

/// The line of the declaration `decl` in its module's source: a `builtin_simproc…`,
/// `builtin_dsimproc…` or `builtin_cbv_simproc…` command naming it (by a dotted suffix of its
/// name, as the source's namespace leaves it), else the command (a `declare_…` macro) naming its
/// namespace, which declares it, else the first line naming it.
fn decl_line(src: &str, decl: &str) -> Option<usize> {
    let comps: Vec<&str> = decl.split('.').collect();
    let suffixes: Vec<String> = (1..=comps.len())
        .map(|k| comps[comps.len() - k..].join("."))
        .collect();
    let tokens = |l: &str| -> Vec<String> {
        l.split(|c: char| c.is_whitespace() || c == '(' || c == ')')
            .filter(|t| !t.is_empty())
            .map(str::to_string)
            .collect()
    };
    let names_it = |l: &str| tokens(l).iter().any(|t| suffixes.contains(t));
    let lines: Vec<&str> = src.lines().collect();
    let command = |l: &str| {
        let t = l.trim_start();
        t.starts_with("builtin_simproc")
            || t.starts_with("builtin_dsimproc")
            || t.starts_with("builtin_cbv_simproc")
            || t.starts_with("builtin_grind_propagator")
    };
    let namespace = comps[..comps.len().saturating_sub(1)].join(".");
    lines
        .iter()
        .position(|l| command(l) && names_it(l))
        .or_else(|| {
            (!namespace.is_empty())
                .then(|| {
                    lines.iter().position(|l| {
                        let t = l.trim_start();
                        t.starts_with("declare_") && tokens(t).iter().any(|w| *w == namespace)
                    })
                })
                .flatten()
        })
        .or_else(|| lines.iter().position(|l| names_it(l)))
        .map(|i| i + 1)
}

/// The crate's active ports.txt entries: Lean name → Rust path. A hygienic name (a macro's
/// declaration, `X._@.M._hygCtx._hyg.N`) is also found by its name with the macro scope erased
/// (`X`), the name its registrations use, when no other entry has that name.
fn ports(root: &Path, krate: &str) -> Result<HashMap<String, String>, String> {
    let p = root.join("crates").join(krate).join("ports.txt");
    let text = std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?;
    let mut out: HashMap<String, String> = text
        .lines()
        .filter(|l| !l.trim_start().starts_with('#'))
        .filter_map(|l| l.split_once(" = "))
        .map(|(a, b)| (a.trim().to_string(), b.trim().to_string()))
        .collect();
    let mut erased: HashMap<String, Vec<String>> = HashMap::new();
    for (k, v) in &out {
        if let Some((base, _)) = k.split_once("._@.") {
            erased.entry(base.to_string()).or_default().push(v.clone());
        }
    }
    for (base, paths) in erased {
        if let [one] = paths.as_slice() {
            out.entry(base).or_insert_with(|| one.clone());
        }
    }
    Ok(out)
}

/// The file defining a Rust path's function and the function's name: the longest module prefix
/// that is a file (`a/b.rs` or `a/b/mod.rs`; the rest are inline modules).
fn rust_file(root: &Path, krate: &str, path: &str) -> Option<(PathBuf, String)> {
    let parts: Vec<&str> = path.split("::").collect();
    let (f, mods) = parts.split_last()?;
    let src = root.join("crates").join(krate).join("src");
    for k in (0..=mods.len()).rev() {
        let rel: PathBuf = mods[..k].iter().collect();
        let cands = if k == 0 {
            vec![src.join("lib.rs")]
        } else {
            vec![
                src.join(&rel).with_extension("rs"),
                src.join(&rel).join("mod.rs"),
            ]
        };
        if let Some(c) = cands.into_iter().find(|c| c.is_file()) {
            return Some((c, f.to_string()));
        }
    }
    None
}

/// The attribute for `r`, at `indent`.
fn attribute(r: &Reg, lean_src: &str, indent: &str) -> Result<String, String> {
    if let Some(k) = &r.propagator {
        let k = k.as_ref().map_err(|e| format!("propagator key: {e}"))?;
        let dirs: Vec<&str> = [(r.up, "up"), (r.down, "down")]
            .iter()
            .filter(|(on, _)| *on)
            .map(|(_, d)| *d)
            .collect();
        return Ok(format!(
            "{indent}#[lean_obj::builtin_grind_propagator(\n{indent}    \"{k}\",\n{indent}    decl = \"{}\",\n{indent}    lean_src = \"{lean_src}\",\n{indent}    {}\n{indent})]\n",
            r.decl,
            dirs.join(", ")
        ));
    }
    let keys = match &r.keys {
        Some(Ok(k)) => k.join(" "),
        Some(Err(e)) => return Err(format!("keys: {e}")),
        None => return Err("no declaration entry (keys)".into()),
    };
    let (attr, extra) = if r.cbv {
        let phase = r.phase.ok_or("no cbv attribute entry (phase)")?;
        ("builtin_cbv_simproc", format!("phase = \"{phase}\""))
    } else {
        let mut extra = Vec::new();
        // `sets` defaults to `simp`; a `builtin_simproc_decl` adds no attribute (`sets = ""`)
        if r.sets != ["simp"] {
            extra.push(format!("sets = \"{}\"", r.sets.join(" ")));
        }
        if r.post == Some(false) {
            extra.push("pre".to_string());
        }
        let attr = if r.dsimproc {
            "builtin_dsimproc"
        } else {
            "builtin_simproc"
        };
        (attr, extra.join(", "))
    };
    let mut s = format!(
        "{indent}#[lean_obj::{attr}(\n{indent}    decl = \"{}\",\n{indent}    lean_src = \"{lean_src}\",\n{indent}    keys = \"{keys}\"",
        r.decl
    );
    if !extra.is_empty() {
        s.push_str(&format!(",\n{indent}    {extra}"));
    }
    s.push_str(&format!("\n{indent})]\n"));
    Ok(s)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let val = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .and_then(|i| args.get(i + 1).cloned())
    };
    // `--fr19 --owner O` (no `--crate`): every crate, the modules O owns (porting's owner table).
    if args.iter().any(|a| a == "--fr19")
        && val("--crate").is_none()
        && let Some(owner) = val("--owner")
    {
        let root = crate::util::repo_root();
        let write = args.iter().any(|a| a == "--write");
        let mut crates: Vec<String> = std::fs::read_dir(root.join("crates"))
            .map_err(|e| e.to_string())?
            .flatten()
            .filter(|d| d.path().join("src/gen/exports.rs").is_file())
            .map(|d| d.file_name().to_string_lossy().into_owned())
            .collect();
        crates.sort();
        for c in &crates {
            println!("=== {c}");
            run_fr19(&root, c, &[], Some(&owner), write)?;
        }
        return Ok(());
    }
    let krate = val("--crate").ok_or("builtin-attrs: --crate C (or --fr19 --owner O)")?;
    let only: Vec<String> = args
        .windows(2)
        .filter(|w| w[0] == "--module")
        .map(|w| w[1].clone())
        .collect();
    let write = args.iter().any(|a| a == "--write");
    // `--propagators`: the grind propagators instead (their attribute names its key)
    let propagators = args.iter().any(|a| a == "--propagators");
    let root = crate::util::repo_root();
    if args.iter().any(|a| a == "--fr19") {
        return run_fr19(&root, &krate, &only, val("--owner").as_deref(), write);
    }
    let sysroot = crate::gen_check::lean_sysroot()?;
    let search = vec![sysroot.join("lib").join("lean")];
    let lean_src_root = sysroot.join("src").join("lean");
    let ports = ports(&root, &krate)?;
    // The crate's modules with registry init steps of these kinds.
    let exports = root.join("crates").join(&krate).join("src/gen/exports.rs");
    let text =
        std::fs::read_to_string(&exports).map_err(|e| format!("{}: {e}", exports.display()))?;
    let mut modules = Vec::new();
    let mut current: Option<String> = None;
    for l in text.lines() {
        let t = l.trim_start();
        if let Some(rest) = t.strip_prefix("module ")
            && let Some((_, m)) = rest.split_once(" = \"")
        {
            current = m.strip_suffix("\";").map(str::to_string);
        } else if t.starts_with("init_steps ")
            && [
                "SimprocDecl",
                "CbvSimprocDecl",
                "GrindUpPropagator",
                "GrindDownPropagator",
            ]
            .iter()
            .any(|k| t.contains(k))
            && let Some(m) = current.take()
            && (only.is_empty() || only.contains(&m))
        {
            modules.push(m);
        }
    }
    let (mut written, mut skipped, mut problems) = (0usize, 0usize, Vec::new());
    for m in &modules {
        let ir = lean_abi_gen::calls::module_ir(&search, m)?;
        let regs = registrations(&ir.decls);
        let src_rel = format!("{}.lean", m.replace('.', "/"));
        let src = std::fs::read_to_string(lean_src_root.join(&src_rel)).unwrap_or_default();
        println!("== {m}: {} registered declarations", regs.len());
        for r in regs.values() {
            if r.propagator.is_some() != propagators {
                continue;
            }
            let Some(path) = ports.get(&r.decl) else {
                println!("  {}: not ported (no active ports.txt entry)", r.decl);
                continue;
            };
            let Some(line) = decl_line(&src, &r.decl) else {
                problems.push(format!("{}: no line in {src_rel}", r.decl));
                continue;
            };
            let Some((file, f)) = rust_file(&root, &krate, path) else {
                problems.push(format!("{}: no file for {path}", r.decl));
                continue;
            };
            let code = std::fs::read_to_string(&file).map_err(|e| e.to_string())?;
            let mut lines: Vec<String> = code.lines().map(str::to_string).collect();
            let defs: Vec<usize> = lines
                .iter()
                .enumerate()
                .filter(|(_, l)| {
                    let t = l.trim_start();
                    let t = t.strip_prefix("pub ").unwrap_or(t);
                    let t = t.strip_prefix("pub(crate) ").unwrap_or(t);
                    t.strip_prefix("fn ").is_some_and(|r| {
                        r.starts_with(&format!("{f}(")) || r.starts_with(&format!("{f}<"))
                    })
                })
                .map(|(i, _)| i)
                .collect();
            // Several: the one inside the path's inline module (`…::exports::f`).
            let inline = path.rsplit("::").nth(1).unwrap_or_default();
            let defs = if defs.len() > 1 {
                let open = lines.iter().position(|l| {
                    let t = l.trim_start();
                    let t = t.strip_prefix("pub ").unwrap_or(t);
                    t.starts_with(&format!("mod {inline} {{"))
                });
                match open {
                    Some(o) => defs.into_iter().filter(|d| *d > o).collect(),
                    None => defs,
                }
            } else {
                defs
            };
            // None: a function a `macro_rules!` invocation defines (`f = …;`, `f(…)`), whose
            // macro passes the entry's attributes on (`$(#[$a:meta])*`).
            let defs = if defs.is_empty() {
                lines
                    .iter()
                    .enumerate()
                    .filter(|(_, l)| {
                        let t = l.trim_start();
                        t.strip_prefix(f.as_str()).is_some_and(|r| {
                            r.starts_with(" =") || r.starts_with('(') || r.starts_with(',')
                        })
                    })
                    .map(|(i, _)| i)
                    .collect()
            } else {
                defs
            };
            let [at] = defs.as_slice() else {
                problems.push(format!(
                    "{}: {} definitions of fn {f} in {}",
                    r.decl,
                    defs.len(),
                    file.display()
                ));
                continue;
            };
            // Above the function's own attributes (not its doc comment).
            let mut top = *at;
            while top > 0 && lines[top - 1].trim_start().starts_with("#[") {
                top -= 1;
            }
            if lines[top..*at]
                .iter()
                .any(|l| l.contains("#[lean_obj::builtin_"))
                || (top > 0 && lines[top - 1].trim_start().starts_with(')'))
            {
                skipped += 1;
                continue;
            }
            let indent: String = lines[*at]
                .chars()
                .take_while(|c| c.is_whitespace())
                .collect();
            let a = match attribute(r, &format!("{src_rel}:{line}"), &indent) {
                Ok(a) => a,
                Err(e) => {
                    problems.push(format!("{}: {e}", r.decl));
                    continue;
                }
            };
            print!("  {} -> {}::{f}\n{a}", r.decl, file.display());
            if write {
                let new: Vec<String> = a.lines().map(str::to_string).collect();
                lines.splice(top..top, new);
                let mut out = lines.join("\n");
                out.push('\n');
                std::fs::write(&file, out).map_err(|e| e.to_string())?;
                written += 1;
            }
        }
    }
    for p in &problems {
        println!("problem: {p}");
    }
    println!(
        "builtin-attrs: {} module(s), {written} attribute(s) written, {skipped} already there, {} problem(s)",
        modules.len(),
        problems.len()
    );
    Ok(())
}

// ----- spec 002 FR19: keyed attributes, doc strings and declaration ranges -----

/// A position of a declaration range as the attributes write it: line, column, UTF-16 column.
type Pos = (u64, u64, u64);

/// A declaration's registrations (spec 002 FR19), read from its `_regBuiltin` entries' IR.
#[derive(Default, Debug)]
pub(crate) struct Fr19 {
    decl: String,
    /// `KeyedDeclsAttribute.addBuiltin attr key decl v`: the attribute and the key.
    keyed: Option<Result<(&'static str, String, Option<String>), String>>,
    /// Its other Declare steps' registrations (a later key of a declaration Lean registers under
    /// several, a registrar's call), each with its ordinal: one more attribute each.
    extra: Vec<(u32, Result<Extra, String>)>,
    /// `addBuiltinParser cat decl leading p prio`: the category, whether leading, the priority.
    pub(crate) parser: Option<Result<(String, bool, u64), String>>,
    /// `addBuiltinDocString decl doc`.
    pub(crate) doc: Option<Result<String, String>>,
    /// `addBuiltinDeclarationRanges decl ranges`: the range and the selection range.
    range: Option<Result<((Pos, Pos), (Pos, Pos)), String>>,
    /// Registrations this mode does not read: kind and callee.
    other: Vec<String>,
}

/// A Declare step's registration besides a declaration's first keyed or parser one: a later key
/// (attribute and key), or a registrar's call (its Lean name, its name arguments, and the arity of
/// the declaration's value, `None` when the call takes none).
#[derive(Debug)]
pub(crate) enum Extra {
    Keyed(&'static str, String, Option<String>),
    /// A registrar, its name arguments, its value's arity, the declaration whose value it is
    /// when not the attribute's own (`value`), and the wrapper applied to it with its arity.
    Call {
        registrar: &'static str,
        names: Vec<String>,
        arity: Option<u32>,
        of: Option<String>,
        wrap: Option<(String, u32)>,
    },
}

/// The registrars `builtin_registrar` covers: Lean function, number of name arguments, and
/// whether a value follows them.
const REGISTRARS: &[(&str, usize, bool)] = &[
    ("Lean.Elab.addBuiltinIncrementalElab", 1, false),
    ("Lean.Linter.MissingDocs.addBuiltinHandler", 1, true),
    ("Lean.Server.addBuiltinCodeActionProvider", 1, true),
    ("Lean.Doc.addBuiltinCodeSuggester", 1, true),
    ("Lean.Doc.addBuiltinCodeBlockSuggester", 1, true),
    ("Lean.Doc.addBuiltinRoleExpander", 2, true),
    ("Lean.Doc.addBuiltinCodeBlockExpander", 2, true),
    ("Lean.Doc.addBuiltinDirectiveExpander", 2, true),
    ("Lean.Doc.addBuiltinCommandExpander", 2, true),
    ("Lean.Widget.addBuiltinModule", 1, true),
];

/// The keyed attributes' tables (lean-obj's `BuiltinTable`) and the attributes adding to them.
const KEYED: &[(&str, &str)] = &[
    ("Lean.Elab.Term.termElabAttribute", "builtin_term_elab"),
    ("Lean.Elab.Tactic.tacticElabAttribute", "builtin_tactic"),
    (
        "Lean.Elab.Command.commandElabAttribute",
        "builtin_command_elab",
    ),
    ("Lean.Elab.macroAttribute", "builtin_macro"),
    (
        "Lean.Elab.Tactic.Grind.grindTacElabAttribute",
        "builtin_grind_tactic",
    ),
    (
        "Lean.Elab.Tactic.Grind.symSimprocElabAttribute",
        "builtin_sym_simproc",
    ),
    (
        "Lean.Elab.Tactic.Grind.symDSimprocElabAttribute",
        "builtin_sym_dsimproc",
    ),
    (
        "Lean.Elab.Tactic.Grind.symDischargerElabAttribute",
        "builtin_sym_discharger",
    ),
    ("Lean.PrettyPrinter.formatterAttribute", "builtin_formatter"),
    (
        "Lean.PrettyPrinter.parenthesizerAttribute",
        "builtin_parenthesizer",
    ),
    (
        "Lean.PrettyPrinter.categoryParenthesizerAttribute",
        "builtin_category_parenthesizer",
    ),
    (
        "Lean.PrettyPrinter.Delaborator.delabAttribute",
        "builtin_delab",
    ),
    (
        "Lean.Elab.Term.Quotation.precheckAttribute",
        "builtin_quot_precheck",
    ),
    ("Lean.Elab.Do.doElemElabAttribute", "builtin_do_elem_elab"),
    (
        "Lean.Elab.Do.controlInfoElemAttribute",
        "builtin_do_elem_control_info",
    ),
    (
        "Lean.Elab.Command.inductiveElabAttr",
        "builtin_inductive_elab",
    ),
    (
        "Lean.Elab.Tactic.Try.tryTacticElabAttribute",
        "builtin_try_tactic",
    ),
];

/// An argument of a registration call: the global it reads (an attribute, a parser) when it reads
/// one, and its value.
type CallArg = (Option<String>, Result<V, String>);

/// The registration call an entry's body returns: its callee and its arguments.
fn fr19_call(ev: &mut Eval<'_>, body: &FnBody) -> Option<(String, Vec<CallArg>)> {
    let mut defs: HashMap<u32, &Expr> = HashMap::new();
    let mut env: HashMap<u32, V> = HashMap::new();
    for i in &body.instrs {
        if let Instr::Vdecl(x, _, e) = i {
            defs.insert(*x, e);
            if let Ok(v) = ev.expr(e, &env) {
                env.insert(*x, v);
            }
        }
    }
    let Terminal::Ret(Arg::Var(r)) = &body.term else {
        return None;
    };
    let Some(Expr::Fap(f, xs)) = defs.get(r) else {
        return None;
    };
    let args = xs
        .iter()
        .map(|a| match a {
            Arg::Var(x) => {
                let global = match defs.get(x) {
                    Some(Expr::Fap(g, ys)) if ys.is_empty() => Some(g.to_string()),
                    // A closure built in the body itself, with no fixed arguments.
                    Some(Expr::Pap(f, ys)) if ys.is_empty() => Some(format!("pap {f}")),
                    _ => None,
                };
                let v = env
                    .get(x)
                    .cloned()
                    .ok_or_else(|| format!("x_{x} has no closed value"));
                (global, v)
            }
            Arg::Erased => (None, Ok(V::Erased)),
        })
        .collect();
    Some((f.to_string(), args))
}

fn fr19_pos(v: &V) -> Result<(u64, u64), String> {
    match v {
        V::Ctor(c, f) if c == "Lean.Position.mk" => match f.as_slice() {
            [V::Nat(l), V::Nat(c)] => Ok((*l, *c)),
            _ => Err(format!("a position {f:?}")),
        },
        _ => Err(format!("a position {v:?}")),
    }
}

fn fr19_range(v: &V) -> Result<(Pos, Pos), String> {
    match v {
        V::Ctor(c, f) if c == "Lean.DeclarationRange.mk" => match f.as_slice() {
            [p, V::Nat(u0), e, V::Nat(u1)] => {
                let (l0, c0) = fr19_pos(p)?;
                let (l1, c1) = fr19_pos(e)?;
                Ok(((l0, c0, *u0), (l1, c1, *u1)))
            }
            _ => Err(format!("a range {f:?}")),
        },
        _ => Err(format!("a range {v:?}")),
    }
}

/// `DeclarationRanges.mk range selectionRange`.
fn fr19_ranges(v: &V) -> Result<((Pos, Pos), (Pos, Pos)), String> {
    match v {
        V::Ctor(c, f) if c == "Lean.DeclarationRanges.mk" => match f.as_slice() {
            [r, s] => Ok((fr19_range(r)?, fr19_range(s)?)),
            _ => Err(format!("ranges {f:?}")),
        },
        _ => Err(format!("ranges {v:?}")),
    }
}

/// A position as the attributes write it: `line:col`, or `line:col:utf16col` when they differ.
fn fr19_pos_text(p: &Pos) -> String {
    if p.1 == p.2 {
        format!("{}:{}", p.0, p.1)
    } else {
        format!("{}:{}:{}", p.0, p.1, p.2)
    }
}

fn fr19_range_text(r: &(Pos, Pos)) -> String {
    format!("{}-{}", fr19_pos_text(&r.0), fr19_pos_text(&r.1))
}

/// A doc string as the macros read it (each `///` line without its first space, joined by
/// newlines): a line ending in whitespace as `#[doc = "…"]`, which formatting keeps byte for byte.
fn fr19_doc_lines(doc: &str, indent: &str) -> String {
    let mut s = String::new();
    for l in doc.split('\n') {
        if l.is_empty() {
            s.push_str(&format!("{indent}///\n"));
        } else if l.ends_with(char::is_whitespace) || l.contains('\r') {
            s.push_str(&format!("{indent}#[doc = {:?}]\n", format!(" {l}")));
        } else {
            s.push_str(&format!("{indent}/// {l}\n"));
        }
    }
    s
}

/// The doc lines and attribute for `d`: the keyed attribute with its key, or `builtin_doc` for a
/// declaration whose only registrations are its doc string and ranges; `lean_src`'s line is the
/// range's first, else `fallback_line`.
pub(crate) fn fr19_attribute(
    d: &Fr19,
    src_rel: &str,
    fallback_line: usize,
    indent: &str,
) -> Result<String, String> {
    let range = match &d.range {
        Some(Ok(r)) => Some(r),
        Some(Err(e)) => return Err(format!("ranges: {e}")),
        None => None,
    };
    let doc = match &d.doc {
        Some(Ok(s)) => Some(s),
        Some(Err(e)) => return Err(format!("doc string: {e}")),
        None => None,
    };
    // One attribute per Declare step (its macro, leading fields and ordinal), in ordinal order:
    // the first keyed or parser registration is ordinal 0, the others carry theirs.
    let mut heads: Vec<(&str, Vec<String>, u32)> = Vec::new();
    match (&d.keyed, &d.parser) {
        (Some(_), Some(_)) => return Err("a keyed and a parser registration".into()),
        (Some(Err(e)), _) => return Err(format!("keyed registration: {e}")),
        (_, Some(Err(e))) => return Err(format!("parser registration: {e}")),
        (Some(Ok((a, k, of))), None) => {
            let mut f = vec![format!("{k:?}")];
            if let Some(v) = of {
                f.push(format!("value = {v:?}"));
            }
            heads.push((a, f, 0))
        }
        (None, Some(Ok((cat, leading, prio)))) => {
            let mut f = vec![format!("{cat:?}")];
            if !leading {
                f.push("trailing".into());
            }
            if *prio != 1000 {
                f.push(format!("prio = \"{prio}\""));
            }
            heads.push(("builtin_parser", f, 0));
        }
        (None, None) => {}
    }
    for (ord, e) in &d.extra {
        match e {
            Ok(Extra::Keyed(a, k, of)) => {
                let mut f = vec![format!("{k:?}")];
                if let Some(v) = of {
                    f.push(format!("value = {v:?}"));
                }
                heads.push((a, f, *ord))
            }
            Ok(Extra::Call {
                registrar: r,
                names,
                arity,
                of,
                wrap,
            }) => {
                let mut f = vec![format!("{r:?}"), format!("names = {:?}", names.join(" "))];
                if let Some(n) = arity {
                    f.push(format!("arity = \"{n}\""));
                }
                if let Some(v) = of {
                    f.push(format!("value = {v:?}"));
                }
                if let Some((w, n)) = wrap {
                    f.push(format!("wrap = {w:?}"));
                    f.push(format!("wrap_arity = \"{n}\""));
                }
                heads.push(("builtin_registrar", f, *ord));
            }
            Err(e) => return Err(format!("registration: {e}")),
        }
    }
    heads.sort_by_key(|h| h.2);
    if heads.is_empty() {
        if doc.is_none() {
            return Err("neither a registration nor a doc string".into());
        }
        heads.push(("builtin_doc", Vec::new(), 0));
    }
    let line = range.map_or(fallback_line as u64, |r| (r.0).0.0);
    let mut s = String::new();
    if let Some(doc) = doc {
        s.push_str(&fr19_doc_lines(doc, indent));
    }
    for (i, (attr, leading, ord)) in heads.iter().enumerate() {
        let mut fields = leading.clone();
        fields.push(format!("decl = {:?}", d.decl));
        fields.push(format!("lean_src = \"{src_rel}:{line}\""));
        if *ord > 0 {
            fields.push(format!("ordinal = \"{ord}\""));
        }
        // The doc string and ranges are the declaration's, registered once (by the first).
        if i == 0 {
            if doc.is_some() {
                fields.push("doc".into());
            }
            if let Some(r) = range {
                fields.push(format!("range = \"{}\"", fr19_range_text(&r.0)));
                fields.push(format!("selection = \"{}\"", fr19_range_text(&r.1)));
            }
        }
        s.push_str(&format!("{indent}#[lean_obj::{attr}(\n"));
        for (j, f) in fields.iter().enumerate() {
            let comma = if j + 1 < fields.len() { "," } else { "" };
            s.push_str(&format!("{indent}    {f}{comma}\n"));
        }
        s.push_str(&format!("{indent})]\n"));
    }
    Ok(s)
}

/// Whether `p` is under a generated directory (`gen/`, `gen_pp/`, `gen_init/`, …), whose files
/// their generators write (a file named `gen…`, like `generalize.rs`, is not).
fn in_gen_dir(p: &Path) -> bool {
    p.parent().is_some_and(|d| {
        d.components().any(|c| {
            let c = c.as_os_str().to_string_lossy();
            c == "gen" || c.starts_with("gen_")
        })
    })
}

/// The module a `pub use` in `code` re-exports `f` from (`pub use a::b::f;`,
/// `pub use a::b::{f, g};`), as a crate-relative path.
fn reexport_path(code: &str, f: &str) -> Option<String> {
    let word = |s: &str| {
        s.split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .any(|w| w == f)
    };
    let mut rest = code;
    while let Some(i) = rest.find("pub use ") {
        rest = &rest[i + "pub use ".len()..];
        let stmt = rest.split(';').next().unwrap_or("");
        if !word(stmt) {
            continue;
        }
        let stmt: String = stmt.chars().filter(|c| !c.is_whitespace()).collect();
        let module = match stmt.split_once("::{") {
            Some((m, _)) => m.to_string(),
            None => stmt.strip_suffix(&format!("::{f}"))?.to_string(),
        };
        let module = module
            .strip_prefix("crate::")
            .or_else(|| module.strip_prefix("self::"))
            .unwrap_or(&module);
        return Some(module.to_string());
    }
    None
}

/// The line of `fn f` among `lines` for the Rust path `path` (the one inside the path's inline
/// module when there are several; a `macro_rules!` invocation's `f = …`/`f(…)` when there is no
/// `fn` and the file's macros pass attributes on, `$(#[$a:meta])*`).
fn fn_line(lines: &[String], f: &str, path: &str) -> Result<usize, usize> {
    let defs: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| {
            let t = l.trim_start();
            let t = t.strip_prefix("pub ").unwrap_or(t);
            let t = t.strip_prefix("pub(crate) ").unwrap_or(t);
            t.strip_prefix("fn ")
                .is_some_and(|r| r.starts_with(&format!("{f}(")) || r.starts_with(&format!("{f}<")))
        })
        .map(|(i, _)| i)
        .collect();
    let inline = path.rsplit("::").nth(1).unwrap_or_default();
    let defs = if defs.len() > 1 {
        let open = lines.iter().position(|l| {
            let t = l.trim_start();
            let t = t.strip_prefix("pub ").unwrap_or(t);
            let t = t.strip_prefix("pub(crate) ").unwrap_or(t);
            t.starts_with(&format!("mod {inline} {{"))
        });
        match open {
            Some(o) => {
                // The inline module's extent: up to its closing brace.
                let mut depth = 0i64;
                let mut close = lines.len();
                for (i, l) in lines.iter().enumerate().skip(o) {
                    depth += l.matches('{').count() as i64 - l.matches('}').count() as i64;
                    if depth <= 0 && i > o {
                        close = i;
                        break;
                    }
                }
                defs.into_iter().filter(|d| *d > o && *d < close).collect()
            }
            None => defs,
        }
    } else {
        defs
    };
    let defs = if defs.is_empty() && lines.iter().any(|l| l.contains("$(#[$")) {
        lines
            .iter()
            .enumerate()
            .filter(|(_, l)| {
                let t = l.trim_start();
                t.strip_prefix(f).is_some_and(|r| {
                    r.starts_with(" =") || r.starts_with('(') || r.starts_with(',')
                })
            })
            .map(|(i, _)| i)
            .collect()
    } else {
        defs
    };
    match defs.as_slice() {
        [at] => Ok(*at),
        _ => Err(defs.len()),
    }
}

/// What each declaration of `module` registers (spec 002 FR19's keyed attributes, parsers, doc
/// strings and declaration ranges), from all its `_regBuiltin` entries' IR, keyed by the
/// declaration each entry names (printed with Lean's escaping), and the module's source path
/// relative to Lean's `src` (`lake/…` for Lake's).
pub(crate) fn fr19_module(
    search: &[PathBuf],
    module: &str,
) -> Result<(BTreeMap<String, Fr19>, String), String> {
    let ir = lean_abi_gen::calls::module_ir(search, module)?;
    let decls: HashMap<Name, &Decl> = ir.decls.iter().map(|d| (d.name().clone(), d)).collect();
    let mut ev = Eval {
        decls: &decls,
        memo: HashMap::new(),
    };
    let mut out: BTreeMap<String, Fr19> = BTreeMap::new();
    for d in &ir.decls {
        let Decl::Fdecl { name, body, .. } = d else {
            continue;
        };
        if !name.to_string().contains("._regBuiltin.") {
            continue;
        }
        let Some((callee, args)) = fr19_call(&mut ev, body) else {
            continue;
        };
        let val = |i: usize| -> Result<V, String> {
            match args.get(i) {
                Some((_, v)) => v.clone(),
                None => Err(format!("no argument {i}")),
            }
        };
        let decl_of = |i: usize| match val(i) {
            Ok(V::Name(c)) => Some(Name::from_comps(c)),
            _ => None,
        };
        let (decl_arg, kind) = match callee.as_str() {
            "Lean.addBuiltinDocString" => (decl_of(0), 1),
            "Lean.addBuiltinDeclarationRanges" => (decl_of(0), 2),
            "Lean.Parser.addBuiltinLeadingParser" | "Lean.Parser.addBuiltinTrailingParser" => {
                (decl_of(1), 3)
            }
            "Lean.KeyedDeclsAttribute.addBuiltin"
            | "Lean.KeyedDeclsAttribute.addBuiltin._redArg" => {
                let i = args.iter().position(|(g, _)| {
                    g.as_deref()
                        .is_some_and(|g| KEYED.iter().any(|(t, _)| *t == g))
                });
                (i.and_then(|i| decl_of(i + 2)), 4)
            }
            _ => continue,
        };
        let Some(decl) = decl_arg else { continue };
        let decl = decl.to_string();
        let r = out.entry(decl.clone()).or_insert_with(|| Fr19 {
            decl,
            ..Fr19::default()
        });
        match kind {
            1 => {
                r.doc = Some(match val(1) {
                    Ok(V::Str(s)) => Ok(s),
                    Ok(o) => Err(format!("{o:?}")),
                    Err(e) => Err(e),
                })
            }
            2 => r.range = Some(val(1).and_then(|v| fr19_ranges(&v))),
            3 => {
                let leading = callee.ends_with("LeadingParser");
                r.parser = Some(match (val(0), val(3)) {
                    (Ok(V::Name(c)), Ok(V::Nat(p))) => dotted(&c).map(|cat| (cat, leading, p)),
                    other => Err(format!("{other:?}")),
                });
            }
            _ => {
                let i = args
                    .iter()
                    .position(|(g, _)| {
                        g.as_deref()
                            .is_some_and(|g| KEYED.iter().any(|(t, _)| *t == g))
                    })
                    .unwrap_or(0);
                let table = args[i].0.as_deref().unwrap_or("");
                let attr = KEYED.iter().find(|(t, _)| *t == table).map(|(_, a)| *a);
                r.keyed = Some(match (attr, val(i + 1)) {
                    (Some(a), Ok(V::Name(c))) => dotted(&c).map(|k| (a, k, None)),
                    (_, Ok(o)) => Err(format!("a key {o:?}")),
                    (_, Err(e)) => Err(e),
                });
            }
        }
    }
    let src_rel = if module.starts_with("Lake.") || module == "Lake" {
        format!("lake/{}.lean", module.replace('.', "/"))
    } else {
        format!("{}.lean", module.replace('.', "/"))
    };
    Ok((out, src_rel))
}

/// Whether a registration's value argument, the closed term or global `global`, is what the
/// attributes register for `decl`: its bare closure (`pap D._boxed`, or `pap D`) or its constant
/// (a read of `D`'s global). A value built otherwise (a wrapper such as
/// `SimpleHandler.toHandler D`) is reported, not written.
fn fr19_value_is_decl(
    decls: &HashMap<Name, &Decl>,
    global: Option<&str>,
    decl: &str,
) -> Result<(), String> {
    let Some(g) = global else {
        return Err("its value is not a closed term".into());
    };
    if g == decl {
        return Ok(());
    }
    // `pap D._boxed` (or `pap D`) built in the registration's body.
    if let Some(f) = g.strip_prefix("pap ") {
        return if f == format!("{decl}._boxed") || f == decl {
            Ok(())
        } else {
            Err(format!("its value is a closure of {f}, not of {decl}"))
        };
    }
    // A constant whose body returns the closed term `g`: the registration passes that same object.
    if let Some(Decl::Fdecl { params, body, .. }) = decls.get(&Name::parse_escaped(decl))
        && params.is_empty()
        && let [Instr::Vdecl(x, _, Expr::Fap(f, xs))] = body
            .instrs
            .iter()
            .filter(|i| matches!(i, Instr::Vdecl(..)))
            .collect::<Vec<_>>()
            .as_slice()
        && xs.is_empty()
        && f.to_string() == g
        && matches!(&body.term, Terminal::Ret(Arg::Var(r)) if r == x)
    {
        return Ok(());
    }
    let Some(Decl::Fdecl { params, body, .. }) = decls.get(&Name::parse_escaped(g)) else {
        return Err(format!("its value {g} is not in the module's IR"));
    };
    let vdecls: Vec<&Expr> = body
        .instrs
        .iter()
        .filter_map(|i| match i {
            Instr::Vdecl(_, _, e) => Some(e),
            _ => None,
        })
        .collect();
    let boxed = format!("{decl}._boxed");
    match (params.is_empty(), vdecls.as_slice()) {
        (true, [Expr::Pap(f, xs)])
            if xs.is_empty() && (f.to_string() == boxed || f.to_string() == decl) =>
        {
            Ok(())
        }
        (true, [Expr::Fap(f, xs)]) if xs.is_empty() && f.to_string() == decl => Ok(()),
        _ => Err(format!(
            "its value {g} is not {decl}'s bare closure or constant (a wrapper?)"
        )),
    }
}

/// The declaration and wrapper of a registration's value built as a wrapper applied to a
/// declaration's bare closure (`let x := pap D._boxed; pap W._boxed x` in a closed term:
/// `SimpleHandler.toHandler D`), if it is one.
fn fr19_wrapped_closure(
    decls: &HashMap<Name, &Decl>,
    global: Option<&str>,
) -> Option<(String, String)> {
    let g = global?;
    let Some(Decl::Fdecl { params, body, .. }) = decls.get(&Name::parse_escaped(g)) else {
        return None;
    };
    let vdecls: Vec<(&slean_ir::types::VarId, &Expr)> = body
        .instrs
        .iter()
        .filter_map(|i| match i {
            Instr::Vdecl(x, _, e) => Some((x, e)),
            _ => None,
        })
        .collect();
    let strip = |f: &Name| {
        let f = f.to_string();
        f.strip_suffix("._boxed").unwrap_or(&f).to_string()
    };
    match (params.is_empty(), vdecls.as_slice()) {
        (true, [(x, Expr::Pap(d, ds)), (_, Expr::Pap(w, ws))])
            if ds.is_empty() && matches!(ws.as_slice(), [Arg::Var(y)] if y == *x) =>
        {
            Some((strip(d), strip(w)))
        }
        _ => None,
    }
}

/// The number of IR parameters of `decl`, declared in another module than the one at hand: the
/// longest prefix of its name that is a module with it (`Lean.Linter.MissingDocs.SimpleHandler.
/// toHandler` in `Lean.Linter.MissingDocs`), each module's table read once into `cache`.
fn params_elsewhere(
    search: &[PathBuf],
    decl: &str,
    cache: &mut HashMap<String, Option<HashMap<String, u32>>>,
) -> Option<u32> {
    let parts: Vec<&str> = decl.split('.').collect();
    (1..parts.len()).rev().find_map(|k| {
        let module = parts[..k].join(".");
        let table = cache.entry(module.clone()).or_insert_with(|| {
            let ir = lean_abi_gen::calls::module_ir(search, &module).ok()?;
            Some(
                ir.decls
                    .iter()
                    .filter_map(|d| match d {
                        Decl::Fdecl { name, params, .. } | Decl::Extern { name, params, .. } => {
                            Some((name.to_string(), params.len() as u32))
                        }
                    })
                    .collect(),
            )
        });
        table.as_ref()?.get(decl).copied()
    })
}

/// The declaration whose bare closure a registration's value argument is (`pap V._boxed` or
/// `pap V`, built in the registration's body or in a closed term holding only that), if it is one.
fn fr19_closure_of(decls: &HashMap<Name, &Decl>, global: Option<&str>) -> Option<String> {
    let g = global?;
    let f = match g.strip_prefix("pap ") {
        Some(f) => f.to_string(),
        None => {
            let Some(Decl::Fdecl { params, body, .. }) = decls.get(&Name::parse_escaped(g)) else {
                return None;
            };
            let vdecls: Vec<&Expr> = body
                .instrs
                .iter()
                .filter_map(|i| match i {
                    Instr::Vdecl(_, _, e) => Some(e),
                    _ => None,
                })
                .collect();
            match (params.is_empty(), vdecls.as_slice()) {
                (true, [Expr::Pap(f, xs)]) if xs.is_empty() => f.to_string(),
                _ => return None,
            }
        }
    };
    Some(f.strip_suffix("._boxed").unwrap_or(&f).to_string())
}

/// spec 002 FR19 for spec 016 FR46's generated constants: the attribute block `--fr19` writes on
/// a port, for each generated constant (`ports`: declaration, function) whose declaration has
/// registration steps in the crate's glue (`exports`, its generated exports): parsers, keyed
/// attributes, doc strings and ranges (`fr19_module`). By function: the block, and whether it
/// carries Lean's doc string (then it replaces the function's doc comment).
pub(crate) fn fr19_constant_attributes(
    search: &[PathBuf],
    exports: &str,
    krate: &str,
    ports: &[(String, String)],
) -> HashMap<String, (String, bool)> {
    let wanted: HashMap<&str, &str> = ports
        .iter()
        .map(|(d, f)| (d.as_str(), f.as_str()))
        .collect();
    let mut out = HashMap::new();
    for g in crate::link_check::glue_modules_of(krate, exports) {
        let decls: std::collections::BTreeSet<&str> = g
            .builtins
            .iter()
            .map(|(_, d, _)| d.as_str())
            .filter(|d| wanted.contains_key(d))
            .collect();
        if decls.is_empty() {
            continue;
        }
        let Ok((fr19, src_rel)) = fr19_module(search, &g.module) else {
            continue;
        };
        // The source, for a declaration without ranges: its line (as `--fr19` writes it).
        let src = crate::gen_check::lean_sysroot()
            .ok()
            .and_then(|s| std::fs::read_to_string(s.join("src").join("lean").join(&src_rel)).ok())
            .unwrap_or_default();
        for decl in decls {
            let fallback = decl_line(&src, decl).unwrap_or(0);
            match fr19
                .get(decl)
                .map(|d| (d, fr19_attribute(d, &src_rel, fallback, "")))
            {
                Some((d, Ok(block))) => {
                    out.insert(wanted[decl].to_string(), (block, d.doc.is_some()));
                }
                Some((_, Err(e))) => {
                    eprintln!("abi-gen --constants: {decl}: no FR19 attribute: {e}")
                }
                None => eprintln!(
                    "abi-gen --constants: {decl}: no FR19 attribute: no _regBuiltin entry in {}",
                    g.module
                ),
            }
        }
    }
    out
}

/// `--fr19`: the keyed attributes, doc strings and declaration ranges (spec 002 FR19) of the
/// crate's unregistered `builtin <fn> "<decl>" <Kind>` init steps, the ones link-check's
/// `--startup-gap` lists (no registry entry for (module, decl, kind), no port defining `<fn>`).
/// Each declaration with one gets one attribute on its Rust port, with all its registrations
/// (Declare, DocString, DeclRange), its `///` lines Lean's doc string when it has one.
fn run_fr19(
    root: &Path,
    krate: &str,
    only: &[String],
    owner: Option<&str>,
    write: bool,
) -> Result<(), String> {
    let sysroot = crate::gen_check::lean_sysroot()?;
    let search = vec![sysroot.join("lib").join("lean")];
    let lean_src_root = sysroot.join("src").join("lean");
    // Every crate's ported declarations: a registration's value of another declaration or wrapper
    // is linked into the same executable wherever it is ported.
    let ported_anywhere: HashSet<String> = std::fs::read_dir(root.join("crates"))
        .map_err(|e| format!("crates: {e}"))?
        .filter_map(|e| e.ok())
        .filter_map(|e| ports(root, &e.file_name().to_string_lossy()).ok())
        .flat_map(|m| m.into_keys())
        .collect();
    let ports = ports(root, krate)?;
    let mut ir_cache: HashMap<String, Option<HashMap<String, u32>>> = HashMap::new();
    let exports = root.join("crates").join(krate).join("src/gen/exports.rs");
    let text =
        std::fs::read_to_string(&exports).map_err(|e| format!("{}: {e}", exports.display()))?;
    let glue = crate::link_check::glue_modules_of(krate, &text);
    let defined = crate::link_check::glue_functions(root);
    let registry = crate::link_check::builtin_registry(root);
    let (mut written, mut decls_seen, mut problems) = (0usize, 0usize, Vec::<String>::new());
    let mut unported = 0usize;
    for g in glue
        .iter()
        .filter(|g| only.is_empty() || only.contains(&g.module))
        .filter(|g| owner.is_none_or(|o| crate::porting::owner(&g.module) == o))
    {
        let mut by_decl: BTreeMap<String, Vec<(String, String, bool)>> = BTreeMap::new();
        for (sym, decl, kind, ord_kind) in crate::link_check::with_ordinals(&g.builtins) {
            let missing = !defined.contains(sym)
                && !registry.contains(&(g.module.clone(), decl.clone(), ord_kind));
            by_decl
                .entry(decl.clone())
                .or_default()
                .push((sym.clone(), kind.clone(), missing));
        }
        by_decl.retain(|_, steps| steps.iter().any(|s| s.2));
        if by_decl.is_empty() {
            continue;
        }
        let ir = lean_abi_gen::calls::module_ir(&search, &g.module)?;
        // Each `builtin_initialize` global's initFn (its init entry), by the global's name.
        let init_fns: HashMap<String, String> = lean_abi_gen::calls::init_order(&search, &g.module)
            .unwrap_or_default()
            .into_iter()
            .filter_map(|e| Some((e.decl.to_string(), e.init_fn?.to_string())))
            .collect();
        let decls: HashMap<Name, &Decl> = ir.decls.iter().map(|d| (d.name().clone(), d)).collect();
        let by_sym: HashMap<String, &Decl> = ir
            .decls
            .iter()
            .filter(|d| d.name().to_string().contains("._regBuiltin."))
            .map(|d| (d.name().mangle("l_"), d))
            .collect();
        let mut ev = Eval {
            decls: &decls,
            memo: HashMap::new(),
        };
        let src_rel = if g.module.starts_with("Lake.") || g.module == "Lake" {
            format!("lake/{}.lean", g.module.replace('.', "/"))
        } else {
            format!("{}.lean", g.module.replace('.', "/"))
        };
        let src = std::fs::read_to_string(lean_src_root.join(&src_rel)).unwrap_or_default();
        for (decl, steps) in &by_decl {
            decls_seen += 1;
            let missing: Vec<&str> = steps.iter().filter(|s| s.2).map(|s| s.1.as_str()).collect();
            let mut d = Fr19 {
                decl: decl.clone(),
                ..Fr19::default()
            };
            // The ordinal of each Declare step among the declaration's.
            let mut ord = 0u32;
            for (sym, kind, _) in steps {
                let Some(Decl::Fdecl { body, .. }) = by_sym.get(sym) else {
                    d.other.push(format!("{kind}: {sym} is not in the IR"));
                    continue;
                };
                let Some((callee, args)) = fr19_call(&mut ev, body) else {
                    d.other.push(format!("{kind}: no registration call"));
                    continue;
                };
                let val = |i: usize| -> Result<V, String> {
                    match args.get(i) {
                        Some((_, v)) => v.clone(),
                        None => Err(format!("no argument {i}")),
                    }
                };
                match callee.as_str() {
                    "Lean.addBuiltinDocString" => {
                        d.doc = Some(match val(1) {
                            Ok(V::Str(s)) => Ok(s),
                            Ok(o) => Err(format!("{o:?}")),
                            Err(e) => Err(e),
                        });
                    }
                    "Lean.addBuiltinDeclarationRanges" => {
                        d.range = Some(val(1).and_then(|v| fr19_ranges(&v)));
                    }
                    "Lean.KeyedDeclsAttribute.addBuiltin"
                    | "Lean.KeyedDeclsAttribute.addBuiltin._redArg" => {
                        let table = args.iter().enumerate().find_map(|(i, (g, _))| {
                            let g = g.as_deref()?;
                            KEYED.iter().find(|(t, _)| *t == g).map(|(_, a)| (i, *a))
                        });
                        // One key per Declare step, in the steps' (init) order: the first is
                        // the attribute's, each later one another attribute of that ordinal.
                        let k = match table {
                            Some((i, attr)) => match val(i + 1) {
                                Ok(V::Name(c)) => dotted(&c).map(|k| (attr, k)),
                                Ok(o) => Err(format!("a key {o:?}")),
                                Err(e) => Err(e),
                            },
                            None => Err(format!(
                                "an attribute table not in FR19's ({:?})",
                                args.iter().filter_map(|a| a.0.clone()).collect::<Vec<_>>()
                            )),
                        };
                        // `addBuiltin attr key decl value`: the value is decl's own, or the bare
                        // closure (or constant) of another ported declaration (`value`: one body
                        // registered for several keys).
                        let k = match (k, table) {
                            (Ok((a, key)), Some((i, _))) => {
                                let at = args.get(i + 3).and_then(|a| a.0.as_deref());
                                match fr19_value_is_decl(&decls, at, decl) {
                                    Ok(()) => Ok((a, key, None)),
                                    Err(e) => match fr19_closure_of(&decls, at) {
                                        Some(v) if v != *decl && ported_anywhere.contains(&v) => {
                                            Ok((a, key, Some(v)))
                                        }
                                        _ => Err(e),
                                    },
                                }
                            }
                            (Ok((a, key)), None) => Ok((a, key, None)),
                            (Err(e), _) => Err(e),
                        };
                        if d.keyed.is_none() && ord == 0 {
                            d.keyed = Some(k);
                        } else {
                            d.extra
                                .push((ord, k.map(|(a, key, of)| Extra::Keyed(a, key, of))));
                        }
                    }
                    "Lean.Parser.addBuiltinLeadingParser"
                    | "Lean.Parser.addBuiltinTrailingParser" => {
                        let leading = callee.ends_with("LeadingParser");
                        d.parser = Some(match (val(0), val(3)) {
                            (Ok(V::Name(c)), Ok(V::Nat(p))) => {
                                dotted(&c).map(|cat| (cat, leading, p))
                            }
                            other => Err(format!("{other:?}")),
                        });
                    }
                    r if REGISTRARS.iter().any(|(n, _, _)| *n == r) => {
                        let &(reg, n_names, value) =
                            REGISTRARS.iter().find(|(n, _, _)| *n == r).expect("found");
                        let names: Result<Vec<String>, String> = (0..n_names)
                            .map(|i| match val(i) {
                                Ok(V::Name(c)) => dotted(&c),
                                Ok(o) => Err(format!("a name argument {o:?}")),
                                Err(e) => Err(e),
                            })
                            .collect();
                        // The value: the declaration's bare closure or constant, else the bare
                        // closure of another ported declaration (`value`, a doc-string
                        // extension's `D.getArgs`), else a ported wrapper applied to the
                        // declaration's closure (`wrap`, `SimpleHandler.toHandler D`); its arity is
                        // that declaration's parameters.
                        let at = args.get(n_names).and_then(|a| a.0.as_deref());
                        let params_of = |d: &str| match decls.get(&Name::parse_escaped(d)) {
                            Some(Decl::Fdecl { params, .. })
                            | Some(Decl::Extern { params, .. }) => Ok(params.len() as u32),
                            None => Err(format!("{d} is not in the module's IR")),
                        };
                        type Val = (Option<u32>, Option<String>, Option<(String, u32)>);
                        let res: Result<Val, String> = if value {
                            match fr19_value_is_decl(&decls, at, decl) {
                                Ok(()) => params_of(decl).map(|n| (Some(n), None, None)),
                                Err(e) => match (
                                    fr19_closure_of(&decls, at),
                                    fr19_wrapped_closure(&decls, at),
                                ) {
                                    (Some(v), _) if v != *decl && ported_anywhere.contains(&v) => {
                                        params_of(&v).map(|n| (Some(n), Some(v), None))
                                    }
                                    (_, Some((d, w)))
                                        if d == *decl && ported_anywhere.contains(&w) =>
                                    {
                                        params_of(decl).and_then(|n| {
                                            params_of(&w)
                                                .ok()
                                                .or_else(|| {
                                                    params_elsewhere(&search, &w, &mut ir_cache)
                                                })
                                                .map(|m| (Some(n), None, Some((w.clone(), m))))
                                                .ok_or_else(|| format!("{w}'s IR is not found"))
                                        })
                                    }
                                    _ => Err(e),
                                },
                            }
                        } else {
                            Ok((None, None, None))
                        };
                        d.extra.push((
                            ord,
                            names.and_then(|ns| {
                                res.map(|(arity, of, wrap)| Extra::Call {
                                    registrar: reg,
                                    names: ns,
                                    arity,
                                    of,
                                    wrap,
                                })
                            }),
                        ));
                    }
                    other => d.other.push(format!("{kind}: {other}")),
                }
                if kind == "Declare" {
                    ord += 1;
                }
            }
            // A `builtin_initialize` global has no port of its own: its initFn's port carries its
            // doc string and ranges (the established pattern: `builtin_doc` on the initFn).
            let Some(path) = ports.get(decl).or_else(|| {
                init_fns
                    .get(decl.as_str())
                    .and_then(|f| ports.get(f.as_str()))
            }) else {
                unported += 1;
                println!("  {decl}: not ported (missing {})", missing.join(", "));
                continue;
            };
            // Registrations this mode does not read first (they say which), then one attribute
            // per Declare step: every one must have been read.
            if !d.other.is_empty() {
                problems.push(format!("{decl}: {}", d.other.join("; ")));
                continue;
            }
            let declares = steps.iter().filter(|s| s.1 == "Declare").count();
            let read = usize::from(d.keyed.is_some() || d.parser.is_some()) + d.extra.len();
            if declares != read && !(declares == 0 && read == 0) {
                problems.push(format!("{decl}: {declares} Declare steps, {read} read"));
                continue;
            }
            // A generated constant: `abi-gen --constants` writes its attributes (spec 016 FR46).
            if path.starts_with("gen_constants::") {
                println!(
                    "  {decl}: a generated constant ({path}): `abi-gen --constants` writes its attributes"
                );
                continue;
            }
            let Some((mut file, f)) = rust_file(root, krate, path) else {
                problems.push(format!("{decl}: no file for {path}"));
                continue;
            };
            // A function re-exported (`pub use`) from another file: the crate's one definition.
            let has_def = |p: &Path| {
                std::fs::read_to_string(p).is_ok_and(|c| {
                    let ls: Vec<String> = c.lines().map(str::to_string).collect();
                    fn_line(&ls, &f, path).is_ok()
                })
            };
            if !has_def(&file)
                && let Some(target) = std::fs::read_to_string(&file)
                    .ok()
                    .and_then(|c| reexport_path(&c, &f))
                && let Some((p, _)) = rust_file(root, krate, &format!("{target}::{f}"))
                && has_def(&p)
            {
                file = p;
            }
            // Else the crate's one definition that is not a wrapper calling the original
            // (`…::originals::f`), e.g. a module declared with `#[path]` or a raw identifier.
            if !has_def(&file) {
                let mut all = Vec::new();
                crate::util::walk(&root.join("crates").join(krate).join("src"), &mut all);
                let found: Vec<PathBuf> = all
                    .into_iter()
                    .filter(|p| {
                        p.extension().is_some_and(|e| e == "rs")
                            && !in_gen_dir(p)
                            && std::fs::read_to_string(p).is_ok_and(|c| {
                                let ls: Vec<String> = c.lines().map(str::to_string).collect();
                                fn_line(&ls, &f, path).is_ok_and(|at| {
                                    !ls.get(at + 1).is_some_and(|n| n.contains("::originals::"))
                                })
                            })
                    })
                    .collect();
                if let [one] = found.as_slice() {
                    file = one.clone();
                }
            }
            if !has_def(&file) {
                let mut all = Vec::new();
                crate::util::walk(&root.join("crates").join(krate).join("src"), &mut all);
                let found: Vec<PathBuf> = all
                    .into_iter()
                    .filter(|p| {
                        p.extension().is_some_and(|e| e == "rs") && !in_gen_dir(p) && has_def(p)
                    })
                    .collect();
                if let [one] = found.as_slice() {
                    file = one.clone();
                }
            }
            let code = std::fs::read_to_string(&file).map_err(|e| e.to_string())?;
            if code.lines().take(12).any(|l| l.contains("do not edit")) || in_gen_dir(&file) {
                problems.push(format!(
                    "{decl}: {} is generated (its generator writes the attribute)",
                    file.display()
                ));
                continue;
            }
            let mut lines: Vec<String> = code.lines().map(str::to_string).collect();
            let at = match fn_line(&lines, &f, path) {
                Ok(at) => at,
                Err(n) => {
                    problems.push(format!(
                        "{decl}: {n} definitions of fn {f} in {}",
                        file.display()
                    ));
                    continue;
                }
            };
            let mut top = at;
            while top > 0 && lines[top - 1].trim_start().starts_with("#[") {
                top -= 1;
            }
            if lines[top..at].iter().any(|l| l.contains("builtin_"))
                || (top > 0 && lines[top - 1].trim_start().starts_with(')'))
            {
                problems.push(format!(
                    "{decl}: fn {f} already carries an attribute (missing {})",
                    missing.join(", ")
                ));
                continue;
            }
            // Its doc comment, replaced by Lean's doc string when the attribute reads one.
            let mut doc_top = top;
            while doc_top > 0 && lines[doc_top - 1].trim_start().starts_with("///") {
                doc_top -= 1;
            }
            let indent: String = lines[at]
                .chars()
                .take_while(|c| c.is_whitespace())
                .collect();
            let fallback = decl_line(&src, decl).unwrap_or(0);
            let a = match fr19_attribute(&d, &src_rel, fallback, &indent) {
                Ok(a) => a,
                Err(e) => {
                    problems.push(format!("{decl}: {e}"));
                    continue;
                }
            };
            print!("  {decl} -> {}::{f}\n{a}", file.display());
            if write {
                let new: Vec<String> = a.lines().map(str::to_string).collect();
                if d.doc.is_some() {
                    lines.splice(doc_top..top, new);
                } else {
                    lines.splice(top..top, new);
                }
                let mut out = lines.join("\n");
                out.push('\n');
                std::fs::write(&file, out).map_err(|e| e.to_string())?;
                written += 1;
            }
        }
    }
    for p in &problems {
        println!("problem: {p}");
    }
    println!(
        "builtin-attrs --fr19: {decls_seen} declaration(s) with unregistered steps, {written} attribute(s) written, {unported} not ported, {} problem(s)",
        problems.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR19: a declaration's doc string, ranges and keyed registration read from its
    /// `_regBuiltin` entries' IR values print as the attribute and `///` lines the macros read.
    #[test]
    fn fr19_attributes_print_what_the_entries_register() {
        let pos = |l, c| V::Ctor("Lean.Position.mk".into(), vec![V::Nat(l), V::Nat(c)]);
        let range = |a: V, u0, b: V, u1| {
            V::Ctor(
                "Lean.DeclarationRange.mk".into(),
                vec![a, V::Nat(u0), b, V::Nat(u1)],
            )
        };
        let ranges = V::Ctor(
            "Lean.DeclarationRanges.mk".into(),
            vec![
                range(pos(682, 26), 26, pos(684, 43), 43),
                range(pos(682, 51), 49, pos(682, 70), 68),
            ],
        );
        let r = fr19_ranges(&ranges).unwrap();
        assert_eq!(fr19_range_text(&r.0), "682:26-684:43");
        assert_eq!(fr19_range_text(&r.1), "682:51:49-682:70:68");
        let d = Fr19 {
            decl: "Lean.Elab.Term.elabFoo".into(),
            keyed: Some(Ok((
                "builtin_term_elab",
                "Lean.Parser.Term.foo".into(),
                None,
            ))),
            doc: Some(Ok("First line.\n\n  indented `x`  \nlast".into())),
            range: Some(Ok(r)),
            ..Fr19::default()
        };
        let text = fr19_attribute(&d, "Lean/Elab/Foo.lean", 1, "").unwrap();
        assert_eq!(
            text,
            "/// First line.\n///\n#[doc = \"   indented `x`  \"]\n/// last\n#[lean_obj::builtin_term_elab(\n    \"Lean.Parser.Term.foo\",\n    decl = \"Lean.Elab.Term.elabFoo\",\n    lean_src = \"Lean/Elab/Foo.lean:682\",\n    doc,\n    range = \"682:26-684:43\",\n    selection = \"682:51:49-682:70:68\"\n)]\n"
        );
        // Without a keyed registration: `builtin_doc`, no key.
        let d = Fr19 {
            decl: "Lean.Parser.withCache".into(),
            doc: Some(Ok("Run `p`.".into())),
            ..Fr19::default()
        };
        assert_eq!(
            fr19_attribute(&d, "Lean/Parser/Types.lean", 572, "    ").unwrap(),
            "    /// Run `p`.\n    #[lean_obj::builtin_doc(\n        decl = \"Lean.Parser.withCache\",\n        lean_src = \"Lean/Parser/Types.lean:572\",\n        doc\n    )]\n"
        );
    }

    /// spec 016 FR44: a registration entry names its declaration (`_regBuiltin.<decl>.declare_N`).
    #[test]
    fn registered_decls_are_read_from_hygienic_entries() {
        assert_eq!(
            registered_decl(
                "_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat.0._regBuiltin.Nat.reduceAdd.declare_34._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat.2577847471._hygCtx._hyg.26"
            )
            .as_deref(),
            Some("Nat.reduceAdd")
        );
        assert_eq!(registered_decl("Lean.Meta.Simp.reduceAdd"), None);
    }

    /// spec 016 FR44: keys print in the attributes' syntax.
    #[test]
    fn keys_print_in_the_attribute_syntax() {
        let c = |n: &str, a| {
            V::Ctor(
                "Lean.Meta.DiscrTree.Key.const".into(),
                vec![
                    V::Name(n.split('.').map(|s| Comp::Str(s.into())).collect()),
                    V::Nat(a),
                ],
            )
        };
        assert_eq!(key(&c("HAdd.hAdd", 6)).unwrap(), "c:HAdd.hAdd:6");
        assert_eq!(
            key(&V::Ctor("Lean.Meta.DiscrTree.Key.star".into(), vec![])).unwrap(),
            "*"
        );
        let lit = V::Ctor(
            "Lean.Meta.DiscrTree.Key.lit".into(),
            vec![V::Ctor("Lean.Literal.natVal".into(), vec![V::Nat(3)])],
        );
        assert_eq!(key(&lit).unwrap(), "n:3");
    }
}
