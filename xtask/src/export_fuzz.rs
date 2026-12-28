//! spec 040 FR103: random exports for the check of many declarations (`cargo xtask oracle export-fuzz`).
//! The number of a case makes one file: a few hundred declarations of stock Lean's library, with slow
//! right ones put between them, and up to three broken. slean's `leanchecker --from-export` answers on 1,
//! 2, 16 and 64 threads, and stock Lean's says whether the answer is right: the verdict is its own, and
//! where slean names a declaration, stock refuses the file up to it and accepts the file before it (which
//! of several wrong ones stock names of the whole file goes by the hash of their names).

use rayon::prelude::*;
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use slean_base::random::Random;
use slean_oracle::asked::Cases;
use slean_oracle::toolchain::users_command;

/// The theorems whose exports are broken: each file holds what one of them needs, 10 to 700 declarations
/// of every kind.
const ROOTS: &[&str] = &[
    "Nat.add_comm",
    "List.map_append",
    "List.reverse_reverse",
    "Nat.gcd_comm",
    "Int.add_assoc",
    "funext",
    "Classical.em",
    "WellFounded.fix_eq",
    "Option.map_some",
    "Nat.div_add_mod",
    "Subsingleton.elim",
    "Array.size_push",
    "Quotient.inductionOn",
    "Nat.sub_add_cancel",
    "Char.ofNat",
    "List.mem_append",
    "Fin.ext",
    "Nat.strongRecOn",
    "BitVec.add_comm",
    "String.append_assoc",
    "Int.emod_emod_of_dvd",
    "Array.map_map",
    "Prod.lex_def",
    "Sum.inl.inj",
    "Nat.le_antisymm",
];

/// The threads slean's checker answers on.
const THREADS: [usize; 4] = [1, 2, 16, 64];
/// How many cases a run makes when it is not told.
const CASES: usize = 300;
/// Past it a checker that has not answered is taken to never answer.
const LIMIT: Duration = Duration::from_secs(120);
/// `Nat`'s operations that Lean's kernel computes by their names, whatever they're defined as (type_checker.cpp, `reduce_nat`).
const BY_NAME: [&str; 14] = [
    "add",
    "sub",
    "mul",
    "pow",
    "gcd",
    "mod",
    "div",
    "beq",
    "ble",
    "land",
    "lor",
    "xor",
    "shiftLeft",
    "shiftRight",
];
/// The cases shown when the two sides differ.
const SHOWN: usize = 5;
/// The slow theorems compare `2^d` pairs, `d` one of these.
const DEPTHS: std::ops::RangeInclusive<usize> = 3..=13;

/// An export, or the start of one.
#[derive(Clone, Default)]
struct Export {
    /// Its lines, without the first (the exporter's).
    lines: Vec<String>,
    /// Which of them declare something, and how many expressions the lines before each define.
    decls: Vec<(usize, u64)>,
    names: u64,
    levels: u64,
    exprs: u64,
}

impl Export {
    fn name(&mut self, before: u64, s: &str) -> u64 {
        self.names += 1;
        let n = self.names;
        (self.lines).push(json!({"in": n, "str": {"pre": before, "str": s}}).to_string());
        n
    }

    fn expr(&mut self, kind: &str, e: Value) -> u64 {
        let id = self.exprs;
        self.exprs += 1;
        self.lines.push(json!({kind: e, "ie": id}).to_string());
        id
    }

    /// The constant `f` applied to `args`.
    fn app(&mut self, f: u64, args: &[u64]) -> u64 {
        let c = self.expr("const", json!({"name": f, "us": []}));
        (args.iter()).fold(c, |f, a| self.expr("app", json!({"fn": f, "arg": a})))
    }

    fn arrow(&mut self, x: u64, a: u64, b: u64) -> u64 {
        self.expr(
            "forallE",
            json!({"binderInfo": "default", "name": x, "type": a, "body": b}),
        )
    }

    /// The line of declaration `d`, which is right or wrong, at its end.
    fn declare(&mut self, d: &Value) {
        self.decls.push((self.lines.len(), self.exprs));
        self.lines.push(d.to_string());
    }
}

/// The theorems a case may put anywhere into its file: by depth, the right and the wrong one of each.
struct Slow {
    /// What they need, declared at the start of every file.
    prelude: Export,
    right: Vec<Value>,
    wrong: Vec<Value>,
    /// The names `Slow.s0`, `Slow.s1`, … for those a case takes.
    names: Vec<u64>,
    /// `def first.8463890500 := @Quot`, which every file with `Quot` has right after it. Stock Lean declares what a file holds
    /// by the hash of the names, and a declaration can name `Quot.mk` and not `Quot`: whether it finds it went by chance, and
    /// was another in the file up to a declaration than in the whole one (DIFFERENCES.md, "Checking exports"). This name's
    /// hash is 0x2f4b8d4f, about the least there is, and stock declares what it names before it.
    first: Value,
}

/// `T : Type`, `t : T`, `f : T → T → T`, `g h : T → T`, `Q : T → T → Prop` and `q : (x y : T) → Q x y`; the
/// definitions `a_i x := f (a_(i-1) (g x)) (a_(i-1) (h x))` with `a_0 x := x`, and the same as `b_i`; and
/// for each depth `d` the statement `Q t (a_d t)` with the proofs `q t (b_d t)` and `q (g t) (b_d t)`,
/// whose check compares `2^d` pairs, and then `t` with `t`, or with `g t`.
fn slow() -> Slow {
    let mut s = Export::default();
    let ns = s.name(0, "Slow");
    let axiom = |name: u64, ty: u64| json!({"axiom": {"isUnsafe": false, "levelParams": [], "name": name, "type": ty}});
    s.levels = 1;
    s.lines.push(json!({"il": 1, "succ": 0}).to_string());
    let x = s.name(0, "x");
    let ty = s.expr("sort", json!(1));
    let prop = s.expr("sort", json!(0));
    let [t_ty, t, f, g, h, q_ty, q] = ["T", "t", "f", "g", "h", "Q", "q"].map(|n| s.name(ns, n));
    s.declare(&axiom(t_ty, ty));
    let tt = s.app(t_ty, &[]);
    s.declare(&axiom(t, tt));
    let unary = s.arrow(x, tt, tt);
    let binary = s.arrow(x, tt, unary);
    s.declare(&axiom(f, binary));
    s.declare(&axiom(g, unary));
    s.declare(&axiom(h, unary));
    let pred = s.arrow(x, tt, prop);
    let pred = s.arrow(x, tt, pred);
    s.declare(&axiom(q_ty, pred));
    let (v0, v1) = (s.expr("bvar", json!(0)), s.expr("bvar", json!(1)));
    let holds = s.app(q_ty, &[v1, v0]);
    let holds = s.arrow(x, tt, holds);
    let holds = s.arrow(x, tt, holds);
    s.declare(&axiom(q, holds));
    let (gx, hx) = (s.app(g, &[v0]), s.app(h, &[v0]));
    let mut last = [0, 0];
    let point = s.app(t, &[]);
    let gt = s.app(g, &[point]);
    let (mut right, mut wrong) = (Vec::new(), Vec::new());
    for i in 0..=*DEPTHS.end() {
        for (k, last) in ["a", "b"].iter().zip(&mut last) {
            let n = s.name(ns, &format!("{k}{i}"));
            let body = match i {
                0 => v0,
                _ => {
                    let (l, r) = (s.app(*last, &[gx]), s.app(*last, &[hx]));
                    s.app(f, &[l, r])
                }
            };
            let value = s.expr(
                "lam",
                json!({"binderInfo": "default", "name": x, "type": tt, "body": body}),
            );
            s.declare(
                &json!({"def": {"all": [n], "hints": {"regular": i + 1}, "levelParams": [],
                "name": n, "safety": "safe", "type": unary, "value": value}}),
            );
            *last = n;
        }
        if DEPTHS.contains(&i) {
            let (a, b) = (s.app(last[0], &[point]), s.app(last[1], &[point]));
            let ty = s.app(q_ty, &[point, a]);
            for (first, of) in [(point, &mut right), (gt, &mut wrong)] {
                let value = s.app(q, &[first, b]);
                // Its name is the case's to give.
                of.push(json!({"thm": {"all": [0], "levelParams": [], "name": 0, "type": ty, "value": value}}));
            }
        }
    }
    let names = (0..16).map(|k| s.name(ns, &format!("s{k}"))).collect();
    let first = first_of_all(&mut s);
    Slow {
        prelude: s,
        right,
        wrong,
        names,
        first,
    }
}

/// [`Slow::first`], what it needs added to `s`: `Quot.{u}` and its type `{α : Sort u} → (α → α → Prop) → Sort u`.
fn first_of_all(s: &mut Export) -> Value {
    let [first, quot, u, x] = ["first", "Quot", "u", "x"].map(|n| s.name(0, n));
    s.names += 1;
    let name = s.names;
    (s.lines).push(json!({"in": name, "num": {"pre": first, "i": 8463890500u64}}).to_string());
    s.levels += 1;
    let level = s.levels;
    s.lines.push(json!({"il": level, "param": u}).to_string());
    let [sort, prop] = [level, 0].map(|l| s.expr("sort", json!(l)));
    let [v0, v1] = [0, 1].map(|i| s.expr("bvar", json!(i)));
    let relation = s.arrow(x, v1, prop);
    let relation = s.arrow(x, v0, relation);
    let ty = s.arrow(x, relation, sort);
    let ty = s.arrow(x, sort, ty);
    let value = s.expr("const", json!({"name": quot, "us": [level]}));
    json!({"def": {"all": [name], "hints": "abbrev", "levelParams": [u], "name": name, "safety": "safe",
    "type": ty, "value": value}})
}

/// How far the ids of a base's names, levels and expressions move to make room for [`Slow::prelude`]'s.
#[derive(Clone, Copy)]
struct Shift {
    names: u64,
    levels: u64,
    exprs: u64,
}

/// The fields of a line whose numbers are expressions.
const OF_EXPRS: [&str; 8] = [
    "fn", "arg", "type", "body", "value", "struct", "rhs", "expr",
];

/// `v`, the value of `key` in a line of an export, with its ids moved. (Name 0 is the anonymous one, level
/// 0 is zero.)
fn shift(v: &mut Value, key: &str, by: Shift) {
    match v {
        Value::Object(m) => m.iter_mut().for_each(|(k, x)| shift(x, k, by)),
        Value::Array(xs) => xs.iter_mut().for_each(|x| shift(x, key, by)),
        Value::Number(n) => {
            let n = n.as_u64().unwrap_or(0);
            let by = match key {
                "in" | "pre" | "param" | "name" | "all" | "levelParams" | "typeName" | "induct"
                | "ctor" | "ctors"
                    if n > 0 =>
                {
                    by.names
                }
                "il" | "succ" | "max" | "imax" | "sort" | "us" if n > 0 => by.levels,
                "ie" => by.exprs,
                _ if OF_EXPRS.contains(&key) => by.exprs,
                _ => 0,
            };
            *v = json!(n + by);
        }
        _ => {}
    }
}

/// The export `text` with its ids after `before`'s, and the names of each declaration, dotted.
fn read(text: &str, before: &Export) -> Result<(Export, Vec<Vec<String>>), String> {
    let by = Shift {
        names: before.names,
        levels: before.levels,
        exprs: before.exprs,
    };
    let mut e = Export {
        exprs: before.exprs,
        ..Default::default()
    };
    let mut dotted: HashMap<u64, String> = HashMap::new();
    let mut declared = Vec::new();
    for l in text.lines().skip(1).filter(|l| !l.is_empty()) {
        let mut v: Value = serde_json::from_str(l).map_err(|err| format!("{l}: {err}"))?;
        shift(&mut v, "", by);
        if let Some(n) = v["in"].as_u64() {
            let last = match (&v["str"]["str"], &v["num"]["i"]) {
                (Value::String(s), _) => s.clone(),
                (_, i) => i.to_string(),
            };
            let before = v["str"]["pre"].as_u64().or(v["num"]["pre"].as_u64());
            let name = match before.and_then(|p| dotted.get(&p)) {
                Some(p) => format!("{p}.{last}"),
                None => last,
            };
            dotted.insert(n, name);
        } else if v.get("ie").is_some() {
            e.exprs += 1;
        } else if v.get("il").is_none() {
            let names = names_of(&v).iter().map(|n| dotted[n].clone()).collect();
            declared.push(names);
            e.decls.push((e.lines.len(), e.exprs));
        }
        e.lines.push(v.to_string());
    }
    Ok((e, declared))
}

/// The names a declaration's line declares.
fn names_of(d: &Value) -> Vec<u64> {
    let Some(body) = d.as_object().and_then(|m| m.values().next()) else {
        return Vec::new();
    };
    let mut names: Vec<u64> = body["name"].as_u64().into_iter().collect();
    for part in ["types", "ctors", "recs"] {
        names.extend(
            (body[part].as_array().into_iter().flatten()).filter_map(|c| c["name"].as_u64()),
        );
    }
    names
}

/// A case: its file, line by line, and what was done to it.
struct Case {
    lines: Vec<String>,
    /// The line of each declaration, and its names.
    declared: Vec<(usize, Vec<String>)>,
    done: Vec<String>,
    /// The lines of the declarations that aren't as Lean has them: they're broken, or have another name ([`Case::called_otherwise`]).
    broken: Vec<usize>,
    /// The operations of [`BY_NAME`] that are broken.
    computed: Vec<&'static str>,
}

impl Case {
    /// Which of `names`, each behind `space`, are [`Case::broken`] or made of what is: their declarations name it, or name what names it, and so on.
    fn made_of_broken(&self, space: &str, names: &[&'static str]) -> Vec<&'static str> {
        let read = |l: &String| serde_json::from_str::<Value>(l).unwrap_or_default();
        let lines: Vec<Value> = self.lines.iter().map(read).collect();
        // The line of each expression, and of the declaration of each name.
        let exprs = lines.iter().enumerate();
        let exprs: HashMap<u64, usize> = exprs
            .filter_map(|(l, v)| Some((v["ie"].as_u64()?, l)))
            .collect();
        let its_names = |l: usize| names_of(&lines[l]).into_iter().map(move |n| (n, l));
        let declared: HashMap<u64, usize> =
            (self.declared.iter().flat_map(|(l, _)| its_names(*l))).collect();
        let is_made_of_broken = |name: &&str| {
            let is_it = |n: &String| n.strip_prefix(space) == Some(*name);
            let at = self
                .declared
                .iter()
                .find(|(_, names)| names.iter().any(is_it));
            let mut todo: Vec<usize> = at.map(|(l, _)| *l).into_iter().collect();
            let mut seen = HashSet::new();
            while let Some(l) = todo.pop() {
                if self.broken.contains(&l) {
                    return true;
                }
                if seen.insert(l) {
                    let v = &lines[l];
                    let mut its = Vec::new();
                    exprs_in(v, "", &mut its);
                    todo.extend(its.iter().filter_map(|e| exprs.get(e)));
                    let named = [&v["const"]["name"], &v["proj"]["typeName"]];
                    todo.extend(named.iter().filter_map(|n| declared.get(&n.as_u64()?)));
                }
            }
            false
        };
        names.iter().copied().filter(is_made_of_broken).collect()
    }

    /// Whether slean's kernel has no type for a string literal here: `String`, with all that it's made of, isn't a Lean release's own (spec 014 FR64).
    fn has_another_string(&self) -> bool {
        !self.made_of_broken("", &["String"]).is_empty()
    }

    /// The same case with the operations `computed` called otherwise ([`called`]): definitions like any other then, to a kernel that computes them by
    /// their names. None if there are none.
    fn called_otherwise(&self, computed: &[&'static str]) -> Option<Case> {
        if computed.is_empty() {
            return None;
        }
        let mut nat = None;
        let mut lines = Vec::with_capacity(self.lines.len());
        for l in &self.lines {
            let mut v: Value = serde_json::from_str(l).ok()?;
            let of = v["str"]["pre"].as_u64().zip(v["str"]["str"].as_str());
            let is_computed = |of: (u64, &str)| Some(of.0) == nat && computed.contains(&of.1);
            if of == Some((0, "Nat")) {
                nat = v["in"].as_u64();
            } else if let Some(of) = of.filter(|of| is_computed(*of)) {
                v["str"]["str"] = json!(format!("{}'", of.1));
                lines.push(v.to_string());
                continue;
            }
            lines.push(l.clone());
        }
        let mut other = Case {
            lines,
            declared: self.declared.clone(),
            done: self.done.clone(),
            broken: self.broken.clone(),
            computed: Vec::new(),
        };
        for (line, names) in &mut other.declared {
            let now: Vec<String> = names.iter().map(|n| called(n, computed)).collect();
            if now != *names {
                other.broken.push(*line);
                *names = now;
            }
        }
        Some(other)
    }
}

/// The expressions that `v`, the value of `key` in a line of an export, names.
fn exprs_in(v: &Value, key: &str, out: &mut Vec<u64>) {
    match v {
        Value::Object(m) => m.iter().for_each(|(k, x)| exprs_in(x, k, out)),
        Value::Array(xs) => xs.iter().for_each(|x| exprs_in(x, key, out)),
        _ if OF_EXPRS.contains(&key) => out.extend(v.as_u64()),
        _ => {}
    }
}

/// What the declaration `name` is called where each of `Nat`'s operations `computed` has a mark behind its name.
fn called(name: &str, computed: &[&str]) -> String {
    let its = |of: &&str| {
        let rest = name.strip_prefix("Nat.")?.strip_prefix(*of)?;
        (rest.is_empty() || rest.starts_with('.')).then(|| format!("Nat.{of}'{rest}"))
    };
    computed.iter().find_map(its).unwrap_or_else(|| name.into())
}

/// Breaks the declaration `d` (which it may leave right: only stock Lean knows): `exprs` expressions are
/// defined before it, and the declarations `earlier`. What it did, or `None` where there is nothing to break.
fn break_it(d: &mut Value, exprs: u64, earlier: &[&Value], rng: &mut Random) -> Option<String> {
    let (kind, body) = d.as_object_mut()?.iter_mut().next()?;
    if body["safety"].as_str().is_some_and(|s| s != "safe") {
        return None;
    }
    // Another declaration's type or value (which is likelier to fit), or any expression.
    let other = |field: &str, rng: &mut Random| {
        let of = (rng.below(4) > 0 && !earlier.is_empty())
            .then(|| rng.pick(earlier))
            .and_then(|e| e.as_object()?.values().next()?[field].as_u64());
        of.unwrap_or_else(|| rng.bits() % exprs)
    };
    let part = if kind == "inductive" {
        let of = *rng.pick(&["types", "ctors", "recs"]);
        let parts = body[of].as_array_mut()?;
        if parts.is_empty() {
            return None;
        }
        let i = rng.below(parts.len());
        &mut parts[i]
    } else {
        body
    };
    // Stock Lean works a type's own numbers out again and doesn't compare them (DIFFERENCES.md, "Checking
    // exports"); it reads its number of parameters.
    let own = |k: &str| k == "numNested" || k == "numIndices" && part.get("ctors").is_some();
    let numbers: Vec<String> = (part.as_object()?.iter())
        .filter(|(k, v)| k.starts_with("num") && !own(k) && v.is_u64())
        .map(|(k, _)| k.clone())
        .collect();
    match rng.below(6) {
        0 | 1 if part.get("value").is_some() => {
            part["value"] = json!(other("value", rng));
            Some("another value".into())
        }
        0 if part["rules"].as_array().is_some_and(|r| !r.is_empty()) => {
            let rules = part["rules"].as_array_mut()?;
            let i = rng.below(rules.len());
            rules[i]["rhs"] = json!(rng.bits() % exprs);
            Some("another rule".into())
        }
        2 if !numbers.is_empty() => {
            let k = rng.pick(&numbers);
            let n = part[k.as_str()].as_u64()?;
            part[k.as_str()] = json!(if rng.chance(1, 2) {
                n + 1
            } else {
                n.saturating_sub(1)
            });
            Some(format!("another {k}"))
        }
        3 => {
            let params = part["levelParams"].as_array_mut()?;
            if params.is_empty() {
                return None;
            }
            let i = rng.below(params.len());
            // (as an earlier declaration's, or by the name of one)
            let another = earlier.iter().find_map(|e| {
                let e = e.as_object()?.values().next()?;
                e["levelParams"]
                    .as_array()?
                    .first()
                    .or(e.get("name"))
                    .cloned()
            });
            match another.filter(|_| rng.chance(1, 2)) {
                Some(name) => {
                    params[i] = name;
                    Some("another universe parameter".into())
                }
                None => {
                    params.remove(i);
                    Some("a universe parameter less".into())
                }
            }
        }
        _ => {
            part["type"] = json!(other("type", rng));
            Some("another type".into())
        }
    }
}

/// Case `n`, from its number alone.
fn case(n: u64, bases: &[(Export, Vec<Vec<String>>)], slow: &Slow) -> Case {
    let mut rng = Random::new(n);
    let (base, names) = rng.pick(bases);
    let mut done = Vec::new();
    let mut broken: HashMap<usize, String> = HashMap::new();
    let mut computed = Vec::new();
    // Before which of the base's declarations each slow theorem goes.
    let mut put: Vec<(usize, usize, bool)> = (0..rng.below(7))
        .map(|_| {
            (
                rng.below(base.decls.len()),
                rng.below(slow.right.len()),
                true,
            )
        })
        .collect();
    for _ in 0..*rng.pick(&[0, 1, 1, 1, 2, 2, 3]) {
        if rng.below(4) == 0 {
            put.push((
                rng.below(base.decls.len()),
                rng.below(slow.wrong.len()),
                false,
            ));
            continue;
        }
        for _ in 0..20 {
            let at = rng.below(base.decls.len());
            let parse = |i: usize| serde_json::from_str::<Value>(&base.lines[base.decls[i].0]);
            let Ok(mut d) = parse(at) else { continue };
            let earlier: Vec<Value> = (0..5.min(at))
                .filter_map(|_| parse(rng.below(at)).ok())
                .collect();
            let earlier: Vec<&Value> = earlier.iter().collect();
            if let Some(what) = break_it(&mut d, base.decls[at].1, &earlier, &mut rng) {
                done.push(format!("{} has {what}", names[at][0]));
                let of = names[at][0].strip_prefix("Nat.");
                computed.extend(BY_NAME.into_iter().filter(|op| of == Some(*op)));
                broken.insert(at, d.to_string());
                break;
            }
        }
    }
    put.sort();
    let mut lines = vec![
        json!({"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"},
        "format": {"version": "3.1.0"}, "lean": {"githash": "", "version": slean_base::lean_release::VERSION}}})
        .to_string(),
    ];
    let (mut declared, mut are_broken) = (Vec::new(), Vec::new());
    for l in &slow.prelude.lines {
        lines.push(l.clone());
    }
    let mut slow_ones = put.iter().enumerate().peekable();
    let mut next = 0;
    for (i, &(at, _)) in base.decls.iter().enumerate() {
        lines.extend(base.lines[next..at].iter().cloned());
        next = at + 1;
        while let Some(&(k, &(_, depth, right))) = slow_ones.peek().filter(|(_, p)| p.0 == i) {
            slow_ones.next();
            let mut d = if right { &slow.right } else { &slow.wrong }[depth].clone();
            let name = slow.names[k];
            d["thm"]["name"] = json!(name);
            d["thm"]["all"] = json!([name]);
            if !right {
                done.push(format!(
                    "Slow.s{k} is wrong after 2^{} steps",
                    DEPTHS.start() + depth
                ));
            }
            declared.push((lines.len(), vec![format!("Slow.s{k}")]));
            lines.push(d.to_string());
        }
        declared.push((lines.len(), names[i].clone()));
        are_broken.extend(broken.contains_key(&i).then_some(lines.len()));
        lines.push(broken.get(&i).unwrap_or(&base.lines[at]).clone());
        if names[i] == ["Quot.ind"] {
            declared.push((lines.len(), vec!["first.8463890500".into()]));
            lines.push(slow.first.to_string());
        }
    }
    Case {
        lines,
        declared,
        done,
        broken: are_broken,
        computed,
    }
}

/// What a checker says of a file.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Answer {
    Accept,
    /// The declaration refused, by one of its names where the checker says one, and all that it says.
    Refuse(Option<String>, String),
    /// slean refuses nothing, and says nothing of this declaration: it has a string literal, and [`Case::has_another_string`].
    NoString(String),
    /// None of these: what it said instead.
    Other(String),
}

impl Answer {
    fn of(code: Option<i32>, out: &str, err: &str) -> Answer {
        let accepts = "Lean default kernel accepts the solution\n";
        if code == Some(0) && out == accepts {
            return Answer::Accept;
        }
        if code == Some(1)
            && let Some((_, why)) = out.split_once(" rejects the solution: ")
        {
            let first = why.lines().next().unwrap_or_default();
            let replayed = first.strip_prefix("while replaying declaration '");
            // What stock Lean compares after every declaration: a constructor or recursor that is not the one the
            // kernel makes, and a constant of the quotient package.
            let compared = [
                "Invalid constructor ",
                "Invalid recursor ",
                "Quotient constant mismatch on: ",
            ];
            let name = (replayed.and_then(|l| l.strip_suffix("':")))
                .or_else(|| compared.iter().find_map(|c| first.strip_prefix(c)));
            let plain = name.map(|name| name.replace(['«', '»'], ""));
            return Answer::Refuse(plain, out.to_string());
        }
        let before = "slean: unsupported: slean-kernel cannot check '";
        let behind =
            "' (a literal of 'String', which is none of a Lean release that this kernel knows)";
        if code == Some(2)
            && out.is_empty()
            && let Some(of) = err.trim_end().strip_prefix(before)
            && let Some(of) = of.strip_suffix(behind)
        {
            return Answer::NoString(of.to_string());
        }
        Answer::Other(format!("exit {code:?}: {} {}", out.trim(), err.trim()))
    }
}

/// What `leanchecker` says of the file at `path`, on `threads` threads where it takes a number (slean's).
fn ask(leanchecker: &Path, path: &Path, threads: usize) -> Answer {
    let mut cmd = users_command(leanchecker);
    cmd.arg("--from-export")
        .arg(path)
        .env("LEAN_NUM_THREADS", threads.to_string());
    // Stock's runs the `lean` it finds in `PATH`.
    if let Some(bin) = leanchecker.parent() {
        let rest = std::env::var_os("PATH").unwrap_or_default();
        let dirs = std::iter::once(bin.to_path_buf()).chain(std::env::split_paths(&rest));
        cmd.env("PATH", std::env::join_paths(dirs).unwrap_or_default());
    }
    match crate::ide_smoke::output_within(cmd, LIMIT) {
        Ok(o) => Answer::of(
            o.status.code(),
            &String::from_utf8_lossy(&o.stdout),
            &String::from_utf8_lossy(&o.stderr),
        ),
        Err(e) => Answer::Other(e),
    }
}

/// What's said of a case: whether stock Lean accepts it, slean's answers on each number of threads, and what isn't right about them.
struct Judged {
    accepts: bool,
    ours: [Answer; THREADS.len()],
    wrong: Vec<String>,
}

/// slean's answers to `case`, stock Lean's being the judge. The files go to `dir`, under `name`.
fn judge(
    case: &Case,
    dir: &Path,
    name: &str,
    stock: &Path,
    slean: &Path,
) -> Result<Judged, String> {
    let write = |what: &str, lines: &[String]| -> Result<PathBuf, String> {
        let path = dir.join(format!("{name}{what}.ndjson"));
        std::fs::write(&path, lines.join("\n") + "\n")
            .map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(path)
    };
    let whole = write("", &case.lines)?;
    let theirs = ask(stock, &whole, 1);
    let ours = THREADS.map(|n| ask(slean, &whole, n));
    let mut wrong = Vec::new();
    for (n, a) in THREADS.iter().zip(&ours) {
        if *a != ours[0] {
            wrong.push(format!("{n} threads: {a:?}, but one: {:?}", ours[0]));
        }
    }
    let accepts = theirs == Answer::Accept;
    match &ours[0] {
        Answer::Refuse(Some(of), _) if !accepts => {
            let line = case.declared.iter().find(|(_, names)| names.contains(of));
            let Some(&(line, _)) = line else {
                return Err(format!(
                    "{}: no declaration is called {of}",
                    whole.display()
                ));
            };
            let before = ask(stock, &write("-before", &case.lines[..line])?, 1);
            if before != Answer::Accept {
                wrong.push(format!(
                    "slean names {of}, but one before it is wrong: {before:?}"
                ));
            }
            let with = ask(stock, &write("-with", &case.lines[..=line])?, 1);
            if ours[0] != with {
                wrong.push(format!(
                    "slean: {:?}, stock Lean of the same declaration: {with:?}",
                    ours[0]
                ));
            }
        }
        Answer::NoString(_) if accepts && case.has_another_string() => {}
        a if *a != theirs => wrong.push(format!("slean: {a:?}, stock Lean: {theirs:?}")),
        _ => {}
    }
    if wrong.is_empty() {
        for what in ["", "-before", "-with"] {
            let _ = std::fs::remove_file(dir.join(format!("{name}{what}.ndjson")));
        }
    }
    Ok(Judged {
        accepts,
        ours,
        wrong,
    })
}

/// Whether the answers `ours` to a case are those of a kernel that doesn't compute the operations `computed` by their names, whatever stock Lean's
/// are: it does, and slean computes one only once its definition is Lean's (spec 014 FR63; DIFFERENCES.md, "Literals and native `Nat` operations").
/// `other`: what's said where those have other names, by which nobody computes. There all has to be right, and slean's verdict the same, of the same
/// declaration. (The words needn't be: an exception's terms are given in stock Lean's words, by a check that goes by the names. And a string literal that has a
/// type here may have none there: an operation that `String` is made of can be Lean's by all that counts, and by another name it isn't.)
fn is_by_name(ours: &[Answer], other: &Judged, computed: &[&str]) -> bool {
    let verdict = |a: &Answer| match a {
        Answer::Accept | Answer::NoString(_) => Some(None),
        Answer::Refuse(Some(of), _) => Some(Some(of.clone())),
        _ => None,
    };
    let its = verdict(&other.ours[0]);
    let is_same = |a: &Answer| {
        let mine = verdict(a).map(|of| of.map(|of| called(&of, computed)));
        mine.is_some() && mine == its && *a == ours[0]
    };
    other.wrong.is_empty() && ours.iter().all(is_same)
}

/// Stock Lean's exports of what each of [`ROOTS`] needs.
fn bases(stock: &Path, before: &Export) -> Result<Vec<(Export, Vec<Vec<String>>)>, String> {
    let leanexport = stock.with_file_name("leanexport");
    ROOTS
        .par_iter()
        .map(|root| {
            let mut cmd = users_command(&leanexport);
            let bin = stock.parent().unwrap_or(Path::new("."));
            cmd.args(["Init", "--", root]).env("PATH", bin);
            let o = crate::ide_smoke::output_within(cmd, LIMIT)
                .map_err(|e| format!("leanexport of {root}: {e}"))?;
            if !o.status.success() {
                return Err(format!(
                    "leanexport of {root}: {}",
                    String::from_utf8_lossy(&o.stderr)
                ));
            }
            read(&String::from_utf8_lossy(&o.stdout), before)
        })
        .collect()
}

pub fn run(
    slean_arg: Option<&Path>,
    stock_arg: Option<&Path>,
    allow_other_reference: bool,
    jobs: Option<usize>,
    seed: Option<u64>,
    cases: Option<usize>,
) -> Result<(), String> {
    let t0 = Instant::now();
    let (slean, stock, _) =
        crate::soundness_corpus::resolve_pair(slean_arg, stock_arg, allow_other_reference)?;
    let [stock, slean] = [&stock.lean, &slean.lean].map(|l| l.with_file_name("leanchecker"));
    let first = seed.unwrap_or(1);
    let count = cases.unwrap_or(CASES).max(1) as u64;
    let dir = crate::util::repo_root().join("target/export-fuzz");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let slow = slow();
    let bases = bases(&stock, &slow.prelude)?;

    // (each case is read by up to 64 threads)
    let room = || slean_oracle::room::at_once(256 * slean_oracle::room::MIB, 32);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs.unwrap_or_else(room))
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;
    let found: Vec<Result<_, String>> = pool.install(|| {
        (first..first + count)
            .into_par_iter()
            .map(|n| {
                let case = case(n, &bases, &slow);
                let name = format!("case-{n}");
                let mut its = judge(&case, &dir, &name, &stock, &slean)?;
                if let (Answer::NoString(of), true) = (&its.ours[0], its.wrong.is_empty()) {
                    println!(
                        "known: case {n} ({}): `String` is no Lean release's own there, so slean says nothing of {of}, which has a string literal (spec 014 FR64)",
                        case.done.join("; ")
                    );
                }
                // An operation that's broken itself is asked about by another name whatever was said: slean mustn't compute it by this one. One that's made of
                // what's broken can still be Lean's own (a proof's value says nothing of what it computes), so of it that's asked only where slean's answer isn't
                // stock Lean's. (Case 1798419928530580: with another `Nat.beq._f` slean refuses `Nat.div.go.match_1`, and so does stock Lean, in the same words,
                // once `Nat.beq` has another name.)
                let computed = match its.wrong.is_empty() {
                    true => case.computed.clone(),
                    false => case.made_of_broken("Nat.", &BY_NAME),
                };
                if let Some(other) = case.called_otherwise(&computed) {
                    let name = format!("{name}-otherwise");
                    let other = judge(&other, &dir, &name, &stock, &slean)?;
                    match is_by_name(&its.ours, &other, &computed) {
                        true if its.wrong.is_empty() => {}
                        true => {
                            println!(
                                "known: case {n} ({}): stock Lean computes by name what's no longer its own, of Nat's {} (spec 014 FR63)",
                                case.done.join("; "),
                                computed.join(", ")
                            );
                            its.wrong.clear();
                        }
                        // (Both sides can have computed it by its name, and slean mustn't.)
                        false => its.wrong.push(format!(
                            "slean says otherwise where Nat's {} have other names: {:?}; not right there: {:?}",
                            computed.join(", "),
                            other.ours[0],
                            other.wrong
                        )),
                    }
                }
                let text = slean_oracle::hash::bytes(case.lines.join("\n").as_bytes());
                Ok((n, its.accepts, its.wrong, case.done, text))
            })
            .collect()
    });
    let (mut accepted, mut bad) = (0, 0);
    let mut key = slean_oracle::hash::KeyBuilder::new("export-fuzz");
    let mut its_wrong = vec![];
    for r in found {
        let (n, right, wrong, done, text) = r?;
        key.hash(text);
        if !wrong.is_empty() {
            its_wrong.push(format!("case {n}"));
        }
        accepted += right as u64;
        bad += !wrong.is_empty() as usize;
        if !wrong.is_empty() && bad <= SHOWN {
            println!(
                "case {n} ({}):",
                if done.is_empty() {
                    "nothing broken".into()
                } else {
                    done.join("; ")
                }
            );
            for w in wrong {
                println!("  {w}");
            }
            println!(
                "  the file: {}",
                dir.join(format!("case-{n}.ndjson")).display()
            );
        }
    }
    println!(
        "{count} exports, {accepted} accepted by stock Lean, {bad} answered otherwise by slean"
    );
    let mut said = Cases::new(key.finish());
    said.wrong.extend(its_wrong);
    println!("{}", said.line());
    // A generator whose files are all refused, or all accepted, would find little.
    if count >= 100 && (accepted < count / 20 || accepted > count - count / 5) {
        return Err("export-fuzz: stock Lean gave nearly every file one verdict".into());
    }
    if bad > 0 {
        return Err(format!(
            "export-fuzz: {bad} answers are not right (--seed {first} --cases {count})"
        ));
    }
    let _ = std::fs::remove_dir_all(&dir);
    println!(
        "export-fuzz: OK, cases {first} to {}, each on {THREADS:?} threads, in {:.1} s",
        first + count - 1,
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR103: what a checker prints is read as its verdict, the declaration it names (without the
    /// marks Lean puts around an odd name) and all that it says; anything else is no verdict.
    #[test]
    fn a_checkers_answer_is_read() {
        let stock = "Lean default kernel rejects the solution: while replaying declaration 'A.«b c»':\n(kernel) declaration type mismatch, 'A.«b c»' has type\n  Nat\n";
        let without_terms = "Lean default kernel rejects the solution: while replaying declaration 'A.«b c»':\n(kernel) declaration type mismatch, 'A.«b c»'\n";
        let other = "Lean default kernel rejects the solution: while replaying declaration 'A.d':\n(kernel) function expected\n";
        let [a, b, c] = [stock, without_terms, other].map(|t| Answer::of(Some(1), t, ""));
        assert!(a != b && a != c && a != Answer::Accept, "{a:?} {b:?} {c:?}");
        assert!(matches!(&a, Answer::Refuse(Some(n), _) if n == "A.b c"));
        let accept = "Lean default kernel accepts the solution\n";
        assert_eq!(Answer::of(Some(0), accept, ""), Answer::Accept);
        // A verdict with another exit code, or none, is no answer, and never stock's.
        for (code, text) in [
            (Some(1), accept),
            (None, accept),
            (Some(0), stock),
            (Some(1), ""),
        ] {
            let x = Answer::of(code, text, "");
            assert!(
                matches!(x, Answer::Other(_)) && x != a && x != Answer::Accept,
                "{x:?}"
            );
        }
        // What slean says of a string literal where `String` isn't Lean's own, and nothing that's like it: another type, or a word more.
        let says = |of: &str| {
            format!(
                "slean: unsupported: slean-kernel cannot check 'A.«b c»' (a literal of '{of}', which is none of a Lean release that this kernel knows)\n"
            )
        };
        let string = says("String");
        assert_eq!(
            Answer::of(Some(2), "", &string),
            Answer::NoString("A.«b c»".into())
        );
        let more = format!("{string}and more\n");
        for (code, out, err) in [
            (Some(2), "", &says("Nat")),
            (Some(2), "", &more),
            (Some(2), accept, &string),
            (Some(0), "", &string),
        ] {
            let x = Answer::of(code, out, err);
            assert!(matches!(x, Answer::Other(_)), "{x:?}");
        }
        // A constructor that is not the kernel's names its declaration too.
        let made = "Lean default kernel rejects the solution: Invalid constructor T.mk\n";
        // So does a quotient constant, once the rest is accepted.
        let quot = "Lean default kernel accepts the solution\nQuotient post-check rejects the solution: Quotient constant mismatch on: Quot.mk\n";
        for (said, of) in [(made, "T.mk"), (quot, "Quot.mk")] {
            let x = Answer::of(Some(1), said, "");
            assert_eq!(x, Answer::Refuse(Some(of.into()), said.into()));
        }
    }

    /// spec 040 FR103: a base's ids move past those of the slow theorems, but not the anonymous name's and
    /// level zero's, and its names are read.
    #[test]
    fn an_export_is_read_with_its_ids_moved() {
        let text = concat!(
            "{\"meta\":{}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n",
            "{\"in\":2,\"num\":{\"pre\":1,\"i\":7}}\n",
            "{\"il\":1,\"succ\":0}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"sort\":1}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}\n",
        );
        let slow = slow();
        let p = &slow.prelude;
        let (e, names) = read(text, p).unwrap();
        assert_eq!(names, [["A.7"]]);
        let at = |i: usize| serde_json::from_str::<Value>(&e.lines[i]).unwrap();
        assert_eq!(
            at(1),
            json!({"in": p.names + 2, "num": {"pre": p.names + 1, "i": 7}})
        );
        assert_eq!(at(2), json!({"il": p.levels + 1, "succ": 0}));
        assert_eq!(at(3), json!({"ie": p.exprs, "sort": 0}));
        assert_eq!(at(5)["axiom"]["type"], json!(p.exprs + 1));
        assert_eq!(e.decls, [(5, p.exprs + 2)]);
    }

    /// spec 040 FR103, spec 014 FR63: an operation of `Nat`'s that's broken has another name for the second question, with what's named after it, and
    /// nothing else has. A case without one has no second question.
    #[test]
    fn a_broken_operation_is_called_otherwise() {
        let name = |n: u64, pre: u64, s: &str| json!({"in": n, "str": {"pre": pre, "str": s}});
        // (`Nat.beq`, `Nat.beq.match_1`, a `beq` that isn't `Nat`'s, and an operation that isn't broken)
        let lines = |beq: &str| {
            let of = [
                name(1, 0, "Nat"),
                name(2, 1, beq),
                name(3, 2, "match_1"),
                name(4, 0, "beq"),
                name(5, 1, "ble"),
                json!({"def": {"name": 2}}),
            ];
            of.map(|l| l.to_string()).to_vec()
        };
        let case = Case {
            lines: lines("beq"),
            declared: vec![(
                3,
                ["Nat.beq", "Nat.beq.match_1", "Nat.beqs", "beq"]
                    .map(String::from)
                    .into(),
            )],
            done: vec![],
            broken: vec![],
            computed: vec![],
        };
        let other = case.called_otherwise(&["beq"]).unwrap();
        assert_eq!(other.lines, lines("beq'"));
        assert_eq!(
            other.declared[0].1,
            ["Nat.beq'", "Nat.beq'.match_1", "Nat.beqs", "beq"]
        );
        // (what has another name isn't Lean's own any more)
        assert_eq!((case.broken.len(), other.broken), (0, vec![3]));
        assert!(case.called_otherwise(&[]).is_none());
    }

    /// spec 040 FR103, spec 014 FR63: an operation is made of what's broken where its definition names it, or names what does, in a type, a value, a
    /// projection or a recursor's rule; and no other one is.
    #[test]
    fn an_operation_is_made_of_what_its_definition_names() {
        let names = [
            (0, "Nat"),
            (1, "beq"),
            (2, "_f"),
            (1, "ble"),
            (0, "T"),
            (0, "c"),
        ];
        let mut lines: Vec<Value> = (1..)
            .zip(names)
            .map(|(n, (pre, s))| json!({"in": n, "str": {"pre": pre, "str": s}}))
            .collect();
        let def =
            |n: u64, value: u64| json!({"def": {"name": n, "type": 0, "value": value, "all": [n]}});
        lines.extend([
            json!({"ie": 0, "sort": 0}),
            json!({"axiom": {"name": 6, "type": 0}}),
            // a type whose recursor's rule names `c`
            json!({"ie": 1, "const": {"name": 6, "us": []}}),
            json!({"inductive": {"types": [{"name": 5, "type": 0}], "ctors": [], "recs": [{"name": 5, "type": 0, "rules": [{"ctor": 5, "rhs": 1}]}]}}),
            // `Nat.beq._f := fun _ => #0.0`, of a `T`; `Nat.beq := Nat.beq._f Nat.beq._f`; `Nat.ble := Prop`
            json!({"ie": 2, "bvar": 0}),
            json!({"ie": 3, "proj": {"typeName": 5, "idx": 0, "struct": 2}}),
            json!({"ie": 4, "lam": {"name": 6, "type": 0, "body": 3, "binderInfo": "default"}}),
            def(3, 4),
            json!({"ie": 5, "const": {"name": 3, "us": []}}),
            json!({"ie": 6, "app": {"fn": 5, "arg": 5}}),
            def(2, 6),
            def(4, 0),
        ]);
        let at = |n: u64| {
            lines
                .iter()
                .position(|v| names_of(v).first() == Some(&n))
                .unwrap()
        };
        let of = [
            (6, "c"),
            (5, "T"),
            (3, "Nat.beq._f"),
            (2, "Nat.beq"),
            (4, "Nat.ble"),
        ];
        let case = |broken: u64| Case {
            lines: lines.iter().map(Value::to_string).collect(),
            declared: of.map(|(n, name)| (at(n), vec![name.to_string()])).into(),
            done: vec![],
            broken: vec![at(broken)],
            computed: vec![],
        };
        let made_of = |broken: u64| case(broken).made_of_broken("Nat.", &BY_NAME);
        for of_beq in [6, 5, 3, 2] {
            assert_eq!(made_of(of_beq), ["beq"], "{of_beq}");
        }
        assert_eq!(made_of(4), ["ble"]);
        // (`T` as `String`: it's made of `c`, and by its recursor alone)
        let another = |broken: u64| {
            let mut case = case(broken);
            let of = |names: &Vec<String>| names[0] == "T";
            let of_t = case.declared.iter_mut().find(|(_, names)| of(names));
            of_t.unwrap().1 = vec!["String".into()];
            case.has_another_string()
        };
        assert_eq!(
            [6, 5, 3, 2, 4].map(another),
            [true, true, false, false, false]
        );
    }

    /// spec 040 FR103, spec 014 FR63: an answer that isn't stock Lean's is right only where the operation's other name changes nothing about it, and
    /// everything is stock Lean's there.
    #[test]
    fn a_name_excuses_what_goes_by_it_alone() {
        let refuse = |of: &str, said: &str| Answer::Refuse(Some(of.into()), said.into());
        let all = |a: &Answer| THREADS.map(|_| a.clone());
        let judged = |a: Answer, wrong: &[&str]| Judged {
            accepts: false,
            ours: all(&a),
            wrong: wrong.iter().map(|w| w.to_string()).collect(),
        };
        let mine = all(&refuse("Nat.div.go", "short"));
        let is = |ours: &[Answer], other: &Judged| is_by_name(ours, other, &["beq"]);
        assert!(is(&mine, &judged(refuse("Nat.div.go", "in full"), &[])));
        assert!(!is(
            &mine,
            &judged(refuse("Nat.div.go", "in full"), &["another word"])
        ));
        assert!(!is(&mine, &judged(refuse("Nat.mod", "in full"), &[])));
        assert!(!is(&mine, &judged(Answer::Accept, &[])));
        // (the operation itself, by its other name)
        assert!(is(
            &all(&refuse("Nat.beq._f", "")),
            &judged(refuse("Nat.beq'._f", ""), &[])
        ));
        assert!(is(&all(&Answer::Accept), &judged(Answer::Accept, &[])));
        // (a string literal that has no type refuses nothing, on either side; and nothing that's refused is excused by one)
        let no_string = Answer::NoString("f".into());
        assert!(is(&all(&Answer::Accept), &judged(no_string.clone(), &[])));
        assert!(is(&all(&no_string), &judged(no_string.clone(), &[])));
        assert!(!is(&mine, &judged(no_string.clone(), &[])));
        assert!(!is(
            &all(&no_string),
            &judged(refuse("Nat.div.go", "in full"), &[])
        ));
        assert!(!is(&all(&no_string), &judged(no_string, &["another word"])));
        // (no verdict is none, and all threads have to say the same)
        let none = Answer::Other("exit None".into());
        assert!(!is(&all(&none), &judged(none.clone(), &[])));
        let mut mixed = mine.clone();
        mixed[2] = refuse("Nat.div.go", "in other words");
        assert!(!is(&mixed, &judged(refuse("Nat.div.go", "in full"), &[])));
    }

    /// spec 040 FR103: a case is made from its number alone, its declarations in the base's order.
    #[test]
    fn a_case_is_its_numbers() {
        let slow = slow();
        let text = "{}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n{\"ie\":0,\"sort\":0}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n";
        let bases = [read(text, &slow.prelude).unwrap()];
        let cases: Vec<Case> = (0..60).map(|n| case(n, &bases, &slow)).collect();
        assert!((0..60).all(|n| case(n, &bases, &slow).lines == cases[n as usize].lines));
        let broken = cases.iter().filter(|c| !c.done.is_empty()).count();
        assert!((20..60).contains(&broken), "{broken} of 60 broken");
        for c in &cases {
            assert!(
                c.declared
                    .iter()
                    .all(|(l, _)| c.lines[*l].starts_with("{\"thm\"")
                        || c.lines[*l].starts_with("{\"axiom\""))
            );
        }
    }
}
