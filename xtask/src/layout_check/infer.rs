//! spec 036 FR12: which Lean type each piece of positional code reads or builds.
//!
//! An `Obj` says nothing of its Lean type, so the check infers it, as a type checker would: every
//! value has a type variable, and what is known of it comes from the Lean declaration a function
//! ports (`#[lean_export]`: its parameters and result, from the stock environment), from typed Rust
//! (`LArray<Name>`, lean-types' structures), from the fields' own types, from the calls between
//! functions, and last from the panic message of a `ctor().expect("a JobState")`. A function's
//! type is general: `field(o, 3)` is checked at each call with the caller's object.
//!
//! What is read here is only ever less than what the code does: an expression this module does not
//! know has an unknown type, and positional code on it is reported, not skipped.

use super::facts::{CtorFact, Facts, TypeFact};
use super::scan::Sources;
use super::ty::Place;
use super::unify::{Clash, Node, Types, V};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

pub type SiteId = usize;

/// One piece of positional code.
#[derive(Clone, Debug)]
pub struct Site {
    pub file: Rc<str>,
    pub line: usize,
    pub col: usize,
    /// The function it is in.
    pub func: String,
    /// What it does (`field(3)`, `new_ctor(0, 3 fields, 2)`).
    pub what: String,
}

/// What a site was found to be.
#[derive(Clone, Debug, Default)]
pub struct Found {
    /// The type, the constructors it can be, and the field.
    pub fields: BTreeSet<(String, String, String)>,
    pub errors: BTreeSet<String>,
    /// Reached with an object of unknown type.
    pub open: bool,
    /// What a call that passes a constructor's number on builds: a function that builds one of
    /// several shapes (by its fields' count) builds a right one if any is.
    pub built: bool,
    pub misbuilt: BTreeSet<String>,
}

/// A number written in the source, or the parameter of the function that passes it on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Idx {
    Lit(u32),
    Arg(u32),
    Unknown,
}

/// The constructors an object can be here (`match c.tag()`).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Tags {
    pub only: Option<Vec<u32>>,
    pub not: Vec<u32>,
}

impl Tags {
    pub(super) fn allows(&self, t: u32) -> bool {
        self.only.as_ref().is_none_or(|o| o.contains(&t)) && !self.not.contains(&t)
    }
}

#[derive(Clone, Debug)]
pub(super) enum What {
    Field { idx: Idx, out: V },
    Scalar { size: u32, off: Idx, out: V },
    USize { idx: Idx },
    /// `args`, its fields where they are written; `objs`, their number.
    Build { tag: Idx, args: Option<Vec<V>>, objs: Idx, scalars: Idx },
    Shape { objs: Idx, scalars: Idx },
    /// A constructor number compared, or a boxed one built or compared.
    Tag(Idx),
    Boxed(Idx),
    /// The number of an enumeration's constructor, unboxed.
    Enum(Idx),
    /// Fields reached by a position computed at run time.
    Whole,
    /// The panic message names the type.
    Hint(Rc<str>),
}

#[derive(Clone, Debug)]
pub(super) struct Con {
    pub(super) site: SiteId,
    pub(super) what: What,
    pub(super) obj: V,
    pub(super) tags: Tags,
}

pub(super) struct Scheme {
    pub(super) params: Vec<V>,
    pub(super) ret: V,
    pub(super) cons: Vec<Con>,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum State {
    New,
    Running,
    Done,
}

/// Two types that met where one was expected.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Conflict {
    pub file: String,
    pub line: usize,
    pub func: String,
    pub a: String,
    pub b: String,
}

pub struct Infer<'a> {
    pub src: &'a Sources,
    pub facts: &'a Facts,
    pub t: Types,
    pub(super) schemes: Vec<Option<Scheme>>,
    pub(super) state: Vec<State>,
    pub sites: Vec<Site>,
    pub(super) site_ids: HashMap<(Rc<str>, usize, usize, String), SiteId>,
    pub found: Vec<Found>,
    pub conflicts: BTreeSet<Conflict>,
    pub(super) lits: HashMap<String, Option<u32>>,
    /// The types of structs' and variants' fields and of statics.
    pub(super) slots: HashMap<String, V>,
    pub(super) global_cons: Vec<Con>,
    /// Lean types by their last component.
    pub(super) by_last: HashMap<&'a str, Vec<&'a str>>,
    /// Functions of `impl` blocks: `<type path>::name`.
    pub(super) methods: HashMap<String, usize>,
    /// Those of any type, by name alone: `None` when several.
    pub(super) by_name: HashMap<String, Option<usize>>,
    /// Lean declarations by their C symbol.
    pub(super) symbols: HashMap<String, String>,
    pub(super) next_vid: u32,
}

#[derive(Clone, Debug)]
pub(super) struct Val {
    pub(super) ty: V,
    /// The value itself: `c` of `let c = x.ctor()?` is `x`.
    pub(super) vid: u32,
    pub(super) lit: Idx,
    /// The value whose constructor number this is.
    pub(super) tag_of: Option<(u32, V)>,
    /// A tuple's parts.
    pub(super) parts: Vec<Val>,
    /// A closure (or another name of a function), read at each of its calls: `let f = |o, i| …`
    /// may take objects of several types.
    pub(super) code: Option<Rc<Code>>,
}

/// What a variable names, and whether anything calls it.
#[derive(Debug)]
pub(super) struct Code {
    pub(super) expr: syn::Expr,
    /// How many calls have read it.
    pub(super) used: std::cell::Cell<u32>,
    /// Its type, once it is read as one function: a join point of generated code, or a closure
    /// called more often than is worth reading again.
    pub(super) one: std::cell::RefCell<Option<Val>>,
}

pub(super) struct Cx {
    pub(super) module: Rc<str>,
    pub(super) file: Rc<str>,
    pub(super) func: String,
    pub(super) scopes: Vec<HashMap<String, Val>>,
    pub(super) uses: Vec<HashMap<String, Vec<String>>>,
    pub(super) globs: Vec<Vec<String>>,
    pub(super) tags: Vec<(u32, Tags)>,
    pub(super) generics: HashMap<String, V>,
    pub(super) self_ty: Option<V>,
    pub(super) ret: V,
    pub(super) cons: Vec<Con>,
    pub(super) depth: u32,
    /// The call of a closure being read, when it passes the closure a position.
    pub(super) at: Option<(proc_macro2::Span, String)>,
}

fn rust_name(t: &str) -> bool {
    t.starts_with("rust:")
}

/// Types the runtime gives a representation of its own, whatever their constructors say.
pub(super) fn own_runtime(n: &str) -> bool {
    matches!(
        n,
        "Array" | "ByteArray" | "FloatArray" | "String" | "Nat" | "Int" | "Thunk" | "Task"
            | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Char" | "Float" | "Float32"
            | "Int8" | "Int16" | "Int32" | "Int64" | "ISize"
    )
}

/// A Lean field's name as Rust spells it, compared without `_` and case (`cancelTk?` is
/// `cancel_tk_q`).
pub fn plain(s: &str) -> String {
    let mut o = String::new();
    for c in s.trim_start_matches("r#").chars() {
        match c {
            '_' | '\'' => {}
            '?' => o.push('q'),
            '!' => o.push('b'),
            c => o.extend(c.to_lowercase()),
        }
    }
    o
}

impl<'a> Infer<'a> {
    pub fn new(src: &'a Sources, facts: &'a Facts) -> Infer<'a> {
        let mut by_last: HashMap<&str, Vec<&str>> = HashMap::new();
        for n in facts.types.keys() {
            by_last
                .entry(n.rsplit('.').next().unwrap_or(n))
                .or_default()
                .push(n);
        }
        let mut methods = HashMap::new();
        let mut by_name: HashMap<String, Option<usize>> = HashMap::new();
        for (i, f) in src.fns.iter().enumerate() {
            let Some((m, rest)) = f.path.split_once("::<") else {
                continue;
            };
            let Some((ty, name)) = rest.rsplit_once(">::") else {
                continue;
            };
            let segs: Vec<String> = ty.split("::").map(String::from).collect();
            let full = src.resolve(m, &segs).unwrap_or_else(|| ty.to_string());
            methods.entry(format!("{full}::{name}")).or_insert(i);
            by_name
                .entry(name.to_string())
                .and_modify(|x| *x = None)
                .or_insert(Some(i));
        }
        let symbols = facts
            .sigs
            .keys()
            .map(|n| (lean_abi::mangle(n), n.clone()))
            .collect();
        let n = src.fns.len();
        Infer {
            src,
            facts,
            t: Types::default(),
            schemes: (0..n).map(|_| None).collect(),
            state: vec![State::New; n],
            sites: Vec::new(),
            site_ids: HashMap::new(),
            found: Vec::new(),
            conflicts: BTreeSet::new(),
            lits: HashMap::new(),
            slots: HashMap::new(),
            global_cons: Vec::new(),
            by_last,
            methods,
            by_name,
            symbols,
            next_vid: 0,
        }
    }

    /// Infers every function twice: the second time, a call to a function that was still being
    /// inferred (a recursion) knows its type.
    pub fn run(&mut self) {
        for _ in 0..2 {
            self.state.iter_mut().for_each(|s| *s = State::New);
            self.global_cons.clear();
            self.conflicts.clear();
            self.found.iter_mut().for_each(|f| *f = Found::default());
            for i in 0..self.src.fns.len() {
                self.function(i);
            }
            // What functions share is known once all are read.
            let mut cons = std::mem::take(&mut self.global_cons);
            self.settle(&mut cons, None);
            for c in cons {
                if !matches!(c.what, What::Hint(_)) {
                    self.found[c.site].open = true;
                }
            }
            for f in &mut self.found {
                if !f.built {
                    f.errors.append(&mut f.misbuilt);
                }
            }
            // Positions no call of their function gives a type.
            for s in self.schemes.iter().flatten() {
                for c in &s.cons {
                    let f = &mut self.found[c.site];
                    if f.fields.is_empty() && f.errors.is_empty() && !matches!(c.what, What::Hint(_))
                    {
                        f.open = true;
                    }
                }
            }
        }
    }

    pub(super) fn vid(&mut self) -> u32 {
        self.next_vid += 1;
        self.next_vid
    }

    pub(super) fn val(&mut self, ty: V) -> Val {
        Val {
            ty,
            vid: self.vid(),
            lit: Idx::Unknown,
            tag_of: None,
            parts: Vec::new(),
            code: None,
        }
    }

    pub(super) fn unknown(&mut self) -> Val {
        let t = self.t.fresh();
        self.val(t)
    }

    pub(super) fn site(&mut self, cx: &Cx, span: proc_macro2::Span, what: String) -> SiteId {
        let s = span.start();
        let key = (cx.file.clone(), s.line, s.column, what.clone());
        if let Some(&i) = self.site_ids.get(&key) {
            return i;
        }
        let i = self.sites.len();
        self.sites.push(Site {
            file: cx.file.clone(),
            line: s.line,
            col: s.column,
            func: cx.func.clone(),
            what,
        });
        self.found.push(Found::default());
        self.site_ids.insert(key, i);
        i
    }

    pub(super) fn unify(&mut self, cx: &Cx, span: proc_macro2::Span, a: V, b: V) {
        if let Err(Clash(x, y)) = self.t.unify(a, b)
            && !x.contains("rust:")
            && !y.contains("rust:")
        {
            self.conflicts.insert(Conflict {
                file: cx.file.to_string(),
                line: span.start().line,
                func: cx.func.clone(),
                a: x,
                b: y,
            });
        }
    }

    // ----- What a constraint says once its object's type is known.

    /// Applies the constraints of `cons` whose types are known, until none is; `scope` names the
    /// module of a function, whose panic messages then name what is still unknown.
    pub(super) fn settle(&mut self, cons: &mut Vec<Con>, scope: Option<&str>) {
        loop {
            let mut changed = false;
            let mut left = Vec::new();
            for c in std::mem::take(cons) {
                if self.apply(&c) {
                    changed = true;
                } else {
                    left.push(c);
                }
            }
            *cons = left;
            if changed {
                continue;
            }
            // A panic message, only where nothing else says.
            let Some(m) = scope else { return };
            let mut named = false;
            cons.retain(|c| {
                let What::Hint(h) = &c.what else {
                    return true;
                };
                if self.t.is_free(c.obj)
                    && !named
                    && let Some(n) = hinted(&self.by_last, h, m)
                {
                    let f = &self.facts.types[n];
                    let args: Vec<V> = (0..f.params).map(|_| self.t.fresh()).collect();
                    let ty = match &f.trivial {
                        Some(t) => self.t.inst(t, &args),
                        None => self.t.con(n, args),
                    };
                    named = self.t.unify(c.obj, ty).is_ok();
                    return false;
                }
                true
            });
            if !named {
                return;
            }
        }
    }

    /// Whether `c` said all it can: its object's type is known (or is no Lean object).
    fn apply(&mut self, c: &Con) -> bool {
        let (name, args) = match self.t.node(c.obj) {
            Node::Con(n, a) => (n, a),
            Node::Fun(..) => {
                if !matches!(c.what, What::Hint(_) | What::Boxed(_) | What::Enum(_)) {
                    self.found[c.site]
                        .errors
                        .insert("reads a function as a constructor object".into());
                }
                return true;
            }
            _ => return false,
        };
        if rust_name(&name) {
            // A Rust value this module took for an object: nothing to say of it.
            if !matches!(c.what, What::Hint(_)) {
                self.found[c.site].open = true;
            }
            return true;
        }
        if let What::Hint(_) = c.what {
            return true;
        }
        if own_runtime(&name) {
            if matches!(
                c.what,
                What::Field { .. } | What::Build { .. } | What::USize { .. } | What::Shape { .. }
            ) {
                self.found[c.site]
                    .errors
                    .insert(format!("{name} is not a constructor object"));
            } else {
                self.found[c.site]
                    .fields
                    .insert((name.to_string(), String::new(), String::new()));
            }
            return true;
        }
        let facts: &'a Facts = self.facts;
        let Some(ty) = facts.types.get(&*name) else {
            self.found[c.site].open = true;
            return true;
        };
        let ctors: Vec<&CtorFact> = ty.ctors.iter().filter(|k| c.tags.allows(k.tag)).collect();
        let names = |v: &[&CtorFact]| {
            v.iter()
                .map(|k| k.name.as_str())
                .collect::<Vec<_>>()
                .join("|")
        };
        let mut errors: Vec<String> = Vec::new();
        let mut fields: Vec<(String, String)> = Vec::new();
        match &c.what {
            What::Field { idx, out } => {
                let Idx::Lit(i) = *idx else {
                    if matches!(idx, Idx::Arg(_)) {
                        return false;
                    }
                    fields.push((names(&ctors), "(a computed position)".into()));
                    self.found_in(c.site, &name, fields, errors);
                    return true;
                };
                let hit: Vec<(&CtorFact, usize)> = ctors
                    .iter()
                    .filter_map(|k| {
                        let f = k.fields.iter().position(|f| f.place == Place::Obj(i))?;
                        Some((*k, f))
                    })
                    .collect();
                if hit.is_empty() {
                    errors.push(format!(
                        "reads object field {i} of {name}, which has none: {}",
                        shapes(ty, &c.tags)
                    ));
                }
                let mut fnames: Vec<&str> =
                    hit.iter().map(|(k, f)| k.fields[*f].name.as_str()).collect();
                fnames.dedup();
                if !hit.is_empty() {
                    let ks: Vec<&CtorFact> = hit.iter().map(|(k, _)| *k).collect();
                    fields.push((names(&ks), fnames.join("|")));
                }
                let mut tys: Vec<_> = hit.iter().map(|(k, f)| &k.fields[*f].ty).collect();
                tys.dedup();
                if tys.len() == 1 {
                    let t = self.t.inst(tys[0], &args);
                    if let Err(Clash(x, y)) = self.t.unify(*out, t)
                        && !x.contains("rust:")
                        && !y.contains("rust:")
                    {
                        errors.push(format!(
                            "field {i} of {name} is `{}` : {y}, used here as {x}",
                            fnames.join("|")
                        ));
                    }
                }
            }
            What::Scalar { size, off, out } => {
                let Idx::Lit(o) = *off else {
                    if matches!(off, Idx::Arg(_)) {
                        return false;
                    }
                    fields.push((names(&ctors), "(a computed position)".into()));
                    self.found_in(c.site, &name, fields, errors);
                    return true;
                };
                let hit: Vec<(&CtorFact, usize)> = ctors
                    .iter()
                    .filter_map(|k| {
                        let f = k
                            .fields
                            .iter()
                            .position(|f| f.place == Place::Scalar(*size, o))?;
                        Some((*k, f))
                    })
                    .collect();
                if hit.is_empty() {
                    errors.push(format!(
                        "reads {size} bytes at {o} of {name}, which has no such scalar: {}",
                        shapes(ty, &c.tags)
                    ));
                }
                let ks: Vec<&CtorFact> = hit.iter().map(|(k, _)| *k).collect();
                let mut fnames: Vec<&str> =
                    hit.iter().map(|(k, f)| k.fields[*f].name.as_str()).collect();
                fnames.dedup();
                if !hit.is_empty() {
                    fields.push((names(&ks), fnames.join("|")));
                }
                let mut tys: Vec<_> = hit.iter().map(|(k, f)| &k.fields[*f].ty).collect();
                tys.dedup();
                if tys.len() == 1 {
                    let t = self.t.inst(tys[0], &args);
                    let _ = self.t.unify(*out, t);
                }
            }
            What::USize { idx } => {
                let Idx::Lit(i) = *idx else {
                    return !matches!(idx, Idx::Arg(_));
                };
                let ok = ctors.iter().any(|k| {
                    k.fields
                        .iter()
                        .any(|f| matches!(f.place, Place::USize(j) if j == i || j == i + k.objs))
                });
                if ok {
                    fields.push((names(&ctors), format!("usize {i}")));
                } else {
                    errors.push(format!(
                        "reads usize {i} of {name}, which has none: {}",
                        shapes(ty, &c.tags)
                    ));
                }
            }
            What::Build {
                tag,
                args: given,
                objs,
                scalars,
            } => {
                let Idx::Lit(t) = *tag else {
                    if matches!(tag, Idx::Arg(_)) {
                        return false;
                    }
                    fields.push((names(&ctors), "(a computed constructor)".into()));
                    self.found_in(c.site, &name, fields, errors);
                    return true;
                };
                match ty.ctors.iter().find(|k| k.tag == t) {
                    None => errors.push(format!(
                        "builds constructor {t} of {name}, which has none: {}",
                        shapes(ty, &Tags::default())
                    )),
                    Some(k) => {
                        fields.push((k.name.clone(), "(built)".into()));
                        let n = match objs {
                            Idx::Lit(n) => Some(*n),
                            _ => given.as_ref().map(|g| g.len() as u32),
                        };
                        let s = match scalars {
                            Idx::Lit(s) => Some(*s),
                            _ => None,
                        };
                        let wrong =
                            n.is_some_and(|n| n != k.objs) || s.is_some_and(|s| s != k.scalars);
                        if !wrong {
                            self.found[c.site].built = true;
                        }
                        if wrong {
                            self.found[c.site].misbuilt.insert(format!(
                                "builds {name}.{} of {} fields and {} scalar bytes: {}",
                                k.name,
                                n.map_or("?".into(), |n| n.to_string()),
                                s.map_or("?".into(), |n| n.to_string()),
                                shapes(
                                    ty,
                                    &Tags {
                                        only: Some(vec![t]),
                                        not: Vec::new()
                                    }
                                )
                            ));
                        } else if let Some(g) = given {
                            for f in &k.fields {
                                let Place::Obj(i) = f.place else { continue };
                                let t = self.t.inst(&f.ty, &args);
                                if let Err(Clash(x, y)) = self.t.unify(g[i as usize], t)
                                    && !x.contains("rust:")
                                    && !y.contains("rust:")
                                {
                                    errors.push(format!(
                                        "field {i} of {name} is `{}` : {y}, built here from {x}",
                                        f.name
                                    ));
                                }
                            }
                        }
                    }
                }
            }
            What::Shape { objs, scalars } => {
                let (Idx::Lit(o), Idx::Lit(s)) = (*objs, *scalars) else {
                    return !matches!((objs, scalars), (Idx::Arg(_), _) | (_, Idx::Arg(_)));
                };
                if ctors.iter().any(|k| k.objs == o && k.scalars == s) {
                    fields.push((names(&ctors), "(shape)".into()));
                } else {
                    errors.push(format!(
                        "expects {o} fields and {s} scalar bytes of {name}: {}",
                        shapes(ty, &c.tags)
                    ));
                }
            }
            What::Tag(i) | What::Boxed(i) | What::Enum(i) => {
                let Idx::Lit(i) = *i else {
                    return !matches!(i, Idx::Arg(_));
                };
                match ty.ctors.iter().find(|k| k.tag == i) {
                    Some(k) => fields.push((k.name.clone(), "(constructor)".into())),
                    // `boxed(0)` stands in for a field already taken, or one never read.
                    None if i == 0 => {}
                    None => errors.push(format!(
                        "constructor {i} of {name}, which has none: {}",
                        shapes(ty, &Tags::default())
                    )),
                }
                if let (What::Boxed(_), Some(k)) =
                    (&c.what, ty.ctors.iter().find(|k| k.tag == i))
                    && i != 0
                    && (k.objs != 0 || k.scalars != 0)
                {
                    errors.push(format!(
                        "a boxed {i} as {name}, whose constructor {} has fields",
                        k.name
                    ));
                }
            }
            What::Whole => fields.push((names(&ctors), "(all fields)".into())),
            What::Hint(_) => {}
        }
        self.found_in(c.site, &name, fields, errors);
        true
    }

    fn found_in(
        &mut self,
        site: SiteId,
        ty: &str,
        fields: Vec<(String, String)>,
        errors: Vec<String>,
    ) {
        let f = &mut self.found[site];
        f.fields
            .extend(fields.into_iter().map(|(k, n)| (ty.to_string(), k, n)));
        f.errors.extend(errors);
    }
}

/// The constructors of `ty` as a message says them.
fn shapes(ty: &TypeFact, tags: &Tags) -> String {
    ty.ctors
        .iter()
        .filter(|k| tags.allows(k.tag))
        .map(|k| {
            let fs: Vec<String> = k
                .fields
                .iter()
                .filter(|f| f.place != Place::Erased)
                .map(|f| format!("{}:{}", f.name, f.place))
                .collect();
            format!("{}[{}]({})", k.name, k.tag, fs.join(", "))
        })
        .collect::<Vec<_>>()
        .join(" | ")
}

/// The type a panic message names (`a JobState`, `an EResult is a constructor`): the one of that
/// name, or of several the one of the crate's own package.
fn hinted<'x>(by_last: &HashMap<&'x str, Vec<&'x str>>, h: &str, module: &str) -> Option<&'x str> {
    let w: Vec<&str> = h.split_whitespace().collect();
    let w = match w.first() {
        Some(&("a" | "an" | "the")) => &w[1..],
        _ => &w[..],
    };
    let n = w.first()?.trim_end_matches([',', '.', ':', ';']);
    if !n.starts_with(|c: char| c.is_uppercase()) {
        return None;
    }
    let last = n.rsplit('.').next().unwrap_or(n);
    let all: Vec<&str> = by_last
        .get(last)?
        .iter()
        .copied()
        .filter(|t| *t == n || t.ends_with(&format!(".{n}")))
        .collect();
    if let [one] = all[..] {
        return Some(one);
    }
    let packages: &[&str] = match module.split("::").next() {
        Some("slean_lake") => &["Lake"],
        Some("slean_init") => &["Init", "Std"],
        _ => &["Lean"],
    };
    let own: Vec<&str> = all
        .iter()
        .copied()
        .filter(|t| {
            let t = t.strip_prefix("_private.").unwrap_or(t);
            packages.iter().any(|p| t.starts_with(&format!("{p}.")))
        })
        .collect();
    match own[..] {
        [one] => Some(one),
        // `Lake.Package` itself, not `Lake.X.Package`.
        _ => {
            own.into_iter()
                .find(|t| packages.iter().any(|p| *t == format!("{p}.{n}")))
        }
    }
}
