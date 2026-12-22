//! spec 036 FR12: [`Facts`] of the stock toolchain, from its own `.olean` and `.ir` files.
//! Nothing here is written by hand.

use super::facts::{CtorFact, FieldFact, Facts, ParamFact, Pass, SigFact, TypeFact};
use super::ty::{Place, Term};
use crate::abi::types::{Field, Impure, TypeDb};
use slean_pack::format::const_kind as kind;
use slean_term::{ExprId, ExprView, Local, Terms};
use std::collections::HashMap;
use std::path::Path;

/// Reads types and signatures out of the environment.
pub struct Reader<'a> {
    tdb: &'a TypeDb,
    st: Local<'a>,
    /// Type parameters of an inductive type: which of its parameters are types.
    type_params: HashMap<String, Vec<u32>>,
    /// Closed types already converted.
    closed: HashMap<ExprId, Term>,
}

/// What a bound variable stands for.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Bound {
    /// The `k`-th type parameter.
    Type(u32),
    /// A family of types over values (`β : α → Type`), as a type parameter.
    Family(u32),
    /// Anything else.
    Value,
}

const DEPTH: u32 = 60;

impl<'a> Reader<'a> {
    pub fn new(tdb: &'a TypeDb) -> Reader<'a> {
        Reader {
            tdb,
            st: Local::new(tdb.db.terms()),
            type_params: HashMap::new(),
            closed: HashMap::new(),
        }
    }

    /// Whether `ty`, a binder's type, makes the binder a type (`Type u`) or a family of types over
    /// values (`α → Type u`); a type constructor (`Type u → Type v`) is neither.
    fn kind_of_binder(&self, ty: ExprId, next: u32) -> Bound {
        let mut e = ty;
        let mut args = 0;
        loop {
            match self.st.expr_view(e) {
                ExprView::MData(_, x) => e = x,
                ExprView::Sort(l) => {
                    return if matches!(self.st.level_view(l), slean_term::LevelView::Zero) {
                        Bound::Value
                    } else if args == 0 {
                        Bound::Type(next)
                    } else {
                        Bound::Family(next)
                    };
                }
                ExprView::Pi(_, dom, body, _) => {
                    let mut d = dom;
                    while let ExprView::MData(_, x) = self.st.expr_view(d) {
                        d = x;
                    }
                    if matches!(self.st.expr_view(d), ExprView::Sort(_) | ExprView::Pi(..)) {
                        return Bound::Value;
                    }
                    args += 1;
                    e = body;
                }
                _ => return Bound::Value,
            }
        }
    }

    /// Whether the constant `name` is a proposition former.
    fn is_prop_former(&self, name: &str) -> bool {
        let Some(rec) = self.tdb.record(name) else {
            return false;
        };
        let t = self.tdb.db.terms();
        let mut e = ExprId(self.tdb.db.consts()[rec as usize].ty);
        loop {
            match t.expr_view(e) {
                ExprView::Pi(_, _, b, _) | ExprView::MData(_, b) => e = b,
                ExprView::Sort(l) => {
                    return matches!(t.level_view(l), slean_term::LevelView::Zero);
                }
                _ => return false,
            }
        }
    }

    fn type_params(&mut self, name: &str) -> Vec<u32> {
        if let Some(v) = self.type_params.get(name) {
            return v.clone();
        }
        let mut out = Vec::new();
        if let Some(ind) = self.tdb.inductive(name) {
            let mut e = ExprId(self.tdb.db.consts()[self.tdb.record(name).unwrap() as usize].ty);
            for i in 0..ind.num_params {
                let ExprView::Pi(_, dom, body, _) = self.st.expr_view(e) else {
                    break;
                };
                if self.kind_of_binder(dom, 0) != Bound::Value {
                    out.push(i);
                }
                e = body;
            }
        }
        self.type_params.insert(name.to_string(), out.clone());
        out
    }

    /// The term of type `e`, whose bound variables `env` gives (the innermost last).
    fn term(&mut self, e: ExprId, env: &mut Vec<Bound>, depth: u32) -> Term {
        if depth > DEPTH {
            return Term::Unknown;
        }
        let closed = self.st.expr(e).loose_bvar_range() == 0;
        if closed && let Some(t) = self.closed.get(&e) {
            return t.clone();
        }
        let t = self.term_uncached(e, env, depth);
        if closed && depth < DEPTH / 2 {
            self.closed.insert(e, t.clone());
        }
        t
    }

    fn term_uncached(&mut self, e: ExprId, env: &mut Vec<Bound>, depth: u32) -> Term {
        let mut head = e;
        let mut args = Vec::new();
        loop {
            match self.st.expr_view(head) {
                ExprView::App(f, a) => {
                    args.push(a);
                    head = f;
                }
                ExprView::MData(_, x) => head = x,
                _ => break,
            }
        }
        args.reverse();
        match self.st.expr_view(head) {
            ExprView::Sort(_) => Term::Erased,
            ExprView::BVar(i) => {
                let Some(b) = (env.len()).checked_sub(1 + i as usize).map(|k| env[k]) else {
                    return Term::Unknown;
                };
                match b {
                    Bound::Type(k) if args.is_empty() => Term::Param(k),
                    Bound::Family(k) => Term::Param(k),
                    _ => Term::Unknown,
                }
            }
            ExprView::Pi(_, dom, body, _) => {
                let a = self.term(dom, env, depth + 1);
                env.push(Bound::Value);
                let r = self.term(body, env, depth + 1);
                env.pop();
                if r == Term::Erased {
                    // A type former or a proposition.
                    return Term::Erased;
                }
                Term::Fun(Box::new(a), Box::new(r))
            }
            ExprView::Lam(_, _, body, _) => {
                if args.is_empty() {
                    // A family of types given as a function (`fun _ => β`).
                    env.push(Bound::Value);
                    let r = self.term(body, env, depth + 1);
                    env.pop();
                    r
                } else {
                    match crate::abi::calls::sig::unfold(self.tdb, &mut self.st, e) {
                        Some(x) => self.term(x, env, depth + 1),
                        None => Term::Unknown,
                    }
                }
            }
            ExprView::Const(c, _) => {
                let name = self.tdb.name(c);
                self.constant(&name, &args, e, env, depth)
            }
            _ => Term::Unknown,
        }
    }

    fn constant(
        &mut self,
        name: &str,
        args: &[ExprId],
        e: ExprId,
        env: &mut Vec<Bound>,
        depth: u32,
    ) -> Term {
        match name {
            "optParam" | "autoParam" | "outParam" | "semiOutParam" => {
                return match args.first() {
                    Some(&a) => self.term(a, env, depth + 1),
                    None => Term::Unknown,
                };
            }
            // `Decidable p` is a `Bool` at run time.
            "Decidable" | "Bool" => return Term::con("Bool"),
            "PUnit" | "Unit" => return Term::con("PUnit"),
            _ => {}
        }
        if self.is_prop_former(name) {
            return Term::Erased;
        }
        if let Some(ind) = self.tdb.inductive(name) {
            if let Some(tr) = self.tdb.trivial.get(name) {
                let (ctor, idx) = (tr.ctor.clone(), tr.field_idx as usize);
                let fields = self.ctor_fields(&ctor, ind.num_params);
                let Some((_, t)) = fields.get(idx) else {
                    return Term::Unknown;
                };
                let targs = self.targs(name, args, env, depth);
                return t.subst(&targs);
            }
            return Term::Con(name.into(), self.targs(name, args, env, depth));
        }
        match self.tdb.record(name) {
            Some(rec) => match self.tdb.db.consts()[rec as usize].kind {
                kind::DEFN => match crate::abi::calls::sig::unfold(self.tdb, &mut self.st, e) {
                    Some(x) => self.term(x, env, depth + 1),
                    None => Term::Unknown,
                },
                // An opaque type (`Task`'s runtime types, `NonemptyType`s).
                kind::OPAQUE | kind::AXIOM => Term::con(name),
                // A type computed from a value (a recursor's application).
                _ => Term::Unknown,
            },
            None => Term::Unknown,
        }
    }

    fn targs(
        &mut self,
        name: &str,
        args: &[ExprId],
        env: &mut Vec<Bound>,
        depth: u32,
    ) -> Vec<Term> {
        self.type_params(name)
            .into_iter()
            .map(|i| match args.get(i as usize) {
                Some(&a) => self.term(a, env, depth + 1),
                None => Term::Unknown,
            })
            .collect()
    }

    /// The fields of constructor `ctor`: name and type over the type parameters.
    fn ctor_fields(&mut self, ctor: &str, num_params: u32) -> Vec<(String, Term)> {
        let Some(rec) = self.tdb.record(ctor) else {
            return Vec::new();
        };
        let mut e = ExprId(self.tdb.db.consts()[rec as usize].ty);
        let mut env = Vec::new();
        let mut next = 0;
        let mut out = Vec::new();
        loop {
            match self.st.expr_view(e) {
                ExprView::MData(_, x) => e = x,
                ExprView::Pi(n, dom, body, _) => {
                    if (env.len() as u32) < num_params {
                        let b = self.kind_of_binder(dom, next);
                        if b != Bound::Value {
                            next += 1;
                        }
                        env.push(b);
                    } else {
                        let t = self.term(dom, &mut env, 0);
                        out.push((erase_scopes(&self.tdb.name(n)), t));
                        env.push(Bound::Value);
                    }
                    e = body;
                }
                _ => return out,
            }
        }
    }

    /// The type `name`, if it is an inductive type with a runtime layout.
    pub fn type_fact(&mut self, name: &str) -> Option<TypeFact> {
        let ind = self.tdb.inductive(name)?;
        if self.tdb.is_prop_inductive(name) {
            return None;
        }
        let params = self.type_params(name).len() as u32;
        let scalar = match self.tdb.impure.get(name) {
            Some(Impure::UInt8) => Some(1),
            Some(Impure::UInt16) => Some(2),
            Some(Impure::UInt32) => Some(4),
            _ => None,
        };
        let mut ctors = Vec::new();
        for (i, c) in ind.ctors.iter().enumerate() {
            let short = c
                .strip_prefix(name)
                .and_then(|s| s.strip_prefix('.'))
                .unwrap_or(c)
                .to_string();
            let fields = self.ctor_fields(c, ind.num_params);
            let Some(l) = self.tdb.layouts.get(c) else {
                if fields.is_empty() {
                    ctors.push(CtorFact {
                        name: short,
                        tag: i as u32,
                        objs: 0,
                        scalars: 0,
                        fields: Vec::new(),
                    });
                    continue;
                }
                return None;
            };
            let fields = fields
                .into_iter()
                .zip(&l.fields)
                .map(|((name, ty), f)| FieldFact {
                    name,
                    place: match *f {
                        Field::Erased | Field::Void => Place::Erased,
                        Field::Object { idx, .. } => Place::Obj(idx),
                        Field::USize { idx } => Place::USize(idx),
                        Field::Scalar { size, offset, .. } => Place::Scalar(size, offset),
                        Field::Spilled { depth, idx, .. } => Place::Spilled(depth, idx),
                    },
                    ty,
                })
                .collect();
            ctors.push(CtorFact {
                name: short,
                tag: l.cidx,
                objs: l.num_objs,
                scalars: l.scalar_size + 8 * l.num_usize,
                fields,
            });
        }
        let trivial = self
            .tdb
            .trivial
            .get(name)
            .map(|t| (t.ctor.clone(), t.field_idx as usize))
            .and_then(|(ctor, i)| {
                let (_, t) = self.ctor_fields(&ctor, ind.num_params).into_iter().nth(i)?;
                Some(t)
            });
        Some(TypeFact {
            params,
            ctors,
            scalar,
            trivial,
        })
    }

    /// The type of the declaration `name`, whose IR `decl` is.
    pub fn sig_fact(&mut self, name: &str, decl: &slean_ir::types::Decl) -> Option<SigFact> {
        let rec = self.tdb.record(name)?;
        let ty = ExprId(self.tdb.db.consts()[rec as usize].ty);
        let sig =
            crate::abi::calls::sig::signature(self.tdb, &mut self.st, ty, decl.params().len())?;
        let mut env = Vec::new();
        let mut next = 0;
        let mut params = Vec::new();
        for (p, ir) in sig.params.iter().zip(decl.params()) {
            let t = self.term(p.ty, &mut env, 0);
            let b = self.kind_of_binder(p.ty, next);
            if b != Bound::Value {
                next += 1;
            }
            env.push(b);
            let erased = matches!(
                ir.ty,
                slean_ir::types::IrType::Erased | slean_ir::types::IrType::Void
            );
            params.push(ParamFact {
                pass: if erased || t == Term::Erased {
                    Pass::Erased
                } else {
                    Pass::Value
                },
                from_monad: p.from_monad,
                ty: t,
            });
        }
        let result = self.term(sig.result, &mut env, 0);
        Some(SigFact { params, result })
    }
}

/// A binder's name without macro scopes (`a._@.M._hyg.3` is `a`).
fn erase_scopes(n: &str) -> String {
    n.split("._@").next().unwrap_or(n).to_string()
}

impl Facts {
    /// The facts of the toolchain at `sysroot`: every type, and the declarations `names`.
    pub fn read(sysroot: &Path, names: &[String]) -> Result<Facts, String> {
        let lib = sysroot.join("lib").join("lean");
        let tdb = TypeDb::load(&lib)?;
        let mut r = Reader::new(&tdb);
        let mut facts = Facts::default();
        let mut types: Vec<String> = tdb
            .db
            .consts()
            .iter()
            .filter(|c| c.kind == kind::INDUCT)
            .map(|c| tdb.name(slean_term::NameId(c.name)))
            .collect();
        types.sort();
        types.dedup();
        for t in types {
            if let Some(f) = r.type_fact(&t) {
                facts.types.insert(t, f);
            }
        }
        // A type with computed fields is built as its `_impl`, which has them: `Lean.Name.str`
        // keeps its hash.
        let computed: Vec<String> = facts
            .types
            .keys()
            .filter_map(|n| n.strip_suffix("._impl").map(String::from))
            .collect();
        for n in computed {
            let i = facts.types[&format!("{n}._impl")].clone();
            let Some(t) = facts.types.get_mut(&n) else {
                continue;
            };
            for c in i.ctors {
                let plain = c.name.strip_prefix(&format!("{n}.")).unwrap_or(&c.name);
                let plain = plain.strip_suffix("._impl").unwrap_or(plain).to_string();
                if let Some(k) = t.ctors.iter_mut().find(|k| k.name == plain) {
                    *k = CtorFact { name: plain, ..c };
                }
            }
        }
        let roots = ["Init", "Std", "Lean", "Lake", "LeanExport"]
            .iter()
            .filter(|m| lib.join(format!("{m}.olean")).is_file())
            .map(|m| slean_ir::name::Name::from_dotted(m))
            .collect::<Vec<_>>();
        let env = slean_ir::fileenv::FileEnv::open_modules(&roots, &[lib])?;
        for n in names {
            let Some(Ok(d)) = env.decl(&slean_ir::name::Name::parse_escaped(n)) else {
                continue;
            };
            let plain = n.replace(['«', '»'], "");
            if let Some(s) = r.sig_fact(&plain, &d) {
                facts.sigs.insert(n.clone(), s);
            }
        }
        Ok(facts)
    }
}
