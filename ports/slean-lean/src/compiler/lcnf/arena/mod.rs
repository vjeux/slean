//! Pure LCNF code (`Lean.Compiler.LCNF.Basic`, src/Lean/Compiler/LCNF/Basic.lean) in a flat Rust
//! arena: spec 023 FR86. Variables and code nodes are dense `u32` indices, each variable holding
//! its one declaration (a parameter, a `let` or a local function), so following a variable, the
//! substitution, the used set and the occurrence counts of a pass are vector reads instead of
//! Lean hash maps and object views. Types, names, universe levels and literals stay Lean
//! objects.
//!
//! The code a pass reads is decoded once ([`Arena::decode_code`]); the pass builds new nodes for
//! what it changes (Lean's code is persistent, and so is this: a node is never written after it is
//! made, a variable's declaration only by the pass that owns it) and the result is encoded back
//! ([`Arena::encode_code`]). The LCNF local context (`lctx_store`) stays the object-level one: a
//! variable records whether the local context holds its current declaration ([`Sync`]), and
//! [`Arena::sync_lctx`] brings it up to date, before object-level code that reads it runs and when
//! the pass ends; object-level code that only looks declarations up reads the arena's through
//! [`with_active`].

pub(crate) mod infer;
mod jp_cases;
pub(crate) mod simp;
pub(crate) mod simp_body;
pub(crate) mod simp_main;
pub(crate) mod simp_ops;

use crate::compiler::lcnf::basic::FKey;
use crate::compiler::lcnf::lctx_store::{self, Kind as LKind};
use lean_obj::Value as _;
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Cases, Code, CodeView, FunDecl, LetDecl, LetValue, LetValueView,
    LitValue, Param, Purity,
};
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::level::Level;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_rt::containers::key::Key as _;

/// A variable: an index into [`Arena::vars`].
pub(crate) type V = u32;
/// A code node: an index into [`Arena::codes`].
pub(crate) type C = u32;

/// A slice of one of the arena's list vectors ([`Arena::args`], [`Arena::plist`],
/// [`Arena::alts`]).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct Span {
    pub start: u32,
    pub len: u32,
}

impl Span {
    pub fn range(self) -> std::ops::Range<usize> {
        self.start as usize..(self.start + self.len) as usize
    }
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// `Arg .pure`.
#[derive(Clone)]
pub(crate) enum ArgN {
    Erased,
    Var(V),
    Type(Expr),
}

/// `LetValue .pure`.
#[derive(Clone)]
pub(crate) enum Val {
    Lit(LitValue),
    Erased,
    Proj(Name, Nat, V),
    Const(Name, List<Level>, Span),
    Var(V, Span),
}

/// `Code .pure`.
#[derive(Clone)]
pub(crate) enum CodeN {
    Let(V, C),
    Fun(V, C),
    Jp(V, C),
    Jmp(V, Span),
    /// An index into [`Arena::cases`].
    Cases(u32),
    Return(V),
    Unreach(Expr),
}

/// `Cases .pure`.
#[derive(Clone)]
pub(crate) struct CasesN {
    pub type_name: Name,
    pub result_type: Expr,
    pub discr: V,
    pub alts: Span,
}

/// `Alt .pure`: a constructor's alternative (its fields, a span of [`Arena::plist`]) or the
/// default one.
#[derive(Clone)]
pub(crate) enum AltN {
    Alt(Name, Span, C),
    Default(C),
}

impl AltN {
    /// The constructor, none for the default alternative.
    pub fn ctor(&self) -> Option<&Name> {
        match self {
            AltN::Alt(ctor, ..) => Some(ctor),
            AltN::Default(_) => None,
        }
    }

    /// `alt.updateCode k`.
    pub fn with_code(self, k: C) -> AltN {
        match self {
            AltN::Alt(ctor, fields, _) => AltN::Alt(ctor, fields, k),
            AltN::Default(_) => AltN::Default(k),
        }
    }
}

/// A variable's declaration.
#[derive(Clone)]
pub(crate) enum Kind {
    Param {
        borrow: bool,
    },
    Let(Val),
    /// A local function or join point: its parameters (a span of [`Arena::plist`]) and body.
    Fun {
        params: Span,
        body: C,
    },
}

/// Whether the LCNF local context holds a variable's current declaration.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Sync {
    /// Not in the local context: made by the pass (or a template's).
    Absent,
    /// In the local context, as it is.
    Synced,
    /// In the local context, with an older declaration.
    Stale,
}

/// A variable and its declaration.
#[derive(Clone)]
pub(crate) struct Var {
    pub fvar: FVarId,
    pub name: Name,
    pub ty: Expr,
    pub kind: Kind,
    pub sync: Sync,
    /// Erased (`eraseLetDecl` & co.): gone from the local context once synced.
    pub erased: bool,
    /// Part of a template (an inlined declaration's code, instantiated): never in the local
    /// context, only copied.
    pub template: bool,
}

/// The arena.
#[derive(Default)]
pub(crate) struct Arena {
    pub vars: Vec<Var>,
    pub codes: Vec<CodeN>,
    pub cases: Vec<CasesN>,
    pub alts: Vec<AltN>,
    pub args: Vec<ArgN>,
    pub plist: Vec<V>,
    /// Each variable by its `FVarId`.
    pub index: FxHashMap<FKey, V>,
    /// The variables whose local-context entry is behind: [`Arena::sync_lctx`]'s work list.
    pub pending: Vec<V>,
    /// Whether a variable's declaration changed since it was decoded (or made).
    pub dirty: Vec<bool>,
    /// The object a decoded node was decoded from: encoding gives it back while nothing in it
    /// changed, as the object-level updates keep unchanged code.
    pub orig_code: Vec<Option<Code>>,
    /// The declaration object a decoded variable was decoded from.
    pub orig_decl: Vec<Option<lean_obj::Obj>>,
    /// The local functions: a function's local-context entry holds its body, so a change in the
    /// body is a change of the function ([`Arena::sync_lctx`]).
    pub funs: Vec<V>,
    /// The variables made with fresh ids (`_uniq.<n>` under the name generator's prefix, `n` from
    /// `fresh_base` on), by `n - fresh_base`: their lookups are vector reads ([`Arena::lookup`]);
    /// `NONE` where the id is not one of them.
    pub fresh: Vec<V>,
    pub fresh_prefix: Option<Name>,
    pub fresh_base: u64,
}

/// No variable: an empty slot of [`Arena::fresh`].
const NONE: V = V::MAX;

/// `f`'s name as `pre.n`, if it is a number under a prefix.
fn fvar_num(f: &FVarId) -> Option<(&Name, u64)> {
    use lean_types::init::prelude::NameView;
    use lean_types::lean::expr::FVarIdApi as _;
    match f.name().view() {
        NameView::Num { pre, i } => i.to_u64().map(|n| (pre, n)),
        _ => None,
    }
}

/// What decoding meets that the arena does not represent: impure code.
#[derive(Debug)]
pub(crate) struct Unsupported;

impl Arena {
    // --- building

    pub fn var(&self, v: V) -> &Var {
        &self.vars[v as usize]
    }

    pub fn var_mut(&mut self, v: V) -> &mut Var {
        &mut self.vars[v as usize]
    }

    pub fn code(&self, c: C) -> &CodeN {
        &self.codes[c as usize]
    }

    pub fn mk_code(&mut self, c: CodeN) -> C {
        self.codes.push(c);
        self.orig_code.push(None);
        (self.codes.len() - 1) as C
    }

    pub fn mk_cases(&mut self, c: CasesN) -> C {
        self.cases.push(c);
        let i = (self.cases.len() - 1) as u32;
        self.mk_code(CodeN::Cases(i))
    }

    pub fn mk_args(&mut self, args: impl IntoIterator<Item = ArgN>) -> Span {
        let start = self.args.len() as u32;
        self.args.extend(args);
        Span {
            start,
            len: self.args.len() as u32 - start,
        }
    }

    pub fn mk_plist(&mut self, ps: impl IntoIterator<Item = V>) -> Span {
        let start = self.plist.len() as u32;
        self.plist.extend(ps);
        Span {
            start,
            len: self.plist.len() as u32 - start,
        }
    }

    pub fn mk_alts(&mut self, alts: impl IntoIterator<Item = AltN>) -> Span {
        let start = self.alts.len() as u32;
        self.alts.extend(alts);
        Span {
            start,
            len: self.alts.len() as u32 - start,
        }
    }

    pub fn args_of(&self, s: Span) -> &[ArgN] {
        &self.args[s.range()]
    }

    pub fn params_of(&self, s: Span) -> &[V] {
        &self.plist[s.range()]
    }

    pub fn alts_of(&self, s: Span) -> &[AltN] {
        &self.alts[s.range()]
    }

    /// The spine nodes `spine` (outermost first) over `tail`.
    pub fn rebuild(&mut self, spine: Vec<C>, tail: C) -> C {
        let mut k = tail;
        for c in spine.into_iter().rev() {
            let n = match self.code(c).clone() {
                CodeN::Let(v, old) => (old != k).then_some(CodeN::Let(v, k)),
                CodeN::Fun(v, old) => (old != k).then_some(CodeN::Fun(v, k)),
                CodeN::Jp(v, old) => (old != k).then_some(CodeN::Jp(v, k)),
                _ => unreachable!("a spine node"),
            };
            k = match n {
                Some(n) => self.mk_code(n),
                None => c,
            };
        }
        k
    }

    /// A new variable, indexed by its `FVarId`.
    pub fn add_var(&mut self, var: Var) -> V {
        let key = FKey(var.fvar.clone());
        let pending = var.sync != Sync::Synced && !var.template;
        let fun = !var.template && matches!(var.kind, Kind::Fun { .. });
        self.vars.push(var);
        self.dirty.push(false);
        self.orig_decl.push(None);
        let v = (self.vars.len() - 1) as V;
        if fun {
            self.funs.push(v);
        }
        self.index.insert(key, v);
        if pending {
            self.pending.push(v);
        }
        v
    }

    /// `var`, whose id `mkFreshFVarId` just made: [`Arena::add_var`], indexed by the id's number.
    pub fn add_fresh_var(&mut self, var: Var) -> V {
        let slot = match fvar_num(&var.fvar) {
            Some((pre, n)) => match &self.fresh_prefix {
                None => {
                    self.fresh_prefix = Some(pre.clone());
                    self.fresh_base = n;
                    Some(0)
                }
                Some(p) if p.key_eq(pre) && n >= self.fresh_base => {
                    usize::try_from(n - self.fresh_base).ok()
                }
                Some(_) => None,
            },
            None => None,
        };
        let Some(slot) = slot else {
            return self.add_var(var);
        };
        let pending = var.sync != Sync::Synced && !var.template;
        let fun = !var.template && matches!(var.kind, Kind::Fun { .. });
        self.vars.push(var);
        self.dirty.push(false);
        self.orig_decl.push(None);
        let v = (self.vars.len() - 1) as V;
        if fun {
            self.funs.push(v);
        }
        if slot >= self.fresh.len() {
            self.fresh.resize(slot + 1, NONE);
        }
        self.fresh[slot] = v;
        if pending {
            self.pending.push(v);
        }
        v
    }

    /// The variable of `f`, if the arena has one.
    pub fn lookup(&self, f: &FVarId) -> Option<V> {
        if !self.fresh.is_empty()
            && let Some((pre, n)) = fvar_num(f)
            && n >= self.fresh_base
            && let Some(p) = &self.fresh_prefix
            && let Some(&v) = usize::try_from(n - self.fresh_base)
                .ok()
                .and_then(|i| self.fresh.get(i))
            && v != NONE
            && p.key_eq(pre)
        {
            return Some(v);
        }
        self.index.get(&FKey(f.clone())).copied()
    }

    /// `v`'s declaration changed: its local-context entry, if any, is behind.
    pub fn touch(&mut self, v: V) {
        self.dirty[v as usize] = true;
        let var = &mut self.vars[v as usize];
        if var.template {
            return;
        }
        match var.sync {
            Sync::Synced => {
                var.sync = Sync::Stale;
                self.pending.push(v);
            }
            Sync::Stale | Sync::Absent => {}
        }
    }

    /// The local function `v` with these parameters and this body.
    pub fn set_fun(&mut self, v: V, params: Span, body: C) {
        let same = matches!(self.var(v).kind, Kind::Fun { params: p, body: b } if p == params && b == body);
        if !same {
            self.var_mut(v).kind = Kind::Fun { params, body };
            self.touch(v);
        }
    }

    /// `v` erased (`eraseLetDecl`, `eraseParam`, `eraseFunDecl` without its body).
    pub fn erase_var(&mut self, v: V) {
        let var = &mut self.vars[v as usize];
        if var.erased || var.template {
            return;
        }
        var.erased = true;
        if var.sync != Sync::Absent {
            self.pending.push(v);
        }
    }

    /// `eraseCode code`: every declaration of `c`, nested ones included.
    pub fn erase_code(&mut self, c: C) {
        let mut c = c;
        loop {
            match self.code(c).clone() {
                CodeN::Let(v, k) => {
                    self.erase_var(v);
                    c = k;
                }
                CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                    self.erase_fun_decl(v, true);
                    c = k;
                }
                CodeN::Cases(i) => {
                    let alts = self.cases[i as usize].alts;
                    for a in alts.range() {
                        match self.alts[a].clone() {
                            AltN::Alt(_, ps, k) => {
                                self.erase_params(ps);
                                self.erase_code(k);
                            }
                            AltN::Default(k) => self.erase_code(k),
                        }
                    }
                    return;
                }
                CodeN::Jmp(..) | CodeN::Return(_) | CodeN::Unreach(_) => return,
            }
        }
    }

    /// `eraseParams ps`.
    pub fn erase_params(&mut self, ps: Span) {
        for i in ps.range() {
            let p = self.plist[i];
            self.erase_var(p);
        }
    }

    /// `eraseFunDecl decl recursive`: with its parameters and body when `recursive`.
    pub fn erase_fun_decl(&mut self, v: V, recursive: bool) {
        if recursive && let Kind::Fun { params, body } = self.var(v).kind.clone() {
            self.erase_params(params);
            self.erase_code(body);
        }
        self.erase_var(v);
    }

    // --- decoding

    /// The arena variable of `f`, which `decode_code` meets bound outside the code it decodes:
    /// the declaration's parameters, decoded first, or a variable of the local context.
    pub fn decode_free(&mut self, m: &CompilerM<'_>, f: &FVarId) -> V {
        if let Some(v) = self.lookup(f) {
            return v;
        }
        // A variable the code does not bind: its declaration from the local context.
        if let Some(p) = lctx_store::find_param(m, Purity::Pure, f) {
            return self.decode_param(&p, Sync::Synced, false);
        }
        if let Some(d) = lctx_store::find_let_decl(m, Purity::Pure, f)
            && let Ok(v) = self.decode_let_decl(m, &d, Sync::Synced, false)
        {
            return v;
        }
        if let Some(d) = lctx_store::find_fun_decl(m, Purity::Pure, f)
            && let Ok(v) = self.decode_fun_decl(m, &d, Sync::Synced, false)
        {
            return v;
        }
        // Unknown to the local context too: a variable nothing declares (its uses fail as
        // Lean's lookups do).
        let ty = crate::compiler::lcnf::types::erased_expr();
        let body = self.mk_code(CodeN::Unreach(ty.clone()));
        self.add_var(Var {
            fvar: f.clone(),
            name: Name::anonymous(),
            ty,
            kind: Kind::Fun {
                params: Span::default(),
                body,
            },
            sync: Sync::Synced,
            erased: false,
            template: true,
        })
    }

    pub fn decode_param(&mut self, p: &Param, sync: Sync, template: bool) -> V {
        let v = self.decode_param_var(p, sync, template);
        if !template {
            self.orig_decl[v as usize] = Some(p.as_obj().clone());
        }
        v
    }

    fn decode_param_var(&mut self, p: &Param, sync: Sync, template: bool) -> V {
        self.add_var(Var {
            fvar: p.fvar_id().clone(),
            name: p.binder_name().clone(),
            ty: p.r#type().clone(),
            kind: Kind::Param { borrow: p.borrow() },
            sync,
            erased: false,
            template,
        })
    }

    pub fn decode_params(&mut self, ps: &LArray<Param>, sync: Sync, template: bool) -> Span {
        let vs: Vec<V> = ps
            .iter()
            .map(|p| self.decode_param(p, sync, template))
            .collect();
        self.mk_plist(vs)
    }

    pub fn decode_arg(&mut self, m: &CompilerM<'_>, a: &Arg) -> Result<ArgN, Unsupported> {
        Ok(match a.view() {
            ArgView::Erased => ArgN::Erased,
            ArgView::Fvar { fvar_id } => ArgN::Var(self.decode_free(m, fvar_id)),
            ArgView::Type { expr } => ArgN::Type(expr.clone()),
        })
    }

    fn decode_args(&mut self, m: &CompilerM<'_>, args: &LArray<Arg>) -> Result<Span, Unsupported> {
        let mut out = Vec::with_capacity(args.len());
        for a in args.iter() {
            out.push(self.decode_arg(m, a)?);
        }
        Ok(self.mk_args(out))
    }

    pub fn decode_val(&mut self, m: &CompilerM<'_>, v: &LetValue) -> Result<Val, Unsupported> {
        Ok(match v.view() {
            LetValueView::Lit { value } => Val::Lit(value.clone()),
            LetValueView::Erased => Val::Erased,
            LetValueView::Proj {
                type_name,
                idx,
                r#struct,
            } => Val::Proj(
                type_name.clone(),
                idx.clone(),
                self.decode_free(m, r#struct),
            ),
            LetValueView::Const {
                decl_name,
                us,
                args,
            } => Val::Const(decl_name.clone(), us.clone(), self.decode_args(m, args)?),
            LetValueView::Fvar { fvar_id, args } => {
                let f = self.decode_free(m, fvar_id);
                Val::Var(f, self.decode_args(m, args)?)
            }
            _ => return Err(Unsupported),
        })
    }

    /// `d` as a variable (its value decoded).
    pub fn decode_let_decl(
        &mut self,
        m: &CompilerM<'_>,
        d: &LetDecl,
        sync: Sync,
        template: bool,
    ) -> Result<V, Unsupported> {
        let val = self.decode_val(m, d.value())?;
        let v = self.add_var(Var {
            fvar: d.fvar_id().clone(),
            name: d.binder_name().clone(),
            ty: d.r#type().clone(),
            kind: Kind::Let(val),
            sync,
            erased: false,
            template,
        });
        if !template {
            self.orig_decl[v as usize] = Some(d.as_obj().clone());
        }
        Ok(v)
    }

    /// `d` as a variable (its parameters and body decoded).
    pub fn decode_fun_decl(
        &mut self,
        m: &CompilerM<'_>,
        d: &FunDecl,
        sync: Sync,
        template: bool,
    ) -> Result<V, Unsupported> {
        let params = self.decode_params(d.params(), sync, template);
        // The variable exists before its body (a local function may not refer to itself, but
        // the index must not see a later binder of the same id first).
        let placeholder = self.mk_code(CodeN::Unreach(d.r#type().clone()));
        let v = self.add_var(Var {
            fvar: d.fvar_id().clone(),
            name: d.binder_name().clone(),
            ty: d.r#type().clone(),
            kind: Kind::Fun {
                params,
                body: placeholder,
            },
            sync,
            erased: false,
            template,
        });
        let body = self.decode_code(m, d.value(), sync, template)?;
        self.vars[v as usize].kind = Kind::Fun { params, body };
        if !template {
            self.orig_decl[v as usize] = Some(d.as_obj().clone());
        }
        Ok(v)
    }

    /// `code` as nodes: its binders as new variables (`sync`: whether the local context holds
    /// them, as it does the code of the declaration a pass runs on; `template`: an inlined
    /// declaration's code, only copied).
    pub fn decode_code(
        &mut self,
        m: &CompilerM<'_>,
        code: &Code,
        sync: Sync,
        template: bool,
    ) -> Result<C, Unsupported> {
        // The spine iteratively: `let` chains are long.
        enum Frame {
            Let(V),
            Fun(V),
            Jp(V),
        }
        let mut frames: Vec<(Frame, Code)> = Vec::new();
        let mut c = code.clone();
        let mut tail = loop {
            match c.view() {
                CodeView::Let { decl, k } => {
                    frames.push((
                        Frame::Let(self.decode_let_decl(m, decl, sync, template)?),
                        c.clone(),
                    ));
                    let k = k.clone();
                    c = k;
                }
                CodeView::Fun { decl, k } => {
                    frames.push((
                        Frame::Fun(self.decode_fun_decl(m, decl, sync, template)?),
                        c.clone(),
                    ));
                    let k = k.clone();
                    c = k;
                }
                CodeView::Jp { decl, k } => {
                    frames.push((
                        Frame::Jp(self.decode_fun_decl(m, decl, sync, template)?),
                        c.clone(),
                    ));
                    let k = k.clone();
                    c = k;
                }
                CodeView::Jmp { fvar_id, args } => {
                    let j = self.decode_free(m, fvar_id);
                    let args = self.decode_args(m, args)?;
                    break self.mk_code(CodeN::Jmp(j, args));
                }
                CodeView::Return { fvar_id } => {
                    let x = self.decode_free(m, fvar_id);
                    break self.mk_code(CodeN::Return(x));
                }
                CodeView::Unreach { r#type } => break self.mk_code(CodeN::Unreach(r#type.clone())),
                CodeView::Cases { cases } => {
                    let discr = self.decode_free(m, cases.discr());
                    let mut alts = Vec::with_capacity(cases.alts().len());
                    for alt in cases.alts().iter() {
                        alts.push(match alt.view() {
                            AltView::Alt {
                                ctor_name,
                                params,
                                code,
                            } => {
                                let ps = self.decode_params(params, sync, template);
                                let k = self.decode_code(m, code, sync, template)?;
                                AltN::Alt(ctor_name.clone(), ps, k)
                            }
                            AltView::Default { code } => {
                                AltN::Default(self.decode_code(m, code, sync, template)?)
                            }
                            _ => return Err(Unsupported),
                        });
                    }
                    let alts = self.mk_alts(alts);
                    break self.mk_cases(CasesN {
                        type_name: cases.type_name().clone(),
                        result_type: cases.result_type().clone(),
                        discr,
                        alts,
                    });
                }
                _ => return Err(Unsupported),
            }
        };
        if !template {
            self.orig_code[tail as usize] = Some(c);
        }
        while let Some((f, obj)) = frames.pop() {
            tail = self.mk_code(match f {
                Frame::Let(v) => CodeN::Let(v, tail),
                Frame::Fun(v) => CodeN::Fun(v, tail),
                Frame::Jp(v) => CodeN::Jp(v, tail),
            });
            if !template {
                self.orig_code[tail as usize] = Some(obj);
            }
        }
        Ok(tail)
    }

    // --- encoding

    pub fn encode_arg(&self, a: &ArgN) -> Arg {
        match a {
            ArgN::Erased => Arg::erased(),
            ArgN::Var(v) => Arg::fvar(self.var(*v).fvar.clone()),
            ArgN::Type(e) => Arg::r#type(e.clone()),
        }
    }

    pub fn encode_args(&self, s: Span) -> LArray<Arg> {
        LArray::from_vec(self.args_of(s).iter().map(|a| self.encode_arg(a)).collect())
    }

    pub fn encode_val(&self, v: &Val) -> LetValue {
        match v {
            Val::Lit(l) => LetValue::lit(l.clone()),
            Val::Erased => LetValue::erased(),
            Val::Proj(t, i, s) => LetValue::proj(t.clone(), i.clone(), self.var(*s).fvar.clone()),
            Val::Const(n, us, args) => {
                LetValue::r#const(n.clone(), us.clone(), self.encode_args(*args))
            }
            Val::Var(f, args) => LetValue::fvar(self.var(*f).fvar.clone(), self.encode_args(*args)),
        }
    }

    pub fn encode_param(&self, v: V) -> Param {
        if !self.dirty[v as usize]
            && let Some(o) = &self.orig_decl[v as usize]
        {
            return Param::from_obj(o.clone());
        }
        let var = self.var(v);
        let Kind::Param { borrow } = var.kind else {
            unreachable!("encode_param: not a parameter")
        };
        Param::mk(var.fvar.clone(), var.name.clone(), var.ty.clone(), borrow)
    }

    pub fn encode_params(&self, s: Span) -> LArray<Param> {
        LArray::from_vec(
            self.params_of(s)
                .iter()
                .map(|&p| self.encode_param(p))
                .collect(),
        )
    }

    pub fn encode_let_decl(&self, v: V) -> LetDecl {
        if !self.dirty[v as usize]
            && let Some(o) = &self.orig_decl[v as usize]
        {
            return LetDecl::from_obj(o.clone());
        }
        let var = self.var(v);
        let Kind::Let(val) = &var.kind else {
            unreachable!("encode_let_decl: not a let")
        };
        LetDecl::mk(
            var.fvar.clone(),
            var.name.clone(),
            var.ty.clone(),
            self.encode_val(val),
        )
    }

    pub fn encode_fun_decl(&self, v: V, memo: &mut Memo) -> FunDecl {
        if let Some(d) = memo.funs.get(&v) {
            return d.clone();
        }
        if let Kind::Fun { body, .. } = self.var(v).kind
            && !self.dirty[v as usize]
            && let Some(o) = &self.orig_decl[v as usize]
            && self.clean(body, memo)
        {
            let d = FunDecl::from_obj(o.clone());
            memo.funs.insert(v, d.clone());
            return d;
        }
        let var = self.var(v);
        let Kind::Fun { params, body } = var.kind.clone() else {
            unreachable!("encode_fun_decl: not a local function")
        };
        let d = FunDecl::mk(
            var.fvar.clone(),
            var.name.clone(),
            self.encode_params(params),
            var.ty.clone(),
            self.encode_code_memo(body, memo),
        );
        memo.funs.insert(v, d.clone());
        d
    }

    pub fn encode_code(&self, c: C) -> Code {
        self.encode_code_memo(c, &mut Memo::default())
    }

    pub fn encode_code_memo(&self, c: C, memo: &mut Memo) -> Code {
        let mut spine = Vec::new();
        let mut c = c;
        let tail = loop {
            if let Some(o) = &self.orig_code[c as usize]
                && self.clean(c, memo)
            {
                break o.clone();
            }
            match self.code(c) {
                CodeN::Let(_, k) | CodeN::Fun(_, k) | CodeN::Jp(_, k) => {
                    spine.push(c);
                    c = *k;
                }
                CodeN::Jmp(j, args) => {
                    break Code::jmp(self.var(*j).fvar.clone(), self.encode_args(*args));
                }
                CodeN::Return(x) => break Code::r#return(self.var(*x).fvar.clone()),
                CodeN::Unreach(t) => break Code::unreach(t.clone()),
                CodeN::Cases(i) => {
                    let cs = &self.cases[*i as usize];
                    let alts: Vec<Alt> = self
                        .alts_of(cs.alts)
                        .iter()
                        .map(|a| match a {
                            AltN::Alt(n, ps, k) => Alt::alt(
                                n.clone(),
                                self.encode_params(*ps),
                                self.encode_code_memo(*k, memo),
                            ),
                            AltN::Default(k) => Alt::default(self.encode_code_memo(*k, memo)),
                        })
                        .collect();
                    break Code::cases(Cases::mk(
                        cs.type_name.clone(),
                        cs.result_type.clone(),
                        self.var(cs.discr).fvar.clone(),
                        LArray::from_vec(alts),
                    ));
                }
            }
        };
        let mut code = tail;
        while let Some(c) = spine.pop() {
            code = match self.code(c) {
                CodeN::Let(v, _) => Code::r#let(self.encode_let_decl(*v), code),
                CodeN::Fun(v, _) => Code::fun(self.encode_fun_decl(*v, memo), code),
                CodeN::Jp(v, _) => Code::jp(self.encode_fun_decl(*v, memo), code),
                _ => unreachable!("a spine node"),
            };
        }
        code
    }

    // --- the local context

    /// The local context brought up to date: the variables made or changed since the last time
    /// written, the erased ones erased, and each local function whose body changed written again
    /// (Lean's `FunDecl.update` rewrites a function's entry whenever its body changes).
    pub fn sync_lctx(&mut self, m: &mut CompilerM<'_>) {
        let pending = std::mem::take(&mut self.pending);
        let mut memo = Memo::default();
        let mut written = slean_base::hash::table::FxHashSet::default();
        for v in pending {
            let var = &self.vars[v as usize];
            if var.template {
                continue;
            }
            if var.erased {
                if var.sync != Sync::Absent {
                    let kind = match var.kind {
                        Kind::Param { .. } => LKind::Param,
                        Kind::Let(_) => LKind::Let,
                        Kind::Fun { .. } => LKind::Fun,
                    };
                    lctx_store::erase(m, kind, Purity::Pure, &var.fvar);
                    self.vars[v as usize].sync = Sync::Absent;
                }
                continue;
            }
            if var.sync == Sync::Synced {
                continue;
            }
            match var.kind {
                Kind::Param { .. } => {
                    let p = self.encode_param(v);
                    lctx_store::add_param(m, Purity::Pure, p);
                }
                Kind::Let(_) => {
                    let d = self.encode_let_decl(v);
                    lctx_store::add_let_decl(m, Purity::Pure, d);
                }
                Kind::Fun { .. } => {
                    let d = self.encode_fun_decl(v, &mut memo);
                    lctx_store::add_fun_decl(m, Purity::Pure, d);
                    written.insert(v);
                }
            }
            self.vars[v as usize].sync = Sync::Synced;
        }
        for i in 0..self.funs.len() {
            let v = self.funs[i];
            let var = &self.vars[v as usize];
            if var.erased || var.sync != Sync::Synced || written.contains(&v) {
                continue;
            }
            let Kind::Fun { params, body } = var.kind else {
                continue;
            };
            if self
                .params_of(params)
                .iter()
                .all(|&p| !self.dirty[p as usize])
                && self.clean(body, &mut memo)
            {
                continue;
            }
            let d = self.encode_fun_decl(v, &mut memo);
            lctx_store::add_fun_decl(m, Purity::Pure, d);
        }
    }
}

/// The local functions an encoding made, so that each is encoded once, and which decoded nodes
/// are unchanged.
#[derive(Default)]
pub(crate) struct Memo {
    funs: FxHashMap<V, FunDecl>,
    clean: FxHashMap<C, bool>,
}

impl Arena {
    /// Whether `c` is a decoded node none of whose declarations changed: its object, as decoded,
    /// is its encoding.
    pub fn clean(&self, c: C, memo: &mut Memo) -> bool {
        if self.orig_code[c as usize].is_none() {
            return false;
        }
        if let Some(&r) = memo.clean.get(&c) {
            return r;
        }
        // The spine iteratively; nested code recursively.
        let mut spine = Vec::new();
        let mut x = c;
        let r = loop {
            if self.orig_code[x as usize].is_none() {
                break false;
            }
            if let Some(&r) = memo.clean.get(&x) {
                break r;
            }
            match self.code(x) {
                CodeN::Let(v, k) => {
                    if self.dirty[*v as usize] {
                        break false;
                    }
                    spine.push(x);
                    x = *k;
                }
                CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                    if self.dirty[*v as usize] {
                        break false;
                    }
                    let Kind::Fun { params, body } = self.var(*v).kind else {
                        break false;
                    };
                    if self
                        .params_of(params)
                        .iter()
                        .any(|&p| self.dirty[p as usize])
                        || !self.clean(body, memo)
                    {
                        break false;
                    }
                    spine.push(x);
                    x = *k;
                }
                CodeN::Cases(i) => {
                    let alts = self.cases[*i as usize].alts;
                    let mut ok = true;
                    for a in self.alts_of(alts) {
                        match a {
                            AltN::Alt(_, ps, k) => {
                                if self.params_of(*ps).iter().any(|&p| self.dirty[p as usize])
                                    || !self.clean(*k, memo)
                                {
                                    ok = false;
                                    break;
                                }
                            }
                            AltN::Default(k) => {
                                if !self.clean(*k, memo) {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                    }
                    break ok;
                }
                CodeN::Jmp(..) | CodeN::Return(_) | CodeN::Unreach(_) => break true,
            }
        };
        memo.clean.insert(x, r);
        for n in spine {
            memo.clean.insert(n, r);
        }
        r
    }
}

thread_local! {
    /// The arena a pass lends the object-level code it calls (the constant folders): the local
    /// context's lookups read its variables first ([`lookup_active`]), so that the variables the
    /// pass made need not be written to the local context first.
    static ACTIVE: std::cell::RefCell<Option<Arena>> = const { std::cell::RefCell::new(None) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { active: none(ACTIVE) }
}

/// `f` with `a` lent to the local context's lookups ([`lookup_active`]).
pub(crate) fn with_active<T>(a: &mut Arena, f: impl FnOnce() -> T) -> T {
    struct Back<'a>(&'a mut Arena);
    impl Drop for Back<'_> {
        fn drop(&mut self) {
            if let Some(a) = ACTIVE.with(|c| c.borrow_mut().take()) {
                *self.0 = a;
            }
        }
    }
    ACTIVE.with(|c| *c.borrow_mut() = Some(std::mem::take(a)));
    let _back = Back(a);
    f()
}

/// The lent arena's declaration of `f` in the map of `kind` (pure purity): `Some(None)` when the
/// arena erased it, `None` when the arena does not have it (the local context answers).
pub(crate) fn lookup_active(kind: LKind, f: &FVarId) -> Option<Option<lean_obj::Obj>> {
    ACTIVE.with(|c| {
        let c = c.borrow();
        let a = c.as_ref()?;
        let v = a.lookup(f)?;
        let var = a.var(v);
        if var.template {
            return None;
        }
        if var.erased {
            return Some(None);
        }
        Some(match (&var.kind, kind) {
            (Kind::Param { .. }, LKind::Param) => Some(a.encode_param(v).into_obj()),
            (Kind::Let(_), LKind::Let) => Some(a.encode_let_decl(v).into_obj()),
            (Kind::Fun { .. }, LKind::Fun) => {
                Some(a.encode_fun_decl(v, &mut Memo::default()).into_obj())
            }
            _ => None,
        })
    })
}

/// Whether an arena is lent ([`with_active`]).
pub(crate) fn active() -> bool {
    ACTIVE.with(|c| c.borrow().is_some())
}
