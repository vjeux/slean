//! spec 036 FR12: [`super::infer`]'s reading of Rust: blocks and expressions.

use super::infer::*;
use super::unify::{Node, V};
use std::collections::HashMap;
use syn::spanned::Spanned;

/// Whether control never leaves `b` at its end.
pub(super) fn diverges(b: &syn::Block) -> bool {
    match b.stmts.last() {
        Some(syn::Stmt::Expr(e, _)) => ends(e),
        Some(syn::Stmt::Macro(m)) => never(&m.mac),
        _ => false,
    }
}

fn never(m: &syn::Macro) -> bool {
    m.path.segments.last().is_some_and(|s| {
        ["panic", "unreachable", "todo", "unimplemented", "bail"]
            .iter()
            .any(|n| s.ident == n)
    })
}

fn ends(e: &syn::Expr) -> bool {
    match e {
        syn::Expr::Return(_) | syn::Expr::Break(_) | syn::Expr::Continue(_) => true,
        syn::Expr::Macro(m) => never(&m.mac),
        syn::Expr::Block(b) => diverges(&b.block),
        syn::Expr::If(i) => {
            diverges(&i.then_branch) && i.else_branch.as_ref().is_some_and(|(_, e)| ends(e))
        }
        syn::Expr::Match(m) => !m.arms.is_empty() && m.arms.iter().all(|a| ends(&a.body)),
        _ => false,
    }
}

fn lit_of(e: &syn::Expr) -> Option<u32> {
    match e {
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(i) => i.base10_parse().ok(),
            _ => None,
        },
        syn::Expr::Paren(p) => lit_of(&p.expr),
        syn::Expr::Group(p) => lit_of(&p.expr),
        syn::Expr::Cast(c) => lit_of(&c.expr),
        _ => None,
    }
}

/// The integers of a pattern (`0 | 1`, `Some(2)`).
fn pat_lits(p: &syn::Pat, out: &mut Vec<u32>) -> bool {
    match p {
        syn::Pat::Lit(l) => match &l.lit {
            syn::Lit::Int(i) => i.base10_parse().map(|n| out.push(n)).is_ok(),
            _ => false,
        },
        syn::Pat::Or(o) => o.cases.iter().all(|c| pat_lits(c, out)),
        syn::Pat::Paren(o) => pat_lits(&o.pat, out),
        syn::Pat::Guard(o) => pat_lits(&o.pat, out),
        syn::Pat::Reference(o) => pat_lits(&o.pat, out),
        syn::Pat::TupleStruct(t) if t.elems.len() == 1 && t.path.is_ident("Some") => {
            pat_lits(&t.elems[0], out)
        }
        _ => false,
    }
}

fn guard(p: &syn::Pat) -> Option<&syn::Expr> {
    match p {
        syn::Pat::Guard(g) => Some(&g.guard),
        _ => None,
    }
}

fn catches_all(p: &syn::Pat) -> bool {
    matches!(p, syn::Pat::Wild(_) | syn::Pat::Ident(_))
}

/// Methods that give the value itself.
const SAME: &[&str] = &[
    "clone", "into_obj", "as_obj", "obj", "to_owned", "borrow", "borrow_mut", "by_ref", "into",
    "as_ref", "as_mut", "cloned", "copied", "finish", "get_mut", "lock", "into_inner", "inner",
    "as_slice", "to_vec", "iter", "iter_mut", "into_iter", "collect", "rev", "skip", "chain",
    "filter", "take_while", "skip_while", "step_by", "peekable", "drain", "as_deref", "deref",
    "or", "or_else", "mark_persistent_value", "retype", "into_boxed_slice", "into_vec", "detach",
    "fuse", "dedup", "with_capacity", "freeze", "share", "inspect", "to_obj", "cast",
];

impl<'a> Infer<'a> {
    pub(super) fn block(&mut self, cx: &mut Cx, b: &syn::Block) -> Val {
        cx.scopes.push(HashMap::new());
        cx.uses.push(HashMap::new());
        let (tags, globs) = (cx.tags.len(), cx.globs.len());
        let mut last = None;
        for (k, s) in b.stmts.iter().enumerate() {
            last = self.stmt(cx, s, k + 1 == b.stmts.len());
        }
        // A closure nothing in the block calls, read once for what it does.
        let idle: Vec<_> = cx
            .scopes
            .last()
            .expect("a scope")
            .values()
            .filter_map(|v| v.code.clone())
            .filter(|c| c.used.get() == 0)
            .collect();
        for c in idle {
            c.used.set(1);
            self.expr(cx, &c.expr);
        }
        cx.tags.truncate(tags);
        cx.globs.truncate(globs);
        cx.uses.pop();
        cx.scopes.pop();
        match last {
            Some(v) => v,
            None => {
                let t = self.t.con("rust:tuple", vec![]);
                self.val(t)
            }
        }
    }

    fn stmt(&mut self, cx: &mut Cx, s: &syn::Stmt, last: bool) -> Option<Val> {
        match s {
            syn::Stmt::Local(l) => {
                if let Some(i) = &l.init
                    && let syn::Pat::Ident(p) = &l.pat
                    && self.is_code(cx, &i.expr)
                {
                    let mut v = self.unknown();
                    v.code = Some(std::rc::Rc::new(Code {
                        expr: (*i.expr).clone(),
                        used: Default::default(),
                        one: Default::default(),
                    }));
                    let n = p.ident.to_string();
                    // A join point (`jp_3`) takes values of one type.
                    if n.starts_with("jp_") {
                        v = self.one(cx, v.code.as_ref().expect("its code"));
                    }
                    cx.scopes.last_mut().expect("a scope").insert(n, v);
                    return None;
                }
                let v = match &l.init {
                    Some(i) => {
                        let v = self.expr(cx, &i.expr);
                        if let Some((_, d)) = &i.diverge {
                            self.expr(cx, d);
                        }
                        v
                    }
                    None => self.unknown(),
                };
                self.pattern(cx, &l.pat, v);
                None
            }
            syn::Stmt::Item(syn::Item::Use(u)) => {
                let (u, g) = super::scan::use_names(u);
                cx.uses.last_mut().expect("a scope").extend(u);
                cx.globs.extend(g);
                None
            }
            syn::Stmt::Item(syn::Item::Const(c)) => {
                let mut v = self.expr(cx, &c.expr);
                let t = self.rust_ty(cx, &c.ty);
                self.unify(cx, c.ident.span(), t, v.ty);
                v.vid = self.vid();
                let n = c.ident.to_string();
                cx.scopes.last_mut().expect("a scope").insert(n, v);
                None
            }
            // A function inside a function: read where it is, its parameters by their types.
            syn::Stmt::Item(syn::Item::Fn(f)) => {
                let mut tys = Vec::new();
                cx.scopes.push(HashMap::new());
                for (k, a) in f.sig.inputs.iter().enumerate() {
                    if let syn::FnArg::Typed(t) = a {
                        let ty = self.rust_ty(cx, &t.ty);
                        tys.push(ty);
                        let mut x = self.val(ty);
                        x.lit = Idx::Unknown;
                        let _ = k;
                        self.pattern(cx, &t.pat, x);
                    }
                }
                let ret = match &f.sig.output {
                    syn::ReturnType::Default => self.t.con("rust:tuple", vec![]),
                    syn::ReturnType::Type(_, t) => self.rust_ty(cx, t),
                };
                let saved = std::mem::replace(&mut cx.ret, ret);
                let v = self.block(cx, &f.block);
                if !diverges(&f.block) {
                    self.unify(cx, f.sig.ident.span(), ret, v.ty);
                }
                cx.ret = saved;
                cx.scopes.pop();
                tys.push(ret);
                let t = self.t.con("rust:fn", tys);
                let x = self.val(t);
                cx.scopes
                    .last_mut()
                    .expect("a scope")
                    .insert(f.sig.ident.to_string(), x);
                None
            }
            syn::Stmt::Item(_) => None,
            syn::Stmt::Expr(e, semi) => {
                let mut v = self.expr(cx, e);
                if last && semi.is_none() {
                    v = self.narrowed(cx, v);
                }
                // `if c.tag() != 1 { return … }`: `c` is 1 from here on.
                if let syn::Expr::If(i) = e
                    && i.else_branch.is_none()
                    && diverges(&i.then_branch)
                {
                    let r = self.refine(cx, &i.cond, false);
                    cx.tags.extend(r);
                }
                (last && semi.is_none()).then_some(v)
            }
            syn::Stmt::Macro(m) => {
                let v = self.mac(cx, &m.mac);
                (last && m.semi_token.is_none()).then_some(v)
            }
        }
    }

    /// `c` as one function: its type.
    fn one(&mut self, cx: &mut Cx, c: &Code) -> Val {
        if let Some(v) = &*c.one.borrow() {
            return v.clone();
        }
        c.used.set(c.used.get() + 1);
        let v = self.expr(cx, &c.expr);
        *c.one.borrow_mut() = Some(v.clone());
        v
    }

    /// Whether `let f = e` names code: a closure, or a function by its path.
    fn is_code(&mut self, cx: &Cx, e: &syn::Expr) -> bool {
        match e {
            syn::Expr::Closure(_) => true,
            syn::Expr::Path(p) if p.path.segments.len() > 1 => {
                let sg = path_segs(&p.path);
                sg.last()
                    .is_some_and(|s| s.starts_with(|c: char| c.is_lowercase()))
                    && match self.resolve_struct(cx, &sg) {
                        Some(f) => self.src.fn_by_path.contains_key(&f),
                        None => true,
                    }
            }
            _ => false,
        }
    }

    // ----- Constructor numbers.

    /// The value `e` is, without reading it as code again.
    fn subject(&mut self, cx: &Cx, e: &syn::Expr) -> Option<Val> {
        match e {
            syn::Expr::Path(p) => {
                let i = p.path.get_ident()?.to_string();
                cx.scopes.iter().rev().find_map(|s| s.get(&i)).cloned()
            }
            syn::Expr::Paren(p) => self.subject(cx, &p.expr),
            syn::Expr::Reference(p) => self.subject(cx, &p.expr),
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => self.subject(cx, &u.expr),
            syn::Expr::Try(t) => self.subject(cx, &t.expr),
            syn::Expr::MethodCall(m)
                if m.method == "ctor"
                    || m.method == "expect"
                    || m.method == "unwrap"
                    || m.method == "obj"
                    || m.method == "as_obj"
                    || m.method == "clone" =>
            {
                self.subject(cx, &m.receiver)
            }
            _ => None,
        }
    }

    fn tag_subject(&mut self, cx: &Cx, e: &syn::Expr) -> Option<u32> {
        match e {
            syn::Expr::MethodCall(m) if m.method == "tag" => {
                self.subject(cx, &m.receiver).map(|v| v.vid)
            }
            syn::Expr::MethodCall(m) if m.method == "expect" || m.method == "unwrap" => {
                self.tag_subject(cx, &m.receiver)
            }
            syn::Expr::Paren(p) => self.tag_subject(cx, &p.expr),
            syn::Expr::Cast(p) => self.tag_subject(cx, &p.expr),
            syn::Expr::Path(_) => self.subject(cx, e)?.tag_of.map(|(v, _)| v),
            _ => None,
        }
    }

    /// What `cond` being `yes` says of the constructors of the values it compares.
    fn refine(&mut self, cx: &Cx, cond: &syn::Expr, yes: bool) -> Vec<(u32, Tags)> {
        match cond {
            syn::Expr::Paren(p) => self.refine(cx, &p.expr, yes),
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => {
                self.refine(cx, &u.expr, !yes)
            }
            syn::Expr::Binary(b) => {
                let eq = match b.op {
                    syn::BinOp::And(_) if yes => {
                        let mut v = self.refine(cx, &b.left, true);
                        v.extend(self.refine(cx, &b.right, true));
                        return v;
                    }
                    syn::BinOp::Or(_) if !yes => {
                        let mut v = self.refine(cx, &b.left, false);
                        v.extend(self.refine(cx, &b.right, false));
                        return v;
                    }
                    syn::BinOp::Eq(_) => yes,
                    syn::BinOp::Ne(_) => !yes,
                    _ => return Vec::new(),
                };
                let some = |e: &syn::Expr| -> Option<u32> {
                    if let syn::Expr::Call(c) = e
                        && let syn::Expr::Path(p) = &*c.func
                        && p.path.is_ident("Some")
                    {
                        return lit_of(c.args.first()?);
                    }
                    lit_of(e)
                };
                let (s, n) = match (self.tag_subject(cx, &b.left), some(&b.right)) {
                    (Some(s), Some(n)) => (s, n),
                    _ => match (self.tag_subject(cx, &b.right), some(&b.left)) {
                        (Some(s), Some(n)) => (s, n),
                        _ => return Vec::new(),
                    },
                };
                vec![(s, tags(eq, vec![n]))]
            }
            syn::Expr::Macro(m) if m.mac.path.is_ident("matches") => {
                let Ok((e, p)) = m.mac.parse_body_with(matches_args) else {
                    return Vec::new();
                };
                let mut lits = Vec::new();
                match self.tag_subject(cx, &e) {
                    Some(s) if pat_lits(&p, &mut lits) => vec![(s, tags(yes, lits))],
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        }
    }

    // ----- Expressions.

    pub(super) fn constrain(
        &mut self,
        cx: &mut Cx,
        v: &Val,
        span: proc_macro2::Span,
        text: String,
        what: What,
    ) {
        let site = self.site(cx, span, text);
        let tags = self.tags_of(cx, v.vid).unwrap_or_default();
        cx.cons.push(Con {
            site,
            what,
            obj: v.ty,
            tags,
        });
        // What is known now is said now: the fields' types are what the next lines read.
        let mut last = vec![cx.cons.pop().expect("the constraint")];
        self.settle(&mut last, None);
        cx.cons.extend(last);
    }

    /// Object field `idx` of `v`; `with`, a value it is set to.
    pub(super) fn field(
        &mut self,
        cx: &mut Cx,
        v: &Val,
        idx: Idx,
        span: proc_macro2::Span,
        with: Option<V>,
    ) -> Val {
        let out = with.unwrap_or_else(|| self.t.fresh());
        let text = match (idx, with) {
            (Idx::Lit(i), None) => format!("field({i})"),
            (Idx::Lit(i), Some(_)) => format!("set({i})"),
            _ => "field(…)".into(),
        };
        self.constrain(cx, v, span, text, What::Field { idx, out });
        self.val(out)
    }

    /// The object a constructor view is of.
    fn viewed(&mut self, v: &Val) -> Option<Val> {
        match self.t.head(v.ty) {
            Some((n, a)) if &*n == "rust:ctor" || &*n == "rust:fields" => Some(Val {
                ty: a[0],
                ..v.clone()
            }),
            _ => None,
        }
    }

    fn option(&mut self, v: &Val) -> Option<V> {
        match self.t.head(v.ty) {
            Some((n, a)) if &*n == "rust:Option" || &*n == "rust:Result" => Some(a[0]),
            _ => None,
        }
    }

    fn some(&mut self, v: Val) -> Val {
        let t = self.t.con("rust:Option", vec![v.ty]);
        Val { ty: t, ..v }
    }

    /// The element type of a sequence (a Rust one, an `Array` or a `List`).
    fn elem(&mut self, v: V) -> Option<V> {
        match self.t.head(v) {
            Some((n, a)) if matches!(&*n, "rust:seq" | "Array" | "List") => a.first().copied(),
            _ => None,
        }
    }

    fn idx(&mut self, cx: &mut Cx, e: &syn::Expr) -> Idx {
        self.expr(cx, e).lit
    }

    /// Reads closure `e` on arguments of types `args`; its result's type.
    fn closure(&mut self, cx: &mut Cx, e: &syn::Expr, args: &[Val]) -> V {
        if let syn::Expr::Path(p) = e
            && let Some(i) = p.path.get_ident()
            && let Some(c) = var(cx, &i.to_string()).and_then(|v| v.code)
            && cx.depth < 4
            && c.used.get() < 40
        {
            c.used.set(c.used.get() + 1);
            cx.depth += 1;
            let v = self.closure(cx, &c.expr, args);
            cx.depth -= 1;
            return v;
        }
        if let syn::Expr::Reference(r) = e {
            return self.closure(cx, &r.expr, args);
        }
        match e {
            syn::Expr::Closure(c) => {
                cx.scopes.push(HashMap::new());
                for (k, p) in c.inputs.iter().enumerate() {
                    let v = match args.get(k) {
                        Some(v) => v.clone(),
                        None => self.unknown(),
                    };
                    self.pattern(cx, p, v);
                }
                let ret = match &c.output {
                    syn::ReturnType::Type(_, t) => self.rust_ty(cx, t),
                    _ => self.t.fresh(),
                };
                let saved = std::mem::replace(&mut cx.ret, ret);
                let v = self.expr(cx, &c.body);
                if !ends(&c.body) {
                    self.unify(cx, c.span(), ret, v.ty);
                }
                cx.ret = saved;
                cx.scopes.pop();
                ret
            }
            // A function by its name.
            _ => {
                let f = self.expr(cx, e);
                match self.t.head(f.ty) {
                    Some((n, a)) if &*n == "rust:fn" => {
                        for (p, x) in a[..a.len() - 1].iter().zip(args) {
                            self.unify(cx, e.span(), *p, x.ty);
                        }
                        a[a.len() - 1]
                    }
                    _ => self.t.fresh(),
                }
            }
        }
    }

    /// Joins the types of a branch's results.
    fn join(&mut self, cx: &Cx, span: proc_macro2::Span, a: Option<Val>, b: Val) -> Val {
        match a {
            None => b,
            Some(a) => {
                self.unify(cx, span, a.ty, b.ty);
                let mut v = self.val(a.ty);
                if a.lit == b.lit {
                    v.lit = a.lit;
                }
                v
            }
        }
    }

    pub(super) fn expr(&mut self, cx: &mut Cx, e: &syn::Expr) -> Val {
        match e {
            syn::Expr::Paren(p) => self.expr(cx, &p.expr),
            syn::Expr::Group(p) => self.expr(cx, &p.expr),
            syn::Expr::Reference(p) => self.expr(cx, &p.expr),
            syn::Expr::RawAddr(p) => self.expr(cx, &p.expr),
            syn::Expr::Lit(l) => {
                let mut v = self.unknown();
                if let syn::Lit::Int(i) = &l.lit
                    && let Ok(n) = i.base10_parse()
                {
                    v.lit = Idx::Lit(n);
                }
                v
            }
            syn::Expr::Path(p) => self.path(cx, p),
            syn::Expr::Block(b) => self.block(cx, &b.block),
            syn::Expr::Unsafe(b) => self.block(cx, &b.block),
            syn::Expr::Const(b) => self.block(cx, &b.block),
            syn::Expr::Async(b) => self.block(cx, &b.block),
            syn::Expr::Cast(c) => {
                let v = self.expr(cx, &c.expr);
                Val { ..v }
            }
            syn::Expr::Try(t) => {
                let v = self.expr(cx, &t.expr);
                match self.option(&v) {
                    Some(ty) => Val { ty, ..v },
                    None => {
                        let mut x = self.unknown();
                        x.vid = v.vid;
                        x
                    }
                }
            }
            syn::Expr::Unary(u) => {
                let v = self.expr(cx, &u.expr);
                match u.op {
                    syn::UnOp::Deref(_) => v,
                    _ => self.unknown(),
                }
            }
            syn::Expr::Binary(b) => self.binary(cx, b),
            syn::Expr::Assign(a) => {
                let r = self.expr(cx, &a.right);
                // A variable given a value of another type is another variable from here on.
                if let syn::Expr::Path(p) = &*a.left
                    && let Some(i) = p.path.get_ident()
                {
                    let n = i.to_string();
                    if let Some(k) = cx.scopes.iter().rposition(|s| s.contains_key(&n)) {
                        let old = cx.scopes[k][&n].ty;
                        let new = match self.t.unify(old, r.ty) {
                            Ok(()) => self.val(old),
                            Err(_) => r,
                        };
                        cx.scopes[k].insert(n, new);
                    }
                } else {
                    let l = self.expr(cx, &a.left);
                    self.unify(cx, a.eq_token.span(), l.ty, r.ty);
                }
                self.unknown()
            }
            syn::Expr::Tuple(t) => {
                let parts: Vec<Val> = t.elems.iter().map(|e| self.expr(cx, e)).collect();
                let ty = self.t.con("rust:tuple", parts.iter().map(|p| p.ty).collect());
                let mut v = self.val(ty);
                v.parts = parts;
                v
            }
            syn::Expr::Array(a) => {
                let parts: Vec<Val> = a.elems.iter().map(|e| self.expr(cx, e)).collect();
                self.seq(parts)
            }
            syn::Expr::Repeat(r) => {
                let v = self.expr(cx, &r.expr);
                self.expr(cx, &r.len);
                let ty = self.t.con("rust:seq", vec![v.ty]);
                self.val(ty)
            }
            syn::Expr::Range(r) => {
                for e in [&r.start, &r.end].into_iter().flatten() {
                    self.expr(cx, e);
                }
                let n = self.t.fresh();
                let ty = self.t.con("rust:seq", vec![n]);
                self.val(ty)
            }
            syn::Expr::Return(r) => {
                if let Some(e) = &r.expr {
                    let v = self.expr(cx, e);
                    let v = self.narrowed(cx, v);
                    let ret = cx.ret;
                    self.unify(cx, r.span(), ret, v.ty);
                }
                self.unknown()
            }
            syn::Expr::Break(b) => {
                if let Some(e) = &b.expr {
                    self.expr(cx, e);
                }
                self.unknown()
            }
            syn::Expr::Continue(_) => self.unknown(),
            syn::Expr::If(i) => self.if_(cx, i),
            syn::Expr::Let(l) => {
                let v = self.expr(cx, &l.expr);
                self.pattern(cx, &l.pat, v);
                self.unknown()
            }
            syn::Expr::Match(m) => self.match_(cx, m),
            syn::Expr::Loop(l) => {
                self.block(cx, &l.body);
                self.unknown()
            }
            syn::Expr::While(w) => {
                cx.scopes.push(HashMap::new());
                self.expr(cx, &w.cond);
                let r = self.refine(cx, &w.cond, true);
                let n = cx.tags.len();
                cx.tags.extend(r);
                self.block(cx, &w.body);
                cx.tags.truncate(n);
                cx.scopes.pop();
                self.unknown()
            }
            syn::Expr::ForLoop(f) => {
                let v = self.expr(cx, &f.expr);
                let x = match self.elem(v.ty) {
                    Some(t) => self.val(t),
                    None => match self.viewed(&v) {
                        // Every field of an object.
                        Some(o) => {
                            self.constrain(cx, &o, f.expr.span(), "fields()".into(), What::Whole);
                            self.unknown()
                        }
                        None => self.unknown(),
                    },
                };
                cx.scopes.push(HashMap::new());
                self.pattern(cx, &f.pat, x);
                self.block(cx, &f.body);
                cx.scopes.pop();
                self.unknown()
            }
            syn::Expr::Closure(c) => {
                let args: Vec<Val> = c.inputs.iter().map(|_| self.unknown()).collect();
                let ret = self.closure(cx, e, &args);
                let mut a: Vec<V> = args.iter().map(|a| a.ty).collect();
                a.push(ret);
                let ty = self.t.con("rust:fn", a);
                self.val(ty)
            }
            syn::Expr::Field(f) => {
                let v = self.expr(cx, &f.base);
                let n = match &f.member {
                    syn::Member::Named(i) => i.to_string(),
                    syn::Member::Unnamed(i) => i.index.to_string(),
                };
                if let Some(p) = n.parse::<usize>().ok().and_then(|i| v.parts.get(i)) {
                    return p.clone();
                }
                let ty = self.struct_field(cx, &[], v.ty, n.trim_start_matches("r#"));
                self.val(ty)
            }
            syn::Expr::Index(i) => {
                let v = self.expr(cx, &i.expr);
                let k = self.expr(cx, &i.index);
                if let Some(o) = self.viewed(&v) {
                    return self.field(cx, &o, k.lit, i.index.span(), None);
                }
                if let Idx::Lit(n) = k.lit
                    && let Some(p) = v.parts.get(n as usize)
                {
                    return p.clone();
                }
                match self.t.head(v.ty) {
                    Some((n, a)) if &*n == "rust:args" => match k.lit {
                        Idx::Lit(j) if (j as usize) < a.len() => self.val(a[j as usize]),
                        _ => self.unknown(),
                    },
                    _ => match self.elem(v.ty) {
                        Some(t) => self.val(t),
                        None => self.unknown(),
                    },
                }
            }
            syn::Expr::Struct(s) => {
                let sg = path_segs(&s.path);
                let full = self.resolve_struct(cx, &sg);
                let ty = match &full {
                    Some(f) if self.src.structs.contains_key(f) => {
                        let n = self.src.structs[f].generics.len();
                        let a = (0..n).map(|_| self.t.fresh()).collect();
                        self.t.con(&format!("rust:S:{f}"), a)
                    }
                    Some(f)
                        if f.rsplit_once("::")
                            .is_some_and(|(e, _)| self.src.enums.contains_key(e)) =>
                    {
                        let e = f.rsplit_once("::").expect("a variant").0;
                        let n = self.src.enums[e].generics.len();
                        let a = (0..n).map(|_| self.t.fresh()).collect();
                        self.t.con(&format!("rust:S:{e}"), a)
                    }
                    _ => self.t.fresh(),
                };
                for f in &s.fields {
                    let v = self.expr(cx, &f.expr);
                    let n = match &f.member {
                        syn::Member::Named(i) => i.to_string(),
                        syn::Member::Unnamed(i) => i.index.to_string(),
                    };
                    if let Some(p) = &full {
                        let t = self.slot(cx, &p.clone(), n.trim_start_matches("r#"));
                        self.unify(cx, f.expr.span(), t, v.ty);
                    }
                }
                if let Some(r) = &s.rest {
                    let v = self.expr(cx, r);
                    self.unify(cx, r.span(), ty, v.ty);
                }
                self.val(ty)
            }
            syn::Expr::Macro(m) => self.mac(cx, &m.mac),
            syn::Expr::Call(c) => self.call(cx, c),
            syn::Expr::MethodCall(m) => self.method(cx, m),
            _ => self.unknown(),
        }
    }

    fn resolve_struct(&mut self, cx: &Cx, sg: &[String]) -> Option<String> {
        let v = cx.self_ty.unwrap_or(0);
        self.resolve_self(cx, sg, v)
    }

    /// A written sequence. Its elements' types are one only where they are known to be: an array
    /// of objects is as often a constructor's fields or a closure's arguments ([`Self::same`]).
    fn seq(&mut self, parts: Vec<Val>) -> Val {
        let e = self.t.fresh();
        let mut one = true;
        for p in &parts {
            if !self.t.is_free(p.ty) {
                one &= self.t.unify(e, p.ty).is_ok();
            }
        }
        let e = if one { e } else { self.t.push(Node::Any) };
        let ty = self.t.con("rust:seq", vec![e]);
        let mut v = self.val(ty);
        v.parts = parts;
        v
    }

    /// Makes the elements of a written sequence one type (it becomes an `Array` or a `List`).
    fn same(&mut self, cx: &Cx, span: proc_macro2::Span, v: &Val) {
        if let Some(e) = self.elem(v.ty) {
            for p in &v.parts {
                self.unify(cx, span, e, p.ty);
            }
        }
    }

    fn path(&mut self, cx: &mut Cx, p: &syn::ExprPath) -> Val {
        let sg = path_segs(&p.path);
        if sg.len() == 1
            && let Some(v) = var(cx, &sg[0])
        {
            // Code passed on: its type, once.
            return match &v.code {
                Some(c) => self.one(cx, c),
                None => v,
            };
        }
        if sg.last().is_some_and(|s| s == "None") {
            let a = self.t.fresh();
            let t = self.t.con("rust:Option", vec![a]);
            return self.val(t);
        }
        let Some(full) = self.resolve_struct(cx, &sg) else {
            return self.unknown();
        };
        if let Some(&i) = self.src.fn_by_path.get(&full) {
            // A function as a value: its type, its own positions unknown.
            let n = self.src.fns[i].sig.inputs.len();
            let args: Vec<Val> = (0..n).map(|_| self.unknown()).collect();
            let r = self.call_fn(cx, i, &args, p.span(), &|| "a function's".into());
            let mut a: Vec<V> = args.iter().map(|x| x.ty).collect();
            a.push(r.ty);
            let t = self.t.con("rust:fn", a);
            return self.val(t);
        }
        if self.src.consts.contains_key(&full) {
            let lit = self.const_lit(&full, 0);
            let ty = self.constant(cx, &full);
            let mut v = self.val(ty);
            v.lit = lit.map_or(Idx::Unknown, Idx::Lit);
            return v;
        }
        // A unit variant.
        if let Some((e, _)) = full.rsplit_once("::")
            && self.src.enums.contains_key(e)
        {
            let n = self.src.enums[e].generics.len();
            let a = (0..n).map(|_| self.t.fresh()).collect();
            let t = self.t.con(&format!("rust:S:{e}"), a);
            return self.val(t);
        }
        self.unknown()
    }

    /// The number constant `full` is.
    fn const_lit(&mut self, full: &str, depth: u32) -> Option<u32> {
        if let Some(l) = self.lits.get(full) {
            return *l;
        }
        let c = self.src.consts.get(full)?;
        let r = c.value.as_ref().and_then(|e| self.num(&c.module, e, depth));
        self.lits.insert(full.to_string(), r);
        r
    }

    fn num(&mut self, m: &str, e: &syn::Expr, depth: u32) -> Option<u32> {
        if depth > 8 {
            return None;
        }
        if let Some(n) = lit_of(e) {
            return Some(n);
        }
        match e {
            syn::Expr::Path(p) => {
                let full = self.src.resolve(m, &path_segs(&p.path))?;
                self.const_lit(&full, depth + 1)
            }
            syn::Expr::Binary(b) => {
                let (x, y) = (self.num(m, &b.left, depth + 1)?, self.num(m, &b.right, depth + 1)?);
                match b.op {
                    syn::BinOp::Add(_) => x.checked_add(y),
                    syn::BinOp::Sub(_) => x.checked_sub(y),
                    syn::BinOp::Mul(_) => x.checked_mul(y),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn binary(&mut self, cx: &mut Cx, b: &syn::ExprBinary) -> Val {
        let l = self.expr(cx, &b.left);
        let r = self.expr(cx, &b.right);
        match b.op {
            syn::BinOp::Eq(_)
            | syn::BinOp::Ne(_)
            | syn::BinOp::Lt(_)
            | syn::BinOp::Le(_)
            | syn::BinOp::Gt(_)
            | syn::BinOp::Ge(_) => {
                for (v, n) in [(&l, &r), (&r, &l)] {
                    let Idx::Lit(k) = n.lit else { continue };
                    if let Some((vid, ty)) = v.tag_of {
                        let mut o = v.clone();
                        (o.vid, o.ty) = (vid, ty);
                        let s = format!("tag() == {k}");
                        // The number compared is not what this value is already known to be.
                        let site = self.site(cx, b.span(), s);
                        cx.cons.push(Con {
                            site,
                            what: What::Tag(n.lit),
                            obj: o.ty,
                            tags: Tags::default(),
                        });
                    } else {
                        self.scalar_is(cx, v, k, b.span());
                    }
                }
                self.unknown()
            }
            syn::BinOp::Add(_) | syn::BinOp::Sub(_) | syn::BinOp::Mul(_) => {
                let mut v = self.unknown();
                if let (Idx::Lit(x), Idx::Lit(y)) = (l.lit, r.lit) {
                    let n = match b.op {
                        syn::BinOp::Add(_) => x.checked_add(y),
                        syn::BinOp::Sub(_) => x.checked_sub(y),
                        _ => x.checked_mul(y),
                    };
                    v.lit = n.map_or(Idx::Unknown, Idx::Lit);
                }
                v
            }
            _ => self.unknown(),
        }
    }

    /// A scalar compared with `k`: an enumeration's constructor, if its type is one.
    fn scalar_is(&mut self, cx: &mut Cx, v: &Val, k: u32, span: proc_macro2::Span) {
        let Some((n, _)) = self.t.head(v.ty) else {
            return;
        };
        if &*n != "Bool"
            && self
                .facts
                .types
                .get(&*n)
                .is_some_and(|t| t.scalar.is_some())
        {
            self.constrain(cx, v, span, format!("== {k}"), What::Enum(Idx::Lit(k)));
        }
    }

    fn if_(&mut self, cx: &mut Cx, i: &syn::ExprIf) -> Val {
        cx.scopes.push(HashMap::new());
        self.expr(cx, &i.cond);
        let n = cx.tags.len();
        let r = self.refine(cx, &i.cond, true);
        cx.tags.extend(r);
        let v = self.block(cx, &i.then_branch);
        cx.tags.truncate(n);
        let first = (!diverges(&i.then_branch)).then_some(v);
        cx.scopes.pop();
        match &i.else_branch {
            Some((_, e)) => {
                let r = self.refine(cx, &i.cond, false);
                cx.tags.extend(r);
                let v = self.expr(cx, e);
                cx.tags.truncate(n);
                if ends(e) {
                    first.unwrap_or(v)
                } else {
                    self.join(cx, e.span(), first, v)
                }
            }
            None => self.unknown(),
        }
    }

    fn match_(&mut self, cx: &mut Cx, m: &syn::ExprMatch) -> Val {
        let v = self.expr(cx, &m.expr);
        // `match c.tag()`, `match (a.tag(), b.tag())`.
        let subjects: Vec<Option<(u32, V)>> = if v.parts.is_empty() {
            vec![v.tag_of]
        } else {
            v.parts.iter().map(|p| p.tag_of).collect()
        };
        let mut seen: Vec<Vec<u32>> = vec![Vec::new(); subjects.len()];
        let mut out: Option<Val> = None;
        for a in &m.arms {
            cx.scopes.push(HashMap::new());
            let n = cx.tags.len();
            let bare = match &a.pat {
                syn::Pat::Guard(g) => &*g.pat,
                p => p,
            };
            let pats: Vec<&syn::Pat> = match bare {
                syn::Pat::Tuple(t) if !v.parts.is_empty() => t.elems.iter().collect(),
                p if v.parts.is_empty() => vec![p],
                _ => Vec::new(),
            };
            for (k, p) in pats.iter().enumerate() {
                let Some(s) = subjects.get(k).copied() else {
                    continue;
                };
                let mut lits = Vec::new();
                let whole = pat_lits(p, &mut lits);
                match s {
                    Some((vid, ty)) => {
                        for &l in &lits {
                            let site = self.site(cx, p.span(), format!("tag {l}"));
                            cx.cons.push(Con {
                                site,
                                what: What::Tag(Idx::Lit(l)),
                                obj: ty,
                                tags: Tags::default(),
                            });
                        }
                        if whole {
                            cx.tags.push((vid, tags(true, lits.clone())));
                            // Later arms see the others, when this arm takes all of these.
                            if pats.len() == 1 && guard(&a.pat).is_none() {
                                seen[k].extend(&lits);
                            }
                        } else if catches_all(p) {
                            cx.tags.push((vid, tags(false, seen[k].clone())));
                        }
                    }
                    None => {
                        let x = v.parts.get(k).unwrap_or(&v).clone();
                        for &l in &lits {
                            self.scalar_is(cx, &x, l, p.span());
                        }
                    }
                }
            }
            self.pattern(cx, &a.pat, v.clone());
            if let Some(g) = guard(&a.pat) {
                self.expr(cx, g);
                let r = self.refine(cx, g, true);
                cx.tags.extend(r);
            }
            let b = self.expr(cx, &a.body);
            let b = self.narrowed(cx, b);
            cx.tags.truncate(n);
            cx.scopes.pop();
            if !ends(&a.body) {
                out = Some(self.join(cx, a.body.span(), out, b));
            }
        }
        match out {
            Some(v) => v,
            None => self.unknown(),
        }
    }

    fn mac(&mut self, cx: &mut Cx, m: &syn::Macro) -> Val {
        let name = m
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if name == "matches"
            && let Ok((e, p)) = m.parse_body_with(matches_args)
        {
            let v = self.expr(cx, &e);
            let mut lits = Vec::new();
            if pat_lits(&p, &mut lits) {
                for l in lits {
                    match v.tag_of {
                        Some((_, ty)) => {
                            let site = self.site(cx, p.span(), format!("tag {l}"));
                            cx.cons.push(Con {
                                site,
                                what: What::Tag(Idx::Lit(l)),
                                obj: ty,
                                tags: Tags::default(),
                            });
                        }
                        None => self.scalar_is(cx, &v, l, p.span()),
                    }
                }
            }
            return self.unknown();
        }
        if name == "vec" {
            if let Ok(a) =
                m.parse_body_with(syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated)
            {
                let parts: Vec<Val> = a.iter().map(|e| self.expr(cx, e)).collect();
                return self.seq(parts);
            }
            if let Ok((e, n)) = m.parse_body_with(|i: syn::parse::ParseStream| {
                let e: syn::Expr = i.parse()?;
                i.parse::<syn::Token![;]>()?;
                Ok((e, i.parse::<syn::Expr>()?))
            }) {
                let v = self.expr(cx, &e);
                self.expr(cx, &n);
                let ty = self.t.con("rust:seq", vec![v.ty]);
                return self.val(ty);
            }
        }
        // A macro of the workspace: what it expands to.
        let sg = path_segs(&m.path);
        let def = self
            .resolve(cx, &sg)
            .and_then(|p| self.src.macros.get(&p))
            .or_else(|| self.src.macros.get(&name))
            .cloned();
        if let Some(d) = def
            && cx.depth < 8
            && let Some(t) = crate::mbe::expand(&d, &m.tokens)
        {
            cx.depth += 1;
            let t2 = t.clone();
            let r = if let Ok(e) = syn::parse2::<syn::Expr>(t) {
                Some(self.expr(cx, &e))
            } else if let Ok(b) = syn::parse2::<syn::Block>(quote::quote!({ #t2 })) {
                Some(self.block(cx, &b))
            } else {
                None
            };
            cx.depth -= 1;
            if let Some(v) = r {
                return v;
            }
        }
        // Another crate's (`format!`, `assert!`): its arguments, as expressions.
        if let Ok(a) = m
            .parse_body_with(syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated)
        {
            for e in &a {
                self.expr(cx, e);
            }
        } else {
            let text = m.tokens.to_string();
            if super::scan::positional_text(&text) {
                let id = self.site(cx, m.path.span(), format!("{name}! not read"));
                self.found[id].open = true;
            }
        }
        self.unknown()
    }

    fn call(&mut self, cx: &mut Cx, c: &syn::ExprCall) -> Val {
        let syn::Expr::Path(p) = &*c.func else {
            let f = self.expr(cx, &c.func);
            let args: Vec<Val> = c.args.iter().map(|a| self.expr(cx, a)).collect();
            return self.apply_rust(cx, &f, &args, c.span());
        };
        let sg = path_segs(&p.path);
        let last = sg.last().cloned().unwrap_or_default();
        // A closure in scope.
        if sg.len() == 1
            && let Some(f) = var(cx, &sg[0])
        {
            if let Some(k) = f.code.clone()
                && cx.depth < 4
                && k.used.get() < 40
            {
                k.used.set(k.used.get() + 1);
                if let syn::Expr::Path(_) = &k.expr {
                    let mut d = c.clone();
                    d.func = Box::new(k.expr.clone());
                    cx.depth += 1;
                    let v = self.call(cx, &d);
                    cx.depth -= 1;
                    return v;
                }
                let args: Vec<Val> = c.args.iter().map(|a| self.expr(cx, a)).collect();
                let i = args.iter().any(|a| matches!(a.lit, Idx::Lit(_)));
                // Its positions are this call's when the call writes them.
                let saved = i.then(|| cx.at.replace((c.span(), call_text(&sg[0], &c.args))));
                cx.depth += 1;
                let r = self.closure(cx, &k.expr, &args);
                cx.depth -= 1;
                if let Some(s) = saved {
                    cx.at = s;
                }
                return self.val(r);
            }
            let args: Vec<Val> = c.args.iter().map(|a| self.expr(cx, a)).collect();
            let f = match &f.code {
                Some(k) => self.one(cx, k),
                None => f,
            };
            return self.apply_rust(cx, &f, &args, c.span());
        }
        // `Closure::from_fn(n, |args| …)`: a Lean function of `n` parameters.
        if last.starts_with("from_") && last.contains("fn") && c.args.len() >= 2 {
            let args: Vec<&syn::Expr> = c.args.iter().collect();
            let mut arity = 0;
            let mut caps = None;
            for a in &args[..args.len() - 1] {
                let v = self.expr(cx, a);
                if let Idx::Lit(n) = v.lit {
                    arity = n;
                } else {
                    caps = Some(v);
                }
            }
            let ps: Vec<V> = (0..arity.min(24)).map(|_| self.t.fresh()).collect();
            let all = self.t.con("rust:args", ps.clone());
            let xs = self.val(all);
            let n = match args[args.len() - 1] {
                syn::Expr::Closure(k) => k.inputs.len(),
                _ => 1,
            };
            let mut given = vec![xs];
            if n >= 2 {
                let first = match caps {
                    Some(v) => v,
                    None => self.unknown(),
                };
                given.insert(n - 2, first);
                while given.len() < n {
                    let u = self.unknown();
                    given.insert(0, u);
                }
            }
            let ret = self.closure(cx, args[args.len() - 1], &given);
            let mut t = if last.contains("monadic") { self.t.fresh() } else { ret };
            for p in ps.into_iter().rev() {
                t = self.t.push(Node::Fun(p, t));
            }
            return self.val(t);
        }
        let args: Vec<Val> = c.args.iter().map(|a| self.expr(cx, a)).collect();
        let span = c.span();
        // Conversions, which say the type.
        if matches!(
            last.as_str(),
            "from_obj" | "cast_ref" | "from_obj_ref" | "cast" | "cast_mut" | "downcast" | "from_ref"
        ) && args.len() == 1
        {
            let ty = match (&p.qself, sg.len()) {
                (Some(q), _) => self.rust_ty(cx, &q.ty),
                (None, n) if n >= 2 => self.prefix_ty(cx, &p.path),
                _ => self.t.fresh(),
            };
            self.unify(cx, span, args[0].ty, ty);
            let v = Val { ty, ..args[0].clone() };
            return if last == "downcast" { self.some(v) } else { v };
        }
        // `Value::into_obj(x)`, `Borrow::<Obj>::borrow(x)`, `usize::from(tag)`: `x` itself.
        if sg.len() >= 2
            && args.len() == 1
            && matches!(last.as_str(), "into_obj" | "as_obj" | "borrow" | "from" | "clone" | "to_owned")
            && matches!(
                sg[sg.len() - 2].as_str(),
                "Value" | "Borrow" | "usize" | "u8" | "u16" | "u32" | "u64" | "Clone" | "ToOwned"
            )
        {
            return args[0].clone();
        }
        // `LeanLazy::new(|| …)`: what it computes.
        if last == "new"
            && sg.len() >= 2
            && sg[sg.len() - 2].contains("Laz")
            && let Some(f @ (syn::Expr::Closure(_) | syn::Expr::Path(_))) = c.args.first()
        {
            let r = self.closure(cx, f, &[]);
            return self.val(r);
        }
        // lean-obj's own.
        let full = self.resolve_struct(cx, &sg);
        let known = full.as_ref().and_then(|f| self.src.fn_by_path.get(f)).copied();
        if known.is_none() {
            match (last.as_str(), args.len()) {
                ("new_ctor" | "ctor", 3) => {
                    let ty = self.t.fresh();
                    let mut v = self.val(ty);
                    let fields = (!args[1].parts.is_empty()
                        || matches!(&c.args[1], syn::Expr::Array(_)))
                    .then(|| args[1].parts.iter().map(|p| p.ty).collect::<Vec<V>>());
                    let n = fields.as_ref().map_or("?".into(), |f| f.len().to_string());
                    let text = format!("new_ctor({}, {n} fields, {})", say(args[0].lit), say(args[2].lit));
                    self.constrain(
                        cx,
                        &v,
                        span,
                        text,
                        What::Build {
                            tag: args[0].lit,
                            args: fields,
                            objs: Idx::Unknown,
                            scalars: args[2].lit,
                        },
                    );
                    if let Idx::Lit(t) = args[0].lit {
                        cx.tags.push((v.vid, tags(true, vec![t])));
                    }
                    v.ty = self.t.con("rust:ctor", vec![ty]);
                    return v;
                }
                ("new_ctor_from", 3) => {
                    let v = self.unknown();
                    let fields = (!args[1].parts.is_empty())
                        .then(|| args[1].parts.iter().map(|p| p.ty).collect::<Vec<V>>());
                    let scalars = match args[2].parts.len() {
                        0 => Idx::Unknown,
                        n => Idx::Lit(n as u32),
                    };
                    let text = format!("new_ctor_from({}, …)", say(args[0].lit));
                    self.constrain(
                        cx,
                        &v,
                        span,
                        text,
                        What::Build {
                            tag: args[0].lit,
                            args: fields,
                            objs: Idx::Unknown,
                            scalars,
                        },
                    );
                    return v;
                }
                ("boxed", 1) => {
                    let v = self.unknown();
                    if args[0].lit != Idx::Lit(0) && args[0].lit != Idx::Unknown {
                        self.constrain(
                            cx,
                            &v,
                            span,
                            format!("boxed({})", say(args[0].lit)),
                            What::Boxed(args[0].lit),
                        );
                    }
                    return v;
                }
                ("s", 1) if matches!(&c.args[0], syn::Expr::Lit(_)) => {
                    let t = self.t.con("String", vec![]);
                    return self.val(t);
                }
                ("nat", 1) => {
                    let t = self.t.con("Nat", vec![]);
                    return self.val(t);
                }
                ("Some", 1) => return self.some(args[0].clone()),
                ("Ok" | "Err", 1) => {
                    let (a, e) = (self.t.fresh(), self.t.fresh());
                    let t = self.t.con("rust:Result", vec![a, e]);
                    self.unify(cx, span, if last == "Ok" { a } else { e }, args[0].ty);
                    return Val { ty: t, ..args[0].clone() };
                }
                // Holders of one value, and what gives it back.
                ("new" | "obj" | "take" | "from" | "drop" | "borrowed" | "Owned" | "Borrowed", 1)
                    if sg.len() == 1
                        || matches!(
                            sg[sg.len() - 2].as_str(),
                            "Box" | "Rc" | "Arc" | "Cow" | "Shared" | "Persistent" | "LeanLazy"
                                | "PersistentCell" | "mem" | "cst" | "LeanStatic" | "RefCell"
                                | "Cell" | "Mutex" | "Boxed" | "ManuallyDrop"
                        ) =>
                {
                    return args[0].clone();
                }
                ("replace", 2) => {
                    self.unify(cx, span, args[0].ty, args[1].ty);
                    return self.val(args[0].ty);
                }
                _ => {}
            }
        }
        if let Some(i) = known {
            let text = || call_text(&last, &c.args);
            return self.call_fn(cx, i, &args, span, &text);
        }
        // `T::f(…)`.
        if sg.len() >= 2 || p.qself.is_some() {
            let ty = match &p.qself {
                Some(q) => self.rust_ty(cx, &q.ty),
                None => self.prefix_ty(cx, &p.path),
            };
            if let Some(i) = self.method_of(ty, &last).or_else(|| {
                let full = self.resolve_struct(cx, &sg[..sg.len() - 1])?;
                self.methods.get(&format!("{full}::{last}")).copied()
            }) {
                let text = || call_text(&last, &c.args);
                return self.call_fn(cx, i, &args, span, &text);
            }
            if let Some(v) = self.lean_ctor(cx, ty, &last, &args, span) {
                return v;
            }
            // A variant or a tuple struct.
            if let Some(full) = full {
                let owner = if self.src.structs.contains_key(&full) {
                    Some(full.clone())
                } else {
                    full.rsplit_once("::")
                        .filter(|(e, _)| self.src.enums.contains_key(*e))
                        .map(|(e, _)| e.to_string())
                };
                if let Some(o) = owner {
                    for (k, a) in args.iter().enumerate() {
                        let t = self.slot(cx, &full, &k.to_string());
                        self.unify(cx, span, t, a.ty);
                    }
                    let n = self
                        .src
                        .structs
                        .get(&o)
                        .map(|s| s.generics.len())
                        .or_else(|| self.src.enums.get(&o).map(|e| e.generics.len()))
                        .unwrap_or(0);
                    let a = (0..n).map(|_| self.t.fresh()).collect();
                    let t = self.t.con(&format!("rust:S:{o}"), a);
                    return self.val(t);
                }
            }
            if matches!(last.as_str(), "new" | "empty" | "default" | "from_vec" | "from_iter") {
                // A container's own constructors.
                if let Some(a) = args.first() {
                    self.same(cx, span, a);
                }
                if matches!(last.as_str(), "from_vec" | "from_iter")
                    && let (Some(e), Some(x)) = (self.elem(ty), args.first().and_then(|a| self.elem(a.ty)))
                {
                    self.unify(cx, span, e, x);
                }
                return self.val(ty);
            }
        } else if let Some(full) = full
            && self.src.structs.contains_key(&full)
        {
            for (k, a) in args.iter().enumerate() {
                let t = self.slot(cx, &full, &k.to_string());
                self.unify(cx, span, t, a.ty);
            }
            let t = self.t.con(&format!("rust:S:{full}"), vec![]);
            return self.val(t);
        }
        self.unknown()
    }

    /// The type a path's segments before the last name, with their arguments.
    fn prefix_ty(&mut self, cx: &mut Cx, p: &syn::Path) -> V {
        let mut q = syn::Path {
            leading_colon: p.leading_colon,
            segments: p.segments.iter().take(p.segments.len() - 1).cloned().collect(),
        };
        if let Some(l) = q.segments.last_mut()
            && let syn::PathArguments::AngleBracketed(a) = &mut l.arguments
        {
            a.colon2_token = None;
        }
        if q.segments.last().is_some_and(|s| s.ident == "Value") {
            return self.t.fresh();
        }
        let t = syn::Type::Path(syn::TypePath {
            attrs: Vec::new(),
            qself: None,
            path: q,
        });
        self.rust_ty(cx, &t)
    }

    /// The function `name` of the type `ty`.
    fn method_of(&mut self, ty: V, name: &str) -> Option<usize> {
        let (n, _) = self.t.head(ty)?;
        let base = n.strip_prefix("rust:S:")?;
        self.methods.get(&format!("{base}::{name}")).copied()
    }

    /// `T::mk(a, b)`: a constructor of a lean-types structure, or of `Prod`, `Option`, `List`,
    /// `Except`.
    fn lean_ctor(
        &mut self,
        cx: &mut Cx,
        ty: V,
        name: &str,
        args: &[Val],
        span: proc_macro2::Span,
    ) -> Option<Val> {
        let (n, ta) = self.t.head(ty)?;
        let facts = self.facts;
        let t = facts.types.get(&*n)?;
        let want = plain(name);
        let k = t.ctors.iter().find(|k| {
            plain(&k.name) == want || (want == "new" && t.ctors.len() == 1 && k.name == "mk")
        })?;
        let fields: Vec<_> = k
            .fields
            .iter()
            .filter(|f| f.place != super::ty::Place::Erased)
            .collect();
        if fields.len() == args.len() {
            for (f, a) in fields.iter().zip(args) {
                let ft = self.t.inst(&f.ty, &ta);
                self.unify(cx, span, a.ty, ft);
            }
        }
        Some(self.val(ty))
    }

    /// A call of the Rust function value `f`.
    fn apply_rust(&mut self, cx: &mut Cx, f: &Val, args: &[Val], span: proc_macro2::Span) -> Val {
        match self.t.head(f.ty) {
            Some((n, a)) if &*n == "rust:fn" && a.len() == args.len() + 1 => {
                for (p, x) in a.iter().zip(args) {
                    self.unify(cx, span, *p, x.ty);
                }
                self.val(a[a.len() - 1])
            }
            _ if self.t.is_free(f.ty) => {
                let r = self.t.fresh();
                let mut a: Vec<V> = args.iter().map(|x| x.ty).collect();
                a.push(r);
                let t = self.t.con("rust:fn", a);
                let _ = self.t.unify(f.ty, t);
                self.val(r)
            }
            _ => self.unknown(),
        }
    }

    /// A call of the Lean function `f`.
    fn apply_lean(&mut self, cx: &mut Cx, f: V, args: &[V], span: proc_macro2::Span) -> Val {
        let mut t = f;
        for a in args {
            match self.t.node(t) {
                Node::Fun(p, r) => {
                    self.unify(cx, span, *a, p);
                    t = r;
                }
                Node::Free => {
                    let r = self.t.fresh();
                    let x = self.t.push(Node::Fun(*a, r));
                    let _ = self.t.unify(t, x);
                    t = r;
                }
                _ => return self.unknown(),
            }
        }
        self.val(t)
    }

    fn method(&mut self, cx: &mut Cx, m: &syn::ExprMethodCall) -> Val {
        let name = m.method.to_string();
        let name = name.trim_start_matches("r#");
        let v = self.expr(cx, &m.receiver);
        let span = m.method.span();
        let nargs = m.args.len();
        // The constructor view's own methods; on a value of unknown type, `field(3)` and the like
        // say that it is one.
        let scalar = |n: &str| match n {
            "u8" | "set_u8" => Some(1),
            "u16" | "set_u16" => Some(2),
            "u32" | "f32" | "set_u32" | "set_f32" => Some(4),
            "u64" | "f64" | "set_u64" | "set_f64" => Some(8),
            _ => None,
        };
        let positional = matches!(
            (name, nargs),
            ("field", 1) | ("u8" | "u16" | "u32" | "u64" | "usize" | "f64" | "f32", 1 | 2)
                | ("set_u8" | "set_u16" | "set_u32" | "set_u64" | "set_usize" | "set_f64" | "set_f32", 2)
                | ("set_tag" | "has_shape", 2 | 3) | ("fields" | "num_objs" | "scalar_size", 0)
        );
        let mut view = self.viewed(&v);
        if view.is_none() && positional && self.t.is_free(v.ty) {
            let o = self.t.fresh();
            let c = self.t.con("rust:ctor", vec![o]);
            let _ = self.t.unify(v.ty, c);
            view = Some(Val { ty: o, ..v.clone() });
        }
        if let Some(o) = view {
            if let Some(size) = scalar(name) {
                let off = self.idx(cx, &m.args[0]);
                let out = match m.args.get(1) {
                    Some(e) => self.expr(cx, e).ty,
                    None => self.t.fresh(),
                };
                let text = format!("{name}({})", say(off));
                let k = m.args.get(1).and_then(lit_of);
                self.constrain(cx, &o, span, text, What::Scalar { size, off, out });
                if nargs == 2 {
                    if let Some(k) = k {
                        let x = self.val(out);
                        self.scalar_is(cx, &x, k, span);
                    }
                    return v;
                }
                return self.val(out);
            }
            match (name, nargs) {
                ("field", 1) => {
                    let i = self.idx(cx, &m.args[0]);
                    return self.field(cx, &o, i, span, None);
                }
                ("take", 1) => {
                    let i = self.idx(cx, &m.args[0]);
                    return self.field(cx, &o, i, span, None);
                }
                ("set", 2) => {
                    let i = self.idx(cx, &m.args[0]);
                    let x = self.expr(cx, &m.args[1]);
                    self.field(cx, &o, i, span, Some(x.ty));
                    return v;
                }
                ("usize", 1) | ("set_usize", 2) | ("usize", 2) => {
                    let i = self.idx(cx, &m.args[0]);
                    if let Some(e) = m.args.get(1) {
                        self.expr(cx, e);
                    }
                    self.constrain(cx, &o, span, format!("usize({})", say(i)), What::USize { idx: i });
                    return if nargs == 2 { v } else { self.unknown() };
                }
                ("has_shape", 2) => {
                    let a = self.idx(cx, &m.args[0]);
                    let b = self.idx(cx, &m.args[1]);
                    let text = format!("has_shape({}, {})", say(a), say(b));
                    self.constrain(cx, &o, span, text, What::Shape { objs: a, scalars: b });
                    return self.unknown();
                }
                ("set_tag", 3) => {
                    let tag = self.idx(cx, &m.args[0]);
                    let objs = self.idx(cx, &m.args[1]);
                    let scalars = self.idx(cx, &m.args[2]);
                    // The object is another from here on, of whatever type the code builds in it.
                    let n = self.unknown();
                    let text = format!("set_tag({}, {}, {})", say(tag), say(objs), say(scalars));
                    let what = What::Build {
                        tag,
                        args: None,
                        objs,
                        scalars,
                    };
                    self.constrain(cx, &n, span, text, what);
                    if let Idx::Lit(t) = tag {
                        cx.tags.push((n.vid, tags(true, vec![t])));
                    }
                    let c = self.t.con("rust:ctor", vec![n.ty]);
                    for s in &mut cx.scopes {
                        for v in s.values_mut().filter(|v| v.vid == o.vid) {
                            let view = matches!(self.t.head(v.ty), Some((n, _)) if &*n == "rust:ctor");
                            (v.ty, v.vid) = (if view { c } else { n.ty }, n.vid);
                        }
                    }
                    return self.unknown();
                }
                ("fields", 0) => {
                    let t = self.t.con("rust:fields", vec![o.ty]);
                    return Val { ty: t, ..v };
                }
                ("tag", 0) => {
                    let mut x = self.unknown();
                    x.tag_of = Some((o.vid, o.ty));
                    return x;
                }
                ("finish" | "obj" | "as_obj" | "into_obj", 0) => return Val { ty: o.ty, ..v },
                // `fields().iter()`, `fields().to_vec()`: every field, whatever it is.
                ("iter" | "to_vec" | "into_iter", 0)
                    if self.t.head(v.ty).is_some_and(|(n, _)| &*n == "rust:fields") =>
                {
                    self.constrain(cx, &o, span, "fields()".into(), What::Whole);
                    let any = self.t.push(Node::Any);
                    let t = self.t.con("rust:seq", vec![any]);
                    return self.val(t);
                }
                ("get", 1) if self.t.head(v.ty).is_some_and(|(n, _)| &*n == "rust:fields") => {
                    let i = self.idx(cx, &m.args[0]);
                    let x = self.field(cx, &o, i, span, None);
                    return self.some(x);
                }
                _ => {}
            }
        }
        match (name, nargs) {
            ("ctor" | "make_mut", 0) => {
                let t = self.t.con("rust:ctor", vec![v.ty]);
                return self.some(Val { ty: t, ..v });
            }
            ("tag", 0) => {
                let mut x = self.unknown();
                x.tag_of = Some((v.vid, v.ty));
                let t = x.ty;
                x.ty = self.t.con("rust:Option", vec![t]);
                return x;
            }
            // A constructor without fields is its number, boxed.
            ("unbox", 0) => {
                let mut x = self.unknown();
                x.tag_of = Some((v.vid, v.ty));
                let t = x.ty;
                x.ty = self.t.con("rust:Option", vec![t]);
                return x;
            }
            ("copy_ctor_map", 1) => {
                self.constrain(cx, &v, span, "copy_ctor_map".into(), What::Whole);
                self.expr(cx, &m.args[0]);
                return self.some(v);
            }
            ("copy_ctor", 0) => return self.some(v),
            ("expect" | "unwrap", _) => {
                let hint = match m.args.first() {
                    Some(syn::Expr::Lit(l)) => match &l.lit {
                        syn::Lit::Str(s) => Some(s.value()),
                        _ => None,
                    },
                    _ => None,
                };
                let inner = self.option(&v);
                let r = match inner {
                    Some(ty) => Val { ty, ..v },
                    None => {
                        let t = self.t.fresh();
                        Val { ty: t, ..v }
                    }
                };
                if let Some(h) = hint
                    && let Some(o) = self.viewed(&r)
                    && self.t.is_free(o.ty)
                {
                    let site = self.site(cx, span, "a panic message".into());
                    cx.cons.push(Con {
                        site,
                        what: What::Hint(h.into()),
                        obj: o.ty,
                        tags: Tags::default(),
                    });
                }
                return r;
            }
            _ => {}
        }
        // A method of the workspace.
        let own = self.method_of(v.ty, name);
        let lean = self.t.head(v.ty).filter(|(n, _)| !n.starts_with("rust:"));
        if let Some(i) = own.or_else(|| self.trait_method(&v, name, nargs)) {
            let mut args = vec![v];
            for a in &m.args {
                let x = self.expr(cx, a);
                args.push(x);
            }
            let text = || format!(".{}", call_text(name, &m.args));
            return self.call_fn(cx, i, &args, span, &text);
        }
        // A typed accessor: `ctx.max_rec_depth()`, `s.with_env(e)`.
        if let Some((n, ta)) = &lean
            && let Some(t) = self.facts.types.get(&**n)
            && !super::infer::own_runtime(n)
        {
            let want = plain(name);
            let field = |w: &str| {
                t.ctors
                    .iter()
                    .flat_map(|k| &k.fields)
                    .find(|f| plain(&f.name) == w)
                    .map(|f| f.ty.clone())
            };
            if nargs == 0
                && let Some(ft) = field(&want)
            {
                let ty = self.t.inst(&ft, ta);
                return self.val(ty);
            }
            if let Some(w) = want.strip_prefix("with").or_else(|| want.strip_prefix("set"))
                && nargs == 1
                && let Some(ft) = field(w)
            {
                let ty = self.t.inst(&ft, ta);
                let x = self.expr(cx, &m.args[0]);
                self.unify(cx, span, x.ty, ty);
                return Val { ..v };
            }
        }
        self.std_method(cx, m, name, v)
    }

    /// A trait's function for the type of `v`: by the type if it is known, else the only one of
    /// that name for `Obj`.
    fn trait_method(&mut self, v: &Val, name: &str, nargs: usize) -> Option<usize> {
        let key = match self.t.head(v.ty) {
            Some((n, _)) if n.starts_with("rust:") => return None,
            Some((n, _)) => {
                let last = n.rsplit('.').next().unwrap_or(&n).to_string();
                format!("{last}::{name}")
            }
            None => format!("Obj::{name}"),
        };
        let i = self.methods.get(&key).copied().or_else(|| {
            // An extension of a lean-types item, by the item's path.
            let i = (*self.by_name.get(name)?)?;
            let f = &self.src.fns[i];
            let (n, _) = self.t.head(v.ty)?;
            let last = n.rsplit('.').next().unwrap_or(&n).to_string();
            let t = super::scan::type_path(f.self_ty.as_ref()?)?;
            (t.rsplit("::").next() == Some(&last)).then_some(i)
        })?;
        let f = &self.src.fns[i];
        (f.sig.inputs.len() == nargs + 1 && f.sig.receiver().is_some()).then_some(i)
    }

    /// The standard library's methods, and lean-obj's containers'.
    fn std_method(&mut self, cx: &mut Cx, m: &syn::ExprMethodCall, name: &str, v: Val) -> Val {
        let nargs = m.args.len();
        let span = m.method.span();
        let head = self.t.head(v.ty);
        let h = head.as_ref().map(|(n, _)| n.to_string()).unwrap_or_default();
        let a0 = head.as_ref().and_then(|(_, a)| a.first().copied());
        let opt = matches!(h.as_str(), "rust:Option" | "rust:Result");
        let seq = matches!(h.as_str(), "rust:seq" | "Array" | "List");
        let arg = |k: usize| &m.args[k];
        // Lean's own closures.
        if matches!(name, "apply" | "apply1" | "apply2" | "apply3" | "apply4") {
            let mut xs = Vec::new();
            for a in &m.args {
                xs.push(self.expr(cx, a));
            }
            let tys: Vec<V> = if name == "apply" {
                match xs.first() {
                    Some(x) if !x.parts.is_empty() => x.parts.iter().map(|p| p.ty).collect(),
                    _ => return self.unknown(),
                }
            } else {
                xs.iter().map(|x| x.ty).collect()
            };
            return self.apply_lean(cx, v.ty, &tys, span);
        }
        if name == "get" && nargs == 0 {
            return match h.as_str() {
                "Task" | "Thunk" => self.val(a0.expect("its type")),
                "Option" => {
                    let x = Val {
                        ty: a0.expect("its type"),
                        ..v
                    };
                    self.some(x)
                }
                _ => v,
            };
        }
        if opt {
            let x = Val {
                ty: a0.expect("its type"),
                ..v.clone()
            };
            match (name, nargs) {
                ("map" | "map_ok" | "and_then" | "is_some_and" | "is_ok_and" | "inspect", 1) => {
                    let r = self.closure(cx, arg(0), &[x]);
                    return match name {
                        "map" if h == "rust:Option" => {
                            let t = self.t.con("rust:Option", vec![r]);
                            self.val(t)
                        }
                        "map" | "map_ok" => {
                            let e = head.expect("a Result").1[1];
                            let t = self.t.con("rust:Result", vec![r, e]);
                            self.val(t)
                        }
                        "and_then" => self.val(r),
                        _ => self.unknown(),
                    };
                }
                ("map_or" | "map_or_else", 2) => {
                    let d = if name == "map_or" {
                        self.expr(cx, arg(0)).ty
                    } else {
                        self.closure(cx, arg(0), &[])
                    };
                    let r = self.closure(cx, arg(1), &[x]);
                    self.unify(cx, span, d, r);
                    return self.val(r);
                }
                ("unwrap_or", 1) => {
                    let d = self.expr(cx, arg(0));
                    self.unify(cx, span, x.ty, d.ty);
                    return Val { ..x };
                }
                ("unwrap_or_else", 1) => {
                    if let syn::Expr::Closure(c) = arg(0)
                        && ends(&c.body)
                    {
                        self.closure(cx, arg(0), &[]);
                        return x;
                    }
                    let r = self.closure(cx, arg(0), &[]);
                    self.unify(cx, span, x.ty, r);
                    return x;
                }
                ("unwrap_or_default" | "unwrap_unchecked", 0) => return x,
                ("ok_or" | "ok_or_else", 1) => {
                    let e = if name == "ok_or" {
                        self.expr(cx, arg(0)).ty
                    } else {
                        self.closure(cx, arg(0), &[])
                    };
                    let t = self.t.con("rust:Result", vec![x.ty, e]);
                    return Val { ty: t, ..v };
                }
                ("ok", 0) => return self.some(x),
                ("map_err", 1) => {
                    let e = head.expect("a Result").1;
                    let y = self.val(*e.last().expect("its type"));
                    let r = self.closure(cx, arg(0), &[y]);
                    let t = self.t.con("rust:Result", vec![x.ty, r]);
                    return Val { ty: t, ..v };
                }
                ("err", 0) if h == "rust:Result" => {
                    let y = self.val(head.expect("a Result").1[1]);
                    return self.some(y);
                }
                ("filter" | "is_none_or", 1) => {
                    self.closure(cx, arg(0), &[x]);
                    return v;
                }
                ("take" | "as_deref" | "as_deref_mut" | "to_owned", 0) => return v,
                ("replace" | "insert" | "get_or_insert", 1) => {
                    let y = self.expr(cx, arg(0));
                    self.unify(cx, span, x.ty, y.ty);
                    return if name == "replace" { v } else { x };
                }
                ("iter" | "into_iter", 0) => {
                    let t = self.t.con("rust:seq", vec![x.ty]);
                    return self.val(t);
                }
                ("zip", 1) => {
                    let y = self.expr(cx, arg(0));
                    let yt = self.option(&y).unwrap_or(y.ty);
                    let t = self.t.con("rust:tuple", vec![x.ty, yt]);
                    let o = self.val(t);
                    return self.some(o);
                }
                ("transpose" | "flatten", 0) => return self.unknown(),
                _ => {}
            }
        }
        if seq {
            let e = a0.expect("its type");
            let x = self.val(e);
            match (name, nargs) {
                ("map", 1) => {
                    let r = self.closure(cx, arg(0), &[x]);
                    let t = self.t.con("rust:seq", vec![r]);
                    return self.val(t);
                }
                ("filter_map" | "map_while" | "find_map" | "flat_map", 1) => {
                    let r = self.closure(cx, arg(0), &[x]);
                    let rv = self.val(r);
                    if name == "find_map" {
                        return rv;
                    }
                    let t = match self.option(&rv).or_else(|| self.elem(r)) {
                        Some(t) => self.t.con("rust:seq", vec![t]),
                        None => {
                            let u = self.t.fresh();
                            self.t.con("rust:seq", vec![u])
                        }
                    };
                    return self.val(t);
                }
                ("for_each" | "any" | "all" | "position" | "count", 1) => {
                    self.closure(cx, arg(0), &[x]);
                    return self.unknown();
                }
                ("filter" | "take_while" | "skip_while" | "retain" | "inspect", 1) => {
                    self.closure(cx, arg(0), &[x]);
                    return v;
                }
                ("find" | "rfind" | "max_by_key" | "min_by_key", 1) => {
                    self.closure(cx, arg(0), &[x.clone()]);
                    return self.some(x);
                }
                ("fold", 2) => {
                    let i = self.expr(cx, arg(0));
                    let r = self.closure(cx, arg(1), &[i.clone(), x]);
                    self.unify(cx, span, i.ty, r);
                    return self.val(r);
                }
                ("enumerate", 0) => {
                    let n = self.t.fresh();
                    let p = self.t.con("rust:tuple", vec![n, e]);
                    let t = self.t.con("rust:seq", vec![p]);
                    return self.val(t);
                }
                ("zip", 1) => {
                    let y = self.expr(cx, arg(0));
                    let yt = self.elem(y.ty).unwrap_or_else(|| self.t.fresh());
                    let p = self.t.con("rust:tuple", vec![e, yt]);
                    let t = self.t.con("rust:seq", vec![p]);
                    return self.val(t);
                }
                ("first" | "last" | "next" | "next_back" | "pop" | "peek" | "min" | "max"
                    | "pop_front" | "pop_back", 0) =>
                {
                    return self.some(x);
                }
                ("get" | "nth" | "get_mut", 1) => {
                    self.expr(cx, arg(0));
                    return self.some(x);
                }
                ("push" | "push_back" | "push_front" | "cons", 1) => {
                    let y = self.expr(cx, arg(0));
                    self.unify(cx, span, e, y.ty);
                    return v;
                }
                ("extend" | "append" | "chain", 1) => {
                    let y = self.expr(cx, arg(0));
                    if let Some(t) = self.elem(y.ty) {
                        self.unify(cx, span, e, t);
                    }
                    return v;
                }
                ("set", 2) => {
                    self.expr(cx, arg(0));
                    let y = self.expr(cx, arg(1));
                    self.unify(cx, span, e, y.ty);
                    return v;
                }
                ("insert", 2) if h == "rust:seq" => {
                    self.expr(cx, arg(0));
                    let y = self.expr(cx, arg(1));
                    self.unify(cx, span, e, y.ty);
                    return self.unknown();
                }
                ("take" | "skip" | "truncate", 1) => {
                    self.expr(cx, arg(0));
                    return v;
                }
                ("remove" | "swap_remove", 1) if h == "rust:seq" => {
                    self.expr(cx, arg(0));
                    return x;
                }
                ("concat" | "join" | "len" | "is_empty" | "contains", _) => {
                    for a in &m.args {
                        self.expr(cx, a);
                    }
                    return self.unknown();
                }
                _ => {}
            }
        }
        if h == "Prod" && nargs == 0 {
            let a = &head.as_ref().expect("a pair").1;
            match name {
                "fst" if a.len() == 2 => return self.val(a[0]),
                "snd" if a.len() == 2 => return self.val(a[1]),
                _ => {}
            }
        }
        if h == "rust:args" {
            // Every argument as one sequence: their types differ.
            let n = self.t.push(Node::Any);
            if matches!(name, "iter" | "into_iter" | "clone" | "to_vec") {
                if name == "clone" || name == "to_vec" {
                    return v;
                }
                let t = self.t.con("rust:seq", vec![n]);
                return self.val(t);
            }
            for a in &m.args {
                self.expr(cx, a);
            }
            return self.unknown();
        }
        if name == "then" && nargs == 1 {
            let r = self.closure(cx, arg(0), &[]);
            let t = self.t.con("rust:Option", vec![r]);
            return self.val(t);
        }
        if name == "then_some" && nargs == 1 {
            let r = self.expr(cx, arg(0));
            return self.some(r);
        }
        if SAME.contains(&name) {
            for a in &m.args {
                self.expr(cx, a);
            }
            return v;
        }
        if name == "with" && nargs == 1 {
            let r = self.closure(cx, arg(0), &[v]);
            return self.val(r);
        }
        for a in &m.args {
            self.expr(cx, a);
        }
        self.unknown()
    }
}

/// The variable `n`.
fn var(cx: &Cx, n: &str) -> Option<Val> {
    cx.scopes.iter().rev().find_map(|s| s.get(n)).cloned()
}

fn tags(eq: bool, v: Vec<u32>) -> Tags {
    if eq {
        Tags {
            only: Some(v),
            not: Vec::new(),
        }
    } else {
        Tags { only: None, not: v }
    }
}

fn say(i: Idx) -> String {
    match i {
        Idx::Lit(n) => n.to_string(),
        _ => "…".into(),
    }
}

/// `field(x, 3)`: a call as a report says it, its numbers kept.
fn call_text(
    name: &str,
    args: &syn::punctuated::Punctuated<syn::Expr, syn::Token![,]>,
) -> String {
    let a: Vec<String> = args
        .iter()
        .map(|a| lit_of(a).map_or("…".into(), |n| n.to_string()))
        .collect();
    format!("{name}({})", a.join(", "))
}

fn path_segs(p: &syn::Path) -> Vec<String> {
    let mut v: Vec<String> = p
        .segments
        .iter()
        .map(|s| s.ident.to_string().trim_start_matches("r#").to_string())
        .collect();
    if p.leading_colon.is_some() {
        v.insert(0, String::new());
    }
    v
}

fn matches_args(i: syn::parse::ParseStream) -> syn::Result<(syn::Expr, syn::Pat)> {
    let e: syn::Expr = i.parse()?;
    i.parse::<syn::Token![,]>()?;
    let p = syn::Pat::parse_multi_with_leading_vert(i)?;
    if i.peek(syn::Token![if]) {
        i.parse::<syn::Token![if]>()?;
        i.parse::<syn::Expr>()?;
    }
    let _: Option<syn::Token![,]> = i.parse()?;
    Ok((e, p))
}
