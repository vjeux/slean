//! spec 036 FR12: [`super::infer`]'s reading of Rust: types, functions and patterns.

use super::infer::*;
use super::facts::Pass;
use super::scan::Body;
use super::unify::{Node, V};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use syn::spanned::Spanned;

fn segs(p: &syn::Path) -> Vec<String> {
    let mut v: Vec<String> = p
        .segments
        .iter()
        .map(|s| {
            let s = s.ident.to_string();
            s.strip_prefix("r#").map(String::from).unwrap_or(s)
        })
        .collect();
    if p.leading_colon.is_some() {
        v.insert(0, String::new());
    }
    v
}

fn type_args(s: &syn::PathSegment) -> Vec<&syn::Type> {
    match &s.arguments {
        syn::PathArguments::AngleBracketed(a) => a
            .args
            .iter()
            .filter_map(|x| match x {
                syn::GenericArgument::Type(t) => Some(t),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

impl<'a> Infer<'a> {
    /// The full path `p` names in `cx`, its function's own `use` items first.
    pub(super) fn resolve(&self, cx: &Cx, p: &[String]) -> Option<String> {
        let first = p.first()?;
        for u in cx.uses.iter().rev() {
            if let Some(t) = u.get(first) {
                let mut v = t.clone();
                v.extend(p[1..].iter().cloned());
                return self.src.resolve(&cx.module, &v);
            }
        }
        self.src.resolve(&cx.module, p).or_else(|| {
            cx.globs.iter().find_map(|g| {
                let mut v = g.clone();
                v.extend(p.iter().cloned());
                self.src.resolve(&cx.module, &v)
            })
        })
    }

    /// What `p` was written as where it is imported (`std::option::Option`), if it names nothing
    /// of the workspace.
    fn written(&self, cx: &Cx, p: &[String]) -> String {
        let mut v = p.to_vec();
        if let Some(t) = cx
            .uses
            .iter()
            .rev()
            .find_map(|u| u.get(&p[0]))
            .or_else(|| self.src.modules.get(&*cx.module)?.uses.get(&p[0]))
        {
            v = t.iter().cloned().chain(p[1..].iter().cloned()).collect();
        }
        v.join("::")
    }

    pub(super) fn rust_ty(&mut self, cx: &mut Cx, t: &syn::Type) -> V {
        match t {
            syn::Type::Reference(r) => self.rust_ty(cx, &r.elem),
            syn::Type::Paren(r) => self.rust_ty(cx, &r.elem),
            syn::Type::Group(r) => self.rust_ty(cx, &r.elem),
            syn::Type::Slice(s) => {
                let e = self.rust_ty(cx, &s.elem);
                self.t.con("rust:seq", vec![e])
            }
            syn::Type::Array(s) => {
                let e = self.rust_ty(cx, &s.elem);
                self.t.con("rust:seq", vec![e])
            }
            syn::Type::Tuple(s) => {
                let a = s.elems.iter().map(|e| self.rust_ty(cx, e)).collect();
                self.t.con("rust:tuple", a)
            }
            syn::Type::ImplTrait(i) => self.bounds(cx, i.bounds.iter()),
            syn::Type::TraitObject(i) => self.bounds(cx, i.bounds.iter()),
            syn::Type::FnPtr(f) => {
                let mut a: Vec<V> = f.inputs.iter().map(|x| self.rust_ty(cx, &x.ty)).collect();
                let r = self.ret_ty(cx, &f.output);
                a.push(r);
                self.t.con("rust:fn", a)
            }
            syn::Type::Path(p) if p.qself.is_none() => self.path_ty(cx, &p.path),
            _ => self.t.fresh(),
        }
    }

    fn ret_ty(&mut self, cx: &mut Cx, r: &syn::ReturnType) -> V {
        match r {
            syn::ReturnType::Default => self.t.con("rust:tuple", vec![]),
            syn::ReturnType::Type(_, t) => self.rust_ty(cx, t),
        }
    }

    fn bounds<'b>(
        &mut self,
        cx: &mut Cx,
        b: impl Iterator<Item = &'b syn::TypeParamBound>,
    ) -> V {
        for b in b {
            let syn::TypeParamBound::Trait(t) = b else {
                continue;
            };
            let Some(s) = t.path.segments.last() else {
                continue;
            };
            let n = s.ident.to_string();
            match (&s.arguments, n.as_str()) {
                (syn::PathArguments::Parenthesized(p), "Fn" | "FnMut" | "FnOnce") => {
                    let mut a: Vec<V> = p.inputs.iter().map(|x| self.rust_ty(cx, &x.ty)).collect();
                    let r = self.ret_ty(cx, &p.output);
                    a.push(r);
                    return self.t.con("rust:fn", a);
                }
                (
                    syn::PathArguments::AngleBracketed(g),
                    "Iterator" | "IntoIterator" | "ExactSizeIterator" | "DoubleEndedIterator",
                ) => {
                    for x in &g.args {
                        if let syn::GenericArgument::AssocType(a) = x
                            && a.ident == "Item"
                        {
                            let e = self.rust_ty(cx, &a.ty);
                            return self.t.con("rust:seq", vec![e]);
                        }
                    }
                }
                _ => {}
            }
        }
        self.t.fresh()
    }

    fn path_ty(&mut self, cx: &mut Cx, p: &syn::Path) -> V {
        let Some(last) = p.segments.last() else {
            return self.t.fresh();
        };
        let name = last.ident.to_string();
        let sg = segs(p);
        if sg.len() == 1 {
            if name == "Self" {
                return cx.self_ty.unwrap_or_else(|| self.t.fresh());
            }
            if let Some(&v) = cx.generics.get(&name) {
                return v;
            }
        }
        let full = self.resolve(cx, &sg);
        if let Some(full) = &full {
            if let Some(it) = self.src.lean_items.get(full) {
                let lean = it.lean.clone();
                let args: Vec<V> = type_args(last).iter().map(|t| self.rust_ty(cx, t)).collect();
                return self.lean_ty(&lean, args);
            }
            if let Some((m, gs, ty)) = self.src.aliases.get(full) {
                let args: Vec<V> = type_args(last).iter().map(|t| self.rust_ty(cx, t)).collect();
                if cx.depth > 20 {
                    return self.t.fresh();
                }
                // The containers lean-types names itself (`Option<T> = Lean<kinds::Option<T>>`).
                if let Some(n) = full.strip_prefix("lean_types::containers::") {
                    return match n {
                        "Boxed" => args.first().copied().unwrap_or_else(|| self.t.fresh()),
                        n => self.lean_ty(&n.to_string(), args),
                    };
                }
                let gens = gs
                    .iter()
                    .enumerate()
                    .map(|(i, g)| {
                        let v = args.get(i).copied().unwrap_or_else(|| self.t.fresh());
                        (g.clone(), v)
                    })
                    .collect();
                let (m, ty) = (m.clone(), ty.clone());
                let module = std::mem::replace(&mut cx.module, m);
                let saved = std::mem::replace(&mut cx.generics, gens);
                let uses = std::mem::take(&mut cx.uses);
                cx.depth += 1;
                let v = self.rust_ty(cx, &ty);
                cx.depth -= 1;
                (cx.module, cx.generics, cx.uses) = (module, saved, uses);
                return v;
            }
            if self.src.structs.contains_key(full) || self.src.enums.contains_key(full) {
                let args: Vec<V> = type_args(last).iter().map(|t| self.rust_ty(cx, t)).collect();
                return self.t.con(&format!("rust:S:{full}"), args);
            }
        }
        let ta = type_args(last);
        let args: Vec<V> = ta.iter().map(|t| self.rust_ty(cx, t)).collect();
        let arg = |s: &mut Self, i: usize| args.get(i).copied().unwrap_or_else(|| s.t.fresh());
        let lean = full.as_deref().is_some_and(|f| f.starts_with("lean_types::"))
            || self.written(cx, &sg).contains("lean_types");
        match name.as_str() {
            "Obj" | "Closure" => self.t.fresh(),
            "Ctor" | "CtorMut" | "CtorInit" => {
                let v = self.t.fresh();
                self.t.con("rust:ctor", vec![v])
            }
            "Nat" | "Int" | "ByteArray" | "FloatArray" => self.t.con(&name, vec![]),
            "LString" => self.t.con("String", vec![]),
            "LByteArray" => self.t.con("ByteArray", vec![]),
            "LFloatArray" => self.t.con("FloatArray", vec![]),
            "LArray" | "Array" | "ArrayMut" => {
                let a = arg(self, 0);
                self.t.con("Array", vec![a])
            }
            "List" | "Prod" | "Except" | "Thunk" | "Task" => {
                let n = if name == "Prod" || name == "Except" { 2 } else { 1 };
                let a = (0..n).map(|i| arg(self, i)).collect();
                self.t.con(&name, a)
            }
            "LThunk" | "LTask" => {
                let a = arg(self, 0);
                self.t.con(&name[1..], vec![a])
            }
            "PUnit" => self.t.con("PUnit", vec![]),
            "Option" if lean => {
                let a = arg(self, 0);
                self.t.con("Option", vec![a])
            }
            "Option" => {
                let a = arg(self, 0);
                self.t.con("rust:Option", vec![a])
            }
            "Result" => {
                let a = (0..2).map(|i| arg(self, i)).collect();
                self.t.con("rust:Result", a)
            }
            "Vec" | "VecDeque" | "SmallVec" | "BinaryHeap" | "HashSet" | "BTreeSet" => {
                let a = arg(self, 0);
                self.t.con("rust:seq", vec![a])
            }
            // Holders of one value, read through `get` or `*`.
            "Box" | "Rc" | "Arc" | "Cow" | "Shared" | "Persistent" | "PersistentCell"
            | "LeanLazy" | "LeanStatic" | "OnceLock" | "OnceCell" | "Boxed" | "RefCell"
            | "Cell" | "Mutex" | "ManuallyDrop" | "Global" => arg(self, 0),
            _ => self.t.fresh(),
        }
    }

    /// The type of the Lean type `n`, by its runtime representation.
    pub(super) fn lean_ty(&mut self, n: &str, args: Vec<V>) -> V {
        let Some(f) = self.facts.types.get(n) else {
            // A type this version does not have: what is built or read as one is an error.
            return self.t.con(n, args);
        };
        let args: Vec<V> = if args.len() == f.params as usize {
            args
        } else {
            (0..f.params).map(|_| self.t.fresh()).collect()
        };
        if matches!(n, "Bool" | "Decidable") {
            return self.t.con("Bool", vec![]);
        }
        match &f.trivial {
            Some(t) => {
                let t = t.clone();
                self.t.inst(&t, &args)
            }
            None => self.t.con(n, args),
        }
    }

    // ----- Functions.

    pub(super) fn cx(&mut self, i: usize) -> Cx {
        let f = &self.src.fns[i];
        let ret = self.t.fresh();
        Cx {
            module: f.module.clone(),
            file: f.file.clone(),
            func: f.path.replace("::<", "::").replace(">::", "::"),
            scopes: vec![HashMap::new()],
            uses: Vec::new(),
            globs: Vec::new(),
            tags: Vec::new(),
            generics: HashMap::new(),
            self_ty: None,
            ret,
            cons: Vec::new(),
            depth: 0,
            at: None,
        }
    }

    /// Infers function `i`, unless it is being inferred.
    pub(super) fn function(&mut self, i: usize) {
        if self.state[i] != State::New {
            return;
        }
        self.state[i] = State::Running;
        let src = self.src;
        let f = &src.fns[i];
        let mut cx = self.cx(i);
        for g in &f.impl_generics {
            let v = self.t.fresh();
            cx.generics.insert(g.clone(), v);
        }
        let mut callable = Vec::new();
        for p in f.sig.generics.type_params() {
            let v = self.t.fresh();
            cx.generics.insert(p.ident.to_string(), v);
            callable.push((v, &p.bounds));
        }
        for (v, b) in callable {
            let t = self.bounds(&mut cx, b.iter());
            let _ = self.t.unify(v, t);
        }
        if let Some(w) = &f.sig.generics.where_clause {
            for p in &w.predicates {
                if let syn::WherePredicate::Type(t) = p {
                    let v = self.rust_ty(&mut cx, &t.bounded_ty);
                    let b = self.bounds(&mut cx, t.bounds.iter());
                    let _ = self.t.unify(v, b);
                }
            }
        }
        if let Some(t) = &f.self_ty {
            let v = self.rust_ty(&mut cx, t);
            cx.self_ty = Some(v);
        }
        cx.ret = self.ret_ty(&mut cx, &f.sig.output);
        // The parameters: their Rust types, and the Lean declaration's.
        let mut params = Vec::new();
        let mut pats = Vec::new();
        for a in &f.sig.inputs {
            match a {
                syn::FnArg::Receiver(_) => {
                    let v = cx.self_ty.unwrap_or_else(|| self.t.fresh());
                    params.push(v);
                    pats.push(None);
                }
                syn::FnArg::Typed(t) => {
                    params.push(self.rust_ty(&mut cx, &t.ty));
                    pats.push(Some(t));
                }
            }
        }
        for a in &f.lean {
            self.lean_sig(&mut cx, a, f, &params);
        }
        if let Some((sym, _)) = &f.import
            && let Some(n) = self.symbol(sym)
        {
            let a = lean_abi::ExportArgs {
                lean: n,
                ..Default::default()
            };
            self.lean_sig(&mut cx, &a, f, &params);
        }
        for (k, (v, p)) in params.iter().zip(&pats).enumerate() {
            let mut x = self.val(*v);
            x.lit = Idx::Arg(k as u32);
            match p {
                Some(p) => self.pattern(&mut cx, &p.pat, x),
                None => {
                    cx.scopes[0].insert("self".into(), x);
                }
            }
        }
        match &f.body {
            Body::None => {}
            Body::Block(b) => {
                let v = self.block(&mut cx, b);
                if !super::expr::diverges(b) {
                    let (r, s) = (cx.ret, v.ty);
                    self.unify(&cx, f.sig.ident.span(), r, s);
                }
            }
            Body::Expr(e) => {
                let v = self.expr(&mut cx, e);
                let (r, s) = (cx.ret, v.ty);
                self.unify(&cx, e.span(), r, s);
            }
        }
        // What the types say of the positional code, and what is left for the callers to say.
        let mut cons = std::mem::take(&mut cx.cons);
        self.settle(&mut cons, Some(&f.path));
        let mut reach = HashSet::new();
        for &p in params.iter().chain([&cx.ret]) {
            self.t.free_vars(p, &mut reach, 0);
        }
        // A variable the callers can reach through another's constraint (`field(o, i)`'s result).
        let mut kept = Vec::new();
        let mut seen: HashSet<(SiteId, V, String)> = HashSet::new();
        loop {
            let before = kept.len();
            let mut left = Vec::new();
            for c in cons {
                let r = self.t.root(c.obj);
                let open = matches!(self.t.node(r), Node::Free);
                if self.t.is_global(r) && open {
                    self.global_cons.push(c);
                    continue;
                }
                let through = matches!(
                    c.what,
                    What::Field { idx: Idx::Arg(_), .. }
                        | What::Scalar { off: Idx::Arg(_), .. }
                        | What::USize { idx: Idx::Arg(_) }
                        | What::Build { tag: Idx::Arg(_), .. }
                        | What::Tag(Idx::Arg(_))
                        | What::Boxed(Idx::Arg(_))
                        | What::Enum(Idx::Arg(_))
                );
                if through || reach.contains(&r) {
                    match &c.what {
                        What::Field { out, .. } | What::Scalar { out, .. } => {
                            self.t.free_vars(*out, &mut reach, 0)
                        }
                        What::Build { args: Some(a), .. } => a
                            .iter()
                            .for_each(|&x| self.t.free_vars(x, &mut reach, 0)),
                        _ => {}
                    }
                    let key = (c.site, r, format!("{:?} {:?}", c.tags, c.what));
                    if seen.insert(key) && kept.len() < 600 {
                        kept.push(c);
                    }
                } else {
                    left.push(c);
                }
            }
            cons = left;
            if kept.len() == before || cons.is_empty() {
                break;
            }
        }
        for c in cons {
            if !matches!(c.what, What::Hint(_)) {
                self.found[c.site].open = true;
            }
        }
        self.schemes[i] = Some(Scheme {
            params,
            ret: cx.ret,
            cons: kept,
        });
        self.state[i] = State::Done;
    }

    /// Gives `params` and the result the types the Lean declaration `a.lean` has.
    fn lean_sig(
        &mut self,
        cx: &mut Cx,
        a: &lean_abi::ExportArgs,
        f: &super::scan::FnDef,
        params: &[V],
    ) {
        let facts = self.facts;
        let Some(s) = facts.sigs.get(&a.lean) else {
            return;
        };
        let mut n = 0;
        for p in &s.params {
            n = n.max(type_params(&p.ty));
        }
        n = n.max(type_params(&s.result));
        let tv: Vec<V> = (0..n).map(|_| self.t.fresh()).collect();
        let span = f.sig.ident.span();
        if f.import.as_ref().is_some_and(|(_, pap)| *pap) {
            // A closure: the parameters it holds, erased ones too, then a function of the others.
            for (p, x) in params.iter().zip(&s.params) {
                let t = self.t.inst(&x.ty, &tv);
                self.unify(cx, span, *p, t);
            }
            let mut r = self.t.inst(&s.result, &tv);
            for x in s.params[params.len().min(s.params.len())..].iter().rev() {
                let a = self.t.inst(&x.ty, &tv);
                r = self.t.push(Node::Fun(a, r));
            }
            let ret = cx.ret;
            self.unify(cx, span, ret, r);
            return;
        }
        // The C positions the port takes, in order.
        let world = a.io || a.world;
        let mut given: Vec<usize> = (0..s.params.len())
            .filter(|i| !a.erased.contains(i))
            .collect();
        if world {
            given.pop();
        }
        let handle = f.sig.inputs.iter().any(|x| match x {
            syn::FnArg::Typed(t) => match &*t.ty {
                syn::Type::Reference(r) if r.mutability.is_some() => true,
                _ => false,
            },
            _ => false,
        });
        let import = f.import.is_some();
        if import {
            // The IR says what an import passes: every parameter but the erased ones and the world.
            given.retain(|&i| s.params[i].pass == Pass::Value);
        }
        if handle {
            // The monad's own parameters are the handle's.
            given.retain(|&i| !s.params[i].from_monad);
        }
        let mut taken = 0;
        for (k, x) in f.sig.inputs.iter().enumerate() {
            if let syn::FnArg::Typed(t) = x
                && let syn::Type::Reference(r) = &*t.ty
                && r.mutability.is_some()
            {
                continue;
            }
            let Some(&i) = given.get(taken) else { break };
            taken += 1;
            let t = self.t.inst(&s.params[i].ty, &tv);
            self.unify(cx, span, params[k], t);
        }
        // The result: a monad's `ε`/`σ`/`α` where the port returns them apart.
        let r = self.t.inst(&s.result, &tv);
        let ret = cx.ret;
        let (rh, sh) = (self.t.head(ret), self.t.head(r));
        let io = matches!(&sh, Some((n, _)) if matches!(&**n, "EST.Out" | "EStateM.Result"));
        match (rh, sh) {
            (Some((n, x)), Some((_, y))) if &*n == "rust:Result" && io && y.len() >= 2 => {
                let (e, a) = (y[0], y[y.len() - 1]);
                self.unify(cx, span, x[0], a);
                self.unify(cx, span, x[1], e);
            }
            (_, Some((_, y))) if io && (world || handle) => {
                let a = y[y.len() - 1];
                self.unify(cx, span, ret, a);
            }
            (Some((n, _)), _) if n.starts_with("rust:") => {}
            _ if handle => {}
            _ => self.unify(cx, span, ret, r),
        }
    }

    /// The Lean declaration a C symbol is (its boxed form's too).
    pub(super) fn symbol(&self, s: &str) -> Option<String> {
        self.symbols
            .get(s)
            .or_else(|| self.symbols.get(s.strip_suffix("___boxed")?))
            .cloned()
    }

    /// The type of the constant at path `full`.
    pub(super) fn constant(&mut self, cx: &mut Cx, full: &str) -> V {
        if let Some(&v) = self.slots.get(full) {
            return v;
        }
        let c = &self.src.consts[full];
        let module = std::mem::replace(&mut cx.module, c.module.clone());
        let v = self.rust_ty(cx, &c.ty);
        cx.module = module;
        self.t.make_global(v);
        self.slots.insert(full.to_string(), v);
        if let Some(s) = &c.symbol
            && let Some(n) = self.symbol(s)
            && let Some(f) = self.facts.sigs.get(&n)
            && f.params.is_empty()
        {
            let t = self.t.inst(&f.result, &[]);
            let _ = self.t.unify(v, t);
        }
        if let Some(i) = c.init {
            self.function(i);
            if let Some(s) = &self.schemes[i] {
                let r = s.ret;
                let _ = self.t.unify(v, r);
            }
        }
        v
    }

    /// The type of `v` where only some constructors are left (`return r` once `r` is an error):
    /// a type parameter none of them holds can be another.
    pub(super) fn narrowed(&mut self, cx: &Cx, v: Val) -> Val {
        let Some(tags) = self.tags_of(cx, v.vid) else {
            return v;
        };
        let Some((n, a)) = self.t.head(v.ty) else {
            return v;
        };
        let facts = self.facts;
        let Some(t) = facts.types.get(&*n) else {
            return v;
        };
        let mut held = vec![false; a.len()];
        let mut left = 0;
        for k in t.ctors.iter().filter(|k| tags.allows(k.tag)) {
            left += 1;
            k.fields.iter().for_each(|f| mark(&f.ty, &mut held));
        }
        if left == t.ctors.len() || held.iter().all(|h| *h) {
            return v;
        }
        let a: Vec<V> = a
            .iter()
            .zip(held)
            .map(|(&x, h)| if h { x } else { self.t.fresh() })
            .collect();
        let ty = self.t.con(&n, a);
        Val { ty, ..v }
    }

    /// The type of a call of function `i` with arguments `args`.
    pub(super) fn call_fn(
        &mut self,
        cx: &mut Cx,
        i: usize,
        args: &[Val],
        span: proc_macro2::Span,
        what: &dyn Fn() -> String,
    ) -> Val {
        self.function(i);
        let Some(s) = self.schemes[i].as_ref() else {
            return self.unknown();
        };
        let mut map = HashMap::new();
        let (params, ret) = (s.params.clone(), s.ret);
        let cons = s.cons.clone();
        for (p, a) in params.iter().zip(args) {
            let p = self.t.copy(*p, &mut map);
            self.unify(cx, span, p, a.ty);
        }
        let ret = self.t.copy(ret, &mut map);
        let mut here = None;
        for mut c in cons {
            c.obj = self.t.copy(c.obj, &mut map);
            let mut mine = false;
            let mut lit = |x: &mut Idx| {
                if let Idx::Arg(k) = *x {
                    *x = args.get(k as usize).map_or(Idx::Unknown, |a| a.lit);
                    mine = true;
                }
            };
            match &mut c.what {
                What::Field { idx, .. } | What::USize { idx } => lit(idx),
                What::Scalar { off, .. } => lit(off),
                What::Build { tag, scalars, .. } => {
                    lit(tag);
                    lit(scalars);
                }
                What::Shape { objs, scalars } => {
                    lit(objs);
                    lit(scalars);
                }
                What::Tag(x) | What::Boxed(x) | What::Enum(x) => lit(x),
                What::Whole | What::Hint(_) => {}
            }
            match &mut c.what {
                What::Field { out, .. } | What::Scalar { out, .. } => {
                    *out = self.t.copy(*out, &mut map)
                }
                What::Build { args: Some(a), .. } => {
                    for x in a.iter_mut() {
                        *x = self.t.copy(*x, &mut map);
                    }
                }
                _ => {}
            }
            // A position the call writes is the call's.
            if mine {
                let id = match here {
                    Some(id) => id,
                    None => {
                        let id = self.site(cx, span, what());
                        here = Some(id);
                        id
                    }
                };
                c.site = id;
                if let Some(t) = args.first().map(|a| a.vid).and_then(|v| self.tags_of(cx, v)) {
                    c.tags = t;
                }
            }
            cx.cons.push(c);
        }
        // Early, so that later code knows what this call says.
        let mut cons = std::mem::take(&mut cx.cons);
        self.settle(&mut cons, None);
        cx.cons = cons;
        self.val(ret)
    }

    pub(super) fn tags_of(&self, cx: &Cx, vid: u32) -> Option<Tags> {
        let mut t: Option<Tags> = None;
        for (_, x) in cx.tags.iter().filter(|(v, _)| *v == vid) {
            let t = t.get_or_insert_with(Tags::default);
            if let Some(o) = &x.only {
                t.only = Some(match &t.only {
                    Some(p) => p.iter().copied().filter(|k| o.contains(k)).collect(),
                    None => o.clone(),
                });
            }
            t.not.extend(&x.not);
        }
        t
    }

    // ----- Patterns.

    /// Binds the names of `p` to the parts of `v`.
    pub(super) fn pattern(&mut self, cx: &mut Cx, p: &syn::Pat, v: Val) {
        match p {
            syn::Pat::Ident(i) => {
                if let Some((_, sub)) = &i.subpat {
                    self.pattern(cx, sub, v.clone());
                }
                let n = i.ident.to_string();
                let n = n.strip_prefix("r#").map(String::from).unwrap_or(n);
                // `None`, a constant: no binding.
                if n.starts_with(|c: char| c.is_uppercase()) {
                    return;
                }
                cx.scopes.last_mut().expect("a scope").insert(n, v);
            }
            syn::Pat::Type(t) => {
                let ty = self.rust_ty(cx, &t.ty);
                self.unify(cx, t.span(), ty, v.ty);
                self.pattern(cx, &t.pat, v);
            }
            syn::Pat::Reference(r) => self.pattern(cx, &r.pat, v),
            syn::Pat::Paren(r) => self.pattern(cx, &r.pat, v),
            syn::Pat::Guard(g) => self.pattern(cx, &g.pat, v),
            syn::Pat::Or(o) => {
                for c in &o.cases {
                    self.pattern(cx, c, v.clone());
                }
            }
            syn::Pat::Tuple(t) => {
                let n = t.elems.len();
                let rest = t.elems.iter().any(|e| matches!(e, syn::Pat::Rest(_)));
                let parts: Vec<Val> = if v.parts.len() == n {
                    v.parts
                } else {
                    let tys: Vec<V> = match self.t.head(v.ty) {
                        Some((k, a)) if &*k == "rust:tuple" && a.len() == n => a,
                        _ => {
                            let a: Vec<V> = (0..n).map(|_| self.t.fresh()).collect();
                            if !rest {
                                let c = self.t.con("rust:tuple", a.clone());
                                let _ = self.t.unify(v.ty, c);
                            }
                            a
                        }
                    };
                    tys.into_iter().map(|t| self.val(t)).collect()
                };
                for (e, x) in t.elems.iter().zip(parts) {
                    self.pattern(cx, e, x);
                }
            }
            syn::Pat::Slice(s) => {
                // `[a, b] = c.fields()`: each by its position; else a sequence's elements.
                let fields = match self.t.head(v.ty) {
                    Some((k, a)) if &*k == "rust:fields" => Some(a[0]),
                    _ => None,
                };
                let elem = match self.t.head(v.ty) {
                    Some((k, a)) if &*k == "rust:seq" => a[0],
                    _ => {
                        let e = self.t.fresh();
                        if fields.is_none() {
                            let c = self.t.con("rust:seq", vec![e]);
                            let _ = self.t.unify(v.ty, c);
                        }
                        e
                    }
                };
                for (k, e) in s.elems.iter().enumerate() {
                    if matches!(e, syn::Pat::Rest(_)) {
                        break;
                    }
                    let x = match fields {
                        Some(o) => {
                            let src = Val {
                                ty: o,
                                ..v.clone()
                            };
                            self.field(cx, &src, Idx::Lit(k as u32), e.span(), None)
                        }
                        None if v.parts.len() == s.elems.len() => v.parts[k].clone(),
                        None => self.val(elem),
                    };
                    self.pattern(cx, e, x);
                }
            }
            syn::Pat::TupleStruct(t) => {
                let sg = segs(&t.path);
                let tys = self.variant_parts(cx, &sg, v.ty, t.elems.len());
                for (k, e) in t.elems.iter().enumerate() {
                    let mut x = match tys.get(k) {
                        Some(&ty) => self.val(ty),
                        None => self.unknown(),
                    };
                    // `Some(c)` of `x.ctor()` is `x`.
                    if t.elems.len() == 1 {
                        x.vid = v.vid;
                        x.tag_of = v.tag_of;
                    }
                    self.pattern(cx, e, x);
                }
            }
            syn::Pat::Struct(s) => {
                let sg = segs(&s.path);
                for f in &s.fields {
                    let n = match &f.member {
                        syn::Member::Named(i) => i.to_string(),
                        syn::Member::Unnamed(i) => i.index.to_string(),
                    };
                    let ty = self.struct_field(cx, &sg, v.ty, n.trim_start_matches("r#"));
                    let x = self.val(ty);
                    self.pattern(cx, &f.pat, x);
                }
            }
            _ => {}
        }
    }

    /// The types of the parts of the variant or tuple struct `p` of a value of type `of`.
    pub(super) fn variant_parts(&mut self, cx: &mut Cx, p: &[String], of: V, n: usize) -> Vec<V> {
        let last = p.last().map(String::as_str).unwrap_or("");
        match (last, p.len()) {
            ("Some", _) => {
                let a = self.t.fresh();
                let c = self.t.con("rust:Option", vec![a]);
                let _ = self.t.unify(of, c);
                return vec![a];
            }
            ("Ok" | "Err", 1) => {
                let (a, e) = (self.t.fresh(), self.t.fresh());
                let c = self.t.con("rust:Result", vec![a, e]);
                let _ = self.t.unify(of, c);
                return vec![if last == "Ok" { a } else { e }];
            }
            _ => {}
        }
        let Some(full) = self.resolve_self(cx, p, of) else {
            return (0..n).map(|_| self.t.fresh()).collect();
        };
        (0..n)
            .map(|k| self.slot(cx, &full, &k.to_string()))
            .collect()
    }

    /// The path `p` names, `Self` standing for the type `of`.
    pub(super) fn resolve_self(&mut self, cx: &Cx, p: &[String], of: V) -> Option<String> {
        if p.first().is_some_and(|s| s == "Self") {
            let v = cx.self_ty.unwrap_or(of);
            let (n, _) = self.t.head(v)?;
            let base = n.strip_prefix("rust:S:")?.to_string();
            return Some(
                std::iter::once(base)
                    .chain(p[1..].iter().cloned())
                    .collect::<Vec<_>>()
                    .join("::"),
            );
        }
        self.resolve(cx, p)
    }

    /// The type of field `n` of the struct (or variant) at path `full`: one type for the whole
    /// program, but for a generic struct's.
    pub(super) fn slot(&mut self, cx: &mut Cx, full: &str, n: &str) -> V {
        let src = self.src;
        let (module, generics, ty): (Rc<str>, &[String], &syn::Type) =
            if let Some(s) = src.structs.get(full) {
                match s.fields.iter().find(|(f, _)| f == n) {
                    Some((_, t)) => (s.module.clone(), &s.generics, t),
                    None => return self.t.fresh(),
                }
            } else if let Some((e, v)) = full
                .rsplit_once("::")
                .and_then(|(e, v)| Some((src.enums.get(e)?, v)))
            {
                match e.variants.get(v).and_then(|f| f.iter().find(|(f, _)| f == n)) {
                    Some((_, t)) => (e.module.clone(), &e.generics, t),
                    None => return self.t.fresh(),
                }
            } else {
                return self.t.fresh();
            };
        let key = format!("{full}.{n}");
        if let Some(&v) = self.slots.get(&key) {
            return v;
        }
        let saved = (
            std::mem::replace(&mut cx.module, module),
            std::mem::take(&mut cx.generics),
            std::mem::take(&mut cx.uses),
        );
        for g in generics {
            let v = self.t.fresh();
            cx.generics.insert(g.clone(), v);
        }
        let v = self.rust_ty(cx, ty);
        (cx.module, cx.generics, cx.uses) = saved;
        if generics.is_empty() {
            self.t.make_global(v);
            self.slots.insert(key, v);
        }
        v
    }

    /// The type of field `n` of a value of type `of`, a struct `p` names if its type does not.
    pub(super) fn struct_field(&mut self, cx: &mut Cx, p: &[String], of: V, n: &str) -> V {
        if let Some((k, a)) = self.t.head(of) {
            if let Some(full) = k.strip_prefix("rust:S:")
                && self.src.structs.contains_key(full)
            {
                return self.slot(cx, full, n);
            }
            if &*k == "rust:tuple"
                && let Some(&v) = n.parse::<usize>().ok().and_then(|i| a.get(i))
            {
                return v;
            }
        }
        match (!p.is_empty())
            .then(|| self.resolve_self(cx, p, of))
            .flatten()
        {
            Some(full) => self.slot(cx, &full, n),
            None => self.t.fresh(),
        }
    }
}

/// Marks the type parameters `t` refers to.
fn mark(t: &super::ty::Term, held: &mut [bool]) {
    use super::ty::Term;
    match t {
        Term::Param(k) => {
            if let Some(h) = held.get_mut(*k as usize) {
                *h = true;
            }
        }
        Term::Con(_, a) => a.iter().for_each(|x| mark(x, held)),
        Term::Fun(a, r) => {
            mark(a, held);
            mark(r, held);
        }
        _ => {}
    }
}

/// How many type parameters `t` refers to.
fn type_params(t: &super::ty::Term) -> u32 {
    use super::ty::Term;
    match t {
        Term::Param(k) => k + 1,
        Term::Con(_, a) => a.iter().map(type_params).max().unwrap_or(0),
        Term::Fun(a, r) => type_params(a).max(type_params(r)),
        _ => 0,
    }
}
