//! `cargo xtask unsafe-report --check`'s catch check (spec 003 FR11): ported code catches a Lean
//! exception only through `lean_obj::except`'s combinators (`try_catch`, `try_catch_runtime`,
//! `catch_internal_id`, `try_finally`), never by matching every error, which would also catch the
//! interrupts and the heartbeat and recursion-depth errors that Lean's `Core.tryCatch` lets
//! through.
//!
//! The check parses slean-lean's and slean-lake's sources (not `src/gen/`, not tests) with syn and
//! finds the catches of a Lean computation's `Result` (`Result<_, Lean.Exception>`):
//! - a match arm that matches every error (`Err(_)`, `Err(e)`, `_` after `Ok` arms) and does not
//!   re-raise it (`Err(e) => Err(e)`, `return Err(e.into())`, `est_out(Err(e))`, through a
//!   handler that passes interrupts and runtime exceptions on unchanged, such as
//!   `prepend_error(e, msg)`), unless an earlier arm re-raises interrupts and runtime exceptions
//!   (a hand-written `tryCatch`: `Err(e) if is_interrupt(&e) || is_runtime(&e) => Err(e)`), or an
//!   `if` on the error re-raises the errors it does not select; a guarded arm that looks at the
//!   error catches only what its guard selects;
//! - `if let Err(..)` that does not re-raise, `if let Ok(..)`, `while let`, `let .. else`, and
//!   `matches!(.., Ok(..))`;
//! - `.ok()`, `.err()`, `.is_ok()`, `.is_err()`, and `unwrap_or*`, `map_or*`, `or`, `or_else` on a
//!   Lean computation's `Result`, and `let _ =` of one.
//!
//! An error stored for the code after (`err = Some(e)`) is not caught, nor is a `Result` a test
//! only looks at (`r.is_err()`) when the function uses it after, nor a `Result` a function or
//! closure is handed as a parameter (`withTraceNode`'s message function): its computation ran,
//! and was caught or not, elsewhere. In a function that returns the exception to throw
//! (`fn error(..) -> Exception`), the error itself is re-raised.
//!
//! A `Result`'s type comes from the signatures of the functions it is the value of (the Lean
//! crates' functions, `import!` declarations included, by name and arity; their return types
//! through `use`s and type aliases; a type parameter from the closure that returns it), the types
//! of locals, and the closures they call. One whose type is not known is taken for a Lean
//! computation's where only a `Result` can be (a pattern on `Ok`/`Err`, `.ok()`), and not for
//! `unwrap_or*` (`Option` has those too). A site whose `Result` is not a Lean computation's (an
//! `IO` or parse error) says so with `// not a Lean exception` on its line or the line before, or
//! on its scrutinee's; one whose Lean code catches every exception too, through a combinator of
//! `EIO` (`toBaseIO`, `catchExceptions`, `MonadAlwaysExcept`), says
//! `// Lean catches every exception here` and names it.

use proc_macro2::{Delimiter, Spacing, TokenStream, TokenTree};
use rayon::prelude::*;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Block, Expr, Pat, Stmt};

/// The crates whose code is checked: ported code that runs in Lean's monads.
const CHECKED: &[&str] = &["slean-lean", "slean-reuse", "slean-lake"];
/// The crates whose signatures say which calls return a Lean computation's `Result`.
const INDEXED: &[&str] = &[
    "slean-lean",
    "slean-reuse",
    "slean-lake",
    "slean-init",
    "lean-types",
    "lean-obj",
    "slean-rt",
    "slean-kernel-lean",
    "slean-leanobj",
];
/// The comment that says a site's `Result` is not a Lean computation's.
pub const MARK: &str = "not a Lean exception";
/// The comment that says the Lean code a site ports catches every exception there too, through a
/// combinator of `EIO`'s (`EIO.toBaseIO`, `EIO.catchExceptions`, `MonadAlwaysExcept`'s
/// `tryCatch`), and names it.
pub const MARK_ALL: &str = "Lean catches every exception here";

/// What an expression is, as far as the check is concerned.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// A Lean computation's `Result`.
    Lean,
    /// Anything else: another `Result`, or no `Result`.
    Other,
    /// Not known.
    Unknown,
    /// It does not return (`return`, `panic!`).
    Never,
}

impl Kind {
    /// The kind of a value that is one of `self` and `o` (the branches of an `if`): one known
    /// branch decides.
    fn join(self, o: Kind) -> Kind {
        match (self, o) {
            (Kind::Never, k) | (k, Kind::Never) => k,
            (Kind::Lean, _) | (_, Kind::Lean) => Kind::Lean,
            (Kind::Other, _) | (_, Kind::Other) => Kind::Other,
            _ => Kind::Unknown,
        }
    }

    /// The kind of a call that is one of `kinds` (the functions of its name): they must agree.
    fn agree(kinds: impl Iterator<Item = Kind>) -> Kind {
        let mut out = None;
        for k in kinds {
            out = match out {
                None => Some(k),
                Some(o) if o == k => Some(o),
                Some(_) => return Kind::Unknown,
            };
        }
        out.unwrap_or(Kind::Other)
    }

    /// Whether a site on a value of this kind can catch a Lean exception.
    fn catchable(self) -> bool {
        matches!(self, Kind::Lean | Kind::Unknown)
    }
}

/// A type, as far as the check is concerned (references looked through).
#[derive(Clone, Debug)]
enum Ty {
    /// A path type: its segments and its last segment's type arguments.
    Path(Vec<String>, Vec<Ty>),
    /// A closure or function (`impl FnOnce(..) -> T`, `dyn FnMut(..) -> T`, `fn(..) -> T`): its
    /// output.
    Callable(Box<Ty>),
    Other,
}

/// The canonical path of `Lean.Exception`.
const LEAN_EXCEPTION: &str = "lean_types::lean::exception::Exception";

fn ty_of(ty: &syn::Type, subst: &HashMap<String, Ty>) -> Ty {
    match ty {
        syn::Type::Path(p) => {
            let segs: Vec<String> = p
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect();
            if segs.len() == 1
                && let Some(t) = subst.get(&segs[0])
            {
                return t.clone();
            }
            let args = match p.path.segments.last().map(|s| &s.arguments) {
                Some(syn::PathArguments::AngleBracketed(a)) => a
                    .args
                    .iter()
                    .filter_map(|a| match a {
                        syn::GenericArgument::Type(t) => Some(ty_of(t, subst)),
                        _ => None,
                    })
                    .collect(),
                Some(syn::PathArguments::Parenthesized(a)) => {
                    return Ty::Callable(Box::new(ret_of(&a.output, subst)));
                }
                _ => vec![],
            };
            Ty::Path(segs, args)
        }
        syn::Type::Reference(r) => ty_of(&r.elem, subst),
        syn::Type::Paren(p) => ty_of(&p.elem, subst),
        syn::Type::Group(g) => ty_of(&g.elem, subst),
        syn::Type::ImplTrait(t) => callable_bound(t.bounds.iter(), subst).unwrap_or(Ty::Other),
        syn::Type::TraitObject(t) => callable_bound(t.bounds.iter(), subst).unwrap_or(Ty::Other),
        syn::Type::FnPtr(f) => Ty::Callable(Box::new(ret_of(&f.output, subst))),
        _ => Ty::Other,
    }
}

fn ret_of(r: &syn::ReturnType, subst: &HashMap<String, Ty>) -> Ty {
    match r {
        syn::ReturnType::Default => Ty::Other,
        syn::ReturnType::Type(_, t) => ty_of(t, subst),
    }
}

/// What a type parameter's bounds make it: a closure (`Fn*(..) -> T`), or `Lean.Exception` (the
/// combinators' `E: LeanException`).
fn callable_bound<'a>(
    bounds: impl Iterator<Item = &'a syn::TypeParamBound>,
    subst: &HashMap<String, Ty>,
) -> Option<Ty> {
    for b in bounds {
        if let syn::TypeParamBound::Trait(t) = b
            && let Some(s) = t.path.segments.last()
        {
            match (s.ident.to_string().as_str(), &s.arguments) {
                ("Fn" | "FnMut" | "FnOnce", syn::PathArguments::Parenthesized(a)) => {
                    return Some(Ty::Callable(Box::new(ret_of(&a.output, subst))));
                }
                ("LeanException", _) => {
                    let segs = LEAN_EXCEPTION.split("::").map(str::to_string).collect();
                    return Some(Ty::Path(segs, vec![]));
                }
                _ => {}
            }
        }
    }
    None
}

/// `outer` with the type parameters of `g` that its bounds make closures or Lean exceptions.
fn generic_subst(g: &syn::Generics, outer: &HashMap<String, Ty>) -> HashMap<String, Ty> {
    let mut m = outer.clone();
    for p in &g.params {
        if let syn::GenericParam::Type(t) = p {
            match callable_bound(t.bounds.iter(), &m) {
                Some(c) => m.insert(t.ident.to_string(), c),
                None => m.remove(&t.ident.to_string()),
            };
        }
    }
    if let Some(w) = &g.where_clause {
        for p in &w.predicates {
            if let syn::WherePredicate::Type(t) = p
                && let syn::Type::Path(tp) = &t.bounded_ty
                && let Some(id) = tp.path.get_ident()
                && let Some(c) = callable_bound(t.bounds.iter(), &m)
            {
                m.insert(id.to_string(), c);
            }
        }
    }
    m
}

/// A file's names: its module, its `use`s and its type aliases.
#[derive(Default)]
struct FileCtx {
    /// `slean_lean::core::rt::core_m`.
    module: String,
    /// A `use`d name: its absolute path (`lean_types::lean::exception::Exception`).
    uses: HashMap<String, String>,
    /// The modules of its glob `use`s.
    globs: Vec<String>,
    /// Its type aliases.
    aliases: HashMap<String, Ty>,
}

/// A function's signature, as the index keeps it.
struct RawSig {
    name: String,
    arity: usize,
    has_self: bool,
    owner: String,
    ret: Ty,
    /// The index among its type parameters of its `Result`'s error type, when that is one
    /// (`fn f<E>() -> Result<(), E>`): the caller's choice.
    generic_err: Option<usize>,
    ret_from: Option<RetFrom>,
}

/// A function whose return type is a type parameter that one of its parameters gives
/// (`fn with_ref<R>(m, f: impl FnOnce(&mut M) -> R) -> R`): that parameter's index (`self` not
/// counted), and whether the parameter is a closure returning it (else a value of it).
#[derive(Clone, Copy, PartialEq)]
struct RetFrom {
    param: usize,
    call: bool,
}

struct FnSig {
    arity: usize,
    has_self: bool,
    owner: String,
    file: usize,
    ret: Kind,
    generic_err: Option<usize>,
    ret_from: Option<RetFrom>,
}

/// What a file contributes to the index.
#[derive(Default)]
struct FileInfo {
    ctx: FileCtx,
    /// The module paths of its inline modules (`pub mod prelude { .. }`), whose names the file's
    /// context holds.
    inline_mods: Vec<String>,
    sigs: Vec<RawSig>,
    /// Its functions returning `bool` or an exception: name, whether `bool`, and the names their
    /// bodies use, from which [`World::new`] finds the guards of a hand-written `tryCatch`
    /// (`uncatchable(&ex)`, over `is_interrupt`/`is_runtime`) and the handlers that pass
    /// interrupts and runtime exceptions on unchanged (`prepend_error(ex, msg)`).
    guard_cands: Vec<(String, bool, Vec<String>)>,
}

/// The module path of `file` in crate `krate` (`src/a/b.rs` -> `krate::a::b`).
fn module_of(krate: &str, rel: &Path) -> String {
    let mut parts = vec![krate.replace('-', "_")];
    let comps: Vec<String> = rel
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    for (i, c) in comps.iter().enumerate() {
        let last = i + 1 == comps.len();
        let c = if last { c.trim_end_matches(".rs") } else { c };
        if last && (c == "mod" || c == "lib" || c == "main") || c == "src" && i == 0 {
            continue;
        }
        parts.push(c.to_string());
    }
    parts.join("::")
}

/// `segs` (a `use` path, or a path in code) made absolute from module `module`.
fn absolute(segs: &[String], module: &str, krate: &str) -> String {
    let mut base: Vec<&str> = module.split("::").collect();
    let mut rest = segs;
    match segs.first().map(String::as_str) {
        Some("crate") => {
            base = vec![krate];
            rest = &segs[1..];
        }
        Some("self") => rest = &segs[1..],
        Some("super") => {
            while rest.first().is_some_and(|s| s == "super") {
                base.pop();
                rest = &rest[1..];
            }
        }
        _ => base.clear(),
    }
    base.iter()
        .map(|s| s.to_string())
        .chain(rest.iter().cloned())
        .collect::<Vec<_>>()
        .join("::")
}

fn collect_uses(tree: &syn::UseTree, prefix: &mut Vec<String>, ctx: &mut FileCtx, krate: &str) {
    match tree {
        syn::UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            collect_uses(&p.tree, prefix, ctx, krate);
            prefix.pop();
        }
        syn::UseTree::Name(n) => {
            let name = n.ident.to_string();
            let mut full = prefix.clone();
            if name != "self" {
                full.push(name.clone());
            }
            let local = if name == "self" {
                prefix.last().cloned().unwrap_or_default()
            } else {
                name
            };
            ctx.uses.insert(local, absolute(&full, &ctx.module, krate));
        }
        syn::UseTree::Rename(r) => {
            let mut full = prefix.clone();
            if r.ident != "self" {
                full.push(r.ident.to_string());
            }
            ctx.uses
                .insert(r.rename.to_string(), absolute(&full, &ctx.module, krate));
        }
        syn::UseTree::Glob(_) => ctx.globs.push(absolute(prefix, &ctx.module, krate)),
        syn::UseTree::Group(g) => {
            for t in &g.items {
                collect_uses(t, prefix, ctx, krate);
            }
        }
    }
}

/// Whether `attrs` make an item test-only (`#[test]`, `#[cfg(test)]`).
fn is_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("test")
            || a.path().is_ident("cfg")
                && matches!(&a.meta, syn::Meta::List(l) if l.tokens.to_string() == "test")
    })
}

/// The index's walk of one file: `use`s, aliases and signatures, in macros' items too.
struct Indexer<'a> {
    info: &'a mut FileInfo,
    krate: String,
    owners: Vec<String>,
    subst: Vec<HashMap<String, Ty>>,
}

impl Indexer<'_> {
    fn sig(&mut self, sig: &syn::Signature) {
        let subst = generic_subst(&sig.generics, self.subst.last().unwrap());
        let has_self = sig
            .inputs
            .iter()
            .any(|a| matches!(a, syn::FnArg::Receiver(_)));
        let ret = ret_of(&sig.output, &subst);
        let params: Vec<String> = sig
            .generics
            .params
            .iter()
            .filter_map(|p| match p {
                syn::GenericParam::Type(t) => Some(t.ident.to_string()),
                _ => None,
            })
            .collect();
        let generic_err = match &ret {
            Ty::Path(segs, args)
                if segs.last().is_some_and(|l| l == "Result") && args.len() == 2 =>
            {
                match &args[1] {
                    Ty::Path(e, _) if e.len() == 1 && !subst.contains_key(&e[0]) => {
                        params.iter().position(|p| *p == e[0])
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        let ret_from = match &ret {
            Ty::Path(r, a) if r.len() == 1 && a.is_empty() && params.contains(&r[0]) => sig
                .inputs
                .iter()
                .filter_map(|a| match a {
                    syn::FnArg::Typed(t) => Some(ty_of(&t.ty, &subst)),
                    syn::FnArg::Receiver(_) => None,
                })
                .enumerate()
                .find_map(|(i, t)| match t {
                    Ty::Path(p, _) if p == *r => Some(RetFrom {
                        param: i,
                        call: false,
                    }),
                    Ty::Callable(out) if matches!(&*out, Ty::Path(p, _) if p == r) => {
                        Some(RetFrom {
                            param: i,
                            call: true,
                        })
                    }
                    _ => None,
                }),
            _ => None,
        };
        self.info.sigs.push(RawSig {
            name: sig.ident.to_string(),
            arity: sig.inputs.len() - has_self as usize,
            has_self,
            owner: self.owners.last().cloned().unwrap_or_default(),
            ret,
            generic_err,
            ret_from,
        });
    }

    /// Notes `sig` as a candidate guard (returning `bool`) or handler (returning an exception).
    fn predicate(&mut self, sig: &syn::Signature, body: &Block) {
        let syn::ReturnType::Type(_, t) = &sig.output else {
            return;
        };
        let syn::Type::Path(p) = &**t else { return };
        let is_bool = p.path.is_ident("bool");
        if !is_bool
            && p.path
                .segments
                .last()
                .is_none_or(|s| s.ident != "Exception")
        {
            return;
        }
        let mut names = vec![];
        idents(quote::ToTokens::to_token_stream(body), &mut names);
        names.sort();
        names.dedup();
        self.info
            .guard_cands
            .push((sig.ident.to_string(), is_bool, names));
    }

    fn mac(&mut self, mac: &syn::Macro) {
        if mac.path.is_ident("macro_rules") {
            return;
        }
        if let Ok(file) = syn::parse2::<syn::File>(mac.tokens.clone()) {
            for item in &file.items {
                self.visit_item(item);
            }
            return;
        }
        for (name, arity, has_self, ret) in macro_fns(mac.tokens.clone()) {
            let subst = self.subst.last().unwrap();
            let ret = ret.map_or(Ty::Other, |t| ty_of(&t, subst));
            let owner = self.owners.last().cloned().unwrap_or_default();
            let sig = RawSig {
                name,
                arity,
                has_self,
                owner,
                ret,
                generic_err: None,
                ret_from: None,
            };
            self.info.sigs.push(sig);
        }
    }
}

impl<'ast> Visit<'ast> for Indexer<'_> {
    fn visit_item_use(&mut self, u: &'ast syn::ItemUse) {
        collect_uses(
            &u.tree,
            &mut vec![],
            &mut self.info.ctx,
            &self.krate.clone(),
        );
    }
    fn visit_item_type(&mut self, t: &'ast syn::ItemType) {
        let ty = ty_of(&t.ty, self.subst.last().unwrap());
        self.info.ctx.aliases.insert(t.ident.to_string(), ty);
    }
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        if !is_test(&f.attrs) {
            self.sig(&f.sig);
            self.predicate(&f.sig, &f.block);
            visit::visit_block(self, &f.block);
        }
    }
    fn visit_impl_item_fn(&mut self, f: &'ast syn::ImplItemFn) {
        if !is_test(&f.attrs) {
            self.sig(&f.sig);
            self.predicate(&f.sig, &f.block);
            visit::visit_block(self, &f.block);
        }
    }
    fn visit_trait_item_fn(&mut self, f: &'ast syn::TraitItemFn) {
        self.sig(&f.sig);
    }
    fn visit_item_mod(&mut self, m: &'ast syn::ItemMod) {
        if !is_test(&m.attrs) {
            let path = format!("{}::{}", self.info.ctx.module, m.ident);
            self.info.inline_mods.push(path);
            self.owners.push(m.ident.to_string());
            visit::visit_item_mod(self, m);
            self.owners.pop();
        }
    }
    fn visit_item_impl(&mut self, i: &'ast syn::ItemImpl) {
        if is_test(&i.attrs) {
            return;
        }
        let owner = match &*i.self_ty {
            syn::Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
            _ => None,
        };
        self.owners.push(owner.unwrap_or_default());
        let s = generic_subst(&i.generics, self.subst.last().unwrap());
        self.subst.push(s);
        for item in &i.items {
            self.visit_impl_item(item);
        }
        self.subst.pop();
        self.owners.pop();
    }
    fn visit_item_trait(&mut self, t: &'ast syn::ItemTrait) {
        self.owners.push(t.ident.to_string());
        visit::visit_item_trait(self, t);
        self.owners.pop();
    }
    fn visit_item_macro(&mut self, m: &'ast syn::ItemMacro) {
        self.mac(&m.mac);
    }
    fn visit_expr(&mut self, e: &'ast Expr) {
        // Only items matter: blocks are walked for the items inside them.
        if let Expr::Block(b) = e {
            visit::visit_block(self, &b.block);
        }
    }
    fn visit_stmt(&mut self, s: &'ast Stmt) {
        match s {
            Stmt::Item(i) => self.visit_item(i),
            Stmt::Macro(m) => self.mac(&m.mac),
            // A guard defined as a closure (`let uncatchable = |e| is_interrupt(e) || ..`).
            Stmt::Local(l) => {
                if let Some(init) = &l.init
                    && let Expr::Closure(c) = &*init.expr
                    && let Some(name) = pat_ident(&l.pat)
                {
                    let mut names = vec![];
                    idents(quote::ToTokens::to_token_stream(&c.body), &mut names);
                    names.sort();
                    names.dedup();
                    self.info.guard_cands.push((name, true, names));
                }
            }
            _ => {}
        }
    }
}

/// The identifiers of `ts`.
fn idents(ts: TokenStream, out: &mut Vec<String>) {
    for t in ts {
        match t {
            TokenTree::Ident(i) => out.push(i.to_string()),
            TokenTree::Group(g) => idents(g.stream(), out),
            _ => {}
        }
    }
}

/// The functions an `import!`-style macro declares (`[pub] [pap] fn name(params) -> T = ..;`):
/// name, arity, whether it takes `self`, and return type.
fn macro_fns(tokens: TokenStream) -> Vec<(String, usize, bool, Option<syn::Type>)> {
    let tts: Vec<TokenTree> = tokens.into_iter().collect();
    let mut out = vec![];
    let mut i = 0;
    while i + 2 < tts.len() {
        let (TokenTree::Ident(kw), TokenTree::Ident(name), TokenTree::Group(params)) =
            (&tts[i], &tts[i + 1], &tts[i + 2])
        else {
            i += 1;
            continue;
        };
        if kw != "fn" || params.delimiter() != Delimiter::Parenthesis {
            i += 1;
            continue;
        }
        let (arity, has_self) = count_params(params.stream());
        let mut j = i + 3;
        let mut ret = None;
        let punct =
            |k: usize, c: char| matches!(tts.get(k), Some(TokenTree::Punct(p)) if p.as_char() == c);
        if punct(j, '-') && punct(j + 1, '>') {
            j += 2;
            let start = j;
            let mut depth = 0i32;
            while j < tts.len() {
                if let TokenTree::Punct(p) = &tts[j] {
                    let arrow = j > 0
                        && matches!(&tts[j - 1], TokenTree::Punct(q)
                            if q.as_char() == '-' && q.spacing() == Spacing::Joint);
                    match p.as_char() {
                        '<' => depth += 1,
                        '>' if !arrow => depth -= 1,
                        '=' | ';' if depth == 0 => break,
                        _ => {}
                    }
                }
                j += 1;
            }
            ret = syn::parse2::<syn::Type>(tts[start..j].iter().cloned().collect()).ok();
        }
        out.push((name.to_string(), arity, has_self, ret));
        i = j;
    }
    out
}

/// The number of parameters of a parameter list (`self` not counted), and whether it has `self`.
fn count_params(params: TokenStream) -> (usize, bool) {
    let tts: Vec<TokenTree> = params.into_iter().collect();
    let has_self = tts
        .iter()
        .take(3)
        .any(|t| matches!(t, TokenTree::Ident(i) if i == "self"));
    let (mut n, mut depth, mut pending) = (0, 0i32, false);
    for (k, t) in tts.iter().enumerate() {
        match t {
            TokenTree::Punct(p) if p.as_char() == '<' => depth += 1,
            TokenTree::Punct(p) if p.as_char() == '>' => {
                let arrow =
                    k > 0 && matches!(&tts[k - 1], TokenTree::Punct(q) if q.as_char() == '-');
                if !arrow {
                    depth -= 1;
                }
            }
            TokenTree::Punct(p) if p.as_char() == ',' && depth == 0 => {
                n += pending as usize;
                pending = false;
                continue;
            }
            _ => {}
        }
        pending = true;
    }
    n += pending as usize;
    (n - has_self as usize, has_self)
}

/// What a name resolves to.
enum Resolved<'w> {
    /// A type alias: its body, in its file.
    Alias(&'w Ty, usize),
    /// A path the index has no alias for (`std::io::Result`, `lean_types::...::Exception`).
    Path(String),
    None,
}

/// Every indexed file's names, the type aliases and the function signatures by name.
struct World {
    files: Vec<FileCtx>,
    modules: HashMap<String, usize>,
    aliases: HashMap<String, Vec<(usize, Ty)>>,
    fns: HashMap<String, Vec<FnSig>>,
    /// The names a guard re-raising interrupts and runtime exceptions calls: `is_interrupt`,
    /// `is_runtime` and the predicates over them.
    guards: Vec<String>,
    /// The functions that make a handler's exception and pass interrupts and runtime exceptions
    /// on unchanged (`prepend_error(ex, msg)`).
    passers: Vec<String>,
}

impl World {
    fn new(infos: Vec<FileInfo>) -> World {
        let mut w = World {
            files: Vec::new(),
            modules: HashMap::new(),
            aliases: HashMap::new(),
            fns: HashMap::new(),
            guards: INTERRUPT.iter().map(|s| s.to_string()).collect(),
            passers: vec![],
        };
        let mut sigs = Vec::new();
        let mut cands = Vec::new();
        for (f, info) in infos.into_iter().enumerate() {
            cands.extend(info.guard_cands);
            w.modules.insert(info.ctx.module.clone(), f);
            for m in info.inline_mods {
                w.modules.entry(m).or_insert(f);
            }
            for (name, ty) in &info.ctx.aliases {
                w.aliases
                    .entry(name.clone())
                    .or_default()
                    .push((f, ty.clone()));
            }
            sigs.extend(info.sigs.into_iter().map(|s| (f, s)));
            w.files.push(info.ctx);
        }
        for (f, s) in sigs {
            let ret = if s.generic_err.is_some() {
                Kind::Unknown
            } else {
                w.result_kind(&s.ret, f, 0)
            };
            w.fns.entry(s.name).or_default().push(FnSig {
                arity: s.arity,
                has_self: s.has_self,
                owner: s.owner,
                file: f,
                ret,
                generic_err: s.generic_err,
                ret_from: s.ret_from,
            });
        }
        // The guards and passers: the candidates that use `is_interrupt`/`is_runtime` or another
        // guard, to a fixed point.
        let mut known: std::collections::HashSet<String> = w.guards.iter().cloned().collect();
        loop {
            let before = known.len();
            for (name, is_bool, names) in &cands {
                if !known.contains(name) && names.iter().any(|n| known.contains(n)) {
                    known.insert(name.clone());
                    if *is_bool {
                        w.guards.push(name.clone());
                    } else {
                        w.passers.push(name.clone());
                    }
                }
            }
            if known.len() == before {
                break;
            }
        }
        w.guards.sort();
        w.guards.dedup();
        w.passers.sort();
        w.passers.dedup();
        w
    }

    fn krate(&self, f: usize) -> &str {
        self.files[f].module.split("::").next().unwrap_or("")
    }

    /// The absolute path of `segs` in file `f`, through its `use`s and re-exports.
    fn canonical(&self, segs: &[String], f: usize) -> String {
        let ctx = &self.files[f];
        let abs = match ctx.uses.get(&segs[0]) {
            Some(u) => std::iter::once(u.clone())
                .chain(segs[1..].iter().cloned())
                .collect::<Vec<_>>()
                .join("::"),
            None => absolute(segs, &ctx.module, self.krate(f)),
        };
        self.follow(abs)
    }

    /// `abs` through `pub use` re-exports: the module that names it `use`s it from elsewhere.
    fn follow(&self, mut abs: String) -> String {
        for _ in 0..4 {
            let Some((module, name)) = abs.rsplit_once("::") else {
                break;
            };
            match self
                .modules
                .get(module)
                .and_then(|&g| self.files[g].uses.get(name))
            {
                Some(next) if *next != abs => abs = next.clone(),
                _ => break,
            }
        }
        abs
    }

    /// What the type name `segs` means in file `f`.
    fn resolve(&self, segs: &[String], f: usize) -> Resolved<'_> {
        let ctx = &self.files[f];
        let last = segs.last().unwrap();
        if segs.len() == 1
            && let Some(t) = ctx.aliases.get(last)
        {
            return Resolved::Alias(t, f);
        }
        // Its absolute path, when a `use` names it, or a glob's module defines or `use`s it.
        let abs = if segs.len() > 1 || ctx.uses.contains_key(last) {
            Some(self.canonical(segs, f))
        } else {
            let mut found = None;
            for g in &ctx.globs {
                let Some(&gf) = self.modules.get(g) else {
                    continue;
                };
                if let Some(t) = self.files[gf].aliases.get(last) {
                    return Resolved::Alias(t, gf);
                }
                if let Some(u) = self.files[gf].uses.get(last) {
                    found = Some(self.follow(u.clone()));
                    break;
                }
            }
            found
        };
        match abs {
            Some(abs) => {
                let (module, name) = abs.rsplit_once("::").unwrap_or(("", &abs));
                match self
                    .modules
                    .get(module)
                    .and_then(|&g| Some((self.files[g].aliases.get(name)?, g)))
                {
                    Some((t, g)) => Resolved::Alias(t, g),
                    None => Resolved::Path(abs),
                }
            }
            // Another file of its module, or a glob the index does not have: the one alias of
            // that name.
            None => match self.aliases.get(last).map(Vec::as_slice) {
                Some([(g, t)]) => Resolved::Alias(t, *g),
                _ => Resolved::None,
            },
        }
    }

    /// Whether `ty` (in file `f`) is a Lean computation's `Result`.
    fn result_kind(&self, ty: &Ty, f: usize, depth: u32) -> Kind {
        let Ty::Path(segs, args) = ty else {
            return Kind::Other;
        };
        if depth > 8 {
            return Kind::Unknown;
        }
        let last = segs.last().unwrap();
        if last == "Result" {
            let qual = &segs[..segs.len() - 1];
            let std = qual.last().is_none_or(|q| q == "result");
            if std
                && args.len() == 2
                && (qual.len() > 0 || !self.files[f].aliases.contains_key("Result"))
            {
                return self.error_kind(&args[1], f, depth + 1);
            }
            if !std {
                return Kind::Other;
            }
        }
        match self.resolve(segs, f) {
            Resolved::Alias(t, g) => self.result_kind(t, g, depth + 1),
            Resolved::Path(p)
                if last == "Result"
                    && (p.starts_with("core::") || p.starts_with("std::result")) =>
            {
                args.get(1)
                    .map_or(Kind::Unknown, |e| self.error_kind(e, f, depth + 1))
            }
            Resolved::Path(_) => Kind::Other,
            Resolved::None if last == "Result" => match args.get(1) {
                Some(e) => self.error_kind(e, f, depth + 1),
                None => Kind::Unknown,
            },
            Resolved::None => Kind::Other,
        }
    }

    /// Whether `ty` (in file `f`) is `Lean.Exception`.
    fn error_kind(&self, ty: &Ty, f: usize, depth: u32) -> Kind {
        let Ty::Path(segs, _) = ty else {
            return Kind::Other;
        };
        if depth > 8 {
            return Kind::Unknown;
        }
        let abs = self.canonical(segs, f);
        if abs.ends_with("lean::exception::Exception") {
            return Kind::Lean;
        }
        // An exception as an untyped object (`Closure::call`, `decode_est_out`): the monad's,
        // `Lean.Exception` or `IO.Error`.
        if abs == "lean_obj::Obj" || abs.ends_with("lean_obj::obj::Obj") {
            return Kind::Unknown;
        }
        match self.resolve(segs, f) {
            Resolved::Alias(t, g) => self.error_kind(t, g, depth + 1),
            Resolved::Path(p) => {
                if p.ends_with("lean::exception::Exception") {
                    Kind::Lean
                } else {
                    Kind::Other
                }
            }
            Resolved::None if segs.len() == 1 && segs[0] == "Exception" => {
                // A glob `use`: `Lean.Exception` or `Macro.Exception`.
                let ctx = &self.files[f];
                if ctx.globs.iter().any(|g| g.ends_with("lean::exception")) {
                    Kind::Lean
                } else if ctx.globs.iter().any(|g| g.ends_with("init::prelude")) {
                    Kind::Other
                } else {
                    Kind::Unknown
                }
            }
            Resolved::None => Kind::Other,
        }
    }

    /// What calling a value of type `ty` (in file `f`) returns.
    fn call_kind_of_ty(&self, ty: &Ty, f: usize, depth: u32) -> Kind {
        if depth > 8 {
            return Kind::Unknown;
        }
        match ty {
            Ty::Callable(out) => self.result_kind(out, f, depth + 1),
            Ty::Path(segs, args) => match segs.last().map(String::as_str) {
                Some("Box" | "Rc" | "Arc") if args.len() == 1 => {
                    self.call_kind_of_ty(&args[0], f, depth + 1)
                }
                _ => match self.resolve(segs, f) {
                    Resolved::Alias(t, g) => self.call_kind_of_ty(t, g, depth + 1),
                    _ => Kind::Unknown,
                },
            },
            Ty::Other => Kind::Unknown,
        }
    }

    /// The functions `q::name(args)` (`n` arguments) may call (`segs` the path).
    fn call_cands(&self, segs: &[String], n: usize, f: usize) -> Vec<&FnSig> {
        let name = segs.last().unwrap();
        if segs.len() > 1 {
            let abs = self.canonical(segs, f);
            if ["std::", "core::", "alloc::"]
                .iter()
                .any(|p| abs.starts_with(p))
            {
                return vec![];
            }
        }
        let Some(cands) = self.fns.get(name) else {
            return vec![];
        };
        let fits: Vec<&FnSig> = cands
            .iter()
            .filter(|s| {
                if s.has_self {
                    s.arity + 1 == n
                } else {
                    s.arity == n
                }
            })
            .collect();
        // The function the path names: by its qualifier (a module or a type), else one of
        // this file's, else the one its `use` names.
        let owner = if segs.len() > 1 {
            let q = &segs[segs.len() - 2];
            Some(
                self.files[f]
                    .uses
                    .get(q)
                    .and_then(|u| u.rsplit("::").next().map(str::to_string))
                    .unwrap_or(q.clone()),
            )
        } else {
            self.files[f]
                .uses
                .get(name)
                .and_then(|u| u.rsplit("::").nth(1).map(str::to_string))
        };
        if segs.len() == 1 {
            let here: Vec<&FnSig> = fits.iter().copied().filter(|s| s.file == f).collect();
            if !here.is_empty() {
                return here;
            }
        }
        if let Some(q) = owner {
            let owned: Vec<&FnSig> = fits.iter().copied().filter(|s| s.owner == q).collect();
            if !owned.is_empty() {
                return owned;
            }
        }
        fits
    }

    /// The methods `recv.name(args)` (`n` arguments) may call; `owner` the type of `self` when
    /// the receiver is `self`.
    fn method_cands(&self, name: &str, n: usize, owner: Option<&str>) -> Vec<&FnSig> {
        let Some(cands) = self.fns.get(name) else {
            return vec![];
        };
        let fits: Vec<&FnSig> = cands
            .iter()
            .filter(|s| s.has_self && s.arity == n)
            .collect();
        if let Some(o) = owner {
            let owned: Vec<&FnSig> = fits.iter().copied().filter(|s| s.owner == o).collect();
            if !owned.is_empty() {
                return owned;
            }
        }
        fits
    }

    /// What the function `name`, used as a value, returns when called.
    fn fn_value_kind(&self, name: &str) -> Kind {
        match self.fns.get(name) {
            Some(cands) => Kind::agree(cands.iter().filter(|s| !s.has_self).map(|s| s.ret)),
            None => Kind::Unknown,
        }
    }
}

/// A local's kind, and what calling it returns.
#[derive(Clone, Copy)]
struct Binding {
    value: Kind,
    call: Kind,
}

/// The names a handler may re-raise through: the bound error (`Err(e)`), and the `Result` itself
/// (the scrutinee's local, or a catch-all arm's binding).
#[derive(Clone)]
struct Ids<'a> {
    errs: Vec<String>,
    results: Vec<String>,
    /// In a function that returns the exception to throw (`fn error(..) -> Exception`): the
    /// error itself is re-raised.
    bare: bool,
    /// The names a guard re-raising interrupts and runtime exceptions calls.
    guards: &'a [&'a str],
    /// The functions that pass interrupts and runtime exceptions on unchanged.
    passers: &'a [&'a str],
}

/// One catch: its line, its scrutinee's line, and what it is.
struct Site {
    line: usize,
    scrut_line: usize,
    what: &'static str,
    known: bool,
}

/// The checking walk of one file.
struct Checker<'w> {
    world: &'w World,
    guards: Vec<&'w str>,
    passers: Vec<&'w str>,
    /// The types of the `impl` blocks it is in.
    owners: Vec<String>,
    file: usize,
    scopes: Vec<HashMap<String, Binding>>,
    subst: Vec<HashMap<String, Ty>>,
    sites: Vec<Site>,
    depth: u32,
    /// The bodies of the functions it is in.
    bodies: Vec<TokenStream>,
    /// Whether each function it is in returns the exception to throw.
    throws: Vec<bool>,
}

fn line_of(s: proc_macro2::Span) -> usize {
    s.start().line
}

/// The identifier a pattern binds as a whole (`x`, `mut x`, `ref x`), if it is one.
fn pat_ident(p: &Pat) -> Option<String> {
    match p {
        Pat::Ident(i) if i.subpat.is_none() => Some(i.ident.to_string()),
        Pat::Type(t) => pat_ident(&t.pat),
        Pat::Paren(p) => pat_ident(&p.pat),
        _ => None,
    }
}

/// Every identifier a pattern binds.
fn pat_idents(p: &Pat, out: &mut Vec<String>) {
    struct Ids<'a>(&'a mut Vec<String>);
    impl<'ast> Visit<'ast> for Ids<'_> {
        fn visit_pat_ident(&mut self, i: &'ast syn::PatIdent) {
            self.0.push(i.ident.to_string());
            visit::visit_pat_ident(self, i);
        }
        fn visit_expr(&mut self, _: &'ast Expr) {}
    }
    Ids(out).visit_pat(p);
}

/// A pattern without its guard, and the guard.
fn split_guard(p: &Pat) -> (&Pat, Option<&Expr>) {
    match p {
        Pat::Guard(g) => (&g.pat, Some(&g.guard)),
        p => (p, None),
    }
}

/// What a pattern matches of a `Result`'s errors.
enum ErrMatch {
    /// No error (`Ok(..)`).
    None,
    /// Some errors (`Err(<refutable>)`).
    Some,
    /// Every error, binding it (`Err(e)`) or not (`Err(_)`), or binding the whole `Result` (`r`).
    All {
        err: Option<String>,
        whole: Option<String>,
    },
}

/// The `Result` constructor a pattern names at its top (`Ok`/`Err`), if any.
fn result_ctor(p: &Pat) -> Option<&'static str> {
    match p {
        Pat::TupleStruct(t) => match t.path.segments.last()?.ident.to_string().as_str() {
            "Ok" => Some("Ok"),
            "Err" => Some("Err"),
            _ => None,
        },
        Pat::Or(o) => o.cases.iter().find_map(result_ctor),
        Pat::Paren(p) => result_ctor(&p.pat),
        Pat::Ident(i) => i.subpat.as_ref().and_then(|(_, p)| result_ctor(p)),
        Pat::Guard(g) => result_ctor(&g.pat),
        _ => None,
    }
}

fn irrefutable(p: &Pat) -> bool {
    match p {
        Pat::Wild(_) => true,
        Pat::Ident(i) => i.subpat.is_none(),
        Pat::Paren(p) => irrefutable(&p.pat),
        Pat::Type(t) => irrefutable(&t.pat),
        _ => false,
    }
}

fn err_match(p: &Pat) -> ErrMatch {
    match p {
        Pat::TupleStruct(t) => match t
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .as_deref()
        {
            Some("Err") if t.elems.len() == 1 && irrefutable(&t.elems[0]) => ErrMatch::All {
                err: pat_ident(&t.elems[0]),
                whole: None,
            },
            Some("Err") => ErrMatch::Some,
            _ => ErrMatch::None,
        },
        Pat::Wild(_) => ErrMatch::All {
            err: None,
            whole: None,
        },
        Pat::Ident(i) if i.subpat.is_none() => ErrMatch::All {
            err: None,
            whole: Some(i.ident.to_string()),
        },
        Pat::Paren(p) => err_match(&p.pat),
        Pat::Or(o) => {
            let mut out = ErrMatch::None;
            for c in &o.cases {
                match err_match(c) {
                    all @ ErrMatch::All { .. } => return all,
                    ErrMatch::Some => out = ErrMatch::Some,
                    ErrMatch::None => {}
                }
            }
            out
        }
        _ => ErrMatch::None,
    }
}

/// Whether `e` names one of `names` (a path or method segment).
fn mentions(e: &Expr, names: &[&str]) -> bool {
    struct M<'a>(&'a [&'a str], bool);
    impl<'ast> Visit<'ast> for M<'_> {
        fn visit_ident(&mut self, i: &'ast proc_macro2::Ident) {
            if self.0.iter().any(|n| i == n) {
                self.1 = true;
            }
        }
        fn visit_macro(&mut self, m: &'ast syn::Macro) {
            let s = m.tokens.to_string();
            if self.0.iter().any(|n| {
                s.split(|c: char| !c.is_alphanumeric() && c != '_')
                    .any(|w| w == *n)
            }) {
                self.1 = true;
            }
        }
    }
    let mut m = M(names, false);
    m.visit_expr(e);
    m.1
}

const INTERRUPT: &[&str] = &["is_interrupt", "is_runtime"];

fn is_diverging_macro(m: &syn::Macro) -> bool {
    m.path.segments.last().is_some_and(|s| {
        matches!(
            s.ident.to_string().as_str(),
            "panic" | "unreachable" | "todo" | "unimplemented"
        )
    })
}

/// Whether `x` carries one of `ids`' errors unchanged: `e`, `e.into()`, `From::from(e)`, `&e`.
fn preserves(x: &Expr, ids: &Ids) -> bool {
    match x {
        Expr::Path(p) => p
            .path
            .get_ident()
            .is_some_and(|i| ids.errs.iter().any(|e| i == e)),
        Expr::MethodCall(c) => c.args.is_empty() && preserves(&c.receiver, ids),
        Expr::Call(c) if is_ctor_call(c, ids.passers) => c.args.iter().any(|a| preserves(a, ids)),
        Expr::Call(c) => {
            c.args.len() == 1 && !is_ctor_call(c, &["Ok", "Some"]) && preserves(&c.args[0], ids)
        }
        Expr::Reference(r) => preserves(&r.expr, ids),
        Expr::Paren(p) => preserves(&p.expr, ids),
        Expr::Group(g) => preserves(&g.expr, ids),
        Expr::Cast(c) => preserves(&c.expr, ids),
        Expr::Unary(u) => preserves(&u.expr, ids),
        _ => false,
    }
}

/// Whether `c` is `T::f(..)` with `T` one of the `EStateM.Result` handles (`EResult`,
/// `MacroResult`, `Result`).
fn is_result_type_call(c: &syn::ExprCall) -> bool {
    matches!(&*c.func, Expr::Path(p) if p.path.segments.len() >= 2 && {
        let t = &p.path.segments[p.path.segments.len() - 2].ident;
        t == "EResult" || t == "MacroResult" || t == "Result"
    })
}

fn is_ctor_call(c: &syn::ExprCall, names: &[&str]) -> bool {
    let Expr::Path(p) = &*c.func else {
        return false;
    };
    p.path
        .segments
        .last()
        .is_some_and(|s| names.iter().any(|n| s.ident == n))
}

/// Whether `x` is the error re-raised: `Err(e)` (or a conversion), the `Result` itself, or a call
/// that hands one on (`est_out(Err(e))`).
fn reraise_value(x: &Expr, ids: &Ids) -> bool {
    if ids.bare && preserves(x, ids) {
        return true;
    }
    match x {
        Expr::Call(c) if is_ctor_call(c, &["Err"]) => {
            c.args.len() == 1 && preserves(&c.args[0], ids)
        }
        // The monad's result for a compiled caller: `EStateM.Result.error e s`.
        Expr::Call(c) if is_ctor_call(c, &["error"]) && is_result_type_call(c) => {
            c.args.first().is_some_and(|a| preserves(a, ids))
        }
        Expr::Call(c) => {
            !is_ctor_call(c, &["Ok", "Some"]) && c.args.iter().any(|a| reraise_value(a, ids))
        }
        Expr::MethodCall(c) => {
            reraise_value(&c.receiver, ids) || c.args.iter().any(|a| reraise_value(a, ids))
        }
        Expr::Path(p) => p
            .path
            .get_ident()
            .is_some_and(|i| ids.results.iter().any(|r| i == r)),
        Expr::Paren(p) => reraise_value(&p.expr, ids),
        Expr::Group(g) => reraise_value(&g.expr, ids),
        Expr::Block(b) => block_reraises(&b.block, ids),
        _ => false,
    }
}

/// Whether every way out of `e`, a handler, re-raises the error or does not return.
fn reraises(e: &Expr, ids: &Ids) -> bool {
    match e {
        Expr::Block(b) => block_reraises(&b.block, ids),
        Expr::Unsafe(b) => block_reraises(&b.block, ids),
        Expr::Paren(p) => reraises(&p.expr, ids),
        Expr::Group(g) => reraises(&g.expr, ids),
        Expr::If(i) => match &i.else_branch {
            Some((_, el)) => {
                exits_ok(&i.cond, ids) && block_reraises(&i.then_branch, ids) && reraises(el, ids)
            }
            None => false,
        },
        Expr::Match(m) => exits_ok(&m.expr, ids) && m.arms.iter().all(|a| reraises(&a.body, ids)),
        _ => diverges(e, ids) || exits_ok(e, ids) && reraise_value(e, ids),
    }
}

/// Whether `e` leaves by re-raising the error, or never returns (`return Err(e)`, `panic!`).
fn diverges(e: &Expr, ids: &Ids) -> bool {
    match e {
        Expr::Return(r) => r.expr.as_ref().is_some_and(|x| reraise_value(x, ids)),
        // `break Err(e)`: the loop's value, the error.
        Expr::Break(b) => b.expr.as_ref().is_some_and(|x| reraise_value(x, ids)),
        Expr::Try(t) => reraise_value(&t.expr, ids),
        Expr::Macro(m) => is_diverging_macro(&m.mac),
        Expr::Call(c) => is_ctor_call(c, &["exit", "abort", "resume_unwind"]),
        Expr::Paren(p) => diverges(&p.expr, ids),
        _ => false,
    }
}

fn block_reraises(b: &Block, ids: &Ids) -> bool {
    stmts_reraise(&b.stmts, ids)
}

/// Whether `a` stores the error for the code after to re-raise (`err = Some(e)`,
/// `*uncaught = Some(e)`, `r = Err(e)`).
fn stores(a: &syn::ExprAssign, ids: &Ids) -> bool {
    matches!(&*a.left, Expr::Path(_) | Expr::Unary(_) | Expr::Field(_))
        && (reraise_value(&a.right, ids)
            || matches!(&*a.right, Expr::Call(c)
                if is_ctor_call(c, &["Some"]) && c.args.len() == 1 && preserves(&c.args[0], ids)))
}

/// Whether every way out of statements `stmts`, the end of a handler, re-raises the error.
fn stmts_reraise(stmts: &[Stmt], ids: &Ids) -> bool {
    let ids = &with_aliases(stmts, ids);
    let mut x = Exits {
        ids,
        loops: 0,
        ok: true,
        assigned: false,
    };
    for s in stmts {
        x.visit_stmt(s);
    }
    let stored = stmts
        .iter()
        .any(|s| matches!(s, Stmt::Expr(Expr::Assign(a), _) if stores(a, ids)));
    x.ok && (stored
        || match stmts.last() {
            Some(Stmt::Expr(Expr::Break(br), _)) if br.expr.is_none() => x.assigned,
            Some(Stmt::Expr(e, None)) => reraises(e, ids),
            Some(Stmt::Expr(e, Some(_))) => diverges(e, ids),
            Some(Stmt::Macro(m)) => is_diverging_macro(&m.mac),
            _ => false,
        })
}

/// Whether every `return`, `break` and `continue` in `e` (outside its closures, items and inner
/// loops) re-raises the error.
fn exits_ok(e: &Expr, ids: &Ids) -> bool {
    let mut x = Exits {
        ids,
        loops: 0,
        ok: true,
        assigned: false,
    };
    x.visit_expr(e);
    x.ok
}

struct Exits<'a> {
    ids: &'a Ids<'a>,
    loops: usize,
    ok: bool,
    /// Whether the handler stored the error in a local (`r = Err(e); break;`), which its loop's
    /// value then is.
    assigned: bool,
}

impl<'ast> Visit<'ast> for Exits<'_> {
    fn visit_expr_closure(&mut self, _: &'ast syn::ExprClosure) {}
    fn visit_expr_async(&mut self, _: &'ast syn::ExprAsync) {}
    fn visit_item(&mut self, _: &'ast syn::Item) {}
    fn visit_expr_return(&mut self, r: &'ast syn::ExprReturn) {
        if !r.expr.as_ref().is_some_and(|x| reraise_value(x, self.ids)) {
            self.ok = false;
        }
    }
    fn visit_expr_break(&mut self, b: &'ast syn::ExprBreak) {
        let leaves = self.loops == 0 || b.label.is_some();
        let reraises = match &b.expr {
            Some(x) => reraise_value(x, self.ids),
            None => self.assigned,
        };
        if leaves && !reraises {
            self.ok = false;
        }
        visit::visit_expr_break(self, b);
    }
    fn visit_expr_continue(&mut self, c: &'ast syn::ExprContinue) {
        if self.loops == 0 || c.label.is_some() {
            self.ok = false;
        }
    }
    fn visit_expr_assign(&mut self, a: &'ast syn::ExprAssign) {
        if matches!(&*a.left, Expr::Path(_)) && reraise_value(&a.right, self.ids) {
            self.assigned = true;
        }
        visit::visit_expr_assign(self, a);
    }
    fn visit_expr_loop(&mut self, l: &'ast syn::ExprLoop) {
        self.loops += 1;
        visit::visit_expr_loop(self, l);
        self.loops -= 1;
    }
    fn visit_expr_while(&mut self, l: &'ast syn::ExprWhile) {
        self.loops += 1;
        visit::visit_expr_while(self, l);
        self.loops -= 1;
    }
    fn visit_expr_for_loop(&mut self, l: &'ast syn::ExprForLoop) {
        self.loops += 1;
        visit::visit_expr_for_loop(self, l);
        self.loops -= 1;
    }
}

/// Whether a handler re-raises every error but those an `if` on the error selects
/// (`if !is_interrupt(&e) && is_unsupported_syntax(&e) { .. } else { Err(e) }`), or re-raises
/// interrupts and runtime exceptions first (a hand-written `tryCatch`).
fn guards_inside(e: &Expr, ids: &Ids) -> bool {
    match e {
        Expr::If(i) => if_selects(i, ids, &[]),
        Expr::Block(b) => guards_inside_block(&b.block, ids),
        Expr::Paren(p) => guards_inside(&p.expr, ids),
        _ => false,
    }
}

fn guards_inside_block(b: &Block, ids: &Ids) -> bool {
    let ids = &with_aliases(&b.stmts, ids);
    b.stmts.iter().enumerate().any(|(k, s)| match s {
        Stmt::Expr(Expr::If(i), _) => if_selects(i, ids, &b.stmts[k + 1..]),
        _ => false,
    })
}

/// `ids` with the locals `stmts` bind to the error converted (`let ex = Exception::from_obj(e)`).
fn with_aliases<'a>(stmts: &[Stmt], ids: &Ids<'a>) -> Ids<'a> {
    let mut out = ids.clone();
    for s in stmts {
        if let Stmt::Local(l) = s
            && let Some(init) = &l.init
            && let Some(name) = pat_ident(&l.pat)
            && preserves(&init.expr, &out)
        {
            out.errs.push(name);
        }
    }
    out
}

/// `if c { A } else { B }`, or `if c { A }` then `rest`: `c` looks at the error or at
/// interrupts, and one way on re-raises.
fn if_selects(i: &syn::ExprIf, ids: &Ids, rest: &[Stmt]) -> bool {
    let names: Vec<&str> = ids
        .guards
        .iter()
        .copied()
        .chain(ids.errs.iter().map(String::as_str))
        .collect();
    mentions(&i.cond, &names)
        && (block_reraises(&i.then_branch, ids)
            || match &i.else_branch {
                Some((_, el)) => reraises(el, ids),
                None => stmts_reraise(rest, ids),
            })
}

/// Methods whose `Result` is the receiver's, changed only in its value.
const ADAPTERS: &[&str] = &[
    "map",
    "map_err",
    "and_then",
    "as_ref",
    "as_mut",
    "clone",
    "inspect",
    "inspect_err",
    "cloned",
    "copied",
    "as_deref",
];
/// Methods that drop a `Result`'s error and exist on `Result` only.
const RESULT_ONLY: &[&str] = &["ok", "err", "is_ok", "is_err", "is_ok_and", "is_err_and"];
/// Methods that drop or handle a `Result`'s error and exist on `Option` too.
const OPTION_TOO: &[&str] = &[
    "unwrap_or",
    "unwrap_or_else",
    "unwrap_or_default",
    "map_or",
    "map_or_else",
    "or",
    "or_else",
];
/// Macros whose value is never a `Result`.
const VALUE_MACROS: &[&str] = &[
    "format",
    "vec",
    "matches",
    "m",
    "concat",
    "stringify",
    "line",
    "file",
    "write",
    "writeln",
];

impl<'w> Checker<'w> {
    fn lookup(&self, name: &str) -> Option<Binding> {
        self.scopes.iter().rev().find_map(|s| s.get(name).copied())
    }

    fn bind(&mut self, name: String, b: Binding) {
        self.scopes.last_mut().unwrap().insert(name, b);
    }

    fn bind_unknown(&mut self, p: &Pat) {
        let mut ids = vec![];
        pat_idents(p, &mut ids);
        for id in ids {
            self.bind(
                id,
                Binding {
                    value: Kind::Unknown,
                    call: Kind::Unknown,
                },
            );
        }
    }

    fn ty(&self, t: &syn::Type) -> Ty {
        ty_of(t, self.subst.last().unwrap())
    }

    /// What a call of one of `cands` returns: their kinds agreeing, a generic error type taken
    /// from the turbofish (`f::<()>()`), a generic return type from the argument that gives it.
    /// `path`: called by path, so that a method's receiver is the first argument.
    fn agree(&mut self, cands: &[&FnSig], args: &[&Expr], path: bool, turbofish: &[Ty]) -> Kind {
        let mut kinds = Vec::with_capacity(cands.len());
        for s in cands {
            kinds.push(match (s.generic_err, s.ret_from) {
                (Some(i), _) => turbofish
                    .get(i)
                    .map_or(Kind::Unknown, |t| self.world.error_kind(t, self.file, 0)),
                (None, Some(r)) => match args.get(r.param + (path && s.has_self) as usize) {
                    Some(a) if r.call => self.call_of(a),
                    Some(a) => self.infer(a),
                    None => Kind::Unknown,
                },
                (None, None) => s.ret,
            });
        }
        Kind::agree(kinds.into_iter())
    }

    fn type_args(&self, a: &syn::AngleBracketedGenericArguments) -> Vec<Ty> {
        a.args
            .iter()
            .filter_map(|a| match a {
                syn::GenericArgument::Type(t) => Some(self.ty(t)),
                _ => None,
            })
            .collect()
    }

    fn ty_kind(&self, t: &syn::Type) -> Kind {
        self.world.result_kind(&self.ty(t), self.file, 0)
    }

    fn ty_call(&self, t: &syn::Type) -> Kind {
        self.world.call_kind_of_ty(&self.ty(t), self.file, 0)
    }

    /// Binds a `let`'s or a parameter's pattern, of type `ty` or the value of `init`.
    fn bind_pat(&mut self, p: &Pat, ty: Option<&syn::Type>, init: Option<&Expr>) {
        let (p, ty) = match p {
            Pat::Type(t) => (&*t.pat, Some(&*t.ty)),
            p => (p, ty),
        };
        let Some(name) = pat_ident(p) else {
            return self.bind_unknown(p);
        };
        let infer_ty = ty.filter(|t| !matches!(t, syn::Type::Infer(_)));
        let value = match (infer_ty, init) {
            (Some(t), _) => self.ty_kind(t),
            (None, Some(e)) => self.infer(e),
            (None, None) => Kind::Unknown,
        };
        let call = match (infer_ty, init) {
            (Some(t), _) => self.ty_call(t),
            (None, Some(e)) => self.call_of(e),
            (None, None) => Kind::Unknown,
        };
        self.bind(name, Binding { value, call });
    }

    /// Binds a function's or closure's parameter: a `Result` its caller hands it is a value
    /// (`withTraceNode`'s message function gets the result it traced, a trace classifier the
    /// result to classify), whose computation ran, and was caught or not, elsewhere; calling a
    /// closure parameter runs its computation here.
    fn bind_param(&mut self, p: &Pat, ty: Option<&syn::Type>) {
        let (p, ty) = match p {
            Pat::Type(t) => (&*t.pat, Some(&*t.ty)),
            p => (p, ty),
        };
        let call = ty.map_or(Kind::Unknown, |t| self.ty_call(t));
        let mut ids = vec![];
        pat_idents(p, &mut ids);
        for id in ids {
            self.bind(
                id,
                Binding {
                    value: Kind::Other,
                    call,
                },
            );
        }
    }

    /// What calling the value `e` returns.
    fn call_of(&mut self, e: &Expr) -> Kind {
        match e {
            Expr::Closure(c) => self.closure_output(c),
            Expr::Paren(p) => self.call_of(&p.expr),
            Expr::Reference(r) => self.call_of(&r.expr),
            Expr::Path(p) => match p.path.get_ident() {
                Some(id) => match self.lookup(&id.to_string()) {
                    Some(b) => b.call,
                    None => self.world.fn_value_kind(&id.to_string()),
                },
                None => self
                    .world
                    .fn_value_kind(&p.path.segments.last().unwrap().ident.to_string()),
            },
            _ => Kind::Unknown,
        }
    }

    fn closure_output(&mut self, c: &syn::ExprClosure) -> Kind {
        if let syn::ReturnType::Type(_, t) = &c.output {
            return self.ty_kind(t);
        }
        self.scopes.push(HashMap::new());
        for p in &c.inputs {
            self.bind_param(p, None);
        }
        let mut k = self.infer(&c.body);
        if k == Kind::Unknown {
            k = self.question_kind(&c.body);
        }
        self.scopes.pop();
        k
    }

    /// The kind of a closure's or block's `Result` from what its `?`s propagate (its tail an
    /// `Ok(..)` that says nothing): a Lean computation's when one of them is.
    fn question_kind(&mut self, body: &Expr) -> Kind {
        struct Q<'c, 'w>(&'c mut Checker<'w>, Kind);
        impl<'ast> Visit<'ast> for Q<'_, '_> {
            fn visit_expr_closure(&mut self, _: &'ast syn::ExprClosure) {}
            fn visit_item(&mut self, _: &'ast syn::Item) {}
            fn visit_block(&mut self, b: &'ast Block) {
                self.0.scopes.push(HashMap::new());
                for s in &b.stmts {
                    self.visit_stmt(s);
                    if let Stmt::Local(l) = s {
                        self.0
                            .bind_pat(&l.pat, None, l.init.as_ref().map(|i| &*i.expr));
                    }
                }
                self.0.scopes.pop();
            }
            fn visit_expr_try(&mut self, t: &'ast syn::ExprTry) {
                let k = self.0.infer(&t.expr);
                self.1 = match (self.1, k) {
                    (Kind::Lean, _) | (_, Kind::Lean) => Kind::Lean,
                    (Kind::Other, _) | (_, Kind::Other) => Kind::Other,
                    (a, _) => a,
                };
                visit::visit_expr_try(self, t);
            }
        }
        let mut q = Q(self, Kind::Unknown);
        q.visit_expr(body);
        q.1
    }

    fn infer_block(&mut self, b: &Block) -> Kind {
        self.scopes.push(HashMap::new());
        let mut k = Kind::Other;
        for (i, s) in b.stmts.iter().enumerate() {
            match s {
                Stmt::Local(l) => {
                    self.bind_pat(&l.pat, None, l.init.as_ref().map(|i| &*i.expr));
                }
                Stmt::Expr(e, None) if i + 1 == b.stmts.len() => k = self.infer(e),
                Stmt::Expr(e, Some(_))
                    if i + 1 == b.stmts.len() && matches!(e, Expr::Return(_)) =>
                {
                    k = Kind::Never;
                }
                _ => {}
            }
        }
        self.scopes.pop();
        k
    }

    /// The kind of the value of `e`.
    fn infer(&mut self, e: &Expr) -> Kind {
        if self.depth > 40 {
            return Kind::Unknown;
        }
        self.depth += 1;
        let k = self.infer_inner(e);
        self.depth -= 1;
        k
    }

    fn infer_inner(&mut self, e: &Expr) -> Kind {
        match e {
            Expr::Paren(p) => self.infer(&p.expr),
            Expr::Group(g) => self.infer(&g.expr),
            Expr::Reference(r) => self.infer(&r.expr),
            Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => self.infer(&u.expr),
            Expr::Path(p) => match p.path.get_ident().map(|i| i.to_string()) {
                Some(s) if s.starts_with("__mx_") => Kind::Unknown,
                Some(s) => self.lookup(&s).map_or(Kind::Other, |b| b.value),
                None => Kind::Other,
            },
            Expr::Call(c) => match &*c.func {
                Expr::Path(p) => {
                    let segs: Vec<String> = p
                        .path
                        .segments
                        .iter()
                        .map(|s| s.ident.to_string())
                        .collect();
                    if segs.len() == 1 {
                        if let Some(b) = self.lookup(&segs[0]) {
                            return b.call;
                        }
                        if segs[0].starts_with("__mx_") {
                            return Kind::Unknown;
                        }
                    }
                    let turbofish = match p.path.segments.last().map(|s| &s.arguments) {
                        Some(syn::PathArguments::AngleBracketed(a)) => self.type_args(a),
                        _ => vec![],
                    };
                    match segs.last().unwrap().as_str() {
                        "Ok" | "Err" => Kind::Unknown,
                        "Some" => Kind::Other,
                        _ => {
                            let cands = self.world.call_cands(&segs, c.args.len(), self.file);
                            let args: Vec<&Expr> = c.args.iter().collect();
                            self.agree(&cands, &args, true, &turbofish)
                        }
                    }
                }
                Expr::Closure(cl) => self.closure_output(cl),
                Expr::Paren(p) => self.call_of(&p.expr),
                _ => Kind::Unknown,
            },
            Expr::MethodCall(c) => {
                let name = c.method.to_string();
                if ADAPTERS.contains(&name.as_str()) {
                    return match self.infer(&c.receiver) {
                        Kind::Other => Kind::Other,
                        k => k,
                    };
                }
                if RESULT_ONLY.contains(&name.as_str()) || OPTION_TOO.contains(&name.as_str()) {
                    return Kind::Other;
                }
                if name == "collect"
                    && let Some(t) = &c.turbofish
                    && let Some(syn::GenericArgument::Type(t)) = t.args.first()
                {
                    return self.ty_kind(t);
                }
                let on_self = matches!(&*c.receiver, Expr::Path(p) if p.path.is_ident("self"));
                let owner = self.owners.last().filter(|_| on_self).map(String::as_str);
                let turbofish = c
                    .turbofish
                    .as_ref()
                    .map(|a| self.type_args(a))
                    .unwrap_or_default();
                let cands = self.world.method_cands(&name, c.args.len(), owner);
                let args: Vec<&Expr> = c.args.iter().collect();
                self.agree(&cands, &args, false, &turbofish)
            }
            Expr::Block(b) => self.infer_block(&b.block),
            Expr::Unsafe(b) => self.infer_block(&b.block),
            Expr::If(i) => match &i.else_branch {
                Some((_, el)) => self.infer_block(&i.then_branch).join(self.infer(el)),
                None => Kind::Other,
            },
            Expr::Match(m) => {
                let mut k = Kind::Never;
                for a in &m.arms {
                    self.scopes.push(HashMap::new());
                    self.bind_unknown(split_guard(&a.pat).0);
                    k = k.join(self.infer(&a.body));
                    self.scopes.pop();
                }
                k
            }
            Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => Kind::Never,
            Expr::Macro(m) => {
                let name = m
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if is_diverging_macro(&m.mac) {
                    Kind::Never
                } else if VALUE_MACROS.contains(&name.as_str()) {
                    Kind::Other
                } else {
                    Kind::Unknown
                }
            }
            Expr::Field(_) | Expr::Index(_) => Kind::Unknown,
            _ => Kind::Other,
        }
    }

    /// A catch at `at` of a `Result` (`scrut`) of kind `k`.
    fn site(
        &mut self,
        at: proc_macro2::Span,
        scrut: proc_macro2::Span,
        k: Kind,
        what: &'static str,
    ) {
        let (line, scrut_line) = (line_of(at), line_of(scrut));
        self.sites.push(Site {
            line,
            scrut_line,
            what,
            known: k == Kind::Lean,
        });
    }

    /// The local a scrutinee is, if it is one.
    fn scrut_ids(e: &Expr) -> Vec<String> {
        match e {
            Expr::Path(p) => p
                .path
                .get_ident()
                .map(|i| vec![i.to_string()])
                .unwrap_or_default(),
            Expr::Paren(p) => Self::scrut_ids(&p.expr),
            _ => vec![],
        }
    }

    fn check_match(&mut self, m: &syn::ExprMatch) {
        if !m.arms.iter().any(|a| result_ctor(&a.pat).is_some()) {
            return;
        }
        let k = self.infer(&m.expr);
        if !k.catchable() {
            return;
        }
        let results = Self::scrut_ids(&m.expr);
        // `throwError msg` run for the exception it throws: the other arms do not return, or
        // make an exception (`Exception::error(ref, msg)`), and the error is the match's value.
        let exception_value = m.arms.iter().all(|a| {
            matches!(err_match(split_guard(&a.pat).0), ErrMatch::All { .. })
                || match &*a.body {
                    Expr::Macro(mac) => is_diverging_macro(&mac.mac),
                    // `Exception::error(..)`.
                    Expr::Call(c) => matches!(&*c.func, Expr::Path(p)
                        if p.path.segments.iter().rev().nth(1).is_some_and(|s| s.ident == "Exception")),
                    _ => false,
                }
        });
        let (guards, passers, bare) = self.handler_ctx();
        let peek = self.lives_on(&m.expr, m.brace_token.span.close().end());
        let mut guarded = false;
        for a in &m.arms {
            let (pat, guard) = split_guard(&a.pat);
            let ErrMatch::All { err, whole } = err_match(pat) else {
                continue;
            };
            let ids = Ids {
                errs: err.iter().cloned().collect(),
                results: results
                    .iter()
                    .cloned()
                    .chain(whole.iter().cloned())
                    .collect(),
                guards: &guards,
                passers: &passers,
                bare,
            };
            let reraises = reraises(&a.body, &ids)
                || exception_value && guard.is_none() && preserves(&a.body, &ids);
            if let Some(g) = guard {
                if mentions(g, &guards) && reraises {
                    guarded = true;
                    continue;
                }
                let bound: Vec<&str> = err.iter().chain(whole.iter()).map(String::as_str).collect();
                if !bound.is_empty() && mentions(g, &bound) {
                    // A catch of what the guard selects.
                    continue;
                }
            }
            if !reraises
                && !guarded
                && !guards_inside(&a.body, &ids)
                && !(peek && exits_ok(&a.body, &ids))
            {
                let what =
                    if whole.is_some() || err.is_none() && !matches!(pat, Pat::TupleStruct(_)) {
                        "a catch-all match arm after `Ok` arms catches every error"
                    } else {
                        "an `Err(..)` match arm catches every error"
                    };
                self.site(pat.span(), m.expr.span(), k, what);
            }
            if guard.is_none() {
                break;
            }
        }
    }

    /// `if let` / `while let` conditions on a `Result`.
    fn check_let_cond(
        &mut self,
        cond: &Expr,
        then: &Block,
        els: Option<&Expr>,
        is_while: bool,
        end: proc_macro2::LineColumn,
    ) {
        // Each `let` of the condition, and whether conditions follow it (whose failure drops the
        // error it bound; conditions before it gate the computation itself).
        let mut lets = vec![];
        fn walk<'a>(e: &'a Expr, out: &mut Vec<(&'a syn::ExprLet, bool)>) {
            match e {
                Expr::Let(l) => out.push((l, false)),
                Expr::Binary(b) if matches!(b.op, syn::BinOp::And(_)) => {
                    let n = out.len();
                    walk(&b.left, out);
                    for l in &mut out[n..] {
                        l.1 = true;
                    }
                    walk(&b.right, out);
                }
                Expr::Paren(p) => walk(&p.expr, out),
                _ => {}
            }
        }
        walk(cond, &mut lets);
        let (guards, passers, bare) = self.handler_ctx();
        for (l, chained) in lets {
            let Some(ctor) = result_ctor(&l.pat) else {
                continue;
            };
            let k = self.infer(&l.expr);
            if !k.catchable() {
                continue;
            }
            let results = Self::scrut_ids(&l.expr);
            let peek = !is_while && self.lives_on(&l.expr, end);
            let caught = if is_while {
                Some("`while let` on a Result drops its error")
            } else if ctor == "Err" {
                let err = match &*l.pat {
                    Pat::TupleStruct(t) if t.elems.len() == 1 => pat_ident(&t.elems[0]),
                    _ => None,
                };
                let ids = Ids {
                    errs: err.into_iter().collect(),
                    results,
                    guards: &guards,
                    passers: &passers,
                    bare,
                };
                let handled = !chained
                    && (block_reraises(then, &ids)
                        || guards_inside_block(then, &ids)
                        || peek
                            && then.stmts.iter().all(|s| {
                                let mut x = Exits {
                                    ids: &ids,
                                    loops: 0,
                                    ok: true,
                                    assigned: false,
                                };
                                x.visit_stmt(s);
                                x.ok
                            }));
                (!handled).then_some("`if let Err(..)` catches every error")
            } else {
                let ids = Ids {
                    errs: vec![],
                    results,
                    guards: &guards,
                    passers: &passers,
                    bare,
                };
                let handled = !chained
                    && (els.is_some_and(|e| reraises(e, &ids))
                        || peek && els.is_none_or(|e| exits_ok(e, &ids)));
                (!handled).then_some("`if let Ok(..)` drops the error")
            };
            if let Some(what) = caught {
                self.site(l.let_token.span, l.expr.span(), k, what);
            }
        }
    }

    fn check_method(&mut self, c: &syn::ExprMethodCall) {
        let name = c.method.to_string();
        let result_only = RESULT_ONLY.contains(&name.as_str());
        if !result_only && !OPTION_TOO.contains(&name.as_str()) {
            return;
        }
        let k = self.infer(&c.receiver);
        let test = name.starts_with("is_");
        if test && self.lives_on(&c.receiver, c.span().end()) {
            return;
        }
        if k == Kind::Lean || result_only && k == Kind::Unknown {
            let what = if result_only {
                "`.ok()`/`.err()`/`.is_ok()`/`.is_err()` drops the error"
            } else {
                "`unwrap_or*`/`map_or*`/`or*` drops the error"
            };
            self.site(c.method.span(), c.receiver.span(), k, what);
        }
    }

    /// A macro invocation's arguments, walked as expressions; `matches!` checked.
    fn check_macro(&mut self, m: &syn::Macro) {
        let name = m
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if name == "matches" {
            let parsed = syn::parse::Parser::parse2(
                |input: syn::parse::ParseStream| {
                    let e: Expr = input.parse()?;
                    input.parse::<syn::Token![,]>()?;
                    let p = Pat::parse_multi_with_leading_vert(input)?;
                    let rest: TokenStream = input.parse()?;
                    Ok((e, p, rest))
                },
                m.tokens.clone(),
            );
            if let Ok((e, p, _)) = parsed {
                let k = self.infer(&e);
                if result_ctor(&p).is_some()
                    && k.catchable()
                    && !self.lives_on(&e, m.delimiter.span().close().end())
                {
                    self.site(
                        m.path.span(),
                        e.span(),
                        k,
                        "`matches!(.., Ok|Err)` drops the error",
                    );
                }
                self.visit_expr(&e);
            }
            return;
        }
        let args = syn::parse::Parser::parse2(
            syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_terminated,
            m.tokens.clone(),
        );
        if let Ok(args) = args {
            for a in &args {
                self.visit_expr(a);
            }
        }
    }

    /// A `macro_rules!`'s expansions, its `$x` fragments made locals of unknown kind.
    fn check_macro_rules(&mut self, m: &syn::Macro) {
        let tts: Vec<TokenTree> = m.tokens.clone().into_iter().collect();
        for w in tts.windows(4) {
            if let (TokenTree::Punct(a), TokenTree::Punct(b), TokenTree::Group(body)) =
                (&w[0], &w[1], &w[2])
                && a.as_char() == '='
                && b.as_char() == '>'
            {
                let stream = substitute(body.stream());
                if let Ok(stmts) = syn::parse::Parser::parse2(Block::parse_within, stream.clone()) {
                    self.scopes.push(HashMap::new());
                    for s in &stmts {
                        self.visit_stmt(s);
                    }
                    self.scopes.pop();
                } else if let Ok(file) = syn::parse2::<syn::File>(stream) {
                    for item in &file.items {
                        self.visit_item(item);
                    }
                }
            }
        }
    }

    fn visit_fn(&mut self, sig: &syn::Signature, block: &Block) {
        let subst = generic_subst(&sig.generics, self.subst.last().unwrap());
        self.subst.push(subst);
        self.scopes.push(HashMap::new());
        for a in &sig.inputs {
            if let syn::FnArg::Typed(t) = a {
                self.bind_param(&t.pat, Some(&t.ty));
            }
        }
        self.bodies.push(quote::ToTokens::to_token_stream(block));
        let throws = match &sig.output {
            syn::ReturnType::Type(_, t) => {
                self.world.error_kind(&self.ty(t), self.file, 0) == Kind::Lean
            }
            syn::ReturnType::Default => false,
        };
        self.throws.push(throws);
        self.visit_block(block);
        self.throws.pop();
        self.bodies.pop();
        self.scopes.pop();
        self.subst.pop();
    }

    /// The names of guards and passers, and whether the function returns the exception to throw.
    fn handler_ctx(&self) -> (Vec<&'w str>, Vec<&'w str>, bool) {
        let throws = self.throws.last().copied().unwrap_or(false);
        (self.guards.clone(), self.passers.clone(), throws)
    }

    /// Whether `e` is a local (`r`, `&r`) its function uses again after `after` (not to bind the
    /// name anew): a test of it (`r.is_err()`, `if let Err(e) = &r`) only looks, the `Result`
    /// living on to be returned.
    fn lives_on(&self, e: &Expr, after: proc_macro2::LineColumn) -> bool {
        let name = match e {
            Expr::Path(p) => p.path.get_ident(),
            Expr::Reference(r) => match &*r.expr {
                Expr::Path(p) => p.path.get_ident(),
                _ => None,
            },
            Expr::Paren(p) => return self.lives_on(&p.expr, after),
            _ => None,
        };
        let (Some(name), Some(body)) = (name, self.bodies.last()) else {
            return false;
        };
        // The body's tokens in order: identifiers with their positions, punctuation, braces.
        enum Tok {
            Ident(String, (usize, usize)),
            Punct(char),
            Brace,
        }
        fn flatten(ts: &TokenStream, out: &mut Vec<Tok>) {
            for t in ts.clone() {
                match t {
                    TokenTree::Ident(i) => {
                        let at = i.span().start();
                        out.push(Tok::Ident(i.to_string(), (at.line, at.column)));
                    }
                    TokenTree::Punct(p) => out.push(Tok::Punct(p.as_char())),
                    TokenTree::Group(g) => {
                        let brace = g.delimiter() == Delimiter::Brace;
                        if brace {
                            out.push(Tok::Brace);
                        }
                        flatten(&g.stream(), out);
                        if brace {
                            out.push(Tok::Brace);
                        }
                    }
                    TokenTree::Literal(_) => {}
                }
            }
        }
        let mut toks = vec![];
        flatten(body, &mut toks);
        let name = name.to_string();
        let Some(i) = toks.iter().position(
            |t| matches!(t, Tok::Ident(n, at) if *n == name && *at > (after.line, after.column)),
        ) else {
            return false;
        };
        // A `let` before it in its statement binds the name anew.
        !toks[..i]
            .iter()
            .rev()
            .take_while(|t| !matches!(t, Tok::Punct(';' | '=') | Tok::Brace))
            .any(|t| matches!(t, Tok::Ident(k, _) if k == "let"))
    }
}

/// A macro expansion with its `$x` fragments as identifiers (`__mx_x`) and its repetitions once.
fn substitute(ts: TokenStream) -> TokenStream {
    let tts: Vec<TokenTree> = ts.into_iter().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < tts.len() {
        match (&tts[i], tts.get(i + 1)) {
            (TokenTree::Punct(p), Some(TokenTree::Ident(id))) if p.as_char() == '$' => {
                let name = if id == "crate" {
                    "crate".to_string()
                } else {
                    format!("__mx_{id}")
                };
                out.push(TokenTree::Ident(proc_macro2::Ident::new(&name, id.span())));
                i += 2;
            }
            (TokenTree::Punct(p), Some(TokenTree::Group(g))) if p.as_char() == '$' => {
                out.extend(substitute(g.stream()));
                i += 2;
                // The separator and the repetition operator.
                for _ in 0..2 {
                    if let Some(TokenTree::Punct(q)) = tts.get(i)
                        && q.as_char() != '$'
                    {
                        let op = matches!(q.as_char(), '*' | '+' | '?');
                        i += 1;
                        if op {
                            break;
                        }
                    }
                }
            }
            (TokenTree::Group(g), _) => {
                let mut ng = proc_macro2::Group::new(g.delimiter(), substitute(g.stream()));
                ng.set_span(g.span());
                out.push(TokenTree::Group(ng));
                i += 1;
            }
            (t, _) => {
                out.push(t.clone());
                i += 1;
            }
        }
    }
    out.into_iter().collect()
}

impl<'ast> Visit<'ast> for Checker<'_> {
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        if !is_test(&f.attrs) {
            self.visit_fn(&f.sig, &f.block);
        }
    }
    fn visit_impl_item_fn(&mut self, f: &'ast syn::ImplItemFn) {
        if !is_test(&f.attrs) {
            self.visit_fn(&f.sig, &f.block);
        }
    }
    fn visit_trait_item_fn(&mut self, f: &'ast syn::TraitItemFn) {
        if let Some(b) = &f.default {
            self.visit_fn(&f.sig, b);
        }
    }
    fn visit_item_mod(&mut self, m: &'ast syn::ItemMod) {
        if !is_test(&m.attrs) {
            visit::visit_item_mod(self, m);
        }
    }
    fn visit_item_impl(&mut self, i: &'ast syn::ItemImpl) {
        if is_test(&i.attrs) {
            return;
        }
        let s = generic_subst(&i.generics, self.subst.last().unwrap());
        let owner = match &*i.self_ty {
            syn::Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
            _ => None,
        };
        self.subst.push(s);
        self.owners.push(owner.unwrap_or_default());
        for item in &i.items {
            self.visit_impl_item(item);
        }
        self.owners.pop();
        self.subst.pop();
    }
    fn visit_item_macro(&mut self, m: &'ast syn::ItemMacro) {
        if m.mac.path.is_ident("macro_rules") {
            self.check_macro_rules(&m.mac);
        } else if let Ok(file) = syn::parse2::<syn::File>(m.mac.tokens.clone()) {
            for item in &file.items {
                self.visit_item(item);
            }
        }
    }
    fn visit_block(&mut self, b: &'ast Block) {
        self.scopes.push(HashMap::new());
        visit::visit_block(self, b);
        self.scopes.pop();
    }
    fn visit_local(&mut self, l: &'ast syn::Local) {
        if let Some(init) = &l.init {
            self.visit_expr(&init.expr);
            if let Some((_, d)) = &init.diverge {
                let k = self.infer(&init.expr);
                if result_ctor(&l.pat).is_some() && k.catchable() {
                    let (guards, passers, bare) = self.handler_ctx();
                    let ids = Ids {
                        errs: vec![],
                        results: Self::scrut_ids(&init.expr),
                        guards: &guards,
                        passers: &passers,
                        bare,
                    };
                    if result_ctor(&l.pat) == Some("Err") || !reraises(d, &ids) {
                        let what = "`let .. else` on a Result drops its error";
                        self.site(l.let_token.span, init.expr.span(), k, what);
                    }
                }
                self.visit_expr(d);
            } else if matches!(l.pat, Pat::Wild(_)) && self.infer(&init.expr) == Kind::Lean {
                self.site(
                    l.let_token.span,
                    init.expr.span(),
                    Kind::Lean,
                    "`let _ =` drops the error",
                );
            }
        }
        let init = l
            .init
            .as_ref()
            .filter(|i| i.diverge.is_none())
            .map(|i| &*i.expr);
        if init.is_some() {
            self.bind_pat(&l.pat, None, init);
        } else {
            self.bind_unknown(&l.pat);
        }
    }
    fn visit_expr_closure(&mut self, c: &'ast syn::ExprClosure) {
        self.scopes.push(HashMap::new());
        for p in &c.inputs {
            self.bind_param(p, None);
        }
        self.visit_expr(&c.body);
        self.scopes.pop();
    }
    fn visit_expr_match(&mut self, m: &'ast syn::ExprMatch) {
        self.check_match(m);
        self.visit_expr(&m.expr);
        for a in &m.arms {
            self.visit_arm(a);
        }
    }
    fn visit_arm(&mut self, a: &'ast syn::Arm) {
        self.scopes.push(HashMap::new());
        let (pat, guard) = split_guard(&a.pat);
        self.bind_unknown(pat);
        if let Some(g) = guard {
            self.visit_expr(g);
        }
        self.visit_expr(&a.body);
        self.scopes.pop();
    }
    fn visit_expr_if(&mut self, i: &'ast syn::ExprIf) {
        let els = i.else_branch.as_ref().map(|(_, e)| &**e);
        let end = i.span().end();
        self.check_let_cond(&i.cond, &i.then_branch, els, false, end);
        self.scopes.push(HashMap::new());
        self.visit_expr(&i.cond);
        self.visit_block(&i.then_branch);
        self.scopes.pop();
        if let Some((_, e)) = &i.else_branch {
            self.visit_expr(e);
        }
    }
    fn visit_expr_while(&mut self, w: &'ast syn::ExprWhile) {
        self.check_let_cond(&w.cond, &w.body, None, true, w.span().end());
        self.scopes.push(HashMap::new());
        self.visit_expr(&w.cond);
        self.visit_block(&w.body);
        self.scopes.pop();
    }
    fn visit_expr_let(&mut self, l: &'ast syn::ExprLet) {
        self.visit_expr(&l.expr);
        self.bind_unknown(&l.pat);
    }
    fn visit_expr_for_loop(&mut self, f: &'ast syn::ExprForLoop) {
        self.visit_expr(&f.expr);
        self.scopes.push(HashMap::new());
        self.bind_unknown(&f.pat);
        self.visit_block(&f.body);
        self.scopes.pop();
    }
    fn visit_expr_method_call(&mut self, c: &'ast syn::ExprMethodCall) {
        // `r.err().expect(..)`: the error taken, a panic when there is none; nothing dropped.
        if matches!(c.method.to_string().as_str(), "expect" | "unwrap")
            && let Expr::MethodCall(inner) = &*c.receiver
            && matches!(inner.method.to_string().as_str(), "err" | "ok")
        {
            self.visit_expr(&inner.receiver);
            for a in &c.args {
                self.visit_expr(a);
            }
            return;
        }
        self.check_method(c);
        visit::visit_expr_method_call(self, c);
    }
    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        self.check_macro(m);
    }
}

/// One finding: a file, a line and what catches there.
pub struct Finding {
    pub file: PathBuf,
    pub line: usize,
    pub what: &'static str,
    /// Whether the `Result` is known to be a Lean computation's (else its type is not known).
    pub known: bool,
}

/// Whether line `n` (1-based) of `lines`, or the comment line before it, carries a mark.
fn marked(lines: &[&str], n: usize) -> bool {
    let at = |i: usize| {
        i >= 1
            && lines
                .get(i - 1)
                .is_some_and(|l| l.contains(MARK) || l.contains(MARK_ALL))
    };
    at(n) || n >= 2 && lines[n - 2].trim_start().starts_with("//") && at(n - 1)
}

/// The catches of one parsed file `text` (file `f` of `world`), marked sites left out.
fn check_file(
    world: &World,
    f: usize,
    file: &syn::File,
    text: &str,
) -> Vec<(usize, &'static str, bool)> {
    let mut c = Checker {
        world,
        guards: world.guards.iter().map(String::as_str).collect(),
        passers: world.passers.iter().map(String::as_str).collect(),
        owners: vec![],
        file: f,
        scopes: vec![HashMap::new()],
        subst: vec![HashMap::new()],
        sites: vec![],
        depth: 0,
        bodies: vec![],
        throws: vec![],
    };
    c.visit_file(file);
    let lines: Vec<&str> = text.lines().collect();
    let mut out: Vec<(usize, &'static str, bool)> = c
        .sites
        .into_iter()
        .filter(|s| !marked(&lines, s.line) && !marked(&lines, s.scrut_line))
        .map(|s| (s.line, s.what, s.known))
        .collect();
    out.sort();
    out.dedup();
    out
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            if p.file_name().is_some_and(|n| n != "gen") {
                rust_files(&p, out);
            }
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// What one file contributes to the index (`krate` its crate, `rel` its path under the crate).
fn index_file(krate: &str, rel: &Path, file: &syn::File) -> FileInfo {
    let mut info = FileInfo::default();
    info.ctx.module = module_of(krate, rel);
    let owner = rel
        .file_stem()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let mut ix = Indexer {
        info: &mut info,
        krate: krate.replace('-', "_"),
        owners: vec![owner],
        subst: vec![HashMap::new()],
    };
    ix.visit_file(file);
    info
}

/// The catches of a Lean computation's `Result` in ported code (spec 003 FR11), under `root`.
pub fn findings(root: &Path) -> Result<Vec<Finding>, String> {
    // Beside the build in pre-push: a few threads are enough.
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get().min(16));
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .map_err(|e| format!("catch check: {e}"))?;
    pool.install(|| findings_in(root))
}

fn findings_in(root: &Path) -> Result<Vec<Finding>, String> {
    let mut files: Vec<(String, PathBuf)> = Vec::new();
    for c in INDEXED {
        let mut fs = Vec::new();
        rust_files(&crate::util::crate_dir(&root, c).join("src"), &mut fs);
        fs.sort();
        files.extend(fs.into_iter().map(|p| (c.to_string(), p)));
    }
    let infos: Vec<FileInfo> = files
        .par_iter()
        .map(|(c, p)| {
            let text = std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
            let file = syn::parse_file(&text).map_err(|e| format!("{}: {e}", p.display()))?;
            let rel = p
                .strip_prefix(crate::util::crate_dir(&root, c).join("src"))
                .unwrap_or(p);
            Ok(index_file(c, rel, &file))
        })
        .collect::<Result<_, String>>()?;
    let world = World::new(infos);
    let mut out: Vec<Finding> = files
        .par_iter()
        .enumerate()
        .filter(|(_, (c, _))| CHECKED.contains(&c.as_str()))
        .map(|(f, (_, p))| {
            let text = std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
            let file = syn::parse_file(&text).map_err(|e| format!("{}: {e}", p.display()))?;
            let rel = p.strip_prefix(root).unwrap_or(p).to_path_buf();
            Ok(check_file(&world, f, &file, &text)
                .into_iter()
                .map(|(line, what, known)| Finding {
                    file: rel.clone(),
                    line,
                    what,
                    known,
                })
                .collect::<Vec<_>>())
        })
        .collect::<Result<Vec<_>, String>>()?
        .into_iter()
        .flatten()
        .collect();
    out.sort_by(|a, b| (&a.file, a.line).cmp(&(&b.file, b.line)));
    Ok(out)
}

/// The errors `cargo xtask unsafe-report --check` reports for the catches (spec 003 FR11).
pub fn check(root: &Path) -> Result<Vec<String>, String> {
    let found = findings(root)?;
    println!(
        "catch check (spec 003 FR11): {} catch(es) of a Lean computation's Result",
        found.len()
    );
    Ok(found
        .iter()
        .map(|f| {
            format!(
                "{}:{}: {} of {}, interrupts and heartbeat errors included (spec 003 FR11): \
                 catch through lean_obj::except's try_catch, try_catch_runtime or \
                 catch_internal_id, or mark a Result that is not a Lean computation's with \
                 `// {MARK}`",
                f.file.display(),
                f.line,
                f.what,
                if f.known {
                    "a Lean computation's Result"
                } else {
                    "a Result the check cannot type"
                }
            )
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The lines of `src` the check reports, `src` indexed alone as a slean-lean file.
    fn found(src: &str) -> Vec<usize> {
        let file = syn::parse_file(src).unwrap();
        let world = World::new(vec![index_file(
            "slean-lean",
            Path::new("elab/x.rs"),
            &file,
        )]);
        check_file(&world, 0, &file, src)
            .into_iter()
            .map(|(l, _, _)| l)
            .collect()
    }

    /// The lines of `src` that end with `// FINDING`.
    fn expected(src: &str) -> Vec<usize> {
        src.lines()
            .enumerate()
            .filter(|(_, l)| l.trim_end().ends_with("// FINDING"))
            .map(|(i, _)| i + 1)
            .collect()
    }

    /// The definitions the snippets use: a Lean computation (`lean`), an `IO` one (`io`), the
    /// guards and handlers of a hand-written `tryCatch`.
    const PRELUDE: &str = r#"
use lean_types::lean::exception::Exception;
type Result<T> = core::result::Result<T, Exception>;
fn lean(m: &mut M) -> Result<u32> { Ok(1) }
fn io() -> std::io::Result<u32> { Ok(1) }
fn log(m: &mut M, e: Exception) -> Result<()> { Ok(()) }
fn with_ref<R>(m: &mut M, x: impl FnOnce(&mut M) -> R) -> R { x(m) }
fn uncatchable(e: &Exception) -> bool { is_interrupt(e) || is_runtime(e) }
fn prepend(e: Exception, msg: u32) -> Exception { if uncatchable(&e) { e } else { e } }
"#;

    /// spec 003 FR11: the check finds the catches that match every error of a Lean computation's
    /// `Result`, which would also catch interrupts and heartbeat errors: `Err(_)` and `Err(e)` arms
    /// that do not re-raise, a catch-all arm after `Ok` arms, `if let`, `let .. else`,
    /// `matches!`, `let _ =`, and `.ok()`, `.is_err()` and `unwrap_or*` on such a `Result`, its
    /// type known through locals, closures and functions that return their closure's value.
    #[test]
    fn catches_of_lean_results_are_found() {
        let src = format!(
            "{PRELUDE}{}",
            r#"
fn f(m: &mut M, flag: bool) -> Result<u32> {
    let a = match lean(m) {
        Ok(v) => v,
        Err(_) => 0, // FINDING
    };
    let b = match lean(m) {
        Ok(v) => Ok(v),
        Err(e) => { // FINDING
            log(m, e)?;
            Ok(0)
        }
    };
    if let Err(e) = lean(m) { // FINDING
        log(m, e)?;
    }
    if let Ok(v) = lean(m) { // FINDING
        return Ok(v);
    }
    let Ok(c) = lean(m) else { return Ok(0) }; // FINDING
    let d = match lean(m) {
        Ok(1) => 1,
        _ => 0, // FINDING
    };
    let e = match lean(m) {
        Ok(v) => v,
        Err(_) if flag => 0, // FINDING
        Err(e) => return Err(e),
    };
    let _ = lean(m); // FINDING
    let g = lean(m).ok(); // FINDING
    let h = lean(m).is_err(); // FINDING
    let i = lean(m).unwrap_or(0); // FINDING
    let j = matches!(lean(m), Ok(_)); // FINDING
    let k = |m: &mut M| lean(m);
    let l = k(m).ok(); // FINDING
    let n = with_ref(m, |m| lean(m)).ok(); // FINDING
    let r = lean(m);
    let o = r.is_ok(); // FINDING
    Ok(0)
}
"#
        );
        assert_eq!(found(&src), expected(&src));
    }

    /// spec 003 FR11: what is not a catch of a Lean computation's `Result`: a handler that
    /// re-raises the error (converted, or through a call that hands it on), a guarded arm, the
    /// catch-all after a guard re-raising interrupts and runtime exceptions (a hand-written
    /// `tryCatch`), `?`, an `if` on the error whose other way re-raises, an error stored for the
    /// code after, a test of a `Result` that is returned after, a value a caller hands in, an
    /// `IO` or `Option` value, and a line marked `// not a Lean exception` or
    /// `// Lean catches every exception here`.
    #[test]
    fn reraises_guards_and_other_results_are_not_catches() {
        let src = format!(
            "{PRELUDE}{}",
            r#"
fn est_out(r: Result<u32>) -> u32 { 0 }
fn is_unsupported(e: &Exception) -> bool { false }
fn classify(r: &Result<u32>) -> u32 { match r { Ok(_) => 1, Err(_) => 0 } }
fn throws(m: &mut M) -> Exception { match lean(m) { Err(e) => e, Ok(_) => unreachable!() } }
fn f(m: &mut M, opt: Option<u32>) -> Result<u32> {
    let a = match lean(m) { Ok(v) => v, Err(e) => return Err(e.into()) };
    let b = match lean(m) { Ok(v) => Ok(v), Err(e) => Err(e) };
    let c = match lean(m) { Ok(v) => v, Err(e) => est_out(Err(e)) };
    let d = match lean(m) {
        Ok(v) => v,
        Err(e) if is_interrupt(&e) || is_runtime(&e) => return Err(e),
        Err(_) => 0,
    };
    let e = match lean(m) {
        Ok(v) => v,
        Err(e) if uncatchable(&e) => return Err(e),
        Err(_) => 0,
    };
    let g = match lean(m) {
        Ok(v) => v,
        Err(e) => if is_unsupported(&e) { 0 } else { return Err(e) },
    };
    let h = match lean(m) { Ok(v) => v, Err(e) => return Err(prepend(e, 1)) };
    let mut err = None;
    if let Err(e) = lean(m) {
        err = Some(e);
    }
    let i = lean(m)?;
    let r = lean(m);
    if r.is_err() {
        log_line();
    }
    let j = r?;
    let k = io().ok();
    let l = opt.unwrap_or(0);
    let n = match std::fs::read("x") { Ok(_) => 1, Err(_) => 0 };
    let o = lean(m).err().expect("it throws");
    let p = match unknown() { Ok(v) => v, Err(_) => 0 }; // not a Lean exception: a test value
    // Lean catches every exception here: `EIO.toBaseIO`.
    let q = lean(m).ok();
    Ok(0)
}
"#
        );
        assert_eq!(found(&src), Vec::<usize>::new());
    }
}
