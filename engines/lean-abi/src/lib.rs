//! spec 016: `#[lean_export("Lean.Decl.name", …)]` declares a ported Lean declaration's C
//! entries on its Rust function. This crate is what the attribute macro (lean-obj-macros) and
//! xtask (`abi-verify`, `migrate-ports-to-macro`, the crates' port lists) share:
//!
//! - [`ExportArgs`]: the attribute's arguments and their canonical spelling;
//! - [`mangle`]: Lean's `Name.mangle`, the C symbol of a declaration;
//! - [`handles`]: the monad handles and their slots (its `import-handles.txt`);
//! - [`port_block`]: the `export!` port block an attribute on a function stands for, which the macro
//!   expands as `export!` expands a generated one;
//! - [`Skeleton`]: a port block's ABI (its arguments' and result's C kinds and its symbol forms),
//!   which `abi-verify` compares with the block abi-gen derives from the declaration's IR.

#![forbid(unsafe_code)]

pub mod derived;
pub mod import;
pub mod lake_config;
pub mod layout;

use proc_macro2::{Span, TokenStream};
use quote::{format_ident, quote};
use std::fmt::Write as _;
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::{Ident, LitInt, LitStr, Token, Type, bracketed, parenthesized};

/// One kept argument of a `_redArg` form: the full form's argument `x<index>` (borrowed by the
/// reduced form or not), or the world.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RedItem {
    Param { index: usize, borrowed: bool },
    Void,
}

/// The arguments of `#[lean_export(...)]`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExportArgs {
    /// The Lean declaration, as Lean prints it (`«»` escapes, numeric components).
    pub lean: String,
    /// `symbol = "c_name"`: an `@[export c_name]` declaration's C symbol (default: [`mangle`]).
    pub symbol: Option<String>,
    /// `module = "M"`: a constant's module, whose initializer stores its global (spec 002 FR5).
    pub module: Option<String>,
    /// `erased = [i, ..]`: the C positions of erased arguments (`_ O`), not passed to Rust.
    pub erased: Vec<usize>,
    /// `io`: an `IO` declaration with no monad handle: a trailing world argument, an `EIO` result.
    pub io: bool,
    /// `world`: a `BaseIO` declaration: a trailing world argument, its result plain.
    pub world: bool,
    /// `monad = Handle`: the monad handle the function's first argument is, when its type does not
    /// name one (a generic handle).
    pub monad: Option<String>,
    /// `via = "Lean.Monad"`: a compiler-made declaration (no kernel constant) typed by this monad's
    /// handle, as ports.txt's `(via Lean.Monad)`.
    pub via: Option<String>,
    /// `owned_slots = [k, ..]`: the handle slots the declaration takes owned (default borrowed).
    pub owned_slots: Vec<usize>,
    /// `boxed`: the declaration has a `_boxed` form.
    pub boxed: bool,
    /// `red_arg(x1, x3 borrowed, void)`: the arguments of its `_redArg` form.
    pub red_arg: Option<Vec<RedItem>>,
    /// `red_arg_boxed`: the `_redArg` form has a `_boxed` form.
    pub red_arg_boxed: bool,
    /// `repr(x<i> = u8, ..)`: arguments that are enumerations passed as their representation.
    pub reprs: Vec<(usize, String)>,
    /// `ret_repr = u8`: the result is an enumeration returned as its representation.
    pub ret_repr: Option<String>,
    /// `types(x0 = "&lean_types::List<Name>")`: the C type of an argument the function takes as
    /// another type than its C one (generically, `P0`; through a conversion, `impl Borrow<Name>`
    /// for `&Name`): the type its glue receives and converts, as a port block's did.
    pub types: Vec<(usize, String)>,
    /// `types(ret = "u16")`: likewise the C type of the result (an enumeration's view the glue
    /// converts to its representation).
    pub ret_type: Option<String>,
    /// `pending = "reason"`: the glue is type-checked only, neither exported nor swapped in (spec
    /// 016 FR27).
    pub pending: Option<String>,
    /// `slot`: the port's slot entry (spec 016 FR8), which a `#[slot]` import of its symbol calls
    /// in place of the C entry; only such a port has one (abi-verify checks it).
    pub slot: bool,
    /// `ir`: typed from the declaration's IR (the derived pass's entries, ports.txt's `(ir)`).
    pub ir: bool,
}

fn int_list(input: ParseStream) -> syn::Result<Vec<usize>> {
    let content;
    bracketed!(content in input);
    Punctuated::<LitInt, Token![,]>::parse_terminated(&content)?
        .iter()
        .map(|l| l.base10_parse::<usize>())
        .collect()
}

/// `x<i>`: argument `i` of the full form.
fn arg_index(i: &Ident) -> syn::Result<usize> {
    i.to_string()
        .strip_prefix('x')
        .and_then(|n| n.parse().ok())
        .ok_or_else(|| syn::Error::new(i.span(), "an argument of the full form: `x<i>`"))
}

impl Parse for ExportArgs {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let lean: LitStr = input.parse()?;
        let mut a = ExportArgs {
            lean: lean.value(),
            ..Default::default()
        };
        while !input.is_empty() {
            input.parse::<Token![,]>()?;
            if input.is_empty() {
                break;
            }
            let key: Ident = input.parse()?;
            match key.to_string().as_str() {
                "symbol" => {
                    input.parse::<Token![=]>()?;
                    a.symbol = Some(input.parse::<LitStr>()?.value());
                }
                "module" => {
                    input.parse::<Token![=]>()?;
                    a.module = Some(input.parse::<LitStr>()?.value());
                }
                "erased" => {
                    input.parse::<Token![=]>()?;
                    a.erased = int_list(input)?;
                }
                "io" => a.io = true,
                "world" => a.world = true,
                "monad" => {
                    input.parse::<Token![=]>()?;
                    a.monad = Some(input.parse::<Ident>()?.to_string());
                }
                "via" => {
                    input.parse::<Token![=]>()?;
                    a.via = Some(input.parse::<LitStr>()?.value());
                }
                "owned_slots" => {
                    input.parse::<Token![=]>()?;
                    a.owned_slots = int_list(input)?;
                }
                "boxed" => a.boxed = true,
                "red_arg" => {
                    let content;
                    parenthesized!(content in input);
                    let mut items = Vec::new();
                    while !content.is_empty() {
                        let i: Ident = content.parse()?;
                        if i == "void" {
                            items.push(RedItem::Void);
                        } else {
                            let index = arg_index(&i)?;
                            let borrowed = content.peek(Ident)
                                && content.fork().parse::<Ident>()? == "borrowed";
                            if borrowed {
                                content.parse::<Ident>()?;
                            }
                            items.push(RedItem::Param { index, borrowed });
                        }
                        if content.is_empty() {
                            break;
                        }
                        content.parse::<Token![,]>()?;
                    }
                    a.red_arg = Some(items);
                }
                "red_arg_boxed" => a.red_arg_boxed = true,
                "slot" => a.slot = true,
                "repr" => {
                    let content;
                    parenthesized!(content in input);
                    while !content.is_empty() {
                        let i: Ident = content.parse()?;
                        content.parse::<Token![=]>()?;
                        let r: Ident = content.parse()?;
                        a.reprs.push((arg_index(&i)?, r.to_string()));
                        if content.is_empty() {
                            break;
                        }
                        content.parse::<Token![,]>()?;
                    }
                }
                "ret_repr" => {
                    input.parse::<Token![=]>()?;
                    a.ret_repr = Some(input.parse::<Ident>()?.to_string());
                }
                "types" => {
                    let inner;
                    syn::parenthesized!(inner in input);
                    while !inner.is_empty() {
                        let x: Ident = inner.parse()?;
                        if x == "ret" {
                            inner.parse::<Token![=]>()?;
                            a.ret_type = Some(inner.parse::<LitStr>()?.value());
                            if !inner.is_empty() {
                                inner.parse::<Token![,]>()?;
                            }
                            continue;
                        }
                        let i = x
                            .to_string()
                            .strip_prefix('x')
                            .and_then(|n| n.parse::<usize>().ok())
                            .ok_or_else(|| syn::Error::new(x.span(), "expected `x<n>` or `ret`"))?;
                        inner.parse::<Token![=]>()?;
                        let t: LitStr = inner.parse()?;
                        a.types.push((i, t.value()));
                        if !inner.is_empty() {
                            inner.parse::<Token![,]>()?;
                        }
                    }
                }
                "pending" => {
                    input.parse::<Token![=]>()?;
                    a.pending = Some(input.parse::<LitStr>()?.value());
                }
                "ir" => a.ir = true,
                k => {
                    return Err(syn::Error::new(
                        key.span(),
                        format!("`{k}`: not an argument of #[lean_export] (spec 016)"),
                    ));
                }
            }
        }
        Ok(a)
    }
}

fn join(v: &[usize]) -> String {
    v.iter()
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(", ")
}

impl ExportArgs {
    /// The canonical spelling of the arguments (inside `#[lean_export(…)]`), in a fixed order.
    pub fn render(&self) -> String {
        let mut s = format!("{:?}", self.lean);
        if let Some(x) = &self.symbol {
            let _ = write!(s, ", symbol = {x:?}");
        }
        if let Some(m) = &self.module {
            let _ = write!(s, ", module = {m:?}");
        }
        if !self.erased.is_empty() {
            let _ = write!(s, ", erased = [{}]", join(&self.erased));
        }
        if self.io {
            s.push_str(", io");
        }
        if self.world {
            s.push_str(", world");
        }
        if let Some(m) = &self.monad {
            let _ = write!(s, ", monad = {m}");
        }
        if let Some(v) = &self.via {
            let _ = write!(s, ", via = {v:?}");
        }
        if !self.owned_slots.is_empty() {
            let _ = write!(s, ", owned_slots = [{}]", join(&self.owned_slots));
        }
        if self.boxed {
            s.push_str(", boxed");
        }
        if let Some(r) = &self.red_arg {
            let items: Vec<String> = r
                .iter()
                .map(|i| match i {
                    RedItem::Void => "void".to_string(),
                    RedItem::Param { index, borrowed } => {
                        format!("x{index}{}", if *borrowed { " borrowed" } else { "" })
                    }
                })
                .collect();
            let _ = write!(s, ", red_arg({})", items.join(", "));
        }
        if self.red_arg_boxed {
            s.push_str(", red_arg_boxed");
        }
        if self.slot {
            s.push_str(", slot");
        }
        if !self.reprs.is_empty() {
            let items: Vec<String> = self
                .reprs
                .iter()
                .map(|(i, r)| format!("x{i} = {r}"))
                .collect();
            let _ = write!(s, ", repr({})", items.join(", "));
        }
        if let Some(r) = &self.ret_repr {
            let _ = write!(s, ", ret_repr = {r}");
        }
        if !self.types.is_empty() || self.ret_type.is_some() {
            let mut ts: Vec<String> = self
                .types
                .iter()
                .map(|(i, t)| format!("x{i} = {t:?}"))
                .collect();
            if let Some(t) = &self.ret_type {
                ts.push(format!("ret = {t:?}"));
            }
            let _ = write!(s, ", types({})", ts.join(", "));
        }
        if let Some(p) = &self.pending {
            let _ = write!(s, ", pending = {p:?}");
        }
        if self.ir {
            s.push_str(", ir");
        }
        s
    }

    /// The C symbol of the full form.
    pub fn symbol(&self) -> String {
        self.symbol.clone().unwrap_or_else(|| mangle(&self.lean))
    }

    /// The attribute's source line(s) at indentation `indent`, as rustfmt leaves them: one line,
    /// or, past 100 columns and when every argument is a meta item rustfmt reflows (a literal,
    /// a flag, `key = "literal"`, a `red_arg(..)` of plain arguments), one argument a line.
    pub fn attribute(&self, indent: &str) -> String {
        let line = format!("{indent}#[lean_obj::lean_export({})]", self.render());
        let meta = self.erased.is_empty()
            && self.owned_slots.is_empty()
            && self.monad.is_none()
            && self.reprs.is_empty()
            && self.ret_repr.is_none()
            && self.red_arg.as_ref().is_none_or(|r| {
                r.iter()
                    .all(|i| !matches!(i, RedItem::Param { borrowed: true, .. }))
            });
        if line.chars().count() <= 100 || !meta {
            return line;
        }
        let one = ExportArgs {
            lean: self.lean.clone(),
            ..Default::default()
        };
        let rest = self.render();
        let tail = rest.strip_prefix(&one.render()).unwrap_or("");
        let mut args = vec![one.render()];
        args.extend(
            split_top_level(tail.trim_start_matches(", "))
                .into_iter()
                .filter(|a| !a.is_empty()),
        );
        let mut s = format!("{indent}#[lean_obj::lean_export(\n");
        let n = args.len();
        for (i, a) in args.into_iter().enumerate() {
            let _ = writeln!(s, "{indent}    {a}{}", if i + 1 < n { "," } else { "" });
        }
        let _ = write!(s, "{indent})]");
        s
    }
}

/// `a, b(c, d), e = "f, g"` split at its top-level commas.
fn split_top_level(s: &str) -> Vec<String> {
    let (mut out, mut cur, mut depth, mut quoted, mut escaped) =
        (Vec::new(), String::new(), 0i32, false, false);
    for c in s.chars() {
        if quoted {
            cur.push(c);
            match (escaped, c) {
                (true, _) => escaped = false,
                (false, '\\') => escaped = true,
                (false, '"') => quoted = false,
                _ => {}
            }
            continue;
        }
        match c {
            '"' => {
                quoted = true;
                cur.push(c);
            }
            '(' | '[' => {
                depth += 1;
                cur.push(c);
            }
            ')' | ']' => {
                depth -= 1;
                cur.push(c);
            }
            ',' if depth == 0 => out.push(std::mem::take(&mut cur).trim().to_string()),
            _ => cur.push(c),
        }
    }
    out.push(cur.trim().to_string());
    out
}

// ---- Lean's name mangling (a port of Lean's `Name.mangle`, as slean-ir's `Name::mangle`)

enum Comp {
    Str(String),
    Num(u64),
}

/// The name Lean prints as `s` (`Name.toString`): a `«…»` component taken verbatim, any other
/// all-digit component a numeric one (`_private.M.0.f`).
fn parse_name(s: &str) -> Vec<Comp> {
    let mut comps = Vec::new();
    let mut rest = s;
    while !rest.is_empty() {
        let (comp, after) = if let Some(r) = rest.strip_prefix('«') {
            let end = r.find('»').unwrap_or(r.len());
            (
                Comp::Str(r[..end].to_string()),
                r.get(end + '»'.len_utf8()..).unwrap_or(""),
            )
        } else {
            let end = rest.find('.').unwrap_or(rest.len());
            let c = &rest[..end];
            let comp = match c.parse::<u64>() {
                Ok(i) if c.bytes().all(|b| b.is_ascii_digit()) => Comp::Num(i),
                _ => Comp::Str(c.to_string()),
            };
            (comp, &rest[end..])
        };
        comps.push(comp);
        rest = after.strip_prefix('.').unwrap_or(after);
    }
    comps
}

/// `String.Internal.mangle`.
fn mangle_str(s: &str) -> String {
    let mut r = String::with_capacity(s.len());
    for c in s.chars() {
        let v = c as u32;
        if c.is_ascii_alphanumeric() {
            r.push(c);
        } else if c == '_' {
            r.push_str("__");
        } else if v < 0x100 {
            let _ = write!(r, "_x{v:02x}");
        } else if v < 0x10000 {
            let _ = write!(r, "_u{v:04x}");
        } else {
            let _ = write!(r, "_U{v:08x}");
        }
    }
    r
}

fn check_lower_hex(k: usize, s: &[u8]) -> bool {
    s.len() >= k
        && s[..k]
            .iter()
            .all(|&c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
}

/// `checkDisambiguation`: whether a mangled component could be confused with an escape.
fn check_disambiguation(s: &[u8]) -> bool {
    let mut i = 0;
    loop {
        match s.get(i) {
            None => return true,
            Some(b'_') => i += 1,
            Some(b'x') => return check_lower_hex(2, &s[i + 1..]),
            Some(b'u') => return check_lower_hex(4, &s[i + 1..]),
            Some(b'U') => return check_lower_hex(8, &s[i + 1..]),
            Some(c) if c.is_ascii_digit() => return true,
            Some(_) => return false,
        }
    }
}

fn need_disambiguation(prev: &[Comp], next: &str) -> bool {
    matches!(prev.last(), Some(Comp::Str(s)) if s.ends_with('_'))
        || check_disambiguation(next.as_bytes())
}

/// `Name.mangleAux`.
fn mangle_aux(n: &[Comp], r: &mut String) {
    let Some((last, init)) = n.split_last() else {
        return;
    };
    match last {
        Comp::Str(s) => {
            let m = mangle_str(s);
            if init.is_empty() {
                if check_disambiguation(m.as_bytes()) {
                    r.push_str("00");
                }
                r.push_str(&m);
            } else {
                mangle_aux(init, r);
                r.push_str(if need_disambiguation(init, &m) {
                    "_00"
                } else {
                    "_"
                });
                r.push_str(&m);
            }
        }
        Comp::Num(i) => {
            if !init.is_empty() {
                mangle_aux(init, r);
                r.push('_');
            }
            let _ = write!(r, "{i}_");
        }
    }
}

/// `Name.mangle "l_"`: the C symbol of the declaration Lean prints as `lean`.
pub fn mangle(lean: &str) -> String {
    let mut r = String::from("l_");
    mangle_aux(&parse_name(lean), &mut r);
    r
}

/// spec 016: the stem of module `module`'s initializers (`initialize_<stem>`,
/// `runtime_initialize_<stem>`, `meta_initialize_<stem>`): its name mangled as Lean's
/// `Name.mangle ""` (`mkModuleInitializationFunctionName`).
pub fn module_initializer(module: &str) -> String {
    let mut r = String::new();
    mangle_aux(&parse_name(module), &mut r);
    r
}

// ---- Monad handles

/// A monad handle (lean-types' `monad` module) and the slots its compiled functions take: one role
/// per slot, `-` a context, `c` a state cell, `r` a restored state, `s` a scalar reader's value,
/// `v` a value state (no export glue).
#[derive(Debug)]
pub struct Handle {
    pub lean: &'static str,
    pub name: &'static str,
    pub roles: &'static str,
}

/// The monad handles of its `import-handles.txt`.
pub fn handles() -> &'static [Handle] {
    static H: std::sync::OnceLock<Vec<Handle>> = std::sync::OnceLock::new();
    H.get_or_init(|| {
        include_str!("../import-handles.txt")
            .lines()
            .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
            .filter_map(|l| {
                let f: Vec<&'static str> = l.split('\t').collect();
                (f.len() >= 4).then(|| Handle {
                    lean: f[0],
                    name: f[1],
                    roles: f[3].trim(),
                })
            })
            .collect()
    })
}

/// The handle named `name` (`MetaM`, `TermM`, …).
pub fn handle_named(name: &str) -> Option<&'static Handle> {
    handles().iter().find(|h| h.name == name)
}

/// The handle of the Lean monad `lean` (`Lean.Meta.MetaM`, …).
pub fn handle_of_monad(lean: &str) -> Option<&'static Handle> {
    handles()
        .iter()
        .find(|h| h.lean == lean && !h.roles.contains('v'))
}

// ---- The port block an attribute stands for

fn strip(ty: &Type) -> &Type {
    match ty {
        Type::Group(g) => strip(&g.elem),
        Type::Paren(p) => strip(&p.elem),
        t => t,
    }
}

/// The last segment of a path type.
fn last_ident(ty: &Type) -> Option<String> {
    match strip(ty) {
        Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
        _ => None,
    }
}

/// `ty` with a type parameter of the function read as an object (`lean_obj::Obj`, the view every
/// type parameter's argument is), under one reference at most.
fn objectify(ty: &Type, generics: &[String]) -> Type {
    match strip(ty) {
        Type::Path(p)
            if p.qself.is_none()
                && p.path
                    .get_ident()
                    .is_some_and(|i| generics.contains(&i.to_string())) =>
        {
            syn::parse_quote!(::lean_obj::Obj)
        }
        // An argument-position `impl Value` is a type parameter too: the glue passes it an object.
        Type::ImplTrait(_) => syn::parse_quote!(::lean_obj::Obj),
        Type::Reference(r) => {
            let mut r = r.clone();
            r.lifetime = None;
            *r.elem = objectify(&r.elem, generics);
            Type::Reference(r)
        }
        t => t.clone(),
    }
}

/// The `T` of a result type `R<T, ..>` (`Result<T, E>`, `MetaResult<T>`, …).
fn ok_type(ty: &Type) -> Option<Type> {
    let Type::Path(p) = strip(ty) else {
        return None;
    };
    let syn::PathArguments::AngleBracketed(a) = &p.path.segments.last()?.arguments else {
        return None;
    };
    a.args.iter().find_map(|g| match g {
        syn::GenericArgument::Type(t) => Some(t.clone()),
        _ => None,
    })
}

/// The `export!` port block (`port "Lean.Name" = rust { fn sym(..) -> ..; boxed ..; red_arg ..; }`)
/// the attribute `args` on a function of signature `sig` stands for, calling `rust`; `None` for a
/// constant (no argument: its global and its initialization are its module's, spec 002 FR5).
///
/// The function's arguments are the declaration's explicit arguments in order, the erased ones
/// (`erased`) left out; a monadic declaration's first argument is its monad handle (`&mut Handle`,
/// whose slots follow the explicit arguments in C), and its result `Result<T, _>` is the `EIO`
/// result of `T`; an `io` declaration's world follows its arguments.
pub fn port_block(
    args: &ExportArgs,
    sig: &syn::Signature,
    rust: &TokenStream,
) -> Result<Option<TokenStream>, String> {
    let generics: Vec<String> = sig
        .generics
        .params
        .iter()
        .filter_map(|p| match p {
            syn::GenericParam::Type(t) => Some(t.ident.to_string()),
            _ => None,
        })
        .collect();
    let mut tys: Vec<&Type> = Vec::new();
    for a in &sig.inputs {
        match a {
            syn::FnArg::Typed(pt) => tys.push(&pt.ty),
            syn::FnArg::Receiver(_) => {
                return Err("a method: #[lean_export] goes on a free function".into());
            }
        }
    }
    let mut handle = match (&args.monad, &args.via) {
        (Some(m), _) => Some(handle_named(m).ok_or_else(|| {
            format!("monad = {m}: no monad handle of that name (import-handles.txt)")
        })?),
        (None, Some(v)) => Some(handle_of_monad(v).ok_or_else(|| {
            format!("via = {v:?}: no monad with a handle of that name (import-handles.txt)")
        })?),
        _ => None,
    };
    let mut rest: &[&Type] = &tys;
    let first_mut = match tys.first().map(|t| strip(t)) {
        Some(Type::Reference(r)) if r.mutability.is_some() => Some(r),
        _ => None,
    };
    if let Some(r) = first_mut {
        if handle.is_none() {
            let name = last_ident(&r.elem).unwrap_or_default();
            handle = Some(handle_named(&name).ok_or_else(|| {
                format!(
                    "a `&mut {name}` first argument names no monad handle: name it with `monad = …`"
                )
            })?);
        }
        rest = &tys[1..];
    } else if handle.is_some() {
        return Err(
            "a monadic declaration: the function's first argument is its handle (`&mut Handle<'_>`)"
                .into(),
        );
    }
    if let Some(h) = handle
        && h.roles.contains('v')
    {
        return Err(format!(
            "{}: a value-state monad has no export glue (spec 016)",
            h.name
        ));
    }
    if rest.is_empty() && args.erased.is_empty() && !args.io && !args.world && handle.is_none() {
        return Ok(None);
    }
    if args.module.is_some() {
        return Err(
            "module = \"M\" names a constant's module (spec 002 FR5): a function with arguments has none"
                .into(),
        );
    }
    let n_explicit = rest.len() + args.erased.len();
    if let Some(e) = args.erased.iter().find(|e| **e >= n_explicit) {
        return Err(format!(
            "erased = [.., {e}, ..]: past the declaration's {n_explicit} explicit arguments"
        ));
    }
    let mut params: Vec<TokenStream> = Vec::new();
    let mut it = rest.iter();
    for i in 0..n_explicit {
        let x = format_ident!("x{}", i);
        if args.erased.contains(&i) {
            params.push(quote!(#x: _ O));
            continue;
        }
        let rust_ty = it.next().expect("counted");
        // A generic argument's C type is the attribute's (`types(xi = "…")`).
        let ty = match args.types.iter().find(|(j, _)| *j == i) {
            Some((_, t)) => {
                syn::parse_str::<Type>(t).map_err(|e| format!("types(x{i} = {t:?}): {e}"))?
            }
            None => objectify(rust_ty, &generics),
        };
        if let Type::Reference(r) = &ty
            && r.mutability.is_some()
        {
            return Err(format!(
                "argument x{i}: `&mut` is only the monad handle's, as the first argument"
            ));
        }
        match args.reprs.iter().find(|(j, _)| *j == i) {
            Some((_, r)) => {
                let r = Ident::new(r, Span::call_site());
                params.push(quote!(#x: #r as #ty));
            }
            None => params.push(quote!(#x: #ty)),
        }
    }
    let mut n = n_explicit;
    if let Some(h) = handle {
        for (k, role) in h.roles.bytes().enumerate() {
            let x = format_ident!("x{}", n);
            n += 1;
            let kind = if role == b's' {
                quote!(slot scalar u8)
            } else {
                let owned = args.owned_slots.contains(&k).then(|| quote!(owned));
                let cell = match role {
                    b'c' => quote!(cell),
                    b'r' => quote!(restored),
                    _ => quote!(),
                };
                quote!(slot #owned #cell)
            };
            params.push(quote!(#x: #kind));
        }
    }
    if handle.is_some() || args.io || args.world {
        let x = format_ident!("x{}", n);
        params.push(quote!(#x: void));
    }
    let ret_ty: Type = match &sig.output {
        syn::ReturnType::Default => syn::parse_quote!(()),
        syn::ReturnType::Type(_, t) => (**t).clone(),
    };
    let repr = args
        .ret_repr
        .as_ref()
        .map(|r| Ident::new(r, Span::call_site()));
    let ret = if handle.is_some() || args.io {
        let ok = match &args.ret_type {
            Some(s) => syn::parse_str::<Type>(s).map_err(|e| format!("types(ret = {s:?}): {e}"))?,
            None => objectify(
                &ok_type(&ret_ty).unwrap_or_else(|| syn::parse_quote!(::lean_obj::Obj)),
                &generics,
            ),
        };
        match repr {
            Some(r) => quote!(eio #r as #ok),
            None => quote!(eio #ok),
        }
    } else {
        let t = match &args.ret_type {
            Some(s) => syn::parse_str::<Type>(s).map_err(|e| format!("types(ret = {s:?}): {e}"))?,
            None => objectify(&ret_ty, &generics),
        };
        match repr {
            Some(r) => quote!(#r as #t),
            None => quote!(#t),
        }
    };
    let via = handle.map(|h| {
        let h = Ident::new(h.name, Span::call_site());
        quote!(via ::lean_types::monad::#h<'_>)
    });
    let lean = LitStr::new(&args.lean, Span::call_site());
    let sym = Ident::new(&args.symbol(), Span::call_site());
    let boxed = args.boxed.then(|| {
        let b = Ident::new(&mangle(&format!("{}._boxed", args.lean)), Span::call_site());
        quote!(boxed #b;)
    });
    let red = args.red_arg.as_ref().map(|items| {
        let r = Ident::new(
            &mangle(&format!("{}._redArg", args.lean)),
            Span::call_site(),
        );
        let items: Vec<TokenStream> = items
            .iter()
            .map(|i| match i {
                RedItem::Void => quote!(void),
                RedItem::Param { index, borrowed } => {
                    let x = format_ident!("x{}", index);
                    if *borrowed {
                        quote!(#x borrowed)
                    } else {
                        quote!(#x)
                    }
                }
            })
            .collect();
        let rb = args.red_arg_boxed.then(|| {
            let b = format_ident!("{}___boxed", r);
            quote!(boxed #b)
        });
        quote!(red_arg #r(#(#items),*) #rb;)
    });
    Ok(Some(quote! {
        port #lean = #rust {
            fn #sym(#(#params),*) -> #ret #via;
            #boxed
            #red
        }
    }))
}

// ---- A port block's ABI

/// What a port block declares of the C ABI: each argument's kind (`_ O`, `void`, `slot`,
/// `slot owned`, `slot scalar u8`, a scalar's C type, an object `T` or a borrowed one `&T` by
/// its type's last path segment), the result's (`eio T` for an `EIO` result), the monad handle,
/// and the symbols of its forms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Skeleton {
    pub lean: String,
    pub symbol: String,
    pub params: Vec<String>,
    /// Each argument's type as the block writes it (`None` for an erased argument, the world, a
    /// slot, or an enumeration passed as its representation).
    pub tys: Vec<Option<String>>,
    /// The result's type as the block writes it (an `EIO` result's value type; `None` for a
    /// representation).
    pub ret_ty: Option<String>,
    pub ret: String,
    pub via: Option<String>,
    pub boxed: Option<String>,
    pub red_arg: Option<(String, Vec<String>, Option<String>)>,
    /// The arguments that are enumerations passed as their representation (`u8 as T`).
    pub reprs: Vec<usize>,
    /// Whether the result is an enumeration returned as its representation.
    pub ret_repr: bool,
}

/// A scalar's C type (`bool` a `u8`, `char` a `u32`), or `None` for an object.
fn c_scalar(ty: &Type) -> Option<&'static str> {
    Some(match last_ident(ty)?.as_str() {
        "bool" | "u8" => "u8",
        "char" | "u32" => "u32",
        "u16" => "u16",
        "u64" => "u64",
        "usize" => "usize",
        "f32" => "f32",
        "f64" => "f64",
        _ => return None,
    })
    .filter(|_| matches!(strip(ty), Type::Path(p) if p.path.segments.len() == 1))
}

/// A type by its last path segment, its generic arguments likewise, through `rename` (a source
/// file's `use … as …` and `type … = …;`).
fn type_name(ty: &Type, rename: &dyn Fn(&str) -> String) -> String {
    match strip(ty) {
        Type::Path(p) => {
            let Some(seg) = p.path.segments.last() else {
                return String::new();
            };
            let mut s = rename(&seg.ident.to_string());
            if let syn::PathArguments::AngleBracketed(a) = &seg.arguments {
                let args: Vec<String> = a
                    .args
                    .iter()
                    .filter_map(|g| match g {
                        syn::GenericArgument::Type(t) => Some(type_name(t, rename)),
                        _ => None,
                    })
                    .collect();
                if !args.is_empty() {
                    let _ = write!(s, "<{}>", args.join(", "));
                }
            }
            s
        }
        Type::Reference(r) => format!("&{}", type_name(&r.elem, rename)),
        Type::Tuple(t) if t.elems.is_empty() => "()".into(),
        t => quote!(#t).to_string(),
    }
}

/// An argument's or a result's kind: a scalar's C type, or the object type's name.
fn value_kind(ty: &Type, rename: &dyn Fn(&str) -> String) -> String {
    match c_scalar(ty) {
        Some(c) => c.to_string(),
        None => type_name(ty, rename),
    }
}

struct SkParam(String);

impl Parse for SkParam {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let _name: Ident = input.parse()?;
        input.parse::<Token![:]>()?;
        if input.peek(Token![_]) {
            input.parse::<Token![_]>()?;
            let c: Ident = input.parse()?;
            return Ok(SkParam(format!("_ {c}")));
        }
        if peek_word(input, "void") {
            input.parse::<Ident>()?;
            return Ok(SkParam("void".into()));
        }
        if peek_word(input, "slot") {
            input.parse::<Ident>()?;
            if peek_word(input, "scalar") {
                input.parse::<Ident>()?;
                let c: Ident = input.parse()?;
                return Ok(SkParam(format!("slot scalar {c}")));
            }
            let owned = peek_word(input, "owned");
            if owned {
                input.parse::<Ident>()?;
            }
            if peek_word(input, "cell") || peek_word(input, "restored") {
                input.parse::<Ident>()?;
            }
            return Ok(SkParam(if owned { "slot owned" } else { "slot" }.into()));
        }
        if peek_word(input, "cell") && !input.peek2(Token![,]) && !input.peek2(Token![::]) {
            input.parse::<Ident>()?;
        }
        let ty: Type = input.parse()?;
        if input.peek(Token![as]) {
            input.parse::<Token![as]>()?;
            let view: Type = input.parse()?;
            // The representation, then (after `\u{2}`) the view the glue converts it to.
            return Ok(SkParam(format!(
                "\u{1}{}\u{2}{}",
                c_scalar(&ty).unwrap_or("?"),
                quote!(#view)
            )));
        }
        // Kept raw here; [`Skeleton::parse`] names the types through its renames.
        Ok(SkParam(format!("\u{0}{}", quote!(#ty))))
    }
}

fn peek_word(input: ParseStream, w: &str) -> bool {
    input.peek(Ident) && input.fork().parse::<Ident>().is_ok_and(|i| i == w)
}

impl Skeleton {
    /// The ABI of the port block `text` (`port "…" = path { fn …; boxed …; red_arg …; }`), its
    /// object types named through `rename`.
    pub fn parse(text: &str, rename: &dyn Fn(&str) -> String) -> Result<Skeleton, String> {
        let tokens: TokenStream = text.parse().map_err(|e| format!("not a port block: {e}"))?;
        let parser = |input: ParseStream| -> syn::Result<Skeleton> {
            let port: Ident = input.parse()?;
            if port != "port" {
                return Err(syn::Error::new(port.span(), "expected `port`"));
            }
            let lean: LitStr = input.parse()?;
            input.parse::<Token![=]>()?;
            let _path: syn::Path = input.parse()?;
            while input.peek(Ident) {
                input.parse::<Ident>()?;
            }
            let body;
            syn::braced!(body in input);
            body.parse::<Token![fn]>()?;
            let symbol: Ident = body.parse()?;
            let ps;
            parenthesized!(ps in body);
            let raw: Vec<SkParam> = Punctuated::<SkParam, Token![,]>::parse_terminated(&ps)?
                .into_iter()
                .collect();
            body.parse::<Token![->]>()?;
            let eio = peek_word(&body, "eio");
            if eio {
                body.parse::<Ident>()?;
            }
            let rty: Type = body.parse()?;
            let ret_ty = (!body.peek(Token![as])).then(|| quote!(#rty).to_string());
            let mut ret = value_kind(&rty, rename);
            let ret_repr = body.peek(Token![as]);
            if ret_repr {
                body.parse::<Token![as]>()?;
                let _: Type = body.parse()?;
                ret = c_scalar(&rty).unwrap_or("?").to_string();
            }
            if eio {
                ret = format!("eio {ret}");
            }
            let via = if peek_word(&body, "via") {
                body.parse::<Ident>()?;
                let h: Type = body.parse()?;
                last_ident(&h)
            } else {
                None
            };
            body.parse::<Token![;]>()?;
            let (mut boxed, mut red_arg) = (None, None);
            while !body.is_empty() {
                let k: Ident = body.parse()?;
                if k == "boxed" {
                    boxed = Some(body.parse::<Ident>()?.to_string());
                    body.parse::<Token![;]>()?;
                } else if k == "red_arg" {
                    let rsym: Ident = body.parse()?;
                    let rs;
                    parenthesized!(rs in body);
                    let mut items = Vec::new();
                    while !rs.is_empty() {
                        let i: Ident = rs.parse()?;
                        let b = peek_word(&rs, "borrowed");
                        if b {
                            rs.parse::<Ident>()?;
                        }
                        items.push(format!("{i}{}", if b { " borrowed" } else { "" }));
                        if rs.is_empty() {
                            break;
                        }
                        rs.parse::<Token![,]>()?;
                    }
                    let rb = if peek_word(&body, "boxed") {
                        body.parse::<Ident>()?;
                        Some(body.parse::<Ident>()?.to_string())
                    } else {
                        None
                    };
                    body.parse::<Token![;]>()?;
                    red_arg = Some((rsym.to_string(), items, rb));
                } else {
                    return Err(syn::Error::new(k.span(), "expected `boxed` or `red_arg`"));
                }
            }
            let mut reprs = Vec::new();
            // A representation's view (`u8 as T`: `T`) is the argument's written type too.
            let tys: Vec<Option<String>> = raw
                .iter()
                .map(|SkParam(s)| {
                    s.strip_prefix('\u{0}').map(String::from).or_else(|| {
                        s.strip_prefix('\u{1}')
                            .and_then(|r| r.split_once('\u{2}'))
                            .map(|(_, v)| v.to_string())
                    })
                })
                .collect();
            let params = raw
                .into_iter()
                .enumerate()
                .map(|(i, SkParam(s))| {
                    if let Some(c) = s.strip_prefix('\u{1}') {
                        reprs.push(i);
                        return c.split('\u{2}').next().unwrap_or(c).to_string();
                    }
                    match s.strip_prefix('\u{0}') {
                        Some(t) => match syn::parse_str::<Type>(t) {
                            Ok(ty) => value_kind(&ty, rename),
                            Err(_) => t.to_string(),
                        },
                        None => s,
                    }
                })
                .collect();
            Ok(Skeleton {
                lean: lean.value(),
                symbol: symbol.to_string(),
                params,
                tys,
                ret_ty,
                ret,
                via,
                boxed,
                red_arg,
                reprs,
                ret_repr,
            })
        };
        syn::parse::Parser::parse2(parser, tokens).map_err(|e| e.to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016: the attribute's C symbols are Lean's `Name.mangle` (each printed by the
    /// generated exports of v4.36.0, as abi-gen named them from the IR).
    #[test]
    fn symbols_are_leans_mangled_names() {
        for (lean, c) in [
            ("Lean.mkCasesOnName", "l_Lean_mkCasesOnName"),
            ("Lean.instToLevel_1", "l_Lean_instToLevel__1"),
            (
                "_private.Lean.AuxRecursor.0.Lean.initFn._@.Lean.AuxRecursor.4193738739._hygCtx._hyg.2",
                "l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_4193738739____hygCtx___hyg_2_",
            ),
            ("Lean.privateToUserName?", "l_Lean_privateToUserName_x3f"),
            ("Lean.isAuxRecursor._boxed", "l_Lean_isAuxRecursor___boxed"),
        ] {
            assert_eq!(mangle(lean), c, "{lean}");
        }
    }

    /// spec 016: a long attribute of meta items renders as rustfmt lays it out (generated
    /// files stay rustfmt-stable); others stay on one line, as rustfmt leaves them.
    #[test]
    fn attributes_render_as_rustfmt_leaves_them() {
        let a = ExportArgs {
            lean: "Lean.Elab.Term.something.very.long.name._closed_1".into(),
            pending: Some("generated constants, off until their landing gate".into()),
            ..Default::default()
        };
        assert_eq!(
            a.attribute(""),
            "#[lean_obj::lean_export(\n    \"Lean.Elab.Term.something.very.long.name._closed_1\",\n    pending = \"generated constants, off until their landing gate\"\n)]"
        );
        let b = ExportArgs {
            lean: "_private.LeanExport.Basic.0.Lean.ReducibilityHints.toJson".into(),
            erased: vec![0, 2],
            boxed: true,
            ..Default::default()
        };
        assert_eq!(b.attribute("").lines().count(), 1);
    }

    /// spec 016: an attribute reads back as it renders.
    #[test]
    fn arguments_round_trip() {
        let text = r#""Lean.X", erased = [0, 2], monad = MetaM, owned_slots = [1], boxed, red_arg(x1, x3 borrowed, void), red_arg_boxed, repr(x1 = u8), pending = "why""#;
        let a: ExportArgs = syn::parse_str(text).unwrap();
        assert_eq!(a.render(), text);
        let b: ExportArgs = syn::parse_str(&a.render()).unwrap();
        assert_eq!(a, b);
    }

    /// spec 016: a monadic function's port block: the handle's slots after the explicit
    /// arguments, the world last, the result `EIO`.
    #[test]
    fn a_monadic_function_takes_its_handles_slots() {
        let f: syn::ItemFn = syn::parse_str(
            "fn f(m: &mut MetaM<'_>, e: &Expr, n: u8) -> MetaResult<Expr> { todo!() }",
        )
        .unwrap();
        let a: ExportArgs = syn::parse_str(r#""Lean.Meta.f", erased = [0], boxed"#).unwrap();
        let b = port_block(&a, &f.sig, &quote!(crate::f)).unwrap().unwrap();
        let sk = Skeleton::parse(&b.to_string(), &|s| s.to_string()).unwrap();
        assert_eq!(
            sk.params,
            ["_ O", "&Expr", "u8", "slot", "slot", "slot", "slot", "void"]
        );
        assert_eq!(sk.ret, "eio Expr");
        assert_eq!(sk.via.as_deref(), Some("MetaM"));
        assert_eq!(sk.boxed.as_deref(), Some("l_Lean_Meta_f___boxed"));
    }

    /// spec 016: a function of no argument is a constant: no port block.
    #[test]
    fn a_function_of_no_argument_is_a_constant() {
        let f: syn::ItemFn = syn::parse_str("fn c() -> Name { todo!() }").unwrap();
        let a: ExportArgs = syn::parse_str(r#""Lean.c""#).unwrap();
        assert!(port_block(&a, &f.sig, &quote!(crate::c)).unwrap().is_none());
    }

    /// spec 002 FR5: a constant names its module (`module = "M"`, after `symbol`), whose
    /// initializer stores its global; a function with arguments has none.
    #[test]
    fn a_constant_names_its_module() {
        let text = r#""Lean.c", symbol = "c_sym", module = "Lean.M""#;
        let a: ExportArgs = syn::parse_str(text).unwrap();
        assert_eq!(a.module.as_deref(), Some("Lean.M"));
        assert_eq!(a.render(), text);
        let c: syn::ItemFn = syn::parse_str("fn c() -> Name { todo!() }").unwrap();
        assert!(port_block(&a, &c.sig, &quote!(crate::c)).unwrap().is_none());
        let f: syn::ItemFn = syn::parse_str("fn f(n: &Name) -> Name { todo!() }").unwrap();
        let e = port_block(&a, &f.sig, &quote!(crate::f)).unwrap_err();
        assert!(e.contains("a constant's module"), "{e}");
    }

    /// spec 016: a `BaseIO` declaration (`world`) takes the world last and returns its result
    /// plain; `io`'s result is `EIO`.
    #[test]
    fn a_base_io_function_takes_the_world_and_returns_plain() {
        let f: syn::ItemFn = syn::parse_str("fn new() -> CancelToken { todo!() }").unwrap();
        let a: ExportArgs = syn::parse_str(r#""IO.CancelToken.new", world, boxed"#).unwrap();
        assert_eq!(a.render(), r#""IO.CancelToken.new", world, boxed"#);
        let b = port_block(&a, &f.sig, &quote!(crate::new))
            .unwrap()
            .unwrap();
        let sk = Skeleton::parse(&b.to_string(), &|s| s.to_string()).unwrap();
        assert_eq!(sk.params, ["void"]);
        assert_eq!(sk.ret, "CancelToken");
        let io: ExportArgs = syn::parse_str(r#""IO.f", io"#).unwrap();
        let g: syn::ItemFn = syn::parse_str("fn g() -> Result<Name, IoError> { todo!() }").unwrap();
        let b = port_block(&io, &g.sig, &quote!(crate::g)).unwrap().unwrap();
        let sk = Skeleton::parse(&b.to_string(), &|s| s.to_string()).unwrap();
        assert_eq!(sk.ret, "eio Name");
    }

    /// spec 016: an argument-position `impl Trait` is a type parameter: the glue passes the
    /// function an object (`impl Trait` names no type its C argument could take).
    #[test]
    fn an_impl_trait_argument_takes_an_object() {
        let f: syn::ItemFn =
            syn::parse_str("fn of_build(to_json: impl Value, trace: &Obj) -> Obj { todo!() }")
                .unwrap();
        let a: ExportArgs = syn::parse_str(r#""Lake.f""#).unwrap();
        let b = port_block(&a, &f.sig, &quote!(crate::of_build))
            .unwrap()
            .unwrap();
        assert!(!b.to_string().contains("impl"), "{b}");
        let sk = Skeleton::parse(&b.to_string(), &|s| s.to_string()).unwrap();
        assert_eq!(sk.params, ["Obj", "&Obj"]);
    }
}
