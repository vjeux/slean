//! spec 036 FR12: the workspace's Rust sources as the layout check reads them: every module's
//! names, functions, constants, structs and macros, so that a call or a type in one file is found
//! in another.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// A function (or a constant computed by an expression).
pub struct FnDef {
    pub path: String,
    pub module: Rc<str>,
    pub file: Rc<str>,
    pub sig: syn::Signature,
    pub body: Body,
    /// The type of its `impl` block.
    pub self_ty: Option<syn::Type>,
    /// The type parameters of its `impl` block.
    pub impl_generics: Vec<String>,
    /// Its `#[lean_export]` attributes, or the Lean constant a `lean_const!` computes.
    pub lean: Vec<lean_abi::ExportArgs>,
    /// The symbol an `import!` item names, and whether the item is a closure of it (`pap`).
    pub import: Option<(String, bool)>,
}

pub enum Body {
    None,
    Block(syn::Block),
    Expr(syn::Expr),
}

pub struct StructDef {
    pub path: String,
    pub module: Rc<str>,
    pub generics: Vec<String>,
    /// Its fields: name (or index) and type.
    pub fields: Vec<(String, syn::Type)>,
}

pub struct EnumDef {
    pub path: String,
    pub module: Rc<str>,
    pub generics: Vec<String>,
    pub variants: HashMap<String, Vec<(String, syn::Type)>>,
}

pub struct ConstDef {
    pub module: Rc<str>,
    pub ty: syn::Type,
    pub value: Option<syn::Expr>,
    /// The function that computes it (a `static`'s initializer), or the symbol it is.
    pub init: Option<usize>,
    pub symbol: Option<String>,
}

#[derive(Default)]
pub struct Module {
    pub uses: HashMap<String, Vec<String>>,
    pub globs: Vec<Vec<String>>,
    pub items: HashSet<String>,
}

/// A `#[lean_struct]`/`#[lean_enum]` item.
pub struct LeanItem {
    pub lean: String,
    pub generics: Vec<String>,
}

#[derive(Default)]
pub struct Sources {
    pub modules: HashMap<String, Module>,
    pub crates: HashSet<String>,
    pub fns: Vec<FnDef>,
    pub fn_by_path: HashMap<String, usize>,
    pub structs: HashMap<String, StructDef>,
    pub enums: HashMap<String, EnumDef>,
    pub consts: HashMap<String, ConstDef>,
    pub aliases: HashMap<String, (Rc<str>, Vec<String>, syn::Type)>,
    pub lean_items: HashMap<String, LeanItem>,
    pub macros: HashMap<String, Rc<crate::mbe::Macro>>,
    /// Positional code in macro invocations nobody expands, by file and line.
    pub unread: Vec<(Rc<str>, usize, String)>,
    /// The file and its text, for what a site's line says.
    pub texts: HashMap<Rc<str>, Rc<str>>,
}

fn join(m: &str, n: &str) -> String {
    format!("{m}::{n}")
}

fn generics_of(g: &syn::Generics) -> Vec<String> {
    g.type_params().map(|p| p.ident.to_string()).collect()
}

fn ident(i: &syn::Ident) -> String {
    let s = i.to_string();
    s.strip_prefix("r#").map(String::from).unwrap_or(s)
}

pub fn attr_is(a: &syn::Attribute, name: &str) -> bool {
    a.path().segments.last().is_some_and(|s| s.ident == name)
}

/// Whether an attribute list leaves an item out of the library (`#[cfg(test)]`).
fn is_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        attr_is(a, "test")
            || a.path().is_ident("cfg")
                && a.parse_args::<syn::Path>()
                    .is_ok_and(|p| p.is_ident("test"))
    })
}

fn collect_uses(t: &syn::UseTree, prefix: &mut Vec<String>, m: &mut Module) {
    match t {
        syn::UseTree::Path(p) => {
            prefix.push(ident(&p.ident));
            collect_uses(&p.tree, prefix, m);
            prefix.pop();
        }
        syn::UseTree::Name(n) => {
            let n = ident(&n.ident);
            if n == "self" {
                if let Some(last) = prefix.last() {
                    m.uses.insert(last.clone(), prefix.clone());
                }
            } else {
                let mut p = prefix.clone();
                p.push(n.clone());
                m.uses.insert(n, p);
            }
        }
        syn::UseTree::Rename(r) => {
            let mut p = prefix.clone();
            if r.ident != "self" {
                p.push(ident(&r.ident));
            }
            m.uses.insert(ident(&r.rename), p);
        }
        syn::UseTree::Glob(_) => m.globs.push(prefix.clone()),
        syn::UseTree::Group(g) => {
            for t in &g.items {
                collect_uses(t, prefix, m);
            }
        }
    }
}

/// The names a `use` item brings in, for one inside a function.
pub fn use_names(u: &syn::ItemUse) -> (HashMap<String, Vec<String>>, Vec<Vec<String>>) {
    let mut m = Module::default();
    collect_uses(&u.tree, &mut Vec::new(), &mut m);
    if u.leading_colon.is_some() {
        for p in m.uses.values_mut().chain(m.globs.iter_mut()) {
            p.insert(0, String::new());
        }
    }
    (m.uses, m.globs)
}

/// `import! { fn f(a: &Obj) -> Obj = "l_X"; pap fn g() -> Closure = "l_Y" / 2; … }` and
/// `global! { pub static X: Obj = "l_X"; … }`.
enum Import {
    Fn(syn::Signature, String, bool),
    Static(syn::Ident, syn::Type, String),
}

struct Imports(Vec<Import>);

impl syn::parse::Parse for Imports {
    fn parse(input: syn::parse::ParseStream) -> syn::Result<Self> {
        let mut out = Vec::new();
        while !input.is_empty() {
            input.call(syn::Attribute::parse_outer)?;
            let _: syn::Visibility = input.parse()?;
            let mut pap = false;
            let mut fixed = false;
            while !input.peek(syn::Token![fn]) && !input.peek(syn::Token![unsafe]) {
                if input.peek(syn::Token![static]) {
                    input.parse::<syn::Token![static]>()?;
                    fixed = true;
                    break;
                }
                let k: syn::Ident = input.parse()?;
                pap |= k == "pap";
            }
            let item = if fixed {
                let n: syn::Ident = input.parse()?;
                input.parse::<syn::Token![:]>()?;
                let t: syn::Type = input.parse()?;
                input.parse::<syn::Token![=]>()?;
                Import::Static(n, t, input.parse::<syn::LitStr>()?.value())
            } else {
                let sig: syn::Signature = input.parse()?;
                input.parse::<syn::Token![=]>()?;
                Import::Fn(sig, input.parse::<syn::LitStr>()?.value(), pap)
            };
            while !input.peek(syn::Token![;]) && !input.is_empty() {
                let _: proc_macro2::TokenTree = input.parse()?;
            }
            if input.peek(syn::Token![;]) {
                input.parse::<syn::Token![;]>()?;
            }
            out.push(item);
        }
        Ok(Imports(out))
    }
}

/// `lean_const! { #[…] pub c_x "Lean.x" = expr }`.
struct Const {
    attrs: Vec<syn::Attribute>,
    vis: syn::Visibility,
    name: syn::Ident,
    lean: Option<String>,
    value: syn::Expr,
}

impl syn::parse::Parse for Const {
    fn parse(input: syn::parse::ParseStream) -> syn::Result<Self> {
        let attrs = input.call(syn::Attribute::parse_outer)?;
        let vis = input.parse()?;
        let name = input.parse()?;
        let lean = if input.peek(syn::LitStr) {
            Some(input.parse::<syn::LitStr>()?.value())
        } else {
            None
        };
        input.parse::<syn::Token![=]>()?;
        Ok(Const {
            attrs,
            vis,
            name,
            lean,
            value: input.parse()?,
        })
    }
}

/// Whether source text has code that builds or reads an object by position.
pub fn positional_text(s: &str) -> bool {
    [
        ". field (", ". u8 (", ". u16 (", ". u32 (", ". u64 (", "new_ctor", "ctor (", "field (",
        ".field(", ".u8(", ".u16(", ".u32(", ".u64(", ".take(", "ctor(", "field(",
    ]
    .iter()
    .any(|p| s.contains(p))
}

fn lean_attrs(attrs: &[syn::Attribute]) -> Vec<lean_abi::ExportArgs> {
    attrs
        .iter()
        .filter(|a| attr_is(a, "lean_export"))
        .filter_map(|a| a.parse_args().ok())
        .collect()
}

struct Walk<'a> {
    s: &'a mut Sources,
    file: Rc<str>,
    depth: usize,
}

impl Walk<'_> {
    fn add_fn(&mut self, d: FnDef) {
        let i = self.s.fns.len();
        self.s.fn_by_path.entry(d.path.clone()).or_insert(i);
        self.s.fns.push(d);
    }

    fn unread(&mut self, line: usize, what: &str, text: &str) {
        if positional_text(text) {
            self.s
                .unread
                .push((self.file.clone(), line, format!("{what}!")));
        }
    }

    fn items(&mut self, items: &[syn::Item], module: &str) {
        self.s.modules.entry(module.to_string()).or_default();
        for i in items {
            self.item(i, module);
        }
    }

    fn name(&mut self, module: &str, n: String) {
        self.s
            .modules
            .entry(module.to_string())
            .or_default()
            .items
            .insert(n);
    }

    fn item(&mut self, i: &syn::Item, module: &str) {
        let m: Rc<str> = module.into();
        match i {
            syn::Item::Fn(f) if !is_test(&f.attrs) => {
                let n = ident(&f.sig.ident);
                self.name(module, n.clone());
                self.add_fn(FnDef {
                    path: join(module, &n),
                    module: m,
                    file: self.file.clone(),
                    sig: f.sig.clone(),
                    body: Body::Block((*f.block).clone()),
                    self_ty: None,
                    impl_generics: Vec::new(),
                    lean: lean_attrs(&f.attrs),
                    import: None,
                });
            }
            syn::Item::Impl(im) if !is_test(&im.attrs) => {
                // The type's last path segment, resolved in this module.
                let Some(base) = type_path(&im.self_ty) else {
                    return;
                };
                let generics = generics_of(&im.generics);
                for it in &im.items {
                    if let syn::ImplItem::Fn(f) = it {
                        let n = ident(&f.sig.ident);
                        self.add_fn(FnDef {
                            path: format!("{module}::<{base}>::{n}"),
                            module: m.clone(),
                            file: self.file.clone(),
                            sig: f.sig.clone(),
                            body: Body::Block(f.block.clone()),
                            self_ty: Some((*im.self_ty).clone()),
                            impl_generics: generics.clone(),
                            lean: lean_attrs(&f.attrs),
                            import: None,
                        });
                    }
                }
            }
            syn::Item::Trait(t) => {
                let tn = ident(&t.ident);
                self.name(module, tn.clone());
                for it in &t.items {
                    if let syn::TraitItem::Fn(f) = it
                        && let Some(b) = &f.default
                    {
                        self.add_fn(FnDef {
                            path: format!("{module}::<{tn}>::{}", ident(&f.sig.ident)),
                            module: m.clone(),
                            file: self.file.clone(),
                            sig: f.sig.clone(),
                            body: Body::Block(b.clone()),
                            self_ty: None,
                            impl_generics: Vec::new(),
                            lean: Vec::new(),
                            import: None,
                        });
                    }
                }
            }
            syn::Item::Struct(st) => {
                let n = ident(&st.ident);
                self.name(module, n.clone());
                let path = join(module, &n);
                let generics = generics_of(&st.generics);
                if let Some(lean) = lean_item(&st.attrs) {
                    self.s
                        .lean_items
                        .insert(path.clone(), LeanItem { lean, generics });
                    return;
                }
                let fields = fields_of(&st.fields);
                self.s.structs.insert(
                    path.clone(),
                    StructDef {
                        path,
                        module: m,
                        generics,
                        fields,
                    },
                );
            }
            syn::Item::Enum(en) => {
                let n = ident(&en.ident);
                self.name(module, n.clone());
                let path = join(module, &n);
                let generics = generics_of(&en.generics);
                if let Some(lean) = lean_item(&en.attrs) {
                    self.s
                        .lean_items
                        .insert(path.clone(), LeanItem { lean, generics });
                    return;
                }
                let variants = en
                    .variants
                    .iter()
                    .map(|v| (ident(&v.ident), fields_of(&v.fields)))
                    .collect();
                self.s.enums.insert(
                    path.clone(),
                    EnumDef {
                        path,
                        module: m,
                        generics,
                        variants,
                    },
                );
            }
            syn::Item::Type(t) => {
                let n = ident(&t.ident);
                self.name(module, n.clone());
                self.s.aliases.insert(
                    join(module, &n),
                    (m, generics_of(&t.generics), (*t.ty).clone()),
                );
            }
            syn::Item::Const(c) => self.constant(&c.ident, &c.ty, &c.expr, module),
            syn::Item::Static(c) => self.constant(&c.ident, &c.ty, &c.expr, module),
            syn::Item::Use(u) => {
                let (uses, globs) = use_names(u);
                let md = self.s.modules.entry(module.to_string()).or_default();
                md.uses.extend(uses);
                md.globs.extend(globs);
            }
            syn::Item::Mod(md) if !is_test(&md.attrs) => {
                let n = ident(&md.ident);
                self.name(module, n.clone());
                if let Some((_, items)) = &md.content {
                    self.items(items, &join(module, &n));
                }
            }
            syn::Item::Macro(mc) => self.item_macro(mc, module),
            _ => {}
        }
    }

    /// A constant or a static: a number, or a value a function computes.
    fn constant(&mut self, n: &syn::Ident, ty: &syn::Type, value: &syn::Expr, module: &str) {
        let n = ident(n);
        self.name(module, n.clone());
        let init = (!matches!(value, syn::Expr::Lit(_))).then(|| {
            self.add_fn(FnDef {
                path: format!("{module}::{n} (its value)"),
                module: module.into(),
                file: self.file.clone(),
                sig: syn::parse_quote!(fn value() -> #ty),
                body: Body::Expr(value.clone()),
                self_ty: None,
                impl_generics: Vec::new(),
                lean: Vec::new(),
                import: None,
            });
            self.s.fns.len() - 1
        });
        self.s.consts.insert(
            join(module, &n),
            ConstDef {
                module: module.into(),
                ty: ty.clone(),
                value: Some(value.clone()),
                init,
                symbol: None,
            },
        );
    }

    fn item_macro(&mut self, mc: &syn::ItemMacro, module: &str) {
        let Some(name) = mc.mac.path.segments.last().map(|s| s.ident.to_string()) else {
            return;
        };
        let line = mc.mac.path.segments[0].ident.span().start().line;
        match name.as_str() {
            "macro_rules" => {
                if let Some(id) = &mc.ident
                    && let Ok(def) = crate::mbe::parse_macro_rules(mc.mac.tokens.clone())
                {
                    let def = Rc::new(def);
                    self.s.macros.insert(join(module, &ident(id)), def.clone());
                    self.s.macros.entry(ident(id)).or_insert(def);
                }
            }
            "import" | "global" => match mc.mac.parse_body::<Imports>() {
                Ok(im) => {
                    for i in im.0 {
                        match i {
                            Import::Fn(sig, sym, pap) => {
                                let n = ident(&sig.ident);
                                self.name(module, n.clone());
                                self.add_fn(FnDef {
                                    path: join(module, &n),
                                    module: module.into(),
                                    file: self.file.clone(),
                                    sig,
                                    body: Body::None,
                                    self_ty: None,
                                    impl_generics: Vec::new(),
                                    lean: Vec::new(),
                                    import: Some((sym, pap)),
                                });
                            }
                            Import::Static(n, ty, sym) => {
                                let n = ident(&n);
                                self.name(module, n.clone());
                                self.s.consts.insert(
                                    join(module, &n),
                                    ConstDef {
                                        module: module.into(),
                                        ty,
                                        value: None,
                                        init: None,
                                        symbol: Some(sym),
                                    },
                                );
                            }
                        }
                    }
                }
                Err(_) => self.unread(line, &name, &mc.mac.tokens.to_string()),
            },
            "lean_const" => match mc.mac.parse_body::<Const>() {
                Ok(c) => {
                    let _ = c.vis;
                    let n = ident(&c.name);
                    self.name(module, n.clone());
                    let mut lean = lean_attrs(&c.attrs);
                    if lean.is_empty()
                        && let Some(l) = c.lean
                    {
                        lean.push(lean_abi::ExportArgs {
                            lean: l,
                            ..Default::default()
                        });
                    }
                    let fname = &c.name;
                    self.add_fn(FnDef {
                        path: join(module, &n),
                        module: module.into(),
                        file: self.file.clone(),
                        sig: syn::parse_quote!(fn #fname() -> Obj),
                        body: Body::Expr(c.value),
                        self_ty: None,
                        impl_generics: Vec::new(),
                        lean,
                        import: None,
                    });
                }
                Err(_) => self.unread(line, &name, &mc.mac.tokens.to_string()),
            },
            // The items of a Lean module, written out (`lean_items! { pub fn … }`).
            _ => {
                let toks = mc.mac.tokens.clone();
                let expanded = self
                    .s
                    .macros
                    .get(&join(module, &name))
                    .or_else(|| self.s.macros.get(&name))
                    .cloned()
                    .and_then(|m| crate::mbe::expand(&m, &toks));
                let file = expanded
                    .and_then(|t| syn::parse2::<syn::File>(t).ok())
                    .or_else(|| syn::parse2::<syn::File>(toks.clone()).ok());
                match file {
                    Some(f) if self.depth < 6 => {
                        self.depth += 1;
                        self.items(&f.items, module);
                        self.depth -= 1;
                    }
                    _ => self.unread(line, &name, &toks.to_string()),
                }
            }
        }
    }
}

fn fields_of(f: &syn::Fields) -> Vec<(String, syn::Type)> {
    f.iter()
        .enumerate()
        .map(|(i, f)| {
            (
                f.ident.as_ref().map_or_else(|| i.to_string(), ident),
                f.ty.clone(),
            )
        })
        .collect()
}

/// The Lean name a `#[lean_struct("X")]`/`#[lean_enum("X")]` item declares.
fn lean_item(attrs: &[syn::Attribute]) -> Option<String> {
    let a = attrs
        .iter()
        .find(|a| attr_is(a, "lean_struct") || attr_is(a, "lean_enum"))?;
    let syn::Meta::List(l) = &a.meta else {
        return None;
    };
    l.tokens.clone().into_iter().find_map(|t| match t {
        proc_macro2::TokenTree::Literal(l) => {
            syn::parse_str::<syn::LitStr>(&l.to_string()).ok().map(|s| s.value())
        }
        _ => None,
    })
}

/// The path of a type, its arguments left out (`Foo` of `&Foo<'_>`).
pub fn type_path(t: &syn::Type) -> Option<String> {
    match t {
        syn::Type::Path(p) => Some(
            p.path
                .segments
                .iter()
                .map(|s| ident(&s.ident))
                .collect::<Vec<_>>()
                .join("::"),
        ),
        syn::Type::Reference(r) => type_path(&r.elem),
        syn::Type::Paren(p) => type_path(&p.elem),
        syn::Type::Group(g) => type_path(&g.elem),
        _ => None,
    }
}

impl Sources {
    /// Reads the crates at `dirs` (each a crate's directory).
    pub fn read(root: &Path, dirs: &[PathBuf]) -> Result<Sources, String> {
        let mut s = Sources::default();
        let mut parsed = Vec::new();
        for d in dirs {
            let name = d
                .file_name()
                .map(|n| n.to_string_lossy().replace('-', "_"))
                .unwrap_or_default();
            s.crates.insert(name.clone());
            let src = d.join("src");
            let mut files = Vec::new();
            walk_files(&src, &mut files);
            files.sort();
            for f in files {
                let rel = f.strip_prefix(&src).unwrap_or(&f);
                let mut comps: Vec<String> = rel
                    .with_extension("")
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect();
                if matches!(comps.last().map(String::as_str), Some("lib" | "mod" | "main")) {
                    comps.pop();
                }
                let mut module = name.clone();
                for c in &comps {
                    module.push_str("::");
                    module.push_str(c);
                }
                let text =
                    std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
                let ast =
                    syn::parse_file(&text).map_err(|e| format!("{}: {e}", f.display()))?;
                let file: Rc<str> = f
                    .strip_prefix(root)
                    .unwrap_or(&f)
                    .to_string_lossy()
                    .replace('\\', "/")
                    .into();
                s.texts.insert(file.clone(), text.into());
                parsed.push((file, module, ast));
            }
        }
        s.add(parsed);
        Ok(s)
    }

    /// Adds parsed files (each with its name and module path).
    pub fn add(&mut self, parsed: Vec<(Rc<str>, String, syn::File)>) {
        // `#[path = "x.rs"] mod y;`: the file's module is `y`.
        // Macros first: a file may use one another file defines.
        for (file, module, ast) in &parsed {
            let mut w = Walk {
                s: self,
                file: file.clone(),
                depth: 0,
            };
            macros(&mut w, &ast.items, module);
        }
        for (file, module, ast) in &parsed {
            let mut w = Walk {
                s: self,
                file: file.clone(),
                depth: 0,
            };
            // `mod x;` declares it in its parent (`self.name` on the parent's own walk).
            w.items(&ast.items, module);
        }
    }

    /// The parent of module `m`.
    fn parent(m: &str) -> &str {
        m.rsplit_once("::").map_or(m, |(p, _)| p)
    }

    /// The full path `segs` names in module `m`, through imports and re-exports.
    pub fn resolve(&self, m: &str, segs: &[String]) -> Option<String> {
        self.resolve_rel(m, segs, 0)
    }

    fn resolve_rel(&self, m: &str, segs: &[String], depth: u32) -> Option<String> {
        if depth > 12 || segs.is_empty() {
            return None;
        }
        let rest = &segs[1..];
        let with = |base: &str| -> Vec<String> {
            base.split("::")
                .map(String::from)
                .chain(rest.iter().cloned())
                .collect()
        };
        match segs[0].as_str() {
            "" => return self.resolve_abs(rest, depth + 1),
            "crate" => {
                let root = m.split("::").next().unwrap_or(m);
                return self.resolve_abs(&with(root), depth + 1);
            }
            "self" => return self.resolve_abs(&with(m), depth + 1),
            "super" => {
                let mut p = Self::parent(m).to_string();
                let mut r = rest;
                while r.first().is_some_and(|s| s == "super") {
                    p = Self::parent(&p).to_string();
                    r = &r[1..];
                }
                let v: Vec<String> = p
                    .split("::")
                    .map(String::from)
                    .chain(r.iter().cloned())
                    .collect();
                return self.resolve_abs(&v, depth + 1);
            }
            _ => {}
        }
        if let Some(md) = self.modules.get(m) {
            if md.items.contains(&segs[0]) || md.uses.contains_key(&segs[0]) {
                let v: Vec<String> = m
                    .split("::")
                    .map(String::from)
                    .chain(segs.iter().cloned())
                    .collect();
                return self.resolve_abs(&v, depth + 1);
            }
        }
        if self.crates.contains(&segs[0]) {
            return self.resolve_abs(segs, depth + 1);
        }
        let md = self.modules.get(m)?;
        for g in &md.globs {
            let mut v = g.clone();
            v.extend(segs.iter().cloned());
            if v.first() == segs.first() && g.is_empty() {
                continue;
            }
            // A glob's base resolves in this module; `use super::*` first.
            if g.first() == Some(&segs[0]) && g.len() == 1 {
                continue;
            }
            if let Some(p) = self.resolve_rel(m, &v, depth + 1)
                && self.exists(&p)
            {
                return Some(p);
            }
        }
        None
    }

    fn exists(&self, p: &str) -> bool {
        self.modules.contains_key(p)
            || p.rsplit_once("::").is_some_and(|(m, n)| {
                self.modules.get(m).is_some_and(|m| m.items.contains(n))
                    // An enum's variant, a type's function.
                    || m.rsplit_once("::")
                        .is_some_and(|(m2, t)| self.modules.get(m2).is_some_and(|x| x.items.contains(t)))
            })
    }

    fn resolve_abs(&self, segs: &[String], depth: u32) -> Option<String> {
        if depth > 12 {
            return None;
        }
        let mut n = segs.len();
        while n > 0 {
            let key = segs[..n].join("::");
            if let Some(md) = self.modules.get(&key) {
                let rest = &segs[n..];
                let Some(first) = rest.first() else {
                    return Some(key);
                };
                if md.items.contains(first) {
                    return Some(segs.join("::"));
                }
                if let Some(u) = md.uses.get(first) {
                    let v: Vec<String> =
                        u.iter().cloned().chain(rest[1..].iter().cloned()).collect();
                    // `use self::x::x;` names itself.
                    if v == rest {
                        return Some(segs.join("::"));
                    }
                    return self.resolve_rel(&key, &v, depth + 1);
                }
                for g in &md.globs {
                    let mut v = g.clone();
                    v.extend(rest.iter().cloned());
                    if let Some(p) = self.resolve_rel(&key, &v, depth + 1)
                        && self.exists(&p)
                    {
                        return Some(p);
                    }
                }
                return None;
            }
            n -= 1;
        }
        None
    }
}

fn macros(w: &mut Walk, items: &[syn::Item], module: &str) {
    for i in items {
        match i {
            syn::Item::Macro(m) if m.mac.path.is_ident("macro_rules") => w.item_macro(m, module),
            syn::Item::Mod(md) => {
                if let Some((_, items)) = &md.content {
                    macros(w, items, &join(module, &ident(&md.ident)));
                }
            }
            _ => {}
        }
    }
}

fn walk_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            walk_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}
