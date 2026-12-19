//! spec 016: `lean_module_init!`, a crate's module initializers as one table (hand-maintained,
//! checked against the IR by `cargo xtask abi-verify`): per swapped module, its imports, the
//! imports each phase initializes when they differ from Lean's default, the globals its init
//! entries set, its init steps and its `@[extern]` declarations' boxed forms. Each entry expands
//! to the module table `export!` expands (its initializers, statics and steps), the initializers'
//! names derived from the module's (`Name.mangle`); the table to the crate's `entry_points()`.
//!
//! ```ignore
//! lean_obj::lean_module_init! {
//!     "Init.Data.Random" {
//!         imports ["Init.Data.Nat.Basic", "Init.Data.ToString.Basic"];
//!         globals [l_IO_stdGenRef];
//!         steps [exported l_instInhabitedStdGen, init l___private_…_initFn… -> l_IO_stdGenRef];
//!     }
//! }
//! ```
//! A module's `runtime [..]` (the imports its runtime initializer runs: by default every import)
//! and `meta [..]` (those its comptime initializer runs: by default none) are Lean's
//! `emitInitFn` phases; `scalar_globals [l_x: u8]`, `meta_steps [..]` and `extern_boxed [..]`
//! (`l_X___boxed = csym(params) -> ret`, spec 016) are `export!`'s.

use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::{Ident, LitStr, Token, braced, bracketed};

/// One module's entry.
struct Entry {
    module: LitStr,
    imports: Vec<LitStr>,
    runtime: Option<Vec<LitStr>>,
    meta: Option<Vec<LitStr>>,
    globals: Tokens,
    scalar_globals: Tokens,
    steps: Tokens,
    meta_steps: Tokens,
    extern_boxed: Tokens,
}

/// The table: its entries, in the order written.
pub(crate) struct Table {
    entries: Vec<Entry>,
}

fn names(input: ParseStream) -> syn::Result<Vec<LitStr>> {
    let inner;
    bracketed!(inner in input);
    Ok(inner
        .parse_terminated(<LitStr as Parse>::parse, Token![,])?
        .into_iter()
        .collect())
}

fn raw(input: ParseStream) -> syn::Result<Tokens> {
    let inner;
    bracketed!(inner in input);
    inner.parse()
}

impl Parse for Table {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut entries = Vec::new();
        while !input.is_empty() {
            let module: LitStr = input.parse()?;
            let body;
            braced!(body in input);
            let mut e = Entry {
                module,
                imports: Vec::new(),
                runtime: None,
                meta: None,
                globals: Tokens::new(),
                scalar_globals: Tokens::new(),
                steps: Tokens::new(),
                meta_steps: Tokens::new(),
                extern_boxed: Tokens::new(),
            };
            while !body.is_empty() {
                let key: Ident = body.parse()?;
                match key.to_string().as_str() {
                    "imports" => e.imports = names(&body)?,
                    "runtime" => e.runtime = Some(names(&body)?),
                    "meta" => e.meta = Some(names(&body)?),
                    "globals" => e.globals = raw(&body)?,
                    "scalar_globals" => e.scalar_globals = raw(&body)?,
                    "steps" => e.steps = raw(&body)?,
                    "meta_steps" => e.meta_steps = raw(&body)?,
                    "extern_boxed" => e.extern_boxed = raw(&body)?,
                    k => {
                        return Err(syn::Error::new(
                            key.span(),
                            format!(
                                "`{k}`: expected `imports`, `runtime`, `meta`, `globals`, `scalar_globals`, `steps`, `meta_steps` or `extern_boxed`"
                            ),
                        ));
                    }
                }
                body.parse::<Token![;]>()?;
            }
            entries.push(e);
        }
        Ok(Table { entries })
    }
}

/// The `export!` module identifier of `module` (`Init.Data.Nat.Basic` → `init_data_nat_basic`).
fn module_ident(module: &str) -> Ident {
    format_ident!("{}", module.replace('.', "_").to_lowercase())
}

impl Table {
    pub(crate) fn expand(&self) -> syn::Result<Tokens> {
        let mut out = Tokens::new();
        let mut idents = Vec::new();
        for e in &self.entries {
            let name = e.module.value();
            let ident = module_ident(&name);
            let stem = lean_abi::module_initializer(&name);
            let (rt, mt, init) = (
                format_ident!("runtime_initialize_{}", stem),
                format_ident!("meta_initialize_{}", stem),
                format_ident!("initialize_{}", stem),
            );
            let stem_of = |l: &LitStr| lean_abi::module_initializer(&l.value());
            let imports: Vec<Tokens> = e
                .imports
                .iter()
                .map(|l| {
                    let s = stem_of(l);
                    let (a, b, c) = (
                        format_ident!("{}", s),
                        format_ident!("runtime_initialize_{}", s),
                        format_ident!("initialize_{}", s),
                    );
                    quote!(#a: #b, #c;)
                })
                .collect();
            let phase = |l: &LitStr| format_ident!("runtime_initialize_{}", stem_of(l));
            let runtime: Vec<Ident> = e
                .runtime
                .as_ref()
                .unwrap_or(&e.imports)
                .iter()
                .map(phase)
                .collect();
            let meta: Vec<Ident> = e.meta.iter().flatten().map(phase).collect();
            let (globals, scalar_globals, steps, meta_steps) =
                (&e.globals, &e.scalar_globals, &e.steps, &e.meta_steps);
            let extern_boxed = if e.extern_boxed.is_empty() {
                Tokens::new()
            } else {
                let eb = &e.extern_boxed;
                quote!(extern_boxed [ #eb ];)
            };
            out.extend(quote! {
                ::lean_obj::export! {
                    module #ident = #name;
                    initializers #rt, #mt, #init;
                    imports [ #(#imports)* ];
                    phases runtime [#(#runtime),*] meta [#(#meta),*];
                    #extern_boxed
                    globals [#globals];
                    scalar_globals [#scalar_globals];
                    init_steps runtime [#steps] meta [#meta_steps];
                }
            });
            idents.push(ident);
        }
        out.extend(quote! {
            ::lean_obj::export! {
                entry_points [#(#idents),*];
            }
        });
        // spec 011 FR32: canonical post-order DFS rank of every module reachable from `"Lean"` in
        // `initialize_Lean` order, so `computeExtEntries` orders builtin extensions identically to
        // a full `lean_initialize()` even when a driver defers modules (`begin_deferral`, FR85).
        let mut by_name: std::collections::HashMap<String, usize> =
            std::collections::HashMap::with_capacity(self.entries.len());
        for (i, e) in self.entries.iter().enumerate() {
            by_name.insert(e.module.value(), i);
        }
        let mut visited = vec![false; self.entries.len()];
        let mut order: Vec<String> = Vec::new();
        fn dfs(
            idx: usize,
            entries: &[Entry],
            by_name: &std::collections::HashMap<String, usize>,
            visited: &mut [bool],
            order: &mut Vec<String>,
        ) {
            if visited[idx] {
                return;
            }
            visited[idx] = true;
            let e = &entries[idx];
            for imp in &e.imports {
                if let Some(&j) = by_name.get(&imp.value()) {
                    dfs(j, entries, by_name, visited, order);
                }
            }
            if let Some(rt) = &e.runtime {
                for imp in rt {
                    if let Some(&j) = by_name.get(&imp.value()) {
                        dfs(j, entries, by_name, visited, order);
                    }
                }
            }
            order.push(e.module.value());
        }
        if let Some(&root) = by_name.get("Lean") {
            dfs(root, &self.entries, &by_name, &mut visited, &mut order);
        }
        let arms: Vec<Tokens> = order
            .iter()
            .enumerate()
            .map(|(rank, name)| quote!(#name => Some(#rank),))
            .collect();
        out.extend(quote! {
            /// spec 011 FR32: a builtin module's position in `initialize_Lean`'s DFS init order.
            #[allow(dead_code)]
            pub fn builtin_init_rank(module: &str) -> Option<usize> {
                match module {
                    #(#arms)*
                    _ => None,
                }
            }
        });
        Ok(out)
    }
}
