//! spec 016 FR50/FR51: the functions `#[derive(lean_derive::LakeConfig)]` writes for a Lake
//! configuration type, by Lean declaration: `T.mkDeclFields` (private in
//! `Lake.CLI.Translate.Lean`), `T.toToml` (private in `Lake.CLI.Translate.Toml`) and
//! `T.decodeToml` (public), each written when the item's `#[lake(..)]` gives its parameters. One
//! description for both readers: lean-derive names and types the functions it writes from it, and
//! xtask's `#[lean_export]` scanner reads an attributed crate's derive items through it (a proc
//! macro's output is not visible to it). `#[lake(.., export)]` makes lean-derive attribute each
//! function with `#[lean_obj::lean_export("<declaration>")]`, and `export(to_toml(boxed,
//! red_arg(x1, x2)), ..)` gives a function's attribute its options (the IR's block: its `_boxed`
//! and `_redArg` entries); a crate that still lists its ports in ports.txt leaves it out (its port
//! blocks export them).

use crate::ExportArgs;
use crate::derived::{DerivedExport, DerivedKind};
use proc_macro2::{TokenStream, TokenTree};
use quote::{format_ident, quote};
use syn::parse::{ParseStream, Parser};
use syn::punctuated::Punctuated;
use syn::{FnArg, Ident, LitStr, Token};

/// The item-level options this module reads; lean-derive reads the rest (`named`, `empty`, the
/// runtimes) itself.
#[derive(Default)]
pub struct LakeItem {
    /// `config = "Lake.T"`: the configuration type.
    pub config: Option<String>,
    pub mk_decl_fields: Option<Punctuated<FnArg, Token![,]>>,
    pub to_toml: Option<Punctuated<FnArg, Token![,]>>,
    pub decode_toml: Option<Punctuated<FnArg, Token![,]>>,
    /// `export`: each function carries its `#[lean_export]`.
    pub export: bool,
    /// `export(<function>(<options>), ..)`: a function's `#[lean_export]` options, by its kind
    /// (`mk_decl_fields`, `to_toml`, `decode_toml`).
    pub export_opts: Vec<(String, TokenStream)>,
}

/// `T`'s snake case (`InputDirConfig` → `input_dir_config`), the functions' Rust stem.
pub fn snake(s: &str) -> String {
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if c.is_ascii_uppercase() {
            if i > 0 {
                out.push('_');
            }
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

/// The item's `#[lake(..)]` options this module reads, the others skipped.
pub fn item(input: &syn::DeriveInput) -> syn::Result<LakeItem> {
    let mut o = LakeItem::default();
    for a in input.attrs.iter().filter(|a| a.path().is_ident("lake")) {
        a.parse_args_with(|s: ParseStream| {
            while !s.is_empty() {
                let k: Ident = s.parse()?;
                match k.to_string().as_str() {
                    "config" => {
                        s.parse::<Token![=]>()?;
                        o.config = Some(s.parse::<LitStr>()?.value());
                    }
                    "export" => {
                        o.export = true;
                        if s.peek(syn::token::Paren) {
                            let c;
                            syn::parenthesized!(c in s);
                            while !c.is_empty() {
                                let f: Ident = c.parse()?;
                                let opts;
                                syn::parenthesized!(opts in c);
                                o.export_opts.push((f.to_string(), opts.parse()?));
                                if !c.is_empty() {
                                    c.parse::<Token![,]>()?;
                                }
                            }
                        }
                    }
                    f @ ("mk_decl_fields" | "to_toml" | "decode_toml") => {
                        let c;
                        syn::parenthesized!(c in s);
                        let p = Punctuated::<FnArg, Token![,]>::parse_terminated(&c)?;
                        match f {
                            "mk_decl_fields" => o.mk_decl_fields = Some(p),
                            "to_toml" => o.to_toml = Some(p),
                            _ => o.decode_toml = Some(p),
                        }
                    }
                    // Another reader's option: its tokens up to the next top-level comma.
                    _ => {
                        while !s.is_empty() && !s.peek(Token![,]) {
                            s.parse::<TokenTree>()?;
                        }
                    }
                }
                if !s.is_empty() {
                    s.parse::<Token![,]>()?;
                }
            }
            Ok(())
        })?;
    }
    Ok(o)
}

/// The functions `#[derive(LakeConfig)]` writes for `input`: their declarations, Rust names and
/// signatures (no bodies: lean-derive writes them).
pub fn exports(input: &syn::DeriveInput) -> syn::Result<Vec<DerivedExport>> {
    let o = item(input)?;
    let config = o
        .config
        .clone()
        .ok_or_else(|| syn::Error::new_spanned(&input.ident, "`#[lake(config = \"Lake.T\")]`"))?;
    let last = config.rsplit('.').next().unwrap_or(&config);
    let base = snake(last);
    let mut out = Vec::new();
    let mut errors: Vec<syn::Error> = Vec::new();
    let mut push = |lean: String,
                    suffix: &str,
                    params: &Option<Punctuated<FnArg, Token![,]>>,
                    ret: TokenStream,
                    fr: &str| {
        let Some(ps) = params else {
            return;
        };
        let rust = format_ident!("{base}_{suffix}");
        let sig: syn::Signature = syn::parse_quote!(fn #rust(#ps) -> #ret);
        // The function's `#[lean_export]` options, as `export(..)` gives them.
        let args = match o.export_opts.iter().find(|(f, _)| f == suffix) {
            Some((_, opts)) if !opts.is_empty() => {
                let l = LitStr::new(&lean, proc_macro2::Span::call_site());
                match syn::parse2::<ExportArgs>(quote!(#l, #opts)) {
                    Ok(a) => a,
                    Err(e) => {
                        errors.push(e);
                        return;
                    }
                }
            }
            _ => ExportArgs {
                lean: lean.clone(),
                ..ExportArgs::default()
            },
        };
        out.push(DerivedExport {
            doc: format!("`{lean}` (spec 016 {fr})."),
            args,
            lean,
            kind: DerivedKind::Fn { rust, extra: 0 },
            sig,
            body: TokenStream::new(),
        });
    };
    push(
        format!("_private.Lake.CLI.Translate.Lean.0.{config}.mkDeclFields"),
        "mk_decl_fields",
        &o.mk_decl_fields,
        quote!(::lean_obj::LArray<::lean_types::init::prelude::TSyntax>),
        "FR50",
    );
    push(
        format!("_private.Lake.CLI.Translate.Toml.0.{config}.toToml"),
        "to_toml",
        &o.to_toml,
        quote!(::lean_obj::Obj),
        "FR50",
    );
    push(
        format!("{config}.decodeToml"),
        "decode_toml",
        &o.decode_toml,
        quote!(::lean_obj::Obj),
        "FR51",
    );
    if let Some(e) = errors.into_iter().next() {
        return Err(e);
    }
    // An option for a function that is not written: a typo.
    for (f, _) in &o.export_opts {
        if !out
            .iter()
            .any(|e| e.sig.ident.to_string().ends_with(&format!("_{f}")))
        {
            return Err(syn::Error::new_spanned(
                &input.ident,
                format!("`export({f}(..))`: no `{f}(..)` function"),
            ));
        }
    }
    Ok(out)
}

/// Whether the item asks for `#[lean_export]` attributes.
pub fn exported(input: &syn::DeriveInput) -> syn::Result<bool> {
    Ok(item(input)?.export)
}

/// Parses an item's `#[lake(..)]` attribute tokens alone (for tests and tools holding only the
/// attribute).
pub fn parse_item(tokens: TokenStream) -> syn::Result<syn::DeriveInput> {
    let p = |s: ParseStream| s.parse::<syn::DeriveInput>();
    p.parse2(tokens)
}

#[cfg(test)]
mod tests {
    use super::*;
    use quote::ToTokens;

    /// spec 016 FR50/FR51: a configuration's derive item names its three functions: their Lean
    /// declarations (the encoders private in Lake's translators, the decoder public), Rust names
    /// and signatures; the other readers' options are skipped, and `export` read.
    #[test]
    fn a_lake_configuration_s_functions_and_their_declarations() {
        let input = parse_item(quote! {
            #[lake(
                config = "Lake.InputDirConfig",
                mk_decl_fields(x_1: Name, cfg: Obj, acc: LArray<TSyntax>),
                to_toml(x_1: Name, cfg: Obj, acc: Obj),
                named(inst = NAME, value = x_1.clone()),
                decode_toml(x_1: Name, t: Obj, es: LArray<Obj>),
                empty = empty_dir(x_1.clone()),
                export,
            )]
            struct InputDirConfig {
                path: (),
            }
        })
        .unwrap();
        let e = exports(&input).unwrap();
        let got: Vec<(String, String)> = e
            .iter()
            .map(|x| (x.lean.clone(), x.sig.to_token_stream().to_string()))
            .collect();
        assert_eq!(
            got,
            [
                (
                    "_private.Lake.CLI.Translate.Lean.0.Lake.InputDirConfig.mkDeclFields".into(),
                    "fn input_dir_config_mk_decl_fields (x_1 : Name , cfg : Obj , acc : LArray < \
                     TSyntax >) -> :: lean_obj :: LArray < :: lean_types :: init :: prelude :: \
                     TSyntax >"
                        .into()
                ),
                (
                    "_private.Lake.CLI.Translate.Toml.0.Lake.InputDirConfig.toToml".into(),
                    "fn input_dir_config_to_toml (x_1 : Name , cfg : Obj , acc : Obj) -> :: \
                     lean_obj :: Obj"
                        .into()
                ),
                (
                    "Lake.InputDirConfig.decodeToml".into(),
                    "fn input_dir_config_decode_toml (x_1 : Name , t : Obj , es : LArray < Obj >) \
                     -> :: lean_obj :: Obj"
                        .into()
                ),
            ]
        );
        assert!(exported(&input).unwrap());
        assert_eq!(e[2].args.render(), "\"Lake.InputDirConfig.decodeToml\"");
        // `export(..)`: a function's options, its attribute's.
        let input = parse_item(quote! {
            #[lake(
                export(to_toml(boxed, red_arg(x1, x2, x3)), decode_toml(boxed)),
                config = "Lake.PackageConfig",
                to_toml(x_1: &Name, x_2: Name, cfg: Obj, acc: Obj),
                decode_toml(x_1: &Name, t: Obj, es: LArray<Obj>),
            )]
            struct PackageConfig {}
        })
        .unwrap();
        let e = exports(&input).unwrap();
        assert_eq!(
            e[0].args.render(),
            "\"_private.Lake.CLI.Translate.Toml.0.Lake.PackageConfig.toToml\", boxed, red_arg(x1, x2, x3)"
        );
        assert_eq!(
            e[1].args.render(),
            "\"Lake.PackageConfig.decodeToml\", boxed"
        );
        // No `export`, a function without parameters given: not written.
        let input = parse_item(quote! {
            #[lake(config = "Lake.CacheConfig", decode_toml(t: Obj, es: LArray<Obj>))]
            struct CacheConfig {}
        })
        .unwrap();
        let e = exports(&input).unwrap();
        assert_eq!(e.len(), 1);
        assert_eq!(e[0].lean, "Lake.CacheConfig.decodeToml");
        assert!(!exported(&input).unwrap());
    }
}
