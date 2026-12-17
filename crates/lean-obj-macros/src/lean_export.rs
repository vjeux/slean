//! spec 016 FR67: `#[lean_export]`'s expansion — the `export!` port block lean-export-abi derives
//! from the attribute's arguments and the function's signature, expanded as `export!` expands a
//! generated one (its C entries, boxed and `_redArg` forms and slot), next to the function, with
//! the slot's entry in the binary's link section; and `lean_ports!`, the crate's port-list lines
//! that name no function (read by xtask, expanded to nothing).

use crate::export::{Port, expand_pending_named, expand_port};
use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::{Ident, LitStr, Token};

pub(crate) fn expand(args: Tokens, item: Tokens) -> syn::Result<Tokens> {
    let a: lean_export_abi::ExportArgs = syn::parse2(args)?;
    let f: syn::ItemFn = syn::parse2(item.clone())?;
    let ident = &f.sig.ident;
    let block = lean_export_abi::port_block(&a, &f.sig, &quote!(#ident))
        .map_err(|e| syn::Error::new_spanned(&f.sig, e))?;
    // A constant: its global and its initialization are its module's (the module table's
    // `global sym = path;`, spec 016 FR22).
    let Some(block) = block else {
        return Ok(item);
    };
    let port: Port = syn::parse2(block)?;
    let glue = if a.pending.is_some() {
        expand_pending_named(&port, &format_ident!("__lean_export_pending_{}", ident))?
    } else {
        // The slot's entry, in the binary's link section (spec 016 FR26): an attributed function
        // has no module table to join.
        let (tokens, _symbols, reg) = expand_port(&port, false)?;
        let entry = reg.map(|e| quote!(::lean_obj::lean_export_entry!(__LEAN_EXPORT_ENTRY = #e);));
        quote! {
            #tokens
            #entry
        }
    };
    // Another Lean version's build (spec 036) takes its exports from its own generated glue.
    Ok(quote! {
        #item
        #[cfg(not(slean_non_default_abi))]
        #[allow(non_snake_case, clippy::too_many_arguments)]
        const _: () = {
            #glue
        };
    })
}

/// `lean_ports! { module "M"; owns "M"; unreferenced "D" = "reason"; export "D" = ::krate::f; }`.
pub(crate) struct PortsTable {
    /// `derived ::lean_types::<m>::{"Lean.T", ..}`: the items whose derived functions this crate
    /// instantiates (spec 016 FR69): the crate (`lean_types`), the module path, the Lean names.
    pub(crate) derived: Vec<(Ident, Vec<Ident>, Vec<String>, Option<LitStr>)>,
}

impl PortsTable {
    /// spec 016 FR69: each listed item's instantiation over the crate's runtime
    /// (`::lean_types::__lean_derived_<..>!(RT, lean::message)`); a bare module instantiates
    /// nothing here.
    pub(crate) fn expand(&self) -> syn::Result<Tokens> {
        let krate = std::env::var("CARGO_PKG_NAME").unwrap_or_default();
        let rt: syn::Path = syn::parse_str(lean_export_abi::derived::runtime_of(&krate))?;
        let mut out = Tokens::new();
        for (root, module, items, lean_module) in &self.derived {
            // `in "M"`: the Lean module of their declarations, which their constants name.
            let m = lean_module.as_ref().map(|l| quote!(, #l));
            for lean in items {
                let name = format_ident!("{}", lean_export_abi::derived::instantiation_name(lean));
                out.extend(quote!(::#root::#name!(#rt, #(#module)::* #m);));
            }
        }
        Ok(out)
    }
}

impl Parse for PortsTable {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut table = PortsTable {
            derived: Vec::new(),
        };
        while !input.is_empty() {
            let k: Ident = input.parse()?;
            match k.to_string().as_str() {
                // A module whose `#[derive(Lean..)]` items export instances of a module this
                // crate swaps (spec 016 FR69), all of them or the listed ones
                // (`::lean_types::<m>::{"Lean.T", ..}`).
                "derived" => {
                    input.parse::<Option<Token![::]>>()?;
                    let root: Ident = input.parse()?;
                    let mut module = Vec::new();
                    let mut items = None;
                    while input.peek(Token![::]) {
                        input.parse::<Token![::]>()?;
                        if input.peek(syn::token::Brace) {
                            let c;
                            syn::braced!(c in input);
                            let l =
                                syn::punctuated::Punctuated::<LitStr, Token![,]>::parse_terminated(
                                    &c,
                                )?;
                            items = Some(l.into_iter().map(|s| s.value()).collect::<Vec<_>>());
                            break;
                        }
                        module.push(input.call(syn::ext::IdentExt::parse_any)?);
                    }
                    // `in "M"`: the Lean module of the items' declarations.
                    let lean_module = if input.peek(Token![in]) {
                        input.parse::<Token![in]>()?;
                        Some(input.parse::<LitStr>()?)
                    } else {
                        None
                    };
                    if let Some(items) = items {
                        table.derived.push((root, module, items, lean_module));
                    }
                }
                // An `@[extern]` declaration whose C entry is a runtime symbol (`fabs`): abi-gen's
                // `native fn` item calls the function.
                "native" => {
                    input.parse::<LitStr>()?;
                    input.parse::<Token![=]>()?;
                    input.parse::<syn::Path>()?;
                }
                "module" | "owns" => {
                    input.parse::<LitStr>()?;
                }
                "unreferenced" => {
                    input.parse::<LitStr>()?;
                    input.parse::<Token![=]>()?;
                    input.parse::<LitStr>()?;
                }
                // Another crate's `#[lean_export]` function, of a module this crate swaps.
                "export" => {
                    input.parse::<LitStr>()?;
                    input.parse::<Token![=]>()?;
                    let p: syn::Path = input.parse()?;
                    if p.leading_colon.is_none() {
                        return Err(syn::Error::new_spanned(
                            p,
                            "an `export` names another crate's function: `::crate::path::f`",
                        ));
                    }
                }
                w => {
                    return Err(syn::Error::new(
                        k.span(),
                        format!(
                            "`{w}`: expected `module`, `owns`, `unreferenced`, `export`, `derived` or `native`"
                        ),
                    ));
                }
            }
            input.parse::<Token![;]>()?;
        }
        Ok(table)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR69: a lean_ports! table's `derived` line listing items instantiates each over
    /// the crate's runtime (`__lean_derived_<..>!(RT, <module path>)`); a bare module instantiates
    /// nothing (its functions are the generated exports' until its items are listed).
    #[test]
    fn a_derived_item_list_instantiates_each_item() {
        let t: PortsTable = syn::parse_quote! {
            module "Lean.Message";
            derived ::lean_types::lean::message::{"Lean.BaseMessage", "Lean.MessageSeverity"} in "Lean.Message";
            derived ::lean_types::lean::r#match;
        };
        let out = t.expand().unwrap().to_string().replace(' ', "");
        assert_eq!(
            out,
            "::lean_types::__lean_derived_l_Lean_BaseMessage!(::slean_lean::data::derive_rt::Rt,lean::message,\"Lean.Message\");\
             ::lean_types::__lean_derived_l_Lean_MessageSeverity!(::slean_lean::data::derive_rt::Rt,lean::message,\"Lean.Message\");"
        );
    }
}
