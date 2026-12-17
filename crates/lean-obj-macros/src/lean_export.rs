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
pub(crate) struct PortsTable;

impl Parse for PortsTable {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        while !input.is_empty() {
            let k: Ident = input.parse()?;
            match k.to_string().as_str() {
                // A module whose `#[derive(Lean..)]` items export instances of a module this
                // crate swaps (spec 016 FR69).
                "derived" => {
                    input.parse::<syn::Path>()?;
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
        Ok(PortsTable)
    }
}
