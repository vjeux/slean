//! `#[abi]`: marks a runtime function of Lean's C ABI.
//!
//! With slean-rt's `abi` feature the function is defined and exported under its C name
//! (`#[no_mangle]`). Without it, the attribute replaces the function by an `extern "C-unwind"`
//! import of the same signature, so the same Rust name calls whichever Lean runtime is linked
//! (Lean's own C++ runtime, or slean-rt built with `abi`). One declaration produces both, so the
//! imports cannot drift from the definitions.

#![forbid(unsafe_code)]

use proc_macro::TokenStream;
use quote::quote;
use syn::{FnArg, ItemFn, Pat, Safety, parse_macro_input};

#[proc_macro_attribute]
pub fn abi(_attr: TokenStream, item: TokenStream) -> TokenStream {
    let f = parse_macro_input!(item as ItemFn);
    let ItemFn {
        attrs,
        vis,
        sig,
        block,
        ..
    } = &f;
    let docs: Vec<_> = attrs.iter().filter(|a| a.path().is_ident("doc")).collect();
    let safety = if matches!(sig.safety, Safety::Unsafe(_)) {
        quote!(unsafe)
    } else {
        quote!(safe)
    };
    let ident = &sig.ident;
    let output = &sig.output;
    // Extern declarations take plain names: drop `mut` and patterns.
    let inputs = sig.inputs.iter().enumerate().map(|(i, arg)| match arg {
        FnArg::Typed(pt) => {
            let ty = &pt.ty;
            match &*pt.pat {
                Pat::Ident(pi) => {
                    let name = &pi.ident;
                    quote!(#name: #ty)
                }
                _ => {
                    let name = quote::format_ident!("arg{}", i);
                    quote!(#name: #ty)
                }
            }
        }
        FnArg::Receiver(_) => panic!("#[abi] functions cannot take `self`"),
    });
    quote! {
        #[cfg(feature = "abi")]
        #(#attrs)*
        #[unsafe(no_mangle)]
        #vis #sig #block

        #[cfg(not(feature = "abi"))]
        unsafe extern "C-unwind" {
            #(#docs)*
            #vis #safety fn #ident(#(#inputs),*) #output;
        }
    }
    .into()
}
