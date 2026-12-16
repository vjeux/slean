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
use syn::{FnArg, ItemFn, Pat, ReturnType, Safety, Type, parse_macro_input};

#[proc_macro_attribute]
pub fn abi(attr: TokenStream, item: TokenStream) -> TokenStream {
    if attr.to_string().trim() == "frame" {
        return abi_frame(item);
    }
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

/// `#[abi(frame)]` (SAFETY.md: "every export needs one unsafe frame, where C hands Rust raw
/// pointers; that frame lives in the tier-1 macro"): the function is written as a safe Rust
/// function over slean-rt's frame types (`crate::frame`: `Borrowed<'_>` for a borrowed object,
/// `Owned` for an owned one, scalars as they are), and the attribute generates the C entry around
/// it: each argument converted from its C type (`FromC::from_c`, the one unsafe step, which trusts
/// the C caller to pass what the Lean signature declares), the result back to its C type
/// (`IntoC::into_c`). Without the `abi` feature it is an import of that C signature, as `#[abi]`.
fn abi_frame(item: TokenStream) -> TokenStream {
    let f = parse_macro_input!(item as ItemFn);
    let ItemFn {
        attrs,
        vis,
        sig,
        block,
        ..
    } = &f;
    let docs: Vec<_> = attrs.iter().filter(|a| a.path().is_ident("doc")).collect();
    let ident = &sig.ident;
    let mut names = Vec::new();
    let mut tys = Vec::new();
    for arg in &sig.inputs {
        match arg {
            FnArg::Typed(pt) => match &*pt.pat {
                Pat::Ident(pi) => {
                    names.push(pi.ident.clone());
                    tys.push((*pt.ty).clone());
                }
                _ => panic!("#[abi(frame)] arguments are plain names"),
            },
            FnArg::Receiver(_) => panic!("#[abi(frame)] functions cannot take `self`"),
        }
    }
    let ret: Type = match &sig.output {
        ReturnType::Default => syn::parse_quote!(()),
        ReturnType::Type(_, t) => (**t).clone(),
    };
    // The C signature names the frame types' C types, with every lifetime `'static` (a C type has
    // none).
    let c_tys: Vec<_> = tys.iter().map(|t| static_lifetimes(quote!(#t))).collect();
    let c_ret = static_lifetimes(quote!(#ret));
    let body_args = names.iter().zip(&tys).map(|(n, t)| quote!(#n: #t));
    let c_args: Vec<_> = names
        .iter()
        .zip(&c_tys)
        .map(|(n, t)| quote!(#n: <#t as crate::frame::FromC>::C))
        .collect();
    let convs = names
        .iter()
        .zip(&c_tys)
        .map(|(n, t)| quote!(<#t as crate::frame::FromC>::from_c(#n)));
    quote! {
        #[cfg(feature = "abi")]
        #(#attrs)*
        #[unsafe(no_mangle)]
        #vis unsafe extern "C-unwind" fn #ident(#(#c_args),*) -> <#c_ret as crate::frame::IntoC>::C {
            #[inline(always)]
            fn __body(#(#body_args),*) -> #ret #block
            // SAFETY: the frame: the C caller passes each argument as the function's Lean
            // signature declares it (a live object, borrowed or owned), which `from_c` trusts.
            unsafe { crate::frame::IntoC::into_c(__body(#(#convs),*)) }
        }

        #[cfg(not(feature = "abi"))]
        unsafe extern "C-unwind" {
            #(#docs)*
            #vis fn #ident(#(#c_args),*) -> <#c_ret as crate::frame::IntoC>::C;
        }
    }
    .into()
}

/// `ts` with every lifetime replaced by `'static`.
fn static_lifetimes(ts: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    use proc_macro2::{Group, Ident, Punct, Spacing, TokenTree};
    let mut out = Vec::new();
    let mut it = ts.into_iter().peekable();
    while let Some(t) = it.next() {
        match t {
            TokenTree::Punct(p) if p.as_char() == '\'' => {
                // a lifetime: the quote and its name
                if matches!(it.peek(), Some(TokenTree::Ident(_))) {
                    let name = it.next().unwrap();
                    let span = name.span();
                    let mut q = Punct::new('\'', Spacing::Joint);
                    q.set_span(p.span());
                    out.push(TokenTree::Punct(q));
                    out.push(TokenTree::Ident(Ident::new("static", span)));
                } else {
                    out.push(TokenTree::Punct(p));
                }
            }
            TokenTree::Group(g) => {
                let mut ng = Group::new(g.delimiter(), static_lifetimes(g.stream()));
                ng.set_span(g.span());
                out.push(TokenTree::Group(ng));
            }
            t => out.push(t),
        }
    }
    out.into_iter().collect()
}
