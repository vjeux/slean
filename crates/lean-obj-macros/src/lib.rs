//! The procedural macros of lean-obj's tier-2 glue (SAFETY.md; syntax by IR, spec 016 and its
//! plan.md). Their invocations are generated from compiled Lean's IR, never written by hand; the
//! `unsafe` of each foreign call lives in the expansion, behind the safe signature it declares.

#![forbid(unsafe_code)]

use proc_macro::TokenStream;
use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::{
    Attribute, FnArg, GenericParam, Ident, LitInt, LitStr, Pat, ReturnType, Signature, Token, Type,
    Visibility, parenthesized,
};

/// One argument of the compiled function's C call, in compiled order.
enum CArg {
    /// A parameter of the Rust signature, by name.
    Own(Ident),
    /// An erased argument: `box(0)`.
    Erased,
    /// A monad handle's trailing arguments: `m..N`, optionally `owned(i, ..)` for the slots the
    /// callee takes owned (the rest are borrowed, `@&`) and `scalar(i, ..)` for the slots it takes
    /// as an unboxed `uint8_t` (a scalar reader's value: `ScalarReaderLayer`). `value`: a
    /// value-state handle (`MacroM`, spec 016 FR33): its context, then its state moved out for
    /// the call, which returns an `EStateM.Result` whose state goes back into the handle.
    Slots {
        handle: Ident,
        count: usize,
        owned: Vec<usize>,
        scalar: Vec<usize>,
        value: bool,
    },
}

impl Parse for CArg {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        if input.peek(Token![_]) {
            input.parse::<Token![_]>()?;
            return Ok(CArg::Erased);
        }
        let name: Ident = input.parse()?;
        if !input.peek(Token![..]) {
            return Ok(CArg::Own(name));
        }
        input.parse::<Token![..]>()?;
        let count: LitInt = input.parse()?;
        let mut owned = Vec::new();
        let mut scalar = Vec::new();
        let mut value = false;
        while input.peek(Ident) {
            let kw: Ident = input.parse()?;
            if kw == "value" {
                value = true;
                continue;
            }
            let list = if kw == "owned" {
                &mut owned
            } else if kw == "scalar" {
                &mut scalar
            } else {
                return Err(syn::Error::new(
                    kw.span(),
                    "expected `owned(...)`, `scalar(...)` or `value`",
                ));
            };
            let inner;
            parenthesized!(inner in input);
            for i in Punctuated::<LitInt, Token![,]>::parse_terminated(&inner)? {
                list.push(i.base10_parse()?);
            }
        }
        Ok(CArg::Slots {
            handle: name,
            count: count.base10_parse()?,
            owned,
            scalar,
            value,
        })
    }
}

/// `pub fn name(params) -> R = "symbol"(c args);`, the C argument list optional (then the
/// parameters in order); or `pub pap fn name(params) -> Closure = "symbol" / arity;`, the closure
/// of a partial application of `symbol` (of `arity` object parameters) over the parameters.
struct Import {
    attrs: Vec<Attribute>,
    vis: Visibility,
    sig: Signature,
    symbol: LitStr,
    call: Option<Vec<CArg>>,
    pap: Option<syn::LitInt>,
}

impl Parse for Import {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let attrs = input.call(Attribute::parse_outer)?;
        let vis = input.parse()?;
        let is_pap = input.peek(syn::Ident) && input.fork().parse::<syn::Ident>()? == "pap";
        if is_pap {
            input.parse::<syn::Ident>()?;
        }
        let sig: Signature = input.parse()?;
        input.parse::<Token![=]>()?;
        let symbol = input.parse()?;
        let pap = if is_pap {
            input.parse::<Token![/]>()?;
            Some(input.parse()?)
        } else {
            None
        };
        let call = if !is_pap && input.peek(syn::token::Paren) {
            let inner;
            parenthesized!(inner in input);
            Some(
                Punctuated::<CArg, Token![,]>::parse_terminated(&inner)?
                    .into_iter()
                    .collect(),
            )
        } else {
            None
        };
        input.parse::<Token![;]>()?;
        Ok(Import {
            attrs,
            vis,
            sig,
            symbol,
            call,
            pap,
        })
    }
}

struct Imports(Vec<Import>);

impl Parse for Imports {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut items = Vec::new();
        while !input.is_empty() {
            items.push(input.parse()?);
        }
        Ok(Imports(items))
    }
}

/// Whether `ty` mentions one of the generic type parameters `generics`: its C type is then an
/// object pointer (a polymorphic value is always boxed), since a foreign declaration cannot name
/// the enclosing function's parameters.
fn mentions(ty: &Type, generics: &[Ident]) -> bool {
    let text = quote!(#ty).to_string();
    text.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|w| generics.iter().any(|g| g == w))
}

/// `ty` is a bare type parameter (`T`): it crosses as an object through the `Value` doors, with no
/// `Arg`/`Ret` impl of its own.
fn bare_generic(ty: &Type, generics: &[Ident]) -> bool {
    match ty {
        Type::Path(p) if p.qself.is_none() => p
            .path
            .get_ident()
            .is_some_and(|i| generics.iter().any(|g| g == i)),
        _ => false,
    }
}

/// A `pap` item: the function returning the closure of `symbol` (`arity` owned object
/// parameters, a `___boxed` form's convention) over its parameters, each passed owned and boxed
/// as a boxed call boxes it (`IntoBoxed`).
fn expand_pap(item: &Import, arity: &syn::LitInt) -> syn::Result<Tokens> {
    let Import {
        attrs,
        vis,
        sig,
        symbol,
        ..
    } = item;
    let mut fixed = Vec::new();
    for input in &sig.inputs {
        let FnArg::Typed(pt) = input else {
            return Err(syn::Error::new_spanned(
                input,
                "import! functions take no self",
            ));
        };
        let Pat::Ident(pi) = &*pt.pat else {
            return Err(syn::Error::new_spanned(
                &pt.pat,
                "a parameter is a plain name",
            ));
        };
        if matches!(&*pt.ty, Type::Reference(_)) {
            return Err(syn::Error::new_spanned(
                &pt.ty,
                "a closure keeps its arguments: pass them owned",
            ));
        }
        let (n, ty) = (&pi.ident, &pt.ty);
        fixed.push(quote!(<#ty as ::lean_obj::ffi::IntoBoxed>::into_boxed(#n)));
    }
    let sym = syn::Ident::new(&symbol.value(), symbol.span());
    Ok(quote! {
        #(#attrs)*
        #vis #sig {
            #[allow(clashing_extern_declarations)]
            unsafe extern "C" {
                fn #sym();
            }
            let fixed: ::std::vec::Vec<::lean_obj::Obj> = ::std::vec![#(#fixed),*];
            // SAFETY: `symbol` is a compiled function of `arity` owned object parameters (a
            // `___boxed` form, or a function whose parameters are all objects).
            unsafe { ::lean_obj::closure::Closure::pap(#sym as *const ::core::ffi::c_void, #arity, fixed) }
        }
    })
}

fn expand(item: &Import) -> syn::Result<Tokens> {
    if let Some(arity) = &item.pap {
        return expand_pap(item, arity);
    }
    let Import {
        attrs,
        vis,
        sig,
        symbol,
        call,
        ..
    } = item;
    // spec 016 FR26: `#[slot]` marks the import of a ported declaration.
    let slot = attrs.iter().any(|a| a.path().is_ident("slot"));
    let attrs: Vec<&syn::Attribute> = attrs
        .iter()
        .filter(|a| !a.path().is_ident("slot"))
        .collect();
    let generics: Vec<Ident> = sig
        .generics
        .params
        .iter()
        .filter_map(|p| match p {
            GenericParam::Type(t) => Some(t.ident.clone()),
            _ => None,
        })
        .collect();
    let mut params: Vec<(Ident, Type)> = Vec::new();
    for input in &sig.inputs {
        let FnArg::Typed(pt) = input else {
            return Err(syn::Error::new_spanned(
                input,
                "import! functions take no self",
            ));
        };
        let Pat::Ident(pi) = &*pt.pat else {
            return Err(syn::Error::new_spanned(
                &pt.pat,
                "a parameter is a plain name",
            ));
        };
        params.push((pi.ident.clone(), (*pt.ty).clone()));
    }
    let ty_of = |name: &Ident| -> syn::Result<&Type> {
        params
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, t)| t)
            .ok_or_else(|| syn::Error::new(name.span(), "not a parameter"))
    };
    let call: Vec<CArg> = match call {
        Some(c) => c.iter().map(clone_carg).collect(),
        None => params.iter().map(|(n, _)| CArg::Own(n.clone())).collect(),
    };
    let obj = quote!(*mut ::lean_obj::ffi::lean_object);
    let mut c_params = Vec::new();
    let mut c_args = Vec::new();
    let mut prelude = Vec::new();
    // The value-state handle (`m..2 value`), whose result's state goes back into it.
    let mut value_handle: Option<Ident> = None;
    for (i, a) in call.iter().enumerate() {
        match a {
            CArg::Own(name) => {
                let ty = ty_of(name)?;
                let p = format_ident!("a{}", i);
                if mentions(ty, &generics) {
                    c_params.push(quote!(#p: #obj));
                } else {
                    c_params.push(quote!(#p: <#ty as ::lean_obj::ffi::Arg>::C));
                }
                match ty {
                    Type::Reference(r) if bare_generic(&r.elem, &generics) => {
                        c_args.push(quote!(::lean_obj::ffi::as_raw(#name)))
                    }
                    _ if bare_generic(ty, &generics) => {
                        c_args.push(quote!(::lean_obj::ffi::into_raw(#name)))
                    }
                    _ => c_args.push(quote!(<#ty as ::lean_obj::ffi::Arg>::arg(#name))),
                }
            }
            CArg::Erased => {
                let p = format_ident!("a{}", i);
                c_params.push(quote!(#p: #obj));
                c_args.push(quote!(::lean_obj::ffi::erased()));
            }
            CArg::Slots {
                handle,
                count,
                owned,
                scalar,
                value,
            } => {
                ty_of(handle)?;
                if *value {
                    // spec 016 FR33: a value-state handle (`MacroM`): its context (a clone kept
                    // alive across the call), then its state moved out; the result's state goes
                    // back into the handle after the call.
                    if *count != 2 {
                        return Err(syn::Error::new(
                            handle.span(),
                            "a value-state handle has two slots: its context and its state",
                        ));
                    }
                    let ctx = format_ident!("__vs_ctx_{}", handle);
                    let st = format_ident!("__vs_st_{}", handle);
                    prelude.push(quote! {
                        let #ctx = ::lean_obj::monad::ValueStateHandle::ctx_obj(&*#handle).clone();
                        let #st = ::lean_obj::monad::ValueStateHandle::take_state_obj(&mut *#handle);
                    });
                    let (p0, p1) = (format_ident!("a{}_0", i), format_ident!("a{}_1", i));
                    c_params.push(quote!(#p0: #obj));
                    c_params.push(quote!(#p1: #obj));
                    if owned.contains(&0) {
                        c_args.push(quote!(::lean_obj::ffi::into_raw(#ctx.clone())));
                    } else {
                        c_args.push(quote!(<&::lean_obj::Obj as ::lean_obj::ffi::Arg>::arg(&#ctx)));
                    }
                    c_args.push(quote!(::lean_obj::ffi::into_raw(#st)));
                    value_handle = Some(handle.clone());
                    continue;
                }
                let slots = format_ident!("__slots_{}", handle);
                let n = *count;
                let what = format!("{}: the handle's trailing arguments", sig.ident);
                prelude.push(quote! {
                    let #slots = ::lean_obj::monad::MonadHandle::abi_args(&*#handle);
                    let #slots = #slots.as_slice();
                    assert_eq!(#slots.len(), #n, #what);
                });
                for k in 0..n {
                    let p = format_ident!("a{}_{}", i, k);
                    if scalar.contains(&k) {
                        // A scalar reader's value, pushed as a word.
                        c_params.push(quote!(#p: u8));
                        c_args.push(quote!(#slots[#k] as usize as u8));
                        continue;
                    }
                    c_params.push(quote!(#p: #obj));
                    if owned.contains(&k) {
                        // The callee consumes this argument: give it a new reference.
                        c_args.push(quote! {{
                            // SAFETY: the slot is one of the handle's live arguments, borrowed for
                            // the call; the clone is the new reference the callee consumes.
                            let o: &::lean_obj::Obj = unsafe { ::lean_obj::ffi::borrow(&#slots[#k]) };
                            ::lean_obj::ffi::into_raw(o.clone())
                        }});
                    } else {
                        c_args.push(quote!(#slots[#k]));
                    }
                }
            }
        }
    }
    let ReturnType::Type(_, ret) = &sig.output else {
        return Err(syn::Error::new_spanned(
            sig,
            "import! functions return a value",
        ));
    };
    let c_ret = if mentions(ret, &generics) {
        obj.clone()
    } else {
        quote!(<#ret as ::lean_obj::ffi::Ret>::C)
    };
    let decode = if bare_generic(ret, &generics) {
        quote!(::lean_obj::ffi::from_raw::<#ret>)
    } else {
        quote!(<#ret as ::lean_obj::ffi::Ret>::ret)
    };
    let raw = format_ident!("raw");
    // spec 016 FR26: a non-generic `#[slot]` import first tries its symbol's registered Rust entry
    // (not one taking a Rust callback, which has no slot form).
    let callback = !params
        .iter()
        .all(|(_, t)| matches!(t, Type::Path(_) | Type::Reference(_)));
    let fast = if slot && generics.is_empty() && !callback {
        let lifetimes: Vec<&syn::Lifetime> = sig
            .generics
            .params
            .iter()
            .filter_map(|p| match p {
                GenericParam::Lifetime(l) => Some(&l.lifetime),
                _ => None,
            })
            .collect();
        let mut slot_tys = Vec::new();
        let mut slot_args = Vec::new();
        for (n, ty) in &params {
            match ty {
                Type::Reference(r) if r.mutability.is_some() => {
                    slot_tys.push(quote!(#ty));
                    slot_args.push(quote!(&mut *#n));
                }
                Type::Reference(_) => {
                    slot_tys.push(quote!(&::lean_obj::Obj));
                    slot_args.push(quote!(::lean_obj::slot::slot_ref(#n)));
                }
                _ => {
                    slot_tys.push(quote!(<#ty as ::lean_obj::slot::SlotOwned>::S));
                    slot_args.push(quote!(::lean_obj::slot::SlotOwned::to_slot(#n)));
                }
            }
        }
        let binder = if lifetimes.is_empty() {
            quote!()
        } else {
            quote!(for<#(#lifetimes),*>)
        };
        quote! {
            static __SLOT: ::lean_obj::slot::Slot<#binder fn(#(#slot_tys),*) -> <#ret as ::lean_obj::slot::SlotRet>::S> =
                ::lean_obj::slot::Slot::new();
            if let Some(__slot_fn) = __SLOT.get(#symbol) {
                return <#ret as ::lean_obj::slot::SlotRet>::from_slot(__slot_fn(#(#slot_args),*));
            }
        }
    } else {
        quote!()
    };
    if let Some(h) = &value_handle {
        // spec 016 FR33: the `EStateM.Result`'s state goes back into the handle; its value or
        // exception is the result.
        return Ok(quote! {
            #(#attrs)*
            #vis #sig {
                unsafe extern "C" {
                    #[link_name = #symbol]
                    fn #raw(#(#c_params),*) -> #obj;
                }
                #(#prelude)*
                // SAFETY: the declaration is the compiled function's C signature, generated from
                // its IR: owned arguments passed owned (the state moved out of the handle),
                // borrowed ones borrowed for the call, erased ones as box(0); the result is an
                // owned `EStateM.Result`.
                let (__vs_r, __vs_s) = ::lean_obj::closure::decode_estate_result(unsafe {
                    ::lean_obj::ffi::from_raw::<::lean_obj::Obj>(#raw(#(#c_args),*))
                });
                ::lean_obj::monad::ValueStateHandle::put_state_obj(&mut *#h, __vs_s);
                __vs_r
                    .map(::lean_obj::Value::from_obj)
                    .map_err(::lean_obj::Value::from_obj)
            }
        });
    }
    Ok(quote! {
        #(#attrs)*
        #vis #sig {
            #fast
            unsafe extern "C" {
                #[link_name = #symbol]
                fn #raw(#(#c_params),*) -> #c_ret;
            }
            #(#prelude)*
            // SAFETY: the declaration is the compiled function's C signature, generated from its
            // IR: owned arguments passed owned, borrowed ones (`@&`, the handle's slots unless
            // listed owned) borrowed for the call, erased ones as box(0), the result owned.
            unsafe { #decode(#raw(#(#c_args),*)) }
        }
    })
}

fn clone_carg(a: &CArg) -> CArg {
    match a {
        CArg::Own(n) => CArg::Own(n.clone()),
        CArg::Erased => CArg::Erased,
        CArg::Slots {
            handle,
            count,
            owned,
            scalar,
            value,
        } => CArg::Slots {
            handle: handle.clone(),
            count: *count,
            owned: owned.clone(),
            scalar: scalar.clone(),
            value: *value,
        },
    }
}

/// Calls into compiled Lean (tier-2 glue). Each item is the safe Rust signature of a compiled
/// declaration, its C symbol and, when it differs from the parameters in order, its C argument
/// list in compiled order: parameter names, `_` for an erased argument (`box(0)`), and `m..N`
/// for the `N` trailing arguments of the monad handle `m` (`owned(i, ..)` lists the slots the
/// callee consumes). Owned handles pass by value, borrowed ones (`@&`) as `&T`, scalars by value;
/// an `EIO` result decodes its `EST.Out` into a `Result`.
///
/// ```ignore
/// lean_obj::import! {
///     /// `Lean.Expr.hash`
///     pub fn expr_hash(e: &Expr) -> u64 = "l_Lean_Expr_hash";
///     /// `Lean.Meta.inferType`
///     pub fn infer_type(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> = "l_Lean_Meta_inferType"(e, m..4);
/// }
/// ```
#[proc_macro]
pub fn import(input: TokenStream) -> TokenStream {
    let items = syn::parse_macro_input!(input as Imports);
    let mut out = Tokens::new();
    for item in &items.0 {
        match expand(item) {
            Ok(t) => out.extend(t),
            Err(e) => out.extend(e.to_compile_error()),
        }
    }
    out.into()
}

mod builtin;
mod export;
mod lean_derive;
mod lean_enum;
mod lean_export;
mod lean_struct;

/// spec 016 FR67: `#[lean_export("Lean.Decl.name", …)]` on a ported function: its C entries (full,
/// `___boxed` and `_redArg` forms), slot and slot registration, from its Rust signature and the
/// attribute's ABI arguments (lean-export-abi), expanded as `export!` expands a port; `cargo
/// xtask abi-verify` checks them against the declaration's IR.
#[proc_macro_attribute]
pub fn lean_export(args: TokenStream, item: TokenStream) -> TokenStream {
    lean_export::expand(args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 016 FR67: `lean_ports! { module "M"; owns "M"; unreferenced "D" = "reason"; }`, the
/// lines of a crate's port list that name no function (a module swapped whole, a module owned, a
/// declaration no compiled code references), read by xtask; expands to nothing.
#[proc_macro]
pub fn lean_ports(input: TokenStream) -> TokenStream {
    match syn::parse::<lean_export::PortsTable>(input) {
        Ok(_) => TokenStream::new(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// SAFETY.md, tier 3: `#[c_entry] pub extern "C" fn slean_<name>() { … }` exports the function
/// under its own name (`#[unsafe(no_mangle)]`) from a crate that forbids unsafe code, for a C
/// caller that finds it by that name (slean's `lean_initialize` looks up `slean_library_setup`,
/// spec 035 FR10). Only a safe `extern "C"` function of no arguments that returns nothing and
/// whose name starts with `slean_`, so that it can interpose no symbol of the C library or Lean's.
#[proc_macro_attribute]
pub fn c_entry(args: TokenStream, item: TokenStream) -> TokenStream {
    let f = syn::parse_macro_input!(item as syn::ItemFn);
    let refuse = |msg: &str| {
        syn::Error::new_spanned(&f.sig, msg)
            .to_compile_error()
            .into()
    };
    if !args.is_empty() {
        return syn::Error::new(proc_macro2::Span::call_site(), "c_entry takes no arguments")
            .to_compile_error()
            .into();
    }
    let sig = &f.sig;
    let c_abi = sig
        .abi
        .as_ref()
        .is_some_and(|a| a.name.as_ref().is_some_and(|n| n.value() == "C"));
    if !c_abi
        || matches!(sig.safety, syn::Safety::Unsafe(_))
        || sig.asyncness.is_some()
        || sig.constness.is_some()
        || sig.variadic.is_some()
        || !sig.generics.params.is_empty()
        || sig.generics.where_clause.is_some()
        || !sig.inputs.is_empty()
        || !matches!(sig.output, ReturnType::Default)
    {
        return refuse(
            "c_entry: a safe `extern \"C\" fn name()` of no arguments returning nothing",
        );
    }
    if !sig.ident.to_string().starts_with("slean_") {
        return refuse("c_entry: the exported name starts with `slean_`");
    }
    quote! {
        #[unsafe(no_mangle)]
        #f
    }
    .into()
}

/// The C entries of a swapped module (tier-2 glue; spec 016 FR1, FR5; plan.md): forwarders of its
/// required symbols to the original, its globals and initializer, and for each `port` every symbol
/// form of the ported declaration (full, `___boxed`, `_redArg`, `_redArg___boxed`) running the
/// Rust function through the swap and check machinery. Generated by `cargo xtask abi-gen
/// --exports`; `export! { entry_points [m, ..]; }` gives the crate's `entry_points()`.
#[proc_macro]
pub fn export(input: TokenStream) -> TokenStream {
    let e = syn::parse_macro_input!(input as export::Export);
    match export::expand(&e) {
        Ok(t) => t.into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// spec 002 FR19: `#[builtin_term_elab("<syntax kind>", decl = "<Lean name>", lean_src = "File.lean:line",
/// [range = "l:c-l:c", selection = "l:c-l:c"])]` on a ported term elaborator registers it as Lean's
/// `@[builtin_term_elab]` does (with its `///` doc string and declaration ranges).
#[proc_macro_attribute]
pub fn builtin_term_elab(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_term_elab", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_tactic(..)]`, as [`builtin_term_elab`], for a ported tactic.
#[proc_macro_attribute]
pub fn builtin_tactic(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_tactic", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_command_elab(..)]`, as [`builtin_term_elab`], for a ported command
/// elaborator.
#[proc_macro_attribute]
pub fn builtin_command_elab(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_command_elab", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_grind_tactic(..)]`, as [`builtin_term_elab`], for a tactic of
/// `grind`'s tactic language (`grindTacElabAttribute`).
#[proc_macro_attribute]
pub fn builtin_grind_tactic(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_grind_tactic", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_macro(..)]`, as [`builtin_term_elab`], for a macro
/// (`macroAttribute`).
#[proc_macro_attribute]
pub fn builtin_macro(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_macro", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_sym_simproc(..)]`, as [`builtin_term_elab`], for an elaborator of
/// `grind`'s simproc language (`symSimprocElabAttribute`).
#[proc_macro_attribute]
pub fn builtin_sym_simproc(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_sym_simproc", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_sym_dsimproc(..)]`, as [`builtin_term_elab`], for an elaborator of
/// `grind`'s dsimproc language (`symDSimprocElabAttribute`).
#[proc_macro_attribute]
pub fn builtin_sym_dsimproc(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_sym_dsimproc", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_sym_discharger(..)]`, as [`builtin_term_elab`], for a discharger
/// elaborator of `grind`'s simproc language (`symDischargerElabAttribute`).
#[proc_macro_attribute]
pub fn builtin_sym_discharger(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_sym_discharger", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_formatter("<parser>", decl = "<parser>.formatter", lean_src = "…")]`,
/// as [`builtin_term_elab`], for a parser's formatter (`formatterAttribute`).
#[proc_macro_attribute]
pub fn builtin_formatter(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_formatter", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_parenthesizer(..)]`, as [`builtin_formatter`], for a parser's
/// parenthesizer (`parenthesizerAttribute`).
#[proc_macro_attribute]
pub fn builtin_parenthesizer(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_parenthesizer", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_category_parenthesizer("<category>", ..)]`, as
/// [`builtin_formatter`], for a syntax category's parenthesizer (`categoryParenthesizerAttribute`).
#[proc_macro_attribute]
pub fn builtin_category_parenthesizer(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_category_parenthesizer", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 016 FR44: `#[builtin_simproc(decl = "<Lean name>", lean_src = "File.lean:line", keys = "…",
/// [sets = "simp seval"], [pre])]` on a ported simproc registers it as Lean's `builtin_simproc`
/// does: `registerBuiltinSimproc` with its discrimination-tree keys (`c:<name>:<arity>`, `*`, `o`,
/// `->`, `n:<nat>`, `s:<string>`, `p:<structure>:<index>:<arity>`, space-separated), then
/// `addSimprocBuiltinAttr`/`addSEvalprocBuiltinAttr` for each simp set (post unless `pre`).
#[proc_macro_attribute]
pub fn builtin_simproc(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_simproc", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 016 FR44: `#[builtin_dsimproc(..)]`, as [`builtin_simproc`], for a dsimproc
/// (`registerBuiltinDSimproc`, its closure as `Sum.inr`).
#[proc_macro_attribute]
pub fn builtin_dsimproc(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_dsimproc", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 016 FR44: `#[builtin_cbv_simproc(decl = "…", lean_src = "…", keys = "…",
/// phase = "pre"|"eval"|"post")]` on a ported cbv simproc registers it as Lean's
/// `builtin_cbv_simproc` does (`registerBuiltinCbvSimproc` with its keys, then
/// `addCbvSimprocBuiltinAttr` with its phase).
#[proc_macro_attribute]
pub fn builtin_cbv_simproc(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_cbv_simproc", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 016 FR44: `#[builtin_grind_propagator("<function symbol>", decl = "…", lean_src = "…", up,
/// down)]` on a ported grind propagator registers it as Lean's `builtin_grind_propagator` does,
/// once per direction (`registerBuiltinUpwardPropagator`, `registerBuiltinDownwardPropagator`),
/// under the function symbol it propagates for (the attribute's `↑And`: `"And"`).
#[proc_macro_attribute]
pub fn builtin_grind_propagator(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_grind_propagator", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_delab("<key>", decl = …, lean_src = …)]`, as [`builtin_term_elab`],
/// for a ported delaborator (`@[builtin_delab]`).
#[proc_macro_attribute]
pub fn builtin_delab(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_delab", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_quot_precheck("<key>", …)]`, as [`builtin_term_elab`], for a ported
/// quotation pre-check (`@[builtin_quot_precheck]`).
#[proc_macro_attribute]
pub fn builtin_quot_precheck(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_quot_precheck", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_do_elem_elab("<key>", …)]`, as [`builtin_term_elab`], for a ported
/// do-element elaborator (`@[builtin_doElem_elab]`).
#[proc_macro_attribute]
pub fn builtin_do_elem_elab(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_do_elem_elab", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_do_elem_control_info("<key>", …)]`, as [`builtin_term_elab`], for a
/// ported do-element control-info handler (`@[builtin_doElem_control_info]`).
#[proc_macro_attribute]
pub fn builtin_do_elem_control_info(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_do_elem_control_info", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_try_tactic("<key>", …)]`, as [`builtin_term_elab`], for a ported
/// `try?` tactic (`@[builtin_try_tactic]`).
#[proc_macro_attribute]
pub fn builtin_try_tactic(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_try_tactic", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_inductive_elab("<key>", …)]` on a ported inductive-elaborator
/// descriptor constant (`@[builtin_inductive_elab]`): it registers the constant's value.
#[proc_macro_attribute]
pub fn builtin_inductive_elab(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_inductive_elab", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_registrar("<Lean registrar>", names = "…", [arity = "N"], decl = …,
/// lean_src = …, [ordinal = "N"], [doc], [range, selection])]` on a ported declaration registers
/// what a builtin attribute without a keyed table does through its registrar
/// (`addBuiltinIncrementalElab decl`, `MissingDocs.addBuiltinHandler key v`,
/// `Doc.addBuiltinRoleExpander role wrapper v`, `Server.addBuiltinCodeActionProvider decl v`, …):
/// the name arguments `names`, then the declaration's value (its closure of `arity` arguments, its
/// constant with `arity = "0"`, none without `arity`).
#[proc_macro_attribute]
pub fn builtin_registrar(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_registrar", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_parser("<category>", decl = "<Lean name>", lean_src = "File.lean:line",
/// [trailing], [prio = "N"], [doc], [range = "…", selection = "…"])]` on a ported parser constant
/// registers what Lean's `@[builtin_term_parser]`, `@[builtin_tactic_parser]`, … do
/// (`addBuiltinLeadingParser`, or `addBuiltinTrailingParser` when `trailing`, with the
/// declaration's global as the parser; priority default 1000), with its doc string and ranges.
#[proc_macro_attribute]
pub fn builtin_parser(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_parser", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 002 FR19: `#[builtin_doc(decl = "<Lean name>", lean_src = "File.lean:line", doc, range = "…",
/// selection = "…")]` registers what Lean's `@[builtin_doc]` does for a declaration (its doc string,
/// the function's `///` lines, and its declaration ranges), with no attribute table.
#[proc_macro_attribute]
pub fn builtin_doc(args: TokenStream, item: TokenStream) -> TokenStream {
    builtin::expand("builtin_doc", args.into(), item.into())
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
}

/// spec 016 FR68 (DEC-7): a Lean structure written as a Rust `struct` (see `lean_struct.rs`): the
/// macro lays out its constructor from the fields' types and emits the handle, its view, `Kind`
/// and `<N>Api` (constructor, getters, `with_*`, `update_*`).
#[proc_macro_attribute]
pub fn lean_struct(args: TokenStream, item: TokenStream) -> TokenStream {
    let opts = syn::parse_macro_input!(args as lean_struct::ItemOpts);
    let item = syn::parse_macro_input!(item as syn::ItemStruct);
    lean_struct::expand(opts, item)
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

/// spec 016 FR68 (DEC-7): a Lean inductive type written as a Rust `enum` (see `lean_enum.rs`): an
/// enumeration (every constructor nullary) stays a `#[repr]` enum, an inductive with fields gets
/// the handle, its view enum, `Kind` and `<N>Api` (a function per constructor).
#[proc_macro_attribute]
pub fn lean_enum(args: TokenStream, item: TokenStream) -> TokenStream {
    let opts = syn::parse_macro_input!(args as lean_struct::ItemOpts);
    let item = syn::parse_macro_input!(item as syn::ItemEnum);
    lean_enum::expand(opts, item)
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}
