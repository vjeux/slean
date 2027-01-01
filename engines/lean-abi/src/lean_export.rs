//! spec 016: `#[lean_export]`'s expansion — the `export!` port block lean-export-abi derives
//! from the attribute's arguments and the function's signature, expanded as `export!` expands a
//! port block (its C entries, boxed and `_redArg` forms and slot), next to the function, with
//! the slot's entry in the binary's link section; and `lean_ports!`, the crate's port-list lines
//! that name no function (read by xtask, expanded to nothing).

use crate::ExportArgs;
use crate::export::{Port, expand_pending_named, expand_port};
use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::{Ident, LitStr, Token};

/// A function's head: its signature, its body left as tokens. The attribute reads only the
/// signature and writes the function out as it came (`item`), so parsing the body (27,000 bodies
/// in slean-lean, every one parsed again by rustc from the expansion) is work for nothing.
struct FnHead {
    sig: syn::Signature,
}

impl Parse for FnHead {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        input.call(syn::Attribute::parse_outer)?;
        input.parse::<syn::Visibility>()?;
        let sig: syn::Signature = input.parse()?;
        let body: proc_macro2::Group = input.parse()?;
        if body.delimiter() != proc_macro2::Delimiter::Brace {
            return Err(syn::Error::new(body.span(), "expected a function body"));
        }
        Ok(FnHead { sig })
    }
}

pub fn expand(args: Tokens, item: Tokens) -> syn::Result<Tokens> {
    let a: ExportArgs = syn::parse2(args)?;
    let krate = std::env::var("CARGO_PKG_NAME").unwrap_or_default();
    // (spec 016 FR8: the crate above has them)
    if crate::entries::HAS_THEM_ABOVE.contains(&krate.as_str()) {
        return Ok(item);
    }
    let FnHead { sig } = syn::parse2(item.clone())?;
    let glue = glue(&a, &sig, None)?;
    Ok(quote!(#item #glue))
}

/// The C entries of the function with the signature `sig` that an attribute with the arguments `a` stands for. They call it by its name,
/// next to it, or by its path from a crate above its own (`above`).
pub fn glue(
    a: &ExportArgs,
    sig: &syn::Signature,
    above: Option<&syn::Path>,
) -> syn::Result<Tokens> {
    let ident = &sig.ident;
    let callee = above.map_or(quote!(#ident), |path| quote!(#path));
    let block = crate::port_block(a, sig, &callee).map_err(|e| syn::Error::new_spanned(sig, e))?;
    // A constant: its C global, defined here, stored by its module's initializer (spec 002 FR5).
    let Some(block) = block else {
        let callee = above.map_or(quote!(super::#ident), |path| quote!(#path));
        return constant(a, sig, &callee);
    };
    let mut port: Port = syn::parse2(block)?;
    if above.is_some() {
        let said: Vec<usize> = a.types.iter().map(|(i, _)| *i).collect();
        port.leave_types(&said);
    }
    let given = a.given.iter().map(|(_, v)| syn::parse_str::<syn::Expr>(v));
    port.given = given.collect::<syn::Result<_>>()?;
    // spec 016 FR8: a slot entry only for a port a `#[slot]` import calls (`slot`): the other
    // 27,000 of slean-lean's would be bodies to check and link that nothing reads.
    port.has_slot = a.slot;
    port.answers = a.answers;
    port.reads = match a.reads.as_deref() {
        None => None,
        // (a `#[slot]` import calls the function past its C entry, which is what tells)
        Some(_) if a.slot => return Err(syn::Error::new_spanned(sig, "`reads` with `slot`")),
        Some("file") => Some(format_ident!("File")),
        Some("place") => Some(format_ident!("Place")),
        Some("unseen") => Some(format_ident!("Unseen")),
        Some("threads") => Some(format_ident!("Threads")),
        Some("ended") => Some(format_ident!("Ended")),
        Some(_) => Some(format_ident!("Line")),
    };
    let glue = if a.pending.is_some() {
        expand_pending_named(&port, &format_ident!("__lean_export_pending_{}", ident))?
    } else {
        // The slot's entry, in the binary's link section (spec 016): an attributed function
        // has no module table to join.
        let (tokens, _symbols, reg) = expand_port(&port)?;
        let entry = reg.map(|e| quote!(::lean_obj::lean_export_entry!(__LEAN_EXPORT_ENTRY = #e);));
        // (in a file of nothing but entries, whose names are the C symbols, they need no block around them)
        if above.is_some() && entry.is_none() {
            return Ok(tokens);
        }
        quote! {
            #tokens
            #entry
        }
    };
    Ok(quote! {
        #[allow(non_snake_case, clippy::too_many_arguments)]
        const _: () = {
            #glue
        };
    })
}

/// A constant's glue (spec 002 FR5): its C global `<symbol>` (an object pointer, or the C
/// type of a scalar result), the forcer that stores the function's value into it once (an object
/// persistent: Lean's initializers make their constants so), and its entry in the binary's link
/// section, by which its module's initializer stores it and a Rust reader that comes first forces
/// it (`lean_obj::lean_export::GlobalPort`).
fn constant(a: &ExportArgs, sig: &syn::Signature, value: &Tokens) -> syn::Result<Tokens> {
    let Some(module) = &a.module else {
        return Err(syn::Error::new_spanned(
            sig,
            "a constant names its module: `module = \"M\"` (spec 002 FR5: its initializer stores the global)",
        ));
    };
    let symbol = format_ident!("{}", a.symbol());
    // A scalar result is stored as its C type (spec 016); anything else is an object.
    let scalar = match &sig.output {
        syn::ReturnType::Type(_, t) => match &**t {
            syn::Type::Path(p) if p.qself.is_none() => p.path.get_ident().and_then(|i| {
                let s = i.to_string();
                [
                    "u8", "u16", "u32", "u64", "usize", "f32", "f64", "bool", "char",
                ]
                .contains(&s.as_str())
                .then_some(s)
            }),
            _ => None,
        },
        syn::ReturnType::Default => {
            return Err(syn::Error::new_spanned(
                sig,
                "a constant returns its value (spec 002 FR5)",
            ));
        }
    };
    let (ty, init, store) = match scalar.as_deref() {
        None => (
            quote!(*mut ::slean_rt::lean::lean_object),
            quote!(::std::ptr::null_mut()),
            quote! {
                // SAFETY: module initialization and first reads, single-threaded like Lean's
                // initializers; the value is persistent and stored once.
                unsafe {
                    if __SAVED.is_null() {
                        let v = ::lean_obj::ffi::into_raw(#value());
                        ::slean_rt::lean::lean_mark_persistent(v);
                        __SAVED = v;
                    }
                    ::lean_obj::ffi::sets(&raw mut #symbol, __SAVED);
                }
            },
        ),
        Some(s) => {
            let (cty, conv) = match s {
                "bool" => (quote!(u8), quote!(#value() as u8)),
                "char" => (quote!(u32), quote!(#value() as u32)),
                t => {
                    let t = format_ident!("{}", t);
                    (quote!(#t), quote!(#value()))
                }
            };
            (
                cty.clone(),
                quote!(0 as #cty),
                quote! {
                    // SAFETY: as an object constant's store; a scalar is a plain value.
                    unsafe { ::lean_obj::ffi::sets(&raw mut #symbol, #conv); }
                },
            )
        }
    };
    let saved = if scalar.is_none() {
        quote!(
            static mut __SAVED: *mut ::slean_rt::lean::lean_object = ::std::ptr::null_mut();
        )
    } else {
        quote!()
    };
    let sym_s = symbol.to_string();
    // One module per constant: a function may carry several (a shared `_auto_N` value).
    let m = format_ident!("__lean_constant_{}", sym_s);
    let forcer = format_ident!("slean_force_{}", sym_s);
    Ok(quote! {
        #[doc(hidden)]
        #[allow(non_upper_case_globals, non_snake_case)]
        mod #m {
            #[allow(unused_imports)]
            use super::*;
            #[unsafe(no_mangle)]
            pub static mut #symbol: #ty = #init;
            #saved
            fn __force() {
                #store
            }
            /// The forcer under its C name, which a step of the module's initializer calls when
            /// its schedule stores the constant (`exported <symbol>`, spec 002 FR5).
            #[unsafe(no_mangle)]
            pub extern "C" fn #forcer() {
                __force()
            }
            static __GLOBAL: ::lean_obj::lean_export::GlobalPort = ::lean_obj::lean_export::GlobalPort {
                symbol: #sym_s,
                module: #module,
                slot: ::lean_obj::lean_export::GlobalSlot(&raw const #symbol as *const ()),
                force: __force,
            };
            ::lean_obj::lean_export_entry!(
                __LEAN_EXPORT_ENTRY = ::lean_obj::lean_export::ExportEntry {
                    symbol: #sym_s,
                    slot: &(),
                    global: Some(&__GLOBAL),
                }
            );
        }
    })
}

/// `lean_ports! { module "M"; owns "M"; unreferenced "D" = "reason"; export "D" = ::krate::f; }`.
pub struct PortsTable {
    /// `derived ::lean_types::<m>::{"Lean.T", ..}`: the items whose derived functions this crate
    /// instantiates (spec 016): the crate (`lean_types`), the module path, the Lean names.
    pub derived: Vec<(Ident, Vec<Ident>, Vec<String>, Option<LitStr>)>,
}

impl PortsTable {
    /// spec 016: each listed item's instantiation over the crate's runtime
    /// (`::lean_types::__lean_derived_<..>!(RT, lean::message)`); a bare module instantiates
    /// nothing here.
    pub fn expand(&self) -> syn::Result<Tokens> {
        let krate = std::env::var("CARGO_PKG_NAME").unwrap_or_default();
        let rt: syn::Path = syn::parse_str(crate::derived::runtime_of(&krate))?;
        let mut out = Tokens::new();
        for (root, module, items, lean_module) in &self.derived {
            // `in "M"`: the Lean module of their declarations, which their constants name.
            let m = lean_module.as_ref().map(|l| quote!(, #l));
            for lean in items {
                let name = format_ident!("{}", crate::derived::instantiation_name(lean));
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
                // crate swaps (spec 016), all of them or the listed ones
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
                            "`{w}`: expected `module`, `owns`, `unreferenced`, `export` or `derived`"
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

    /// spec 016: a lean_ports! table's `derived` line listing items instantiates each over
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

    /// spec 016 FR7: a pending port's glue is its entry's body under a Rust name of its own,
    /// type-checked with the crate: no C symbol and no slot entry. The positive control: the same
    /// port active defines its symbol.
    #[test]
    fn a_pending_port_defines_no_symbol() {
        let f = quote!(
            pub fn f(x: &lean_obj::Obj) -> lean_obj::Obj {
                x.clone()
            }
        );
        let pending = expand(quote!("Lean.f", pending = "not yet"), f.clone())
            .expect("expands")
            .to_string();
        assert!(pending.contains("__lean_export_pending_f"), "{pending}");
        assert!(!pending.contains("no_mangle"), "{pending}");
        assert!(!pending.contains("lean_export_entry"), "{pending}");
        let active = expand(quote!("Lean.f"), f).expect("expands").to_string();
        assert!(active.contains("no_mangle"), "{active}");
        assert!(active.contains("l_Lean_f"), "{active}");
    }

    /// spec 016 FR7: an entry's body is its Rust call alone, with no closure around it (one more
    /// body to type- and borrow-check per entry: 27,526 in slean-lean), and its object parameters
    /// are `lean_obj::ffi::O`: the glue of every port is part of its crate's frontend.
    #[test]
    fn an_entry_is_its_rust_call_alone() {
        let f = quote!(
            pub fn f(x: &lean_obj::Obj, y: lean_obj::Obj) -> lean_obj::Obj {
                x.clone()
            }
        );
        let out = expand(quote!("Lean.f", boxed), f)
            .expect("expands")
            .to_string();
        assert!(!out.contains("move ||"), "{out}");
        assert!(!out.contains("slean_rt :: lean :: lean_object"), "{out}");
        assert!(out.contains("x0 : :: lean_obj :: ffi :: O"), "{out}");
    }

    /// spec 002 FR5: a constant's variable in C is set by `sets`, whose write is an atomic one, and by nothing else.
    #[test]
    fn a_constants_variable_is_set_by_an_atomic() {
        for (value, symbol) in [("lean_obj::Obj", "l_Lean_c"), ("bool", "l_Lean_c")] {
            let t: syn::Type = syn::parse_str(value).unwrap();
            let f = quote!(
                pub fn c() -> #t {
                    todo!()
                }
            );
            let out = expand(quote!("Lean.c", module = "Lean.M"), f)
                .expect("expands")
                .to_string();
            let sets = format!(":: lean_obj :: ffi :: sets (& raw mut {symbol} ,");
            assert_eq!(out.matches(&sets).count(), 1, "{value}: {out}");
            assert!(!out.contains(&format!("{symbol} = ")), "{value}: {out}");
        }
    }

    /// spec 016 FR6: an argument that the declaration doesn't have is given by its C entry.
    #[test]
    fn an_argument_of_rusts_own_is_given() {
        let f = quote!(
            pub fn f(x: &lean_obj::Obj, error: Is) -> lean_obj::Obj {
                x.clone()
            }
        );
        let out = expand(quote!("Lean.f", boxed, given(error = Is::Read)), f)
            .expect("expands")
            .to_string();
        assert!(out.contains("f (unsafe { :: lean_obj :: ffi :: borrow :: < lean_obj :: Obj > (& v0) } , Is :: Read)"), "{out}");
        let (item, glue) = out.split_once("const _").expect("the glue");
        assert!(item.contains("error : Is"), "{item}");
        assert_eq!(glue.matches("Is :: Read").count(), 1, "{glue}");
    }

    /// spec 016 FR8: a port has a slot (its `__slot_` function, named by its entry in the link
    /// section) and an entry only when marked `slot`; its C entry either way.
    #[test]
    fn a_port_has_a_slot_only_when_marked() {
        let f = quote!(
            pub fn f(x: &lean_obj::Obj) -> lean_obj::Obj {
                x.clone()
            }
        );
        let plain = expand(quote!("Lean.f"), f.clone())
            .expect("expands")
            .to_string();
        assert!(plain.contains("l_Lean_f"), "{plain}");
        assert!(!plain.contains("__slot_"), "{plain}");
        assert!(!plain.contains("lean_export_entry"), "{plain}");
        let slot = expand(quote!("Lean.f", slot), f)
            .expect("expands")
            .to_string();
        assert!(slot.contains("__slot_l_Lean_f"), "{slot}");
        assert!(slot.contains("symbol : \"l_Lean_f\""), "{slot}");
    }
}
