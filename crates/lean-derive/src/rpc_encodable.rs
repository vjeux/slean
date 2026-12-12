//! `deriving RpcEncodable` (Lean/Server/Rpc/Deriving.lean, Copyright Microsoft Corporation and
//! Lean FRO, Apache 2.0): the derived instance goes through a packet of the type's shape with
//! every field (constructor argument) replaced by `Json`, deriving `ToJson` and `FromJson`. Its
//! `enc` encodes each field with the field's own `RpcEncodable` instance, in order, and builds the
//! packet's JSON; its `dec` reads the packet back (which never fails on a field: they are all
//! `Json`) and decodes each field, in order. A structure's `x?` fields are `Option Json` in the
//! packet: omitted when `none`, `null` or absent read back as `none`.

use super::{Info, Shape, access, generics, hyg, lit, var, view_of};
use proc_macro2::TokenStream as Tokens;
use quote::quote;
use syn::{Ident, LitStr};

pub(crate) fn rpc_encodable(info: &Info) -> Tokens {
    let (j, st, pairs, jsons, tag) = (hyg("j"), hyg("st"), hyg("pairs"), hyg("jsons"), hyg("tag"));
    let rust = &info.rust;
    let rt = quote!(crate::derive_rpc);
    let json = quote!(crate::lean::data::json::basic::Json);
    let store = quote!(crate::lean::server::rpc::basic::RpcObjectStore);
    let (enc, dec) = match &info.shape {
        Shape::Structure { fields, mk, .. } => {
            let Some(mk) = mk else {
                return syn::Error::new(proc_macro2::Span::call_site(), "missing #[lean(mk = ..)]")
                    .to_compile_error();
            };
            let encs = fields.iter().map(|f| {
                let get = access(quote!(self), f);
                // A field read as another type with the same object (`cast`): its instance.
                if let Some(c) = &f.cast {
                    let k = lit(f.name.trim_end_matches('?'));
                    return quote! {
                        let v = <#c as #rt::RpcEncodable>::rpc_encode::<R>(<#c as lean_obj::Value>::cast_ref(lean_obj::Value::as_obj(#get)), #st);
                        #pairs.push((lean_obj::LString::new(#k), v));
                    };
                }
                match f.name.strip_suffix('?') {
                    Some(k) => {
                        let k = lit(k.trim_end_matches('?'));
                        quote! {
                            let v = match (#get).get() {
                                Some(x) => Some(#rt::RpcEncodable::rpc_encode::<R>(x, #st)),
                                None => None,
                            };
                            #pairs.extend(#rt::packet_opt(#k, v));
                        }
                    }
                    None => {
                        let k = lit(&f.name);
                        quote! {
                            let v = (#get).rpc_encode::<R>(#st);
                            #pairs.push((lean_obj::LString::new(#k), v));
                        }
                    }
                }
            });
            let decs = fields.iter().map(|f| {
                let v = var(f);
                let ty = &f.ty;
                let key = lit(f.name.trim_end_matches('?'));
                if let Some(c) = &f.cast {
                    return quote! {
                        let #v = lean_obj::Value::from_obj(lean_obj::Value::into_obj(<#c as #rt::RpcEncodable>::rpc_decode::<R>(&R::get_obj_val_d(#j, #key), #st)?));
                    };
                }
                quote! {
                    let #v = <#ty as #rt::RpcEncodable>::rpc_decode::<R>(&R::get_obj_val_d(#j, #key), #st)?;
                }
            });
            (
                quote! {
                    let mut #pairs: Vec<(lean_obj::LString, #json)> = Vec::new();
                    #(#encs)*
                    R::mk_obj(#pairs)
                },
                quote! {
                    #(#decs)*
                    Ok(#mk)
                },
            )
        }
        Shape::Inductive { ctors, .. } => {
            let view = view_of(rust);
            let enc_arms = ctors.iter().map(|c| {
                let variant = &c.variant;
                let name = lit(&c.name);
                let ids: Vec<&Ident> = c.args.iter().map(|a| &a.ident).collect();
                let pat = if ids.is_empty() {
                    quote!(#view::#variant { .. })
                } else {
                    quote!(#view::#variant { #(#ids,)* .. })
                };
                // Each argument encoded in order, then the packet constructor's JSON.
                let encs = c.args.iter().map(|a| {
                    let id = &a.ident;
                    match &a.cast {
                        Some(cast) => quote!(let #id = <#cast as #rt::RpcEncodable>::rpc_encode::<R>(<#cast as lean_obj::Value>::cast_ref(lean_obj::Value::as_obj(#id)), #st);),
                        None => quote!(let #id = (#id).rpc_encode::<R>(#st);),
                    }
                });
                let named = c.args.iter().all(|a| a.user.is_some());
                let rhs = if c.args.is_empty() {
                    quote!(<#json as crate::lean::data::json::basic::JsonApi>::str(lean_obj::LString::new(#name)))
                } else if !named && c.args.len() == 1 {
                    let id = ids[0];
                    quote!(R::mk_obj(vec![(lean_obj::LString::new(#name), #id)]))
                } else if !named {
                    quote!(R::mk_obj(vec![(
                        lean_obj::LString::new(#name),
                        <#json as crate::lean::data::json::basic::JsonApi>::arr(lean_obj::LArray::from_vec(vec![#(#ids),*])),
                    )]))
                } else {
                    let users: Vec<LitStr> = c.args.iter().map(|a| lit(a.user.as_deref().unwrap_or(""))).collect();
                    quote!(R::mk_obj(vec![(
                        lean_obj::LString::new(#name),
                        R::mk_obj(vec![#((lean_obj::LString::new(#users), #ids)),*]),
                    )]))
                };
                quote!(#pat => { #(#encs)* #rhs })
            });
            let dec_arms = ctors.iter().map(|c| {
                let name = lit(&c.name);
                let mk = &c.mk;
                if c.args.is_empty() {
                    return quote!(#name => Ok(#mk),);
                }
                let n = c.args.len();
                let names = if c.args.iter().all(|a| a.user.is_some()) {
                    let users: Vec<LitStr> = c
                        .args
                        .iter()
                        .map(|a| lit(a.user.as_deref().unwrap_or("")))
                        .collect();
                    quote!(Some(&[#(#users),*][..]))
                } else {
                    quote!(None)
                };
                let lets = c.args.iter().enumerate().map(|(i, a)| {
                    let id = &a.ident;
                    let ty = &a.ty;
                    match &a.cast {
                        Some(cast) => quote!(let #id = <#ty as lean_obj::Value>::from_obj(lean_obj::Value::into_obj(<#cast as #rt::RpcEncodable>::rpc_decode::<R>(&#jsons[#i], #st)?));),
                        None => quote!(let #id = <#ty as #rt::RpcEncodable>::rpc_decode::<R>(&#jsons[#i], #st)?;),
                    }
                });
                quote! {
                    #name => {
                        let #jsons = R::parse_ctor_fields(#j, #name, #n, #names)?;
                        #(#lets)*
                        Ok(#mk)
                    }
                }
            });
            (
                quote! {
                    match self.view() {
                        #(#enc_arms)*
                        #[allow(unreachable_patterns)]
                        _ => unreachable!(),
                    }
                },
                quote! {
                    match R::get_tag_q(#j) {
                        Some(#tag) => match #tag.as_str() {
                            #(#dec_arms)*
                            _ => Err(lean_obj::LString::new("no inductive constructor matched")),
                        },
                        None => Err(lean_obj::LString::new("no inductive tag found")),
                    }
                },
            )
        }
        Shape::Enumeration { .. } => {
            // An enumeration's packet is the enumeration itself: its JSON, its own decoding.
            (
                quote!(crate::derive::ToJson::to_json::<R>(self)),
                quote!(<Self as crate::derive::FromJson>::from_json::<R>(#j)),
            )
        }
    };
    let gens = generics(&info.rust, quote!(crate::derive_rpc::RpcEncodable));
    quote! {
        impl #gens #rt::RpcEncodable for #rust {
            #[allow(unused_variables)]
            fn rpc_encode<R: #rt::RpcRt>(&self, #st: &mut #store) -> #json {
                #[allow(unused_imports)]
                use crate::prelude::*;
                #[allow(unused_imports)]
                use #rt::RpcEncodable as _;
                #enc
            }
            #[allow(unused_variables)]
            fn rpc_decode<R: #rt::RpcRt>(#j: &#json, #st: &#store) -> Result<Self, lean_obj::LString> {
                #[allow(unused_imports)]
                use crate::prelude::*;
                #dec
            }
        }
    }
}
