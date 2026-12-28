//! `deriving ToExpr` (Lean/Elab/Deriving/ToExpr.lean, Copyright Lean FRO, LLC, Apache 2.0): `toExpr`
//! matches on the constructor and applies `Expr.const <ctor> []` to each argument's `toExpr`, in
//! order (`mkAppNTerm`), a field of the type itself through the instance being defined;
//! `toTypeExpr` is `Expr.const <type> []`. Types without parameters or universe levels only.

use super::{Info, Shape, lit, view_of};
use proc_macro2::TokenStream as Tokens;
use quote::quote;

pub(crate) fn to_expr(info: &Info) -> Tokens {
    let rust = &info.rust;
    let rt = quote!(crate::derive_expr);
    let expr = quote!(crate::lean::expr::Expr);
    let name = &info.name;
    // The closed constant `Expr.const n []`, built once.
    let cst = |n: &str| {
        let n = lit(n);
        quote! {{
            static C: lean_obj::LeanLazy<#expr> = lean_obj::LeanLazy::new(|| #rt::mk_const(::slean_base::name!(#n), 0));
            C.get().clone()
        }}
    };
    let body = match &info.shape {
        Shape::Inductive { ctors, .. } => {
            let view = view_of(rust);
            let arms = ctors.iter().map(|c| {
                let variant = &c.variant;
                let ids: Vec<&syn::Ident> = c.args.iter().map(|a| &a.ident).collect();
                let head = cst(&format!("{name}.{}", c.name));
                quote! {
                    #view::#variant { #(#ids,)* .. } => {
                        let e = #head;
                        #(let e = <#expr as crate::lean::expr::ExprApi>::app(e, #rt::ToExpr::to_expr(#ids));)*
                        e
                    }
                }
            });
            quote! {
                match self.view() {
                    #(#arms)*
                    #[allow(unreachable_patterns)]
                    _ => unreachable!(),
                }
            }
        }
        Shape::Enumeration { ctors } => {
            let arms = ctors.iter().map(|(variant, short, _)| {
                let head = cst(&format!("{name}.{short}"));
                quote!(Self::#variant => #head,)
            });
            quote!(match self { #(#arms)* })
        }
        Shape::Structure { .. } => {
            return syn::Error::new(
                proc_macro2::Span::call_site(),
                "`LeanToExpr` derives an inductive type or an enumeration",
            )
            .to_compile_error();
        }
    };
    let ty = cst(name);
    quote! {
        impl #rt::ToExpr for #rust {
            fn to_expr(&self) -> #expr {
                #[allow(unused_imports)]
                use crate::every_api::*;
                #body
            }
            fn to_type_expr() -> #expr {
                #ty
            }
        }
    }
}
