//! Port of Lean v4.37.0's `Lean.Elab.Deriving.Hashable` (Lean/Elab/Deriving/Hashable.lean): the
//! `Hashable` deriving handler's code generation.

use super::util::{
    self as u, K_APP, K_DECL_ID, K_DECL_MODIFIERS, K_DECL_VAL_SIMPLE, K_DECLARATION,
};
use super::util::{K_ATTR_KIND, K_EXPLICIT, K_TERMINATION_SUFFIX, K_TYPE_SPEC};
use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::quote::{Q, decl, mk_ident};
use lean_obj::{LArray, LString, LeanStatic, Nat};
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, SourceInfo, SourceInfoApi};
use lean_types::init::prelude::{Syntax, SyntaxApi};
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi, InductiveVal, InductiveValApi,
};
use lean_types::lean::elab::deriving::util::{Context, ContextApi, Header, HeaderApi};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{CommandM, MetaM, TermM};
use lean_types::prelude::*;

macro_rules! names {
    ($($s:ident = [$($p:literal),*];)*) => {
        $(static $s: LeanStatic<Name> = LeanStatic::new();)*
        /// The module's closed terms, built once at initialization.
        pub fn init() {
            $($s.set(crate::tactic::elab::deriving::dotted(&[$($p),*]));)*
        }
    };
}

names! {
    K_MATCH = ["Lean", "Parser", "Term", "match"];
    K_MATCH_ALTS = ["Lean", "Parser", "Term", "matchAlts"];
    K_MATCH_ALT = ["Lean", "Parser", "Term", "matchAlt"];
    K_HOLE = ["Lean", "Parser", "Term", "hole"];
    K_NUM = ["num"];
    K_PAREN = ["Lean", "Parser", "Term", "paren"];
    K_HYGIENIC_LPAREN = ["Lean", "Parser", "Term", "hygienicLParen"];
    K_HYGIENE_INFO = ["hygieneInfo"];
    K_DEFINITION = ["Lean", "Parser", "Command", "definition"];
    K_OPT_DECL_SIG = ["Lean", "Parser", "Command", "optDeclSig"];
    K_PARTIAL = ["Lean", "Parser", "Command", "partial"];
    K_ATTRIBUTES = ["Lean", "Parser", "Term", "attributes"];
    K_ATTR_INSTANCE = ["Lean", "Parser", "Term", "attrInstance"];
    K_ATTR_SIMPLE = ["Lean", "Parser", "Attr", "simple"];
    K_MUTUAL = ["Lean", "Parser", "Command", "mutual"];
    N_MIX_HASH = ["mixHash"];
    N_HASHABLE_HASH = ["Hashable", "hash"];
    N_HASH = ["hash"];
    N_UINT64 = ["UInt64"];
    N_LEAN_UINT64 = ["Lean", "UInt64"];
    N_NO_EXPOSE = ["no_expose"];
    N_A = ["a"];
    N_HASHABLE = ["Hashable"];
    NS_HASHABLE = ["Lean", "Elab", "Deriving", "Hashable"];
    NS_META = ["Lean", "Meta"];
    NS_PARSER_TERM = ["Lean", "Parser", "Term"];
    NS_ELAB_COMMAND = ["Lean", "Elab", "Command"];
    N_TRACE_HASHABLE = ["Elab", "Deriving", "hashable"];
}

fn q(m: &MetaM<'_>) -> Q {
    Q::new(m.inner().ctx())
}

fn meta<'m, 'a>(t: &'m mut TermM<'a>) -> &'m mut MetaM<'a> {
    t.inner_mut()
}

/// Elements separated by `sep` atoms (`$[$xs],*`).
fn sep_by(q: &Q, xs: Vec<Syntax>, sep: &str) -> Vec<Syntax> {
    let mut out = Vec::with_capacity(xs.len() * 2);
    for (i, x) in xs.into_iter().enumerate() {
        if i > 0 {
            out.push(q.atom(sep));
        }
        out.push(x);
    }
    out
}

/// `quote n` for a natural number: a numeric literal without source info.
fn num_lit(n: usize) -> Syntax {
    let info = SourceInfo::none();
    Syntax::node(
        info.clone(),
        K_NUM.get().clone(),
        LArray::from_vec(vec![Syntax::atom(info, LString::new(&n.to_string()))]),
    )
}

/// `mkHashableHeader indVal`.
pub fn mk_hashable_header(m: &mut MetaM<'_>, ind_val: &InductiveVal) -> MetaResult<Header> {
    u::mk_header(m, N_HASHABLE.get(), 1, ind_val)
}

/// `` `(mixHash $rhs ($f $a:ident)) ``, with `f` written in the quotation as `hash` when `aux` is
/// `none`.
fn mix_hash(m: &MetaM<'_>, rhs: Syntax, aux: Option<&Name>, a: &Syntax) -> Syntax {
    let q = q(m);
    let f = match aux {
        Some(n) => mk_ident(n),
        None => q.ident("hash", N_HASH.get(), vec![decl(N_HASHABLE_HASH.get())]),
    };
    let lparen = q.node(
        &K_HYGIENIC_LPAREN,
        vec![
            q.atom("("),
            q.hygiene_info(
                &K_HYGIENE_INFO,
                &[
                    NS_HASHABLE.get().clone(),
                    NS_META.get().clone(),
                    NS_PARSER_TERM.get().clone(),
                    NS_ELAB_COMMAND.get().clone(),
                ],
            ),
        ],
    );
    let inner = q.node(&K_APP, vec![f, q.null(vec![a.clone()])]);
    let paren = q.node(&K_PAREN, vec![lparen, inner, q.atom(")")]);
    q.node(
        &K_APP,
        vec![
            q.ident("mixHash", N_MIX_HASH.get(), vec![decl(N_MIX_HASH.get())]),
            q.null(vec![rhs, paren]),
        ],
    )
}

fn hole(m: &MetaM<'_>) -> Syntax {
    let q = q(m);
    q.node(&K_HOLE, vec![q.atom("_")])
}

/// `mkMatch.mkAlts`: an alternative per constructor, hashing its index and fields.
fn mk_alts(m: &mut MetaM<'_>, ctx: &Context, ind_val: &InductiveVal) -> MetaResult<Vec<Syntax>> {
    let mut alts = Vec::new();
    let all_ind_vals: Vec<Name> = ind_val.all().iter().cloned().collect();
    let num_indices = crate::tactic::calls::nat_to_usize(ind_val.num_indices());
    let num_params = crate::tactic::calls::nat_to_usize(ind_val.num_params());
    for (ctor_idx, ctor_name) in ind_val.ctors().iter().enumerate() {
        let info = crate::env::environment::find_q(m.env(), ctor_name.clone(), false);
        let Some(ConstantInfoView::CtorInfo { val: ctor_info }) = info.get().map(|i| i.view())
        else {
            return crate::tactic::meta::tactic::util::throw_error(
                m,
                crate::m!(
                    "`",
                    crate::data::vocab::message_format::of_const_name_port(
                        ctor_name.clone(),
                        false
                    ),
                    "` is not a constructor"
                ),
            );
        };
        let ctor_info = ctor_info.clone();
        let ty = lean_types::lean::declaration::ConstructorValApi::to_constant_val(&ctor_info)
            .r#type()
            .clone();
        let num_fields = crate::tactic::calls::nat_to_usize(
            lean_types::lean::declaration::ConstructorValApi::num_fields(&ctor_info),
        );
        let alt = m.forall_telescope_reducing(ty, false, false, |m, xs, _| {
            let mut patterns = Vec::new();
            for _ in 0..num_indices {
                patterns.push(hole(m));
            }
            let mut ctor_args = Vec::new();
            let mut rhs = num_lit(ctor_idx);
            for _ in 0..num_params {
                ctor_args.push(hole(m));
            }
            for i in 0..num_fields {
                let x = xs.get(num_params + i).cloned().unwrap_or_else(|| {
                    crate::tactic::calls::lean_panic("index out of bounds");
                    Expr::bvar(Nat::small(0))
                });
                let a_name =
                    crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), N_A.get().clone())?;
                let a = mk_ident(&a_name);
                ctor_args.push(a.clone());
                let x_ty = m.infer_type(x)?;
                let x_ty = m.whnf(x_ty)?;
                let aux = match x_ty.get_app_fn().view() {
                    ExprView::Const { decl_name, .. } => all_ind_vals
                        .iter()
                        .position(|n| crate::tactic::calls::name_beq(n, decl_name))
                        .map(|k| {
                            ctx.aux_fun_names().get(k).cloned().unwrap_or_else(|| {
                                crate::tactic::calls::lean_panic("index out of bounds");
                                crate::tactic::names::anonymous()
                            })
                        }),
                    _ => None,
                };
                rhs = mix_hash(m, rhs, aux.as_ref(), &a);
            }
            let q = q(m);
            patterns.push(q.node(
                &K_APP,
                vec![
                    q.node(&K_EXPLICIT, vec![q.atom("@"), mk_ident(ctor_name)]),
                    q.null(ctor_args),
                ],
            ));
            let pats = sep_by(&q, patterns, ",");
            Ok(q.node(
                &K_MATCH_ALT,
                vec![q.atom("|"), q.null(vec![q.null(pats)]), q.atom("=>"), rhs],
            ))
        })?;
        alts.push(alt);
    }
    Ok(alts)
}

/// `mkMatch ctx header indVal`: `` `(match $[$discrs],* with $alts:matchAlt*) ``.
pub fn mk_match(
    m: &mut MetaM<'_>,
    ctx: &Context,
    header: &Header,
    ind_val: &InductiveVal,
) -> MetaResult<Syntax> {
    let discrs = u::mk_discrs(m, header, ind_val);
    let alts = mk_alts(m, ctx, ind_val)?;
    let q = q(m);
    let discrs = sep_by(&q, discrs, ",");
    Ok(q.node(
        &K_MATCH,
        vec![
            q.atom("match"),
            q.null(vec![]),
            q.null(vec![]),
            q.null(discrs),
            q.atom("with"),
            q.node(&K_MATCH_ALTS, vec![q.null(alts)]),
        ],
    ))
}

/// `mkAuxFunction ctx i`: the hash function of the `i`th mutual type.
pub fn mk_aux_function(m: &mut MetaM<'_>, ctx: &Context, i: usize) -> MetaResult<Syntax> {
    let aux_fun_name = ctx.aux_fun_names().get(i).cloned().unwrap_or_else(|| {
        crate::tactic::calls::lean_panic("index out of bounds");
        crate::tactic::names::anonymous()
    });
    let ind_val = ctx
        .type_infos()
        .get(i)
        .cloned()
        .expect("a mutual type of the context");
    let header = mk_hashable_header(m, &ind_val)?;
    let mut body = mk_match(m, ctx, &header, &ind_val)?;
    if ctx.use_partial() {
        let arg_names: Vec<Name> = header.arg_names().iter().cloned().collect();
        let let_decls = u::mk_local_instance_let_decls(m, ctx, N_HASHABLE.get(), &arg_names)?;
        body = u::mk_let(m, &let_decls, body);
    }
    let binders: Vec<Syntax> = header
        .binders()
        .iter()
        .map(|b| Syntax::from_obj(b.clone().into_obj()))
        .collect();
    let q = q(m);
    let nulls = |n: usize| (0..n).map(|_| q.null(vec![])).collect::<Vec<_>>();
    let modifiers = if ctx.use_partial() {
        let mut v = nulls(6);
        v.push(q.null(vec![q.node(&K_PARTIAL, vec![q.atom("partial")])]));
        v
    } else {
        let attr = q.node(
            &K_ATTR_INSTANCE,
            vec![
                q.node(&K_ATTR_KIND, vec![q.null(vec![])]),
                q.node(
                    &K_ATTR_SIMPLE,
                    vec![
                        q.ident("no_expose", N_NO_EXPOSE.get(), vec![]),
                        q.null(vec![]),
                    ],
                ),
            ],
        );
        let mut v = vec![
            q.null(vec![]),
            q.null(vec![q.node(
                &K_ATTRIBUTES,
                vec![q.atom("@["), q.null(vec![attr]), q.atom("]")],
            )]),
        ];
        v.extend(nulls(5));
        v
    };
    let uint64 = q.ident(
        "UInt64",
        N_UINT64.get(),
        vec![
            decl(N_UINT64.get()),
            Preresolved::namespace(N_LEAN_UINT64.get().clone()),
        ],
    );
    Ok(q.node(
        &K_DECLARATION,
        vec![
            q.node(&K_DECL_MODIFIERS, modifiers),
            q.node(
                &K_DEFINITION,
                vec![
                    q.atom("def"),
                    q.node(&K_DECL_ID, vec![mk_ident(&aux_fun_name), q.null(vec![])]),
                    q.node(
                        &K_OPT_DECL_SIG,
                        vec![
                            q.null(binders),
                            q.null(vec![q.node(&K_TYPE_SPEC, vec![q.atom(":"), uint64])]),
                        ],
                    ),
                    q.node(
                        &K_DECL_VAL_SIMPLE,
                        vec![
                            q.atom(":="),
                            body,
                            q.node(&K_TERMINATION_SUFFIX, vec![q.null(vec![]), q.null(vec![])]),
                            q.null(vec![]),
                        ],
                    ),
                    q.null(vec![]),
                ],
            ),
        ],
    ))
}

/// `mkHashFuncs ctx`: `` `(mutual $auxDefs:command* end) ``.
pub fn mk_hash_funcs(m: &mut MetaM<'_>, ctx: &Context) -> MetaResult<Syntax> {
    let n = ctx.type_infos().iter().count();
    let mut aux_defs = Vec::with_capacity(n);
    for i in 0..n {
        aux_defs.push(mk_aux_function(m, ctx, i)?);
    }
    let q = q(m);
    Ok(q.node(
        &K_MUTUAL,
        vec![q.atom("mutual"), q.null(aux_defs), q.atom("end")],
    ))
}

/// `mkHashableInstanceCmds declNames`: one block of hash functions for the mutual block of
/// `declNames`, and an instance for each.
pub fn mk_hashable_instance_cmds(
    t: &mut TermM<'_>,
    decl_names: &[Name],
) -> MetaResult<Vec<Syntax>> {
    let first = match decl_names.first() {
        Some(n) => n.clone(),
        None => {
            crate::tactic::calls::lean_panic("index out of bounds");
            crate::tactic::names::anonymous()
        }
    };
    let ctx = u::mk_context(t, N_HASHABLE.get(), "hash", &first, true)?;
    let mut cmds = vec![mk_hash_funcs(meta(t), &ctx)?];
    cmds.extend(u::mk_instance_cmds(
        t,
        &ctx,
        N_HASHABLE.get(),
        decl_names,
        true,
    )?);
    crate::core::rt::trace::trace(meta(t), N_TRACE_HASHABLE.get(), || {
        let items = cmds
            .iter()
            .map(|c| crate::core::rt::message::of_syntax(c))
            .collect();
        crate::m!(
            "\n",
            crate::core::rt::message::of_list(lean_types::List::from_vec(items))
        )
    })?;
    Ok(cmds)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).

/// `mkHashableHandler declNames`.
pub fn mk_hashable_handler(c: &mut CommandM<'_>, decl_names: &[Name]) -> MetaResult<bool> {
    u::cmd::with_exporting(c, false, |c| {
        if u::cmd::all_inductive(c, decl_names) {
            u::cmd::derive_blocks(c, decl_names, mk_hashable_instance_cmds)?;
            Ok(true)
        } else {
            Ok(false)
        }
    })
}

pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Deriving.Hashable.mkHashableHandler", boxed)]
    pub fn mk_hashable_handler(c: &mut CommandM<'_>, decl_names: LArray<Name>) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_hashable_handler(c, &names)
    }
<<<<<<< branch

    #[lean_obj::lean_export("Lean.Elab.Deriving.Hashable.mkHashableHeader", boxed)]
    pub fn mk_hashable_header(t: &mut TermM<'_>, ind_val: InductiveVal) -> MetaResult<Header> {
        crate::tactic::init_ports();
        super::mk_hashable_header(meta(t), &ind_val)
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.Hashable.mkMatch", boxed)]
    pub fn mk_match(
        t: &mut TermM<'_>,
        ctx: Context,
        header: Header,
        ind_val: InductiveVal,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        let s = super::mk_match(meta(t), &ctx, &header, &ind_val)?;
        Ok(lean_types::init::prelude::TSyntax::from_obj(s.into_obj()))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.Hashable.mkAuxFunction", boxed)]
    pub fn mk_aux_function(
        t: &mut TermM<'_>,
        ctx: Context,
        i: &Nat,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        let s = super::mk_aux_function(meta(t), &ctx, crate::tactic::calls::nat_to_usize(i))?;
        Ok(lean_types::init::prelude::TSyntax::from_obj(s.into_obj()))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.Hashable.mkHashFuncs", boxed)]
    pub fn mk_hash_funcs(t: &mut TermM<'_>, ctx: Context) -> MetaResult<Syntax> {
        crate::tactic::init_ports();
        super::mk_hash_funcs(meta(t), &ctx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Hashable.0.Lean.Elab.Deriving.Hashable.mkHashableInstanceCmds",
        boxed
    )]
    pub fn mk_hashable_instance_cmds(
        t: &mut TermM<'_>,
        decl_names: &LArray<Name>,
    ) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        Ok(LArray::from_vec(super::mk_hashable_instance_cmds(
            t, &names,
        )?))
    }
||||||| base

    #[lean_obj::lean_export("Lean.Elab.Deriving.Hashable.mkHashableHeader", boxed)]
    pub fn mk_hashable_header(t: &mut TermM<'_>, ind_val: InductiveVal) -> MetaResult<Header> {
        crate::tactic::init_ports();
        super::mk_hashable_header(meta(t), &ind_val)
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.Hashable.mkMatch", boxed)]
    pub fn mk_match(
        t: &mut TermM<'_>,
        ctx: Context,
        header: Header,
        ind_val: InductiveVal,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        let s = super::mk_match(meta(t), &ctx, &header, &ind_val)?;
        Ok(lean_types::init::prelude::TSyntax::from_obj(s.into_obj()))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.Hashable.mkAuxFunction", boxed)]
    pub fn mk_aux_function(
        t: &mut TermM<'_>,
        ctx: Context,
        i: &Nat,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        let s = super::mk_aux_function(meta(t), &ctx, crate::tactic::calls::nat_to_usize(i))?;
        Ok(lean_types::init::prelude::TSyntax::from_obj(s.into_obj()))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.Hashable.mkHashFuncs", boxed)]
    pub fn mk_hash_funcs(t: &mut TermM<'_>, ctx: Context) -> MetaResult<Syntax> {
        crate::tactic::init_ports();
        super::mk_hash_funcs(meta(t), &ctx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Hashable.0.Lean.Elab.Deriving.Hashable.mkHashableInstanceCmds",
        boxed
    )]
    pub fn mk_hashable_instance_cmds(
        t: &mut TermM<'_>,
        decl_name: Name,
    ) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(super::mk_hashable_instance_cmds(
            t, &decl_name,
        )?))
    }
=======
>>>>>>> main
}
