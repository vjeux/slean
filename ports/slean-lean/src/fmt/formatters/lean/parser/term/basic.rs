//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of holes, binders, structure instance fields and tactic sequences.

use crate::fmt::common_formatters::{fmt_binder, fmt_local_signature, fmt_seq};
use crate::fmt::core_basic::FmtDoc;
use crate::fmt::formatters::prelude::*;
use crate::fmt::primitives::{Component, Sep};
use lean_obj::Value as _;
use lean_obj::closure::Closure;
use lean_types::init::prelude::SyntaxApi as _;
use lean_types::lean::fmt::formatters::lean::parser::term::basic::{
    StructInstFieldDecl, StructInstFieldDeclApi as _,
};
use lean_types::{ListApi as _, OptionApi as _, ProdApi as _};

crate::static_name! {
    K_SYNTHETIC_HOLE = "Lean.Parser.Term.syntheticHole";
    K_EXPLICIT_BINDER = "Lean.Parser.Term.explicitBinder";
    K_IMPLICIT_BINDER = "Lean.Parser.Term.implicitBinder";
    K_STRICT_IMPLICIT_BINDER = "Lean.Parser.Term.strictImplicitBinder";
    K_INST_BINDER = "Lean.Parser.Term.instBinder";
    K_STRUCT_INST_ARRAY_REF = "Lean.Parser.Term.structInstArrayRef";
    K_STRUCT_INST_L_VAL = "Lean.Parser.Term.structInstLVal";
    K_STRUCT_INST_FIELD = "Lean.Parser.Term.structInstField";
    K_TYPE_SPEC = "Lean.Parser.Term.typeSpec";
    K_TACTIC_SEQ1_INDENTED = "Lean.Parser.Tactic.tacticSeq1Indented";
    K_TACTIC_SEQ_BRACKETED = "Lean.Parser.Tactic.tacticSeqBracketed";
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
    K_IDENT = "ident";
    K_FIELD_IDX = "fieldIdx";
    K_GROUP = "group";
    N_STRUCT_INST_FIELD_DECL = "Lean.Fmt.StructInstFieldDecl";
}

/// The default binder kind of `fmtBinder`: `.local (respectPseudoAlignment := false)`.
fn local_binder_kind() -> l::SignatureKind {
    l::SignatureKind::Local {
        respect_pseudo_alignment: false,
    }
}

/// `$[:%$typeAscriptionTk? $type?:term]?` at argument `i`: the type ascription token and the type.
fn opt_type_ascription(stx: &Syntax, i: usize) -> R<(Option<Syntax>, Option<Syntax>)> {
    Ok(match opt_group(stx, i, 2)? {
        Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
        None => (None, None),
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.hole",
    decl = "Lean.Fmt.fmtHole",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtHole", boxed)]
pub fn fmt_hole(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

/// Both alternatives (`?x` and `?_`) format the same way and atoms are never checked, so only
/// the kind is.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.syntheticHole",
    decl = "Lean.Fmt.fmtSyntheticHole",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:21"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSyntheticHole", boxed)]
pub fn fmt_synthetic_hole(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYNTHETIC_HOLE.get()))?;
        let question_tk = fmt(m, arg(&stx, 0))?;
        let id = fmt(m, arg(&stx, 1))?;
        Ok(l::atomic(&[question_tk, id]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.omission",
    decl = "Lean.Fmt.fmtOmission",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:33"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtOmission", boxed)]
pub fn fmt_omission(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.explicitBinder",
    decl = "Lean.Fmt.fmtExplicitBinder",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:36"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExplicitBinder", boxed)]
pub fn fmt_explicit_binder(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXPLICIT_BINDER.get()))?;
        let (type_ascription_tk, type_) = opt_type_ascription(&stx, 2)?;
        let tactic_or_default = opt_of(&stx, 3, None)?;
        fmt_binder(
            m,
            &[arg(&stx, 0)],
            &args(&arg(&stx, 1)),
            &[],
            type_ascription_tk,
            type_,
            tactic_or_default,
            &[arg(&stx, 4)],
            local_binder_kind(),
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.implicitBinder",
    decl = "Lean.Fmt.fmtImplicitBinder",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:42"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtImplicitBinder", boxed)]
pub fn fmt_implicit_binder(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_IMPLICIT_BINDER.get()))?;
        let (type_ascription_tk, type_) = opt_type_ascription(&stx, 2)?;
        fmt_binder(
            m,
            &[arg(&stx, 0)],
            &args(&arg(&stx, 1)),
            &[],
            type_ascription_tk,
            type_,
            None,
            &[arg(&stx, 3)],
            local_binder_kind(),
        )
    })
}

/// The tokens of a strict implicit binder's bracket: `{ {` is a `group` node of two atoms, `⦃` and
/// `⦄` an atom (the four alternatives of the formatter).
fn strict_implicit_bracket_tks(bracket: Syntax) -> Vec<Syntax> {
    if is_of_kind(&bracket, K_GROUP.get()) {
        vec![arg(&bracket, 0), arg(&bracket, 1)]
    } else {
        vec![bracket]
    }
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.strictImplicitBinder",
    decl = "Lean.Fmt.fmtStrictImplicitBinder",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:48"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStrictImplicitBinder", boxed)]
pub fn fmt_strict_implicit_binder(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRICT_IMPLICIT_BINDER.get()))?;
        let (type_ascription_tk, type_) = opt_type_ascription(&stx, 2)?;
        let lb_tks = strict_implicit_bracket_tks(arg(&stx, 0));
        let rb_tks = strict_implicit_bracket_tks(arg(&stx, 3));
        fmt_binder(
            m,
            &lb_tks,
            &args(&arg(&stx, 1)),
            &[],
            type_ascription_tk,
            type_,
            None,
            &rb_tks,
            l::SignatureKind::Global,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.instBinder",
    decl = "Lean.Fmt.fmtInstBinder",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:60"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInstBinder", boxed)]
pub fn fmt_inst_binder(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INST_BINDER.get()))?;
        let (id, type_ascription_tk) = match opt_group(&stx, 1, 2)? {
            Some(g) => (Some(arg_of(&g, 0, K_IDENT.get())?), Some(arg(&g, 1))),
            None => (None, None),
        };
        let ids: Vec<Syntax> = id.into_iter().collect();
        fmt_binder(
            m,
            &[arg(&stx, 0)],
            &ids,
            &[],
            type_ascription_tk,
            Some(arg(&stx, 2)),
            None,
            &[arg(&stx, 3)],
            local_binder_kind(),
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.structInstArrayRef",
    decl = "Lean.Fmt.fmtStructInstArrayRef",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:66"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructInstArrayRef", boxed)]
pub fn fmt_struct_inst_array_ref(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRUCT_INST_ARRAY_REF.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let idx = fmt(m, arg(&stx, 1))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::bracketed(lb_tk, idx, rb_tk, l::BracketFormat::dense()))
    })
}

/// `structInstLValKinds`: the kinds of the head of a structure instance field's left-hand side.
pub fn struct_inst_l_val_kinds() -> [&'static Name; 3] {
    [
        K_IDENT.get(),
        K_FIELD_IDX.get(),
        K_STRUCT_INST_ARRAY_REF.get(),
    ]
}

/// `StructInstLValElem`: a component of a structure instance field's left-hand side, with the
/// `.` before it.
#[derive(Clone)]
pub struct StructInstLValElem {
    pub dot_tk_q: Option<Syntax>,
    pub elem: Syntax,
}

/// `splitStructInstLValIdent`: the components of an identifier with the `.` tokens between them.
///
/// The Lean parser parses left-hand sides that consist purely of dots as identifiers, which the
/// elaborator splits into fields; they are split here so that they can be formatted as separate
/// components. An identifier that cannot be split (e.g. one with macro scopes) is kept whole.
pub fn split_struct_inst_l_val_ident(id: Syntax) -> Vec<StructInstLValElem> {
    let comps =
        crate::data::vocab::syntax::ident_components_q(id.clone(), lean_types::Option::none());
    let Some(comps) = comps.get() else {
        return vec![StructInstLValElem {
            dot_tk_q: None,
            elem: id,
        }];
    };
    let seps: Vec<Syntax> = comps.snd().iter().cloned().collect();
    let comps: Vec<Syntax> = comps.fst().iter().cloned().collect();
    let first = comps.first().cloned().unwrap_or_else(Syntax::missing);
    let mut r = vec![StructInstLValElem {
        dot_tk_q: None,
        elem: first,
    }];
    for i in 1..comps.len() {
        r.push(StructInstLValElem {
            dot_tk_q: Some(seps[i - 1].clone()),
            elem: comps[i].clone(),
        });
    }
    r
}

/// `splitStructInstLValRhs`: the components of the rest of a structure instance field's
/// left-hand side, each `.` field (an identifier split into its components) or array reference.
pub fn split_struct_inst_l_val_rhs(_m: &mut FmtM<'_>, rhs: &Syntax) -> R<Vec<StructInstLValElem>> {
    let mut r = Vec::new();
    for rhs_elem in args(rhs) {
        if is_of_kind(&rhs_elem, K_GROUP.get()) {
            let dot_tk = p::get_stx_arg_bang(&rhs_elem, 0)?;
            let elem = p::get_stx_arg_bang(&rhs_elem, 1)?;
            if is_of_kind(&elem, K_IDENT.get()) {
                let mut elems = split_struct_inst_l_val_ident(elem);
                if let Some(first) = elems.first_mut() {
                    first.dot_tk_q = Some(dot_tk);
                }
                r.extend(elems);
            } else if is_of_kind(&elem, K_FIELD_IDX.get()) {
                r.push(StructInstLValElem {
                    dot_tk_q: Some(dot_tk),
                    elem,
                });
            } else {
                return Err(partial_formatter());
            }
        } else if is_of_kind(&rhs_elem, K_STRUCT_INST_ARRAY_REF.get()) {
            r.push(StructInstLValElem {
                dot_tk_q: None,
                elem: rhs_elem,
            });
        } else {
            return Err(partial_formatter());
        }
    }
    Ok(r)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.structInstLVal",
    decl = "Lean.Fmt.fmtStructInstLVal",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:118"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructInstLVal", boxed)]
pub fn fmt_struct_inst_l_val(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let lhs = p::get_stx_arg_bang(stx, 0)?;
        let lhs_kind = slean_init::core_data::init::prelude::syntax_get_kind(lhs.clone());
        check(struct_inst_l_val_kinds().iter().any(|k| **k == lhs_kind))?;
        let lhs_elems = if is_of_kind(&lhs, K_IDENT.get()) {
            split_struct_inst_l_val_ident(lhs)
        } else {
            vec![StructInstLValElem {
                dot_tk_q: None,
                elem: lhs,
            }]
        };
        let rhs = p::get_stx_arg_bang(stx, 1)?;
        let rhs_elems = split_struct_inst_l_val_rhs(m, &rhs)?;
        let mut elem_components = Vec::new();
        for e in lhs_elems.into_iter().chain(rhs_elems) {
            let dot_tk = fmt_opt(m, e.dot_tk_q)?;
            let elem = fmt(m, e.elem)?;
            elem_components.push(Component::with_sep_before(
                Some(dot_tk),
                Sep::plain(p::brk()),
            ));
            elem_components.push(Component::some(elem));
        }
        Ok(p::nested(p::maybe_flattened(p::combine(elem_components))))
    })
}

/// `convertStructInstFieldBinders`: a `structInstFieldBinder` is an identifier, a hole or a
/// bracketed binder, each of which is a binder as it is (the last alternative,
/// `$bracketedBinder:bracketedBinder`, matches any syntax), so the binders are returned unchanged.
pub fn convert_struct_inst_field_binders(binders: &[Syntax]) -> Vec<Syntax> {
    binders.to_vec()
}

/// `mkStructInstFieldDecl`: a document that carries how a structure instance field declaration
/// (`structInstFieldDecl`) attaches to the field's signature, as its `StructInstFieldDecl`
/// metadata.
pub fn mk_struct_inst_field_decl(format: impl Fn(TaggedDoc) -> TaggedDoc + 'static) -> TaggedDoc {
    let format = Closure::from_fn_local(1, move |args| {
        format(TaggedDoc::from_obj(args[0].clone())).into_obj()
    });
    let decl = StructInstFieldDecl::mk(format.into_obj());
    p::add_meta_data(
        p::failure(),
        N_STRUCT_INST_FIELD_DECL.get().clone(),
        decl.into_obj(),
        |v, f| {
            let format = StructInstFieldDecl::from_obj(v).format().clone();
            let f = f.clone();
            let propagated = Closure::from_fn_local(1, move |args| {
                let doc = Closure::from_obj(format.clone()).apply1(args[0].clone());
                let f = f.clone();
                p::propagate_meta_data(TaggedDoc::from_obj(doc), move |d| {
                    FmtDoc::from_obj(f.apply1(d.into_obj()))
                })
                .into_obj()
            });
            StructInstFieldDecl::mk(propagated.into_obj()).into_obj()
        },
    )
}

/// `getStructInstFieldDecl?`
pub fn get_struct_inst_field_decl_q(doc: &TaggedDoc) -> Option<StructInstFieldDecl> {
    p::get_meta_data_q(doc, N_STRUCT_INST_FIELD_DECL.get()).map(StructInstFieldDecl::from_obj)
}

/// `structInstFieldDecl` is a parser category, and how it is separated from the signature depends
/// on the specific kind of `structInstFieldDecl`, so it (unusually) attaches itself to the
/// signature: its formatter yields a `StructInstFieldDecl`.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.structInstField",
    decl = "Lean.Fmt.fmtStructInstField",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:160"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStructInstField", boxed)]
pub fn fmt_struct_inst_field(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRUCT_INST_FIELD.get()))?;
        let lval = arg_of(&stx, 0, K_STRUCT_INST_L_VAL.get())?;
        let (binders, type_ascription_tk, type_, struct_inst_field_decl) =
            match opt_group(&stx, 1, 3)? {
                Some(g) => {
                    let (type_ascription_tk, type_) = match opt_of(&g, 1, Some(K_TYPE_SPEC.get()))?
                    {
                        Some(t) => (Some(arg(&t, 0)), Some(arg(&t, 1))),
                        None => (None, None),
                    };
                    (
                        args(&arg(&g, 0)),
                        type_ascription_tk,
                        type_,
                        Some(arg(&g, 2)),
                    )
                }
                None => (Vec::new(), None, None, None),
            };
        let binders = convert_struct_inst_field_binders(&binders);
        let signature = fmt_local_signature(m, lval, &binders, type_ascription_tk, type_)?;
        let struct_inst_field_decl = fmt_opt(m, struct_inst_field_decl)?;
        if p::is_always_empty(&struct_inst_field_decl) {
            return Ok(signature);
        }
        let Some(struct_inst_field_decl) = get_struct_inst_field_decl_q(&struct_inst_field_decl)
        else {
            return Err(partial_formatter());
        };
        let doc =
            Closure::from_obj(struct_inst_field_decl.format().clone()).apply1(signature.into_obj());
        Ok(TaggedDoc::from_obj(doc))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticSeq1Indented",
    decl = "Lean.Fmt.fmtTacticSeq1Indented",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:180"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticSeq1Indented", boxed)]
pub fn fmt_tactic_seq1_indented(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TACTIC_SEQ1_INDENTED.get()))?;
        fmt_seq(m, ";", &args(&arg(&stx, 0)), None)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticSeqBracketed",
    decl = "Lean.Fmt.fmtTacticSeqBracketed",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:185"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticSeqBracketed", boxed)]
pub fn fmt_tactic_seq_bracketed(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TACTIC_SEQ_BRACKETED.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let tactics = fmt_seq(m, ";", &args(&arg(&stx, 1)), None)?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::bracketed(
            lb_tk,
            tactics,
            rb_tk,
            l::BracketFormat::sparse(p::hard_nl()),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticSeq",
    decl = "Lean.Fmt.fmtTacticSeq",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Term/Basic.lean:197"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticSeq", boxed)]
pub fn fmt_tactic_seq(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TACTIC_SEQ.get()))?;
        let tactic_seq = arg(&stx, 0);
        check(
            is_of_kind(&tactic_seq, K_TACTIC_SEQ1_INDENTED.get())
                || is_of_kind(&tactic_seq, K_TACTIC_SEQ_BRACKETED.get()),
        )?;
        fmt(m, tactic_seq)
    })
}
/// `Lean.Fmt.instInhabitedStructInstFieldDecl.default._lam_0`: the default `TaggedDoc`, whatever the
/// argument.
#[lean_obj::lean_export("Lean.Fmt.instInhabitedStructInstFieldDecl.default._lam_0", boxed)]
pub fn inst_inhabited_struct_inst_field_decl_default_lam_0(_x: &Obj) -> Obj {
    crate::fmt::attribute::lean_consts::c_l_lean_fmt_instinhabitedtaggeddoc_default()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lean_fmt_instinhabitedstructinstfielddecl_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_instInhabitedStructInstFieldDecl_default___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_fmtinstbinder_closed_2 "Lean.Fmt.fmtInstBinder._closed_2" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_fmtinstbinder_closed_3 "Lean.Fmt.fmtInstBinder._closed_3" = {
        let x_1 = c_l_lean_fmt_fmtinstbinder_closed_2();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_fmtstructinstarrayref_closed_0 "Lean.Fmt.fmtStructInstArrayRef._closed_0" = {
        let x_1 = s("structInstArrayRef");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_fmtstructinstarrayref_closed_1 "Lean.Fmt.fmtStructInstArrayRef._closed_1" = {
        let x_1 = c_l_lean_fmt_fmtstructinstarrayref_closed_0();
        let x_2 = c_l_private_lean_fmt_formatters_lean_parser_term_basic_0_lean_fmt_fmthole_regbuiltin_lean_fmt_fmthole_1_closed_3();
        let x_3 = c_l_private_lean_fmt_formatters_lean_parser_term_basic_0_lean_fmt_fmthole_regbuiltin_lean_fmt_fmthole_1_closed_2();
        let x_4 = c_l_private_lean_fmt_formatters_lean_parser_term_basic_0_lean_fmt_fmthole_regbuiltin_lean_fmt_fmthole_1_closed_1();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instImpl._@.Lean.Fmt.Formatters.Lean.Parser.Term.Basic.3182002522._hygCtx._hyg.15", module = "Lean.Fmt.Formatters.Lean.Parser.Term.Basic")] pub c_l_lean_fmt_instimpl_00_x40_lean_fmt_formatters_lean_parser_term_basic_3182002522_hygctx_hyg_15 "Lean.Fmt.instImpl._@.Lean.Fmt.Formatters.Lean.Parser.Term.Basic.3182002522._hygCtx._hyg.15" = {
        let x_1 = c_l_lean_fmt_instimpl_closed_1_00_x40_lean_fmt_formatters_lean_parser_term_basic_3182002522_hygctx_hyg_15();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instimpl_closed_0_00_x40_lean_fmt_formatters_lean_parser_term_basic_3182002522_hygctx_hyg_15 "Lean.Fmt.instImpl._closed_0._@.Lean.Fmt.Formatters.Lean.Parser.Term.Basic.3182002522._hygCtx._hyg.15" = {
        let x_1 = s("StructInstFieldDecl");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instimpl_closed_1_00_x40_lean_fmt_formatters_lean_parser_term_basic_3182002522_hygctx_hyg_15 "Lean.Fmt.instImpl._closed_1._@.Lean.Fmt.Formatters.Lean.Parser.Term.Basic.3182002522._hygCtx._hyg.15" = {
        let x_1 = c_l_lean_fmt_instimpl_closed_0_00_x40_lean_fmt_formatters_lean_parser_term_basic_3182002522_hygctx_hyg_15();
        let x_2 = c_l_private_lean_fmt_formatters_lean_parser_term_basic_0_lean_fmt_fmthole_regbuiltin_lean_fmt_fmthole_1_closed_6();
        let x_3 = c_l_private_lean_fmt_formatters_lean_parser_term_basic_0_lean_fmt_fmthole_regbuiltin_lean_fmt_fmthole_1_closed_1();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedStructInstFieldDecl", module = "Lean.Fmt.Formatters.Lean.Parser.Term.Basic")] pub c_l_lean_fmt_instinhabitedstructinstfielddecl "Lean.Fmt.instInhabitedStructInstFieldDecl" = {
        let x_1 = c_l_lean_fmt_instinhabitedstructinstfielddecl_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedStructInstFieldDecl.default", module = "Lean.Fmt.Formatters.Lean.Parser.Term.Basic")] pub c_l_lean_fmt_instinhabitedstructinstfielddecl_default "Lean.Fmt.instInhabitedStructInstFieldDecl.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedstructinstfielddecl_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedstructinstfielddecl_default_closed_0 "Lean.Fmt.instInhabitedStructInstFieldDecl.default._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_instinhabitedstructinstfielddecl_default_lam_0_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instTypeNameStructInstFieldDecl", module = "Lean.Fmt.Formatters.Lean.Parser.Term.Basic")] pub c_l_lean_fmt_insttypenamestructinstfielddecl "Lean.Fmt.instTypeNameStructInstFieldDecl" = {
        let x_1 = c_l_lean_fmt_instimpl_00_x40_lean_fmt_formatters_lean_parser_term_basic_3182002522_hygctx_hyg_15();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.structInstLValKinds", module = "Lean.Fmt.Formatters.Lean.Parser.Term.Basic")] pub c_l_lean_fmt_structinstlvalkinds "Lean.Fmt.structInstLValKinds" = {
        let x_1 = c_l_lean_fmt_structinstlvalkinds_closed_4();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_structinstlvalkinds_closed_0 "Lean.Fmt.structInstLValKinds._closed_0" = {
        let x_1 = s("fieldIdx");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_structinstlvalkinds_closed_1 "Lean.Fmt.structInstLValKinds._closed_1" = {
        let x_1 = c_l_lean_fmt_structinstlvalkinds_closed_0();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_structinstlvalkinds_closed_2 "Lean.Fmt.structInstLValKinds._closed_2" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_fmt_fmtstructinstarrayref_closed_1();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_structinstlvalkinds_closed_3 "Lean.Fmt.structInstLValKinds._closed_3" = {
        let x_1 = c_l_lean_fmt_structinstlvalkinds_closed_2();
        let x_2 = c_l_lean_fmt_structinstlvalkinds_closed_1();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_structinstlvalkinds_closed_4 "Lean.Fmt.structInstLValKinds._closed_4" = {
        let x_1 = c_l_lean_fmt_structinstlvalkinds_closed_3();
        let x_2 = c_l_lean_fmt_fmtinstbinder_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_fmt_formatters_lean_parser_term_basic_0_lean_fmt_fmthole_regbuiltin_lean_fmt_fmthole_1_closed_1 "_private.Lean.Fmt.Formatters.Lean.Parser.Term.Basic.0.Lean.Fmt.fmtHole._regBuiltin.Lean.Fmt.fmtHole_1._closed_1" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_fmt_formatters_lean_parser_term_basic_0_lean_fmt_fmthole_regbuiltin_lean_fmt_fmthole_1_closed_2 "_private.Lean.Fmt.Formatters.Lean.Parser.Term.Basic.0.Lean.Fmt.fmtHole._regBuiltin.Lean.Fmt.fmtHole_1._closed_2" = {
        let x_1 = s("Parser");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_fmt_formatters_lean_parser_term_basic_0_lean_fmt_fmthole_regbuiltin_lean_fmt_fmthole_1_closed_3 "_private.Lean.Fmt.Formatters.Lean.Parser.Term.Basic.0.Lean.Fmt.fmtHole._regBuiltin.Lean.Fmt.fmtHole_1._closed_3" = {
        let x_1 = s("Term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_fmt_formatters_lean_parser_term_basic_0_lean_fmt_fmthole_regbuiltin_lean_fmt_fmthole_1_closed_6 "_private.Lean.Fmt.Formatters.Lean.Parser.Term.Basic.0.Lean.Fmt.fmtHole._regBuiltin.Lean.Fmt.fmtHole_1._closed_6" = {
        let x_1 = s("Fmt");
        x_1
    } }
}
