//! Port of `highlightSyntax` from Lean v4.37.0's `src/Lean/Elab/DocString/Builtin.lean` (Copyright
//! Lean FRO, LLC; Apache 2.0): elaborated syntax rendered as highlighted
//! code, each identifier and literal annotated from the info trees the elaboration produced.

use crate::doc::elab::doc_string as ds;
use lean_obj::{LArray, LString, Obj, Value as _};
use lean_types::init::prelude::{
    Name, PosRawApi as _, SourceInfo, SourceInfoView, SubstringRaw, SubstringRawApi as _, Syntax,
    SyntaxView,
};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::doc_string::builtin::{
    DocCode, DocCodeApi as _, DocHighlight, DocHighlightApi as _,
};
use lean_types::lean::elab::info_tree::types::{ContextInfo, Info, InfoTree, InfoView};
use lean_types::lean::exception::{Exception, ExceptionApi as _};
use lean_types::monad::{DocM, MetaFamily, MetaM, TermM};
use lean_types::{Option as LOption, OptionApi as _, Prod, ProdApi as _};

type R<T> = Result<T, Exception>;
type Code = Vec<(LString, LOption<DocHighlight>)>;

/// `Substring.toString`.
fn sub_str(s: &SubstringRaw) -> LString {
    slean_rt::string::utf8_extract(s.str(), s.start_pos().byte_idx(), s.stop_pos().byte_idx())
}

/// `emit code info?`.
fn emit(out: &mut Code, code: LString, info_q: LOption<DocHighlight>) {
    out.push((code, info_q));
}

/// `emitLeading info`: an original source's leading whitespace.
fn emit_leading(out: &mut Code, info: &SourceInfo) {
    if let SourceInfoView::Original { leading, .. } = info.view() {
        emit(out, sub_str(leading), LOption::none());
    }
}

/// `emitTrailing info`: an original source's trailing whitespace.
fn emit_trailing(out: &mut Code, info: &SourceInfo) {
    if let SourceInfoView::Original { trailing, .. } = info.view() {
        emit(out, sub_str(trailing), LOption::none());
    }
}

/// `isLitKind k`.
fn is_lit_kind(k: &Name) -> bool {
    use slean_rt::containers::name::quick_cmp;
    [
        slean_init::lean_globals::init::prelude::STR_LIT_KIND.get(),
        slean_init::lean_globals::init::prelude::NUM_LIT_KIND.get(),
        slean_init::lean_globals::init::prelude::CHAR_LIT_KIND.get(),
        slean_init::lean_globals::init::prelude::NAME_LIT_KIND.get(),
        slean_init::lean_globals::init::prelude::SCIENTIFIC_LIT_KIND.get(),
    ]
    .iter()
    .any(|n| quick_cmp(n, k) == std::cmp::Ordering::Equal)
}

/// `deepestNodes trees fun ci i _ => if i.stx == stx then some (ci, i) else none`.
fn deepest_nodes_at(trees: &PersistentArray<InfoTree>, stx: &Syntax) -> Vec<(ContextInfo, Info)> {
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let stx = stx.clone();
    let f = lean_obj::closure::Closure::from_fn_with(vec![stx.into_obj()], 3, |caps, mut args| {
        args.pop();
        let i = Info::from_obj(args.pop().expect("the info"));
        let ci = args.pop().expect("the context info");
        let i_stx = crate::elab::info_tree::basic::info_stx(&i);
        let target = Syntax::cast_ref(&caps[0]);
        let same_range = {
            use lean_types::init::prelude::PosRawApi as _;
            use lean_types::lean::syntax::RangeApi as _;
            match (
                crate::data::vocab::syntax::get_range_q(&i_stx, false).get(),
                crate::data::vocab::syntax::get_range_q(target, false).get(),
            ) {
                (Some(a), Some(b)) => {
                    a.start().byte_idx() == b.start().byte_idx()
                        && a.stop().byte_idx() == b.stop().byte_idx()
                }
                (None, None) => true,
                _ => false,
            }
        };
        if same_range && slean_init::core_data::init::meta::defs::syntax_struct_eq(&i_stx, target) {
            LOption::some(Prod::new(ContextInfo::from_obj(ci), i)).into_obj()
        } else {
            LOption::<Prod<ContextInfo, Info>>::none().into_obj()
        }
    })
    .into_obj();
    use lean_types::ListApi as _;
    trees.foldl(Vec::new(), |mut out, t| {
        let found: lean_types::List<Prod<ContextInfo, Info>> =
            lean_types::List::from_obj(deepest_obj(&f, t.clone()));
        for p in found.iter() {
            out.push((p.fst().clone(), p.snd().clone()));
        }
        out
    })
}

/// `InfoTree.deepestNodes f t`.
fn deepest_obj(f: &Obj, t: InfoTree) -> Obj {
    crate::elab::info_tree::util::deepest_nodes(f.clone(), t).into_obj()
}

/// `ci.runMetaM lctx x`, lifted into `DocM` (an IO error becomes an error at the reference).
fn run_meta<T: lean_obj::Value + 'static>(
    m: &mut DocM<'_>,
    ci: &ContextInfo,
    lctx: lean_types::lean::local_context::LocalContext,
    caps: Vec<Obj>,
    x: impl Fn(&mut MetaM<'_>, &[Obj]) -> R<T> + Send + Sync + 'static,
) -> R<T> {
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<MetaFamily>(
        caps,
        0,
        move |m, caps, _| x(m, caps).map(|v| v.into_obj()).map_err(|e| e.into_obj()),
    );
    let r = crate::elab::info_tree::main::context_info_run_meta_m(ci.clone(), lctx, k.into_obj())
        .map(T::from_obj);
    ds::lift(m, move |t: &mut TermM<'_>| match r {
        Ok(v) => Ok(v),
        Err(e) => {
            use lean_types::lean::core_m::ContextApi as _;
            let r = t.inner().inner().ctx().r#ref().clone();
            let s = slean_init::system::init::system::io_error::to_string(e);
            Err(Exception::error(
                r,
                crate::core::rt::message::of_text_string(s),
            ))
        }
    })
}

/// `typeFromInfo infos`: the first info's pretty-printed type.
fn type_from_info(
    m: &mut DocM<'_>,
    infos: Vec<(ContextInfo, Info)>,
) -> R<LOption<lean_types::init::data::format::basic::Format>> {
    for (ci, i) in infos {
        let lctx = crate::elab::info_tree::util::lctx(&i);
        let ty: LOption<lean_types::init::data::format::basic::Format> =
            run_meta(m, &ci, lctx, vec![i.clone().into_obj()], |m, caps| {
                match crate::doc::elab::doc_string::builtin::highlight::info_type_q(
                    m,
                    Info::from_obj(caps[0].clone()),
                )?
                .get()
                .cloned()
                {
                    Some(t) => Ok(LOption::some(crate::pp::pretty_printer::entries3::pp_expr(
                        m, t,
                    )?)),
                    None => Ok(LOption::none()),
                }
            })?;
        if ty.get().is_some() {
            return Ok(ty);
        }
    }
    Ok(LOption::none())
}

/// `i.type?`.
fn info_type_q(m: &mut MetaM<'_>, i: Info) -> R<LOption<lean_types::lean::expr::Expr>> {
    crate::elab::info_tree::util::type_q(m, i)
}

/// `toDocInfo infos`: the best highlight the infos give (a constant over a variable).
fn to_doc_info(m: &mut DocM<'_>, infos: Vec<(ContextInfo, Info)>) -> R<LOption<DocHighlight>> {
    use lean_types::lean::elab::info_tree::types::{
        FieldInfoApi as _, OptionInfoApi as _, TermInfoApi as _,
    };
    use lean_types::lean::expr::ExprView;
    let mut best: LOption<DocHighlight> = LOption::none();
    let sig_of = |m: &mut DocM<'_>,
                  ci: &ContextInfo,
                  lctx,
                  n: Name|
     -> R<lean_types::init::data::format::basic::Format> {
        let sig = run_meta(m, ci, lctx, vec![n.into_obj()], |m, caps| {
            crate::pp::pretty_printer::entries3::pp_signature(m, Name::from_obj(caps[0].clone()))
        })?;
        use lean_types::lean::util::pp_ext::FormatWithInfosApi as _;
        Ok(sig.fmt_().clone())
    };
    for (ci, i) in infos {
        match i.view() {
            InfoView::OfTermInfo { i: ti } => {
                let is_var = matches!(
                    best.get().map(|b| b.view()),
                    Some(lean_types::lean::elab::doc_string::builtin::DocHighlightView::Var { .. })
                );
                if is_var {
                    if let ExprView::Const { decl_name, .. } = ti.expr().view() {
                        let n = decl_name.clone();
                        let sig = sig_of(m, &ci, ti.lctx().clone(), n.clone())?;
                        best = LOption::some(DocHighlight::r#const(n, sig));
                    }
                } else if best.get().is_none() {
                    match ti.expr().view() {
                        ExprView::Const { decl_name, .. } => {
                            let n = decl_name.clone();
                            let sig = sig_of(m, &ci, ti.lctx().clone(), n.clone())?;
                            best = LOption::some(DocHighlight::r#const(n, sig));
                        }
                        ExprView::Fvar { fvar_id } => {
                            let doc_info: LOption<DocHighlight> = run_meta(
                                m,
                                &ci,
                                ti.lctx().clone(),
                                vec![fvar_id.clone().into_obj()],
                                |m, caps| {
                                    let fvid =
                                        lean_types::lean::expr::FVarId::from_obj(caps[0].clone());
                                    use crate::meta::basic::{LocalDeclExt as _, MetaOps as _};
                                    let lctx = m.lctx().clone();
                                    match crate::data::vocab::local_context::find_q(
                                        lctx,
                                        fvid.clone(),
                                    )
                                    .get()
                                    .cloned()
                                    {
                                        Some(ldecl) => {
                                            let ty = crate::pp::pretty_printer::entries3::pp_expr(
                                                m,
                                                ldecl.type_().clone(),
                                            )?;
                                            Ok(LOption::some(DocHighlight::var(
                                                crate::data::vocab::local_context::user_name(
                                                    &ldecl,
                                                ),
                                                fvid.clone(),
                                                ty,
                                            )))
                                        }
                                        None => Ok(LOption::none()),
                                    }
                                },
                            )?;
                            if doc_info.get().is_some() {
                                best = doc_info;
                            }
                        }
                        _ => continue,
                    }
                }
            }
            InfoView::OfFieldInfo { i: fi } => {
                let n = fi.proj_name().clone();
                let sig = sig_of(m, &ci, fi.lctx().clone(), n.clone())?;
                best = LOption::some(DocHighlight::field(n, sig));
            }
            InfoView::OfOptionInfo { i: oi } => {
                best = LOption::some(DocHighlight::option(
                    oi.option_name().clone(),
                    oi.decl_name().clone(),
                ));
            }
            _ => continue,
        }
    }
    Ok(best)
}

/// `highlightSyntax.go stx`.
fn go(m: &mut DocM<'_>, trees: &PersistentArray<InfoTree>, stx: &Syntax, out: &mut Code) -> R<()> {
    match stx.view() {
        SyntaxView::Node { info, kind, args } => {
            emit_leading(out, info);
            if slean_rt::containers::name::quick_cmp(
                kind,
                slean_init::lean_globals::init::prelude::HYGIENE_INFO_KIND.get(),
            ) == std::cmp::Ordering::Equal
            {
                // `hygieneInfo` nodes contain no source text: their whitespace only.
                for a in args.iter() {
                    let hi = slean_init::core_data::init::prelude::syntax_get_head_info(a);
                    emit_leading(out, &hi);
                    emit_trailing(out, &hi);
                }
                emit_trailing(out, info);
                return Ok(());
            }
            if is_lit_kind(kind) && args.len() == 1 {
                if let SyntaxView::Atom { info: info2, val } =
                    args.iter().next().expect("one argument").view()
                {
                    emit_leading(out, info2);
                    let ty_q = type_from_info(m, deepest_nodes_at(trees, stx))?;
                    emit(
                        out,
                        val.clone(),
                        LOption::some(DocHighlight::literal(kind.clone(), ty_q)),
                    );
                    emit_trailing(out, info2);
                    emit_trailing(out, info);
                    return Ok(());
                }
            }
            for a in args.iter() {
                go(m, trees, a, out)?;
            }
            emit_trailing(out, info);
        }
        SyntaxView::Ident { info, raw_val, .. } => {
            let doc_info_q = to_doc_info(m, deepest_nodes_at(trees, stx))?;
            emit_leading(out, info);
            emit(out, sub_str(raw_val), doc_info_q);
            emit_trailing(out, info);
        }
        SyntaxView::Atom { info, val } => {
            emit_leading(out, info);
            emit(out, val.clone(), LOption::some(DocHighlight::keyword()));
            emit_trailing(out, info);
        }
        SyntaxView::Missing => {}
        _ => unreachable!(),
    }
    Ok(())
}

/// `highlightSyntax trees stx` in `DocM`.
pub fn highlight_syntax(
    m: &mut DocM<'_>,
    trees: PersistentArray<InfoTree>,
    stx: Syntax,
) -> R<DocCode> {
    let mut out: Code = Vec::new();
    go(m, &trees, &stx, &mut out)?;
    Ok(DocCode::mk(LArray::from_vec(
        out.into_iter().map(|(s, h)| Prod::new(s, h)).collect(),
    )))
}
