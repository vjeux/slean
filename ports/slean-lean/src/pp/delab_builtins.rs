//! Port of part of Lean v4.37.0's `src/Lean/PrettyPrinter/Delaborator/Builtins.lean` (Copyright
//! Sebastian Ullrich, Leonardo de Moura, Gabriel Ebner, Mario Carneiro; Apache 2.0) on lean-obj's
//! safe API: the delaborators of bound and free variables and sorts. Quotations build what the
//! compiled ones build: source information from the context's reference, then atoms and nodes.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use crate::pp::delab_basic::get_expr;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{
    Name, NameApi, SourceInfo, Syntax, SyntaxApi, TSyntax, TSyntaxApi,
};
use lean_types::lean::core_m::ContextApi as _;
use lean_types::lean::expr::ExprView;
use lean_types::lean::level::{Level, LevelView};
use lean_types::monad::DelabM;
use lean_types::prelude::*;

type Exception = lean_types::lean::exception::Exception;

fn term_kind(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

/// The source information quotations give their atoms and nodes: `SourceInfo.fromRef ref`.
fn ref_info(m: &DelabM<'_>) -> SourceInfo {
    let r = m.inner().inner().ctx().r#ref().clone();
    slean_init::core_data::init::prelude::source_info_from_ref(&r, false)
}

fn atom(info: &SourceInfo, s: &str) -> Syntax {
    Syntax::atom(info.clone(), LString::new(s))
}

fn node(info: &SourceInfo, kind: Name, args: Vec<Syntax>) -> Syntax {
    Syntax::node(info.clone(), kind, LArray::from_vec(args))
}

/// `unreachable!` in a delaborator: Lean prints the message and runs the default action
/// (`throw default`).
fn delab_panic(m: &mut DelabM<'_>, decl: &str, line: u64, col: u64) -> Result<TSyntax, Exception> {
    delab_panic_t(m, decl, line, col, "unreachable code has been reached")
}

/// `panic! msg` at any result type (`instInhabitedDelabM`: one instance for every result type).
fn delab_panic_t<T: lean_obj::Value>(
    m: &mut DelabM<'_>,
    decl: &str,
    line: u64,
    col: u64,
    text: &str,
) -> Result<T, Exception> {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.PrettyPrinter.Delaborator.Builtins"),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new(text),
    );
    let inst = ::lean_obj::retype(crate::pp::delab_consts::inst_inhabited_delab_m());
    let act: Obj = lean_types::externs::init::prelude::panic_core(&inst, msg);
    let r = lean_obj::closure::Closure::from_obj(act).call(m, Vec::new());
    match r {
        Ok(v) => Ok(T::from_obj(v)),
        Err(e) => Err(Exception::from_obj(e)),
    }
}

/// `delabBVar`: `#i`.
pub fn delab_bvar(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    match get_expr(m).view() {
        ExprView::Bvar { de_bruijn_index } => {
            let n = Name::str(
                Name::anonymous(),
                LString::new(&format!("#{de_bruijn_index}")),
            );
            Ok(slean_init::core_data::init::meta::defs::mk_ident(n))
        }
        _ => delab_panic(m, "Lean.PrettyPrinter.Delaborator.delabBVar", 61, 32),
    }
}

/// `maybeAddBlockImplicit identLike`: `@identLike` when the analysis asks to block implicits.
pub fn maybe_add_block_implicit(
    m: &mut DelabM<'_>,
    ident_like: Syntax,
) -> Result<Syntax, Exception> {
    let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
    if crate::pp::delab_options::get_pp_analysis_block_implicit(&opts) {
        let info = ref_info(m);
        Ok(node(
            &info,
            term_kind("explicit"),
            vec![atom(&info, "@"), ident_like],
        ))
    } else {
        Ok(ident_like)
    }
}

/// `addBlockImplicit stx`: wraps `stx` in `@` unless already explicit.
fn add_block_implicit(m: &DelabM<'_>, stx: TSyntax) -> TSyntax {
    let explicit = term_kind("explicit");
    if is_kind(stx.raw(), &explicit) {
        stx
    } else {
        let info = ref_info(m);
        TSyntax::mk(node(
            &info,
            explicit,
            vec![atom(&info, "@"), stx.raw().clone()],
        ))
    }
}

/// `delabFVarCore`: the local's user name, else `_fvar.<id>` or `_fvar._` (without `@` insertion).
pub fn delab_fvar_core(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    let fvar_id = match get_expr(m).view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => return delab_panic(m, "Lean.PrettyPrinter.Delaborator.delabFVarCore", 53, 35),
    };
    let id2 = fvar_id.clone();
    lean_obj::except::try_catch(
        m,
        |m| {
            let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(m.inner_mut(), fvar_id)?;
            let id = slean_init::core_data::init::meta::defs::mk_ident(
                crate::data::vocab::local_context::user_name(&decl),
            );
            Ok(TSyntax::mk(maybe_add_block_implicit(m, id.raw().clone())?))
        },
        |m, _| {
            let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
            let n = if crate::pp::delab_options::get_pp_fvars_anonymous(&opts) {
                use lean_types::lean::expr::FVarIdApi;
                slean_init::core_data::init::meta::defs::name_replace_prefix(
                    id2.name().clone(),
                    &name(&["_uniq"]),
                    &name(&["_fvar"]),
                )
            } else {
                name(&["_fvar", "_"])
            };
            let id = slean_init::core_data::init::meta::defs::mk_ident(n);
            Ok(TSyntax::mk(maybe_add_block_implicit(m, id.raw().clone())?))
        },
    )
}

/// `delabFVar` (v4.38): delaborator for unapplied fvars; inserts `@` when `needsExplicit` holds.
pub fn delab_fvar(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    let e = get_expr(m);
    let fvar_id = match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => return delab_fvar_core(m),
    };
    if crate::meta::meta_basic::exports::fvar_id_find_decl_q(m.inner_mut(), fvar_id)?
        .get()
        .is_none()
    {
        return delab_fvar_core(m);
    }
    let (complete, kinds) = get_param_kinds_ex(m.inner_mut(), &e, &[])?;
    let insert_explicit = needs_explicit_ex(&e, 0, complete, &kinds);
    let stx = delab_fvar_core(m)?;
    Ok(if insert_explicit {
        add_block_implicit(m, stx)
    } else {
        stx
    })
}

/// `delabSort`: `Prop`, `Type`, `Type u` or `Sort u`.
pub fn delab_sort(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    let l: Level = match get_expr(m).view() {
        ExprView::Sort { u } => u.clone(),
        _ => return delab_panic(m, "Lean.PrettyPrinter.Delaborator.delabSort", 75, 30),
    };
    match l.view() {
        LevelView::Zero => {
            let info = ref_info(m);
            return Ok(TSyntax::mk(node(
                &info,
                term_kind("prop"),
                vec![atom(&info, "Prop")],
            )));
        }
        LevelView::Succ { a0 } if matches!(a0.view(), LevelView::Zero) => {
            let info = ref_info(m);
            let none = node(
                &info,
                Name::str(Name::anonymous(), LString::new("null")),
                Vec::new(),
            );
            return Ok(TSyntax::mk(node(
                &info,
                term_kind("type"),
                vec![atom(&info, "Type"), none],
            )));
        }
        _ => {}
    }
    let max_prec = Nat::small(1024);
    let (kw, kind, lvl) = match crate::data::vocab::level::dec(&l).get() {
        Some(l2) => ("Type", "type", l2.clone()),
        None => ("Sort", "sort", l.clone()),
    };
    let ls = crate::pp::delab_basic::entries5::delab_level(m, lvl, &max_prec)?;
    let info = ref_info(m);
    let arg = node(
        &info,
        Name::str(Name::anonymous(), LString::new("null")),
        vec![ls.raw().clone()],
    );
    Ok(TSyntax::mk(node(
        &info,
        term_kind(kind),
        vec![atom(&info, kw), arg],
    )))
}

/// Port entries of the builtin delaborators, with abi-gen's signatures.
pub mod entries {
    use super::*;

    /// `delabBVar`.
    #[lean_obj::builtin_delab(
        "bvar",
        decl = "Lean.PrettyPrinter.Delaborator.delabBVar",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:60"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabBVar", boxed)]
    pub fn delab_bvar(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
        super::delab_bvar(m)
    }
    /// `delabFVar`.
    #[lean_obj::builtin_delab(
        "fvar",
        decl = "Lean.PrettyPrinter.Delaborator.delabFVar",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:45"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabFVar", boxed)]
    pub fn delab_fvar(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
        super::delab_fvar(m)
    }
    /// `delabSort`.
    #[lean_obj::builtin_delab(
        "sort",
        decl = "Lean.PrettyPrinter.Delaborator.delabSort",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:74"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabSort", boxed)]
    pub fn delab_sort(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
        super::delab_sort(m)
    }
    /// `maybeAddBlockImplicit`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.maybeAddBlockImplicit", boxed)]
    pub fn maybe_add_block_implicit(
        m: &mut DelabM<'_>,
        ident_like: Syntax,
    ) -> Result<Syntax, Exception> {
        super::maybe_add_block_implicit(m, ident_like)
    }
}

// ---------------------------------------------------------------------------------------------
// Literals and projections

use lean_types::lean::expr::{Expr, Literal, LiteralView};
use lean_types::lean::pretty_printer::delaborator::basic::ContextApi as DelabContextApi;
use lean_types::lean::sub_expr::{SubExpr, SubExprApi};

fn none_info() -> SourceInfo {
    use lean_types::init::prelude::SourceInfoApi;
    SourceInfo::none()
}

/// `failure`: the delaborator does not apply.
fn failure(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    ::lean_obj::retype_result(crate::pp::delab_basic::entries8::failure(m))
}

/// `quote n` at `Nat`: a numeric literal.
fn quote_nat(n: &Nat) -> Syntax {
    slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
        LString::new(&n.to_string()),
        none_info(),
    )
    .raw()
    .clone()
}

/// `delabLit`: `n`, `nat_lit n` (kind `rawNatLit`) under `pp.natLit` or `pp.explicit`, or `"s"`.
pub fn delab_lit(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    let l: Literal = match get_expr(m).view() {
        ExprView::Lit { a0 } => a0.clone(),
        _ => return delab_panic(m, "Lean.PrettyPrinter.Delaborator.delabLit", 1108, 29),
    };
    match l.view() {
        LiteralView::NatVal { val } => {
            let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
            let raw = crate::pp::delab_options::get_pp_nat_lit(&opts) || {
                let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
                crate::pp::delab_options::get_pp_explicit(&opts)
            };
            if raw {
                let info = ref_info(m);
                Ok(TSyntax::mk(node(
                    &info,
                    name(&["rawNatLit"]),
                    vec![atom(&info, "nat_lit"), quote_nat(val)],
                )))
            } else {
                Ok(TSyntax::mk(quote_nat(val)))
            }
        }
        LiteralView::StrVal { val } => Ok(
            slean_init::core_data::init::meta::defs::syntax_mk_str_lit(val.clone(), none_info()),
        ),
        LiteralView::ByteArrayVal { val } => {
            let ba = lean_obj::LByteArray::cast_ref(val.obj());
            let q = crate::compiler_ir::compiler::ir::format::byte_array_quote(ba.as_slice());
            let kind = Name::str(Name::anonymous(), LString::new("byteStr"));
            Ok(TSyntax::mk(
                slean_init::core_data::init::meta::defs::syntax_mk_lit(
                    kind,
                    LString::new(&q),
                    none_info(),
                )
                .raw()
                .clone(),
            ))
        }
    }
}

/// `delabChar`: `Char.ofNat n` as a character literal.
pub fn delab_char(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    let e = get_expr(m);
    if crate::data::vocab::expr::get_app_num_args(&e) != Nat::small(1) {
        return failure(m);
    }
    let arg = crate::data::vocab::expr::app_arg_bang(&e);
    match arg.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => {
                Ok(slean_init::core_data::init::meta::defs::syntax_mk_char_lit(
                    slean_init::core_data::init::prelude::char_of_nat(val),
                    none_info(),
                ))
            }
            _ => failure(m),
        },
        _ => failure(m),
    }
}

/// `SubExpr.Pos.push p c`.
fn pos_push(p: &Nat, c: usize) -> Nat {
    p.mul(&Nat::small(4)).add(&Nat::small(c))
}

/// `descend child childIdx x`: runs `x` on a child of the current subexpression.
fn descend<T>(
    m: &mut DelabM<'_>,
    child: Expr,
    idx: usize,
    x: impl FnOnce(&mut DelabM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    let ctx = m.ctx().clone();
    let pos = pos_push(ctx.sub_expr().pos(), idx);
    let ctx2 = ctx.with_sub_expr(SubExpr::mk(child, pos));
    m.with_ctx(&ctx2, |m| x(m))
}

/// `delabProj`: `e.i`.
pub fn delab_proj(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    let (idx, s) = match get_expr(m).view() {
        ExprView::Proj { idx, r#struct, .. } => (idx.clone(), r#struct.clone()),
        _ => return delab_panic(m, "Lean.PrettyPrinter.Delaborator.delabProj", 1216, 36),
    };
    let e = descend(m, s, 0, |m| crate::pp::delab_basic::delab(m))?;
    let field = slean_init::core_data::init::meta::defs::syntax_mk_lit(
        name(&["fieldIdx"]),
        LString::new(&idx.add(&Nat::small(1)).to_string()),
        none_info(),
    );
    let info = ref_info(m);
    Ok(TSyntax::mk(node(
        &info,
        term_kind("proj"),
        vec![e.raw().clone(), atom(&info, "."), field.raw().clone()],
    )))
}

/// Port entries of the literal and projection delaborators.
pub mod entries2 {
    use super::*;

    /// `delabLit`.
    #[lean_obj::builtin_delab(
        "lit",
        decl = "Lean.PrettyPrinter.Delaborator.delabLit",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1107"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabLit", boxed)]
    pub fn delab_lit(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
        super::delab_lit(m)
    }
    /// `delabChar`.
    #[lean_obj::builtin_delab(
        "app.Char.ofNat",
        decl = "Lean.PrettyPrinter.Delaborator.delabChar",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1100"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabChar", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn delab_char(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
        super::delab_char(m)
    }
    /// `delabProj`.
    #[lean_obj::builtin_delab(
        "proj",
        decl = "Lean.PrettyPrinter.Delaborator.delabProj",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1215"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabProj", boxed)]
    pub fn delab_proj(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
        super::delab_proj(m)
    }
}

// ---------------------------------------------------------------------------------------------
// Parameter kinds

use lean_types::lean::expr::BinderInfo;
use lean_types::lean::pretty_printer::delaborator::builtins::{ParamKind, ParamKindApi};

/// `ParamKind.isRegularExplicit param`: explicit, with no default and no auto-param.
pub fn is_regular_explicit(p: &ParamKind) -> bool {
    p.b_info() == BinderInfo::Default && !p.is_auto_param() && p.def_val().get().is_none()
}

/// `needsExplicit f numArgs paramKindsComplete paramKinds` (v4.38).
pub fn needs_explicit_ex(f: &Expr, num_args: usize, complete: bool, kinds: &[ParamKind]) -> bool {
    if matches!(f.view(), ExprView::Const { .. }) && !complete && kinds.is_empty() {
        return false;
    }
    kinds.len() < num_args
        || !complete
        || kinds[..num_args.min(kinds.len())]
            .iter()
            .any(|p| p.b_info() != BinderInfo::Default)
        || (num_args < kinds.len()
            && matches!(
                kinds[num_args].b_info(),
                BinderInfo::Implicit | BinderInfo::InstImplicit
            ))
        || kinds[num_args.min(kinds.len())..]
            .iter()
            .any(|p| p.b_info() == BinderInfo::Default && !is_regular_explicit(p))
}

/// `needsExplicit f numArgs paramKinds` (legacy 3-arg helper assuming `complete = true`).
pub fn needs_explicit(f: &Expr, num_args: usize, kinds: &[ParamKind]) -> bool {
    needs_explicit_ex(f, num_args, true, kinds)
}

/// Port entries of the parameter-kind helpers.
pub mod entries3 {
    use super::*;

    /// `ParamKind.isRegularExplicit`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.ParamKind.isRegularExplicit", boxed)]
    pub fn is_regular_explicit(p: &ParamKind) -> bool {
        super::is_regular_explicit(p)
    }
    /// `needsExplicit`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.needsExplicit", boxed)]
    pub fn needs_explicit(
        f: &Expr,
        num_args: Nat,
        param_kinds_complete: bool,
        kinds: LArray<ParamKind>,
    ) -> bool {
        let v: Vec<ParamKind> = kinds.iter().cloned().collect();
        super::needs_explicit_ex(
            f,
            num_args.to_u64().unwrap_or(u64::MAX) as usize,
            param_kinds_complete,
            &v,
        )
    }
}

// ---------------------------------------------------------------------------------------------
// Type ascriptions and metavariables

/// The namespaces open where Builtins.lean's quotations are written.
pub const BUILTINS_OPENS: &[&[&str]] = &[
    &["Lean", "PrettyPrinter", "Delaborator"],
    &["Lean", "TSyntax", "Compat"],
    &["Lean", "PrettyPrinter", "Delaborator", "SubExpr"],
    &["Lean", "Parser", "Term"],
    &["Lean", "Meta"],
];

/// `withTypeAscription d cond`: `d`, ascribed its type when `cond`.
pub fn with_type_ascription(
    m: &mut DelabM<'_>,
    d: impl FnOnce(&mut DelabM<'_>) -> Result<TSyntax, Exception>,
    cond: bool,
) -> Result<TSyntax, Exception> {
    let stx = d(m)?;
    if !cond {
        return Ok(stx);
    }
    let stx = crate::pp::delab_basic::annotate_term_info_unless_annotated(m, stx)?;
    let ty = crate::pp::delab_basic::with_type(m, crate::pp::delab_basic::delab)?;
    Ok(crate::pp::delab_basic::type_ascription_with(
        m,
        stx,
        ty,
        BUILTINS_OPENS,
    ))
}

/// `delabMVar`: `?m`, with the metavariable's description as hover documentation.
pub fn delab_mvar(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    let mvar = match get_expr(m).view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => return delab_panic(m, "Lean.PrettyPrinter.Delaborator.delabMVar", 66, 35),
    };
    let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
    let cond = crate::pp::delab_options::get_pp_mvars_with_type(&opts);
    with_type_ascription(
        m,
        |m| {
            let stx = crate::pp::delab_mvar::delab_mvar_aux(m, &mvar)?;
            let stx = crate::pp::delab_basic::annotate_cur_pos(m, stx)?;
            let descr = crate::pp::delab_mvar::mk_describe_mvar(m, mvar.clone(), false)?;
            let pos = crate::pp::delab_basic::get_pos(m);
            let e = get_expr(m);
            crate::pp::delab_basic::add_delab_term_info(
                m,
                pos,
                stx.raw().clone(),
                e,
                false,
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::some(descr),
                true,
            );
            Ok(stx)
        },
        cond,
    )
}

/// Port entries of the type ascription and metavariable delaborators.
pub mod entries4 {
    use super::*;

    /// `withTypeAscription`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.withTypeAscription", boxed)]
    pub fn with_type_ascription(
        m: &mut DelabM<'_>,
        d: Obj,
        cond: bool,
    ) -> Result<TSyntax, Exception> {
        super::with_type_ascription(
            m,
            |m| {
                lean_obj::closure::Closure::from_obj(d)
                    .call(m, Vec::new())
                    .map(TSyntax::from_obj)
                    .map_err(Exception::from_obj)
            },
            cond,
        )
    }
    /// `delabMVar`.
    #[lean_obj::builtin_delab(
        "mvar",
        decl = "Lean.PrettyPrinter.Delaborator.delabMVar",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:65"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabMVar", boxed)]
    pub fn delab_mvar(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
        super::delab_mvar(m)
    }
}

// ---------------------------------------------------------------------------------------------
// Application support: argument records, explicit mode, motives, field notation, over-application

use lean_types::lean::pretty_printer::delaborator::builtins::{AppImplicitArg, AppImplicitArgView};

/// `AppImplicitArg.canUnexpand`.
pub fn app_implicit_arg_can_unexpand(a: &AppImplicitArg) -> bool {
    !matches!(a.view(), AppImplicitArgView::Named { .. })
}

/// `AppImplicitArg.syntax?`.
pub fn app_implicit_arg_syntax_q(a: &AppImplicitArg) -> Option<Syntax> {
    match a.view() {
        AppImplicitArgView::Skip => None,
        AppImplicitArgView::Regular { s } => Some(s.raw().clone()),
        AppImplicitArgView::Optional { s, .. } => Some(s.raw().clone()),
        AppImplicitArgView::Named { s } => Some(s.raw().clone()),
    }
}

/// `useAppExplicit numArgs paramKinds`: whether the application must print in explicit mode.
pub fn use_app_explicit(
    m: &mut DelabM<'_>,
    num_args: usize,
    kinds: &[ParamKind],
) -> Result<bool, Exception> {
    let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
    if crate::pp::delab_options::get_pp_explicit(&opts) {
        return Ok(true);
    }
    let block = crate::pp::delab_basic::with_bounded_app_fn(m, num_args, |m| {
        crate::pp::delab_basic::with_mdatas_options(m, |m| {
            let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
            Ok(crate::pp::delab_options::get_pp_analysis_block_implicit(
                &opts,
            ))
        })
    })?;
    if block {
        return Ok(true);
    }
    if kinds.len() < num_args {
        return Ok(true);
    }
    if num_args < kinds.len()
        && matches!(
            kinds[num_args].b_info(),
            BinderInfo::Implicit | BinderInfo::InstImplicit
        )
    {
        return Ok(true);
    }
    if kinds[num_args.min(kinds.len())..]
        .iter()
        .any(|p| p.b_info() == BinderInfo::Default && !is_regular_explicit(p))
    {
        return Ok(true);
    }
    Ok(false)
}

/// `shouldShowMotive motive opts`.
pub fn should_show_motive(
    m: &mut lean_types::monad::MetaM<'_>,
    motive: &Expr,
    opts: &lean_types::lean::data::options::Options,
) -> Result<bool, Exception> {
    if crate::pp::delab_options::get_pp_motives_all(opts) {
        return Ok(true);
    }
    // `returnsPi` stays compiled: its `lambdaTelescope` advances the name generator
    if crate::pp::delab_options::get_pp_motives_pi(opts)
        && crate::pp::delab_analyze::returns_pi(m, motive.clone())?
    {
        return Ok(true);
    }
    Ok(crate::pp::delab_options::get_pp_motives_non_const(opts)
        && crate::pp::delab_analyze::is_non_const_fun(motive))
}

/// `appFieldNotationCandidate?`: the argument index and field for field notation, if any.
pub fn app_field_notation_candidate_q(
    m: &mut DelabM<'_>,
) -> Result<Option<(usize, Name)>, Exception> {
    let e = get_expr(m);
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(None);
    }
    let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
    let generalized = crate::pp::delab_options::get_pp_field_notation_generalized(&opts);
    let f = crate::data::vocab::expr::get_app_fn(&e);
    let args: Vec<Expr> = crate::data::vocab::expr::get_app_args(e.clone())
        .iter()
        .cloned()
        .collect();
    let cand = crate::pp::delab_field_notation::field_notation_candidate_q(
        m.inner_mut(),
        &f,
        &args,
        generalized,
    )?;
    let Some((field, idx)) = cand else {
        return Ok(None);
    };
    let idx = Nat::small(idx);
    let n = crate::data::vocab::expr::get_app_num_args(&e);
    if idx >= n {
        return Ok(None);
    }
    let obj = crate::data::vocab::expr_odb::more_entries::get_arg_bang(&e, &idx, &n);
    if crate::data::vocab::expr::is_raw_nat_lit(&obj)
        || crate::data::vocab::expr::is_app_of_arity(
            &obj,
            &name(&["OfNat", "ofNat"]),
            Nat::small(3),
        )
        || crate::data::vocab::expr::is_app_of_arity(
            &obj,
            &name(&["OfScientific", "ofScientific"]),
            Nat::small(5),
        )
    {
        return Ok(None);
    }
    if matches!(
        crate::data::vocab::expr::get_app_fn(&obj).view(),
        ExprView::Mvar { .. }
    ) {
        return Ok(None);
    }
    Ok(Some((idx.to_small().unwrap_or(usize::MAX), field)))
}

/// `withOverApp arity x`: `x` for exactly `arity` arguments; further arguments go through the
/// application delaborator with `x` as the head.
pub fn with_over_app(m: &mut DelabM<'_>, arity: usize, x: Obj) -> Result<TSyntax, Exception> {
    let n = crate::data::vocab::expr::get_app_num_args(&get_expr(m))
        .to_small()
        .unwrap_or(usize::MAX);
    if n < arity {
        return failure(m);
    }
    let run = |m: &mut DelabM<'_>, d: &Obj| {
        lean_obj::closure::Closure::from_obj(d.clone())
            .call(m, Vec::new())
            .map(TSyntax::from_obj)
            .map_err(Exception::from_obj)
    };
    if n == arity {
        return run(m, &x);
    }
    let mut head = move |m: &mut DelabM<'_>, insert_explicit: bool| -> RS {
        if insert_explicit {
            return failure(m);
        }
        let stx = run(m, &x)?;
        crate::pp::delab_basic::annotate_term_info_unless_annotated(m, stx)
    };
    delab_app_core(m, n - arity, &mut head, false)
}

/// `delabDelayedAssignedMVar`: a delayed-assigned metavariable application prints as the pending
/// metavariable.
pub fn delab_delayed_assigned_mvar(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
    use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi;
    let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
    if crate::pp::delab_options::get_pp_mvars_delayed(&opts) {
        return failure(m);
    }
    let head = crate::data::vocab::expr::get_app_fn(&get_expr(m));
    let ExprView::Mvar { mvar_id } = head.view() else {
        return failure(m);
    };
    let mvar_id = mvar_id.clone();
    use lean_types::lean::meta::basic::StateApi as _;
    let mctx = m.inner().with_state(|s| s.mctx().clone());
    let Some(decl) =
        crate::data::vocab::metavar_context::get_delayed_mvar_assignment_core_q(&mctx, &mvar_id)
            .get()
            .cloned()
    else {
        return failure(m);
    };
    let arity = decl.fvars().len();
    // The assignment is a Lean value: a capture of the closure (spec 003 FR13).
    let x = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::DelabFamily>(
        vec![decl.into_obj()],
        0,
        |m, caps, _| {
            let decl =
                lean_types::lean::metavar_context::DelayedMetavarAssignment::cast_ref(&caps[0]);
            delayed_body(m, decl)
                .map(|s| s.into_obj())
                .map_err(|e| e.into_obj())
        },
    );
    with_over_app(m, arity, x.into_obj())
}

fn delayed_body(
    m: &mut DelabM<'_>,
    decl: &lean_types::lean::metavar_context::DelayedMetavarAssignment,
) -> Result<TSyntax, Exception> {
    use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi;
    let e = get_expr(m);
    if !crate::pp::delab_mvar::check_delayed_mvar_assignment(m.inner_mut(), &e, decl)? {
        return failure(m);
    }
    let pending = crate::pp::delab_mvar::get_delayed_mvar_id_pending(
        m.inner_mut(),
        decl.mvar_id_pending().clone(),
    )?;
    let descr = crate::pp::delab_mvar::mk_describe_mvar(m, pending.clone(), true)?;
    let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
    let cond = crate::pp::delab_options::get_pp_mvars_with_type(&opts);
    with_type_ascription(
        m,
        |m| {
            let stx = crate::pp::delab_mvar::delab_mvar_aux(m, &pending)?;
            let stx = crate::pp::delab_basic::annotate_cur_pos(m, stx)?;
            let pos = crate::pp::delab_basic::get_pos(m);
            let e = get_expr(m);
            crate::pp::delab_basic::add_delab_term_info(
                m,
                pos,
                stx.raw().clone(),
                e,
                false,
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::some(descr),
                true,
            );
            Ok(stx)
        },
        cond,
    )
}

/// Port entries of the application support.
pub mod entries5 {
    use super::*;

    /// `AppImplicitArg.canUnexpand`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.AppImplicitArg.canUnexpand", boxed)]
    pub fn app_implicit_arg_can_unexpand(a: &AppImplicitArg) -> bool {
        super::app_implicit_arg_can_unexpand(a)
    }
    /// `AppImplicitArg.syntax?`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.AppImplicitArg.syntax?")]
    pub fn app_implicit_arg_syntax_q(a: AppImplicitArg) -> lean_types::Option<Syntax> {
        match super::app_implicit_arg_syntax_q(&a) {
            Some(s) => lean_types::Option::some(s),
            None => lean_types::Option::none(),
        }
    }
    /// `useAppExplicit`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.useAppExplicit", boxed)]
    pub fn use_app_explicit(
        m: &mut DelabM<'_>,
        num_args: Nat,
        kinds: LArray<ParamKind>,
    ) -> Result<bool, Exception> {
        let v: Vec<ParamKind> = kinds.iter().cloned().collect();
        super::use_app_explicit(m, num_args.to_small().unwrap_or(usize::MAX), &v)
    }
    /// `shouldShowMotive`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.shouldShowMotive", boxed)]
    pub fn should_show_motive(
        m: &mut lean_types::monad::MetaM<'_>,
        motive: Expr,
        opts: &lean_types::lean::data::options::Options,
    ) -> Result<bool, Exception> {
        super::should_show_motive(m, &motive, opts)
    }
    /// `appFieldNotationCandidate?`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.appFieldNotationCandidate?", boxed)]
    pub fn app_field_notation_candidate_q(
        m: &mut DelabM<'_>,
    ) -> Result<lean_types::Option<lean_types::Prod<Nat, Name>>, Exception> {
        Ok(match super::app_field_notation_candidate_q(m)? {
            Some((i, f)) => lean_types::Option::some(lean_types::Prod::new(Nat::small(i), f)),
            None => lean_types::Option::none(),
        })
    }
    /// `withOverApp`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.withOverApp", boxed)]
    pub fn with_over_app(m: &mut DelabM<'_>, arity: &Nat, x: Obj) -> Result<TSyntax, Exception> {
        super::with_over_app(m, arity.to_small().unwrap_or(usize::MAX), x)
    }
    /// `delabDelayedAssignedMVar`.
    #[lean_obj::builtin_delab(
        "app",
        decl = "Lean.PrettyPrinter.Delaborator.delabDelayedAssignedMVar",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:578"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabDelayedAssignedMVar", boxed)]
    pub fn delab_delayed_assigned_mvar(m: &mut DelabM<'_>) -> Result<TSyntax, Exception> {
        super::delab_delayed_assigned_mvar(m)
    }
}

// ---------------------------------------------------------------------------------------------
// Numerals: OfNat, Neg, HDiv, OfScientific

type RS = Result<TSyntax, Exception>;

fn opt(
    m: &mut DelabM<'_>,
    f: fn(&lean_types::lean::data::options::Options) -> bool,
) -> Result<bool, Exception> {
    let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
    Ok(f(&opts))
}

/// `withOverApp arity x` for a Rust delaborator `x`.
pub fn with_over_app_fn(
    m: &mut DelabM<'_>,
    arity: usize,
    x: impl Fn(&mut DelabM<'_>) -> RS + 'static,
) -> RS {
    let n = crate::data::vocab::expr::get_app_num_args(&get_expr(m))
        .to_small()
        .unwrap_or(usize::MAX);
    if n < arity {
        return failure(m);
    }
    if n == arity {
        return x(m);
    }
    // `x` is a Rust closure that may hold Lean values; withOverApp applies `c` synchronously on
    // this thread, so a thread-local closure (spec 003 FR13).
    let c = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::DelabFamily>(
        0,
        move |m, _| x(m).map(|s| s.into_obj()).map_err(|e| e.into_obj()),
    );
    with_over_app(m, arity, c.into_obj())
}

/// `(($stx : $ty))` with `ty` the delaborated first argument, when `showType`.
fn with_numeric_type(m: &mut DelabM<'_>, stx: TSyntax, show_type: bool) -> RS {
    if !show_type {
        return Ok(stx);
    }
    let ty = crate::pp::delab_basic::with_nary_arg(m, 0, crate::pp::delab_basic::delab)?;
    Ok(crate::pp::delab_basic::type_ascription_with(
        m,
        stx,
        ty,
        BUILTINS_OPENS,
    ))
}

/// `delabOfNatCore showType`: `OfNat.ofNat _ n _` as the numeral `n`.
pub fn delab_of_nat_core(m: &mut DelabM<'_>, show_type: bool) -> RS {
    let e = get_expr(m);
    // `.app (.app (.app (.const ``OfNat.ofNat ..) _) (.lit (.natVal n))) _`
    let n = (|| {
        let ExprView::App { r#fn: f1, .. } = e.view() else {
            return None;
        };
        let ExprView::App { r#fn: f2, arg: lit } = f1.view() else {
            return None;
        };
        let ExprView::App { r#fn: c, .. } = f2.view() else {
            return None;
        };
        let ExprView::Const { decl_name, .. } = c.view() else {
            return None;
        };
        if *decl_name != name(&["OfNat", "ofNat"]) {
            return None;
        }
        let ExprView::Lit { a0 } = lit.view() else {
            return None;
        };
        match a0.view() {
            LiteralView::NatVal { val } => Some(val.clone()),
            _ => None,
        }
    })();
    let Some(n) = n else {
        return failure(m);
    };
    let stx = crate::pp::delab_basic::annotate_term_info(m, TSyntax::mk(quote_nat(&n)))?;
    with_numeric_type(m, stx, show_type)
}

/// `delabNegIntCore showType`: `-n`.
pub fn delab_neg_int_core(m: &mut DelabM<'_>, show_type: bool) -> RS {
    if !crate::data::vocab::expr::is_app_of_arity(
        &get_expr(m),
        &name(&["Neg", "neg"]),
        Nat::small(3),
    ) {
        return failure(m);
    }
    let n = crate::pp::delab_basic::with_app_arg(m, |m| delab_of_nat_core(m, false))?;
    let info = ref_info(m);
    let neg = node(
        &info,
        name(&["term-_"]),
        vec![atom(&info, "-"), n.raw().clone()],
    );
    let stx = crate::pp::delab_basic::annotate_term_info(m, TSyntax::mk(neg))?;
    with_numeric_type(m, stx, show_type)
}

/// `delabDivRatCore showType`: `p / q` for numerals over one type.
pub fn delab_div_rat_core(m: &mut DelabM<'_>, show_type: bool) -> RS {
    let e = get_expr(m);
    if !crate::data::vocab::expr::is_app_of_arity(&e, &name(&["HDiv", "hDiv"]), Nat::small(6)) {
        return failure(m);
    }
    let n = crate::data::vocab::expr::get_app_num_args(&e);
    let arg =
        |i: usize| crate::data::vocab::expr_odb::more_entries::get_arg_bang(&e, &Nat::small(i), &n);
    if !slean_leanobj::expr_eq::expr_eqv(&arg(0), &arg(1)) {
        return failure(m);
    }
    if !slean_leanobj::expr_eq::expr_eqv(&arg(0), &arg(2)) {
        return failure(m);
    }
    let p = crate::pp::delab_basic::with_app_fn(m, |m| {
        crate::pp::delab_basic::with_app_arg(m, |m| {
            crate::pp::delab_basic::or_else(
                m,
                |m| delab_of_nat_core(m, false),
                |m| delab_neg_int_core(m, false),
            )
        })
    })?;
    let q = crate::pp::delab_basic::with_app_arg(m, |m| delab_of_nat_core(m, false))?;
    let info = ref_info(m);
    let div = node(
        &info,
        name(&["term_/_"]),
        vec![p.raw().clone(), atom(&info, "/"), q.raw().clone()],
    );
    let stx = crate::pp::delab_basic::annotate_term_info(m, TSyntax::mk(div))?;
    with_numeric_type(m, stx, show_type)
}

/// `delabOfNat`.
pub fn delab_of_nat(m: &mut DelabM<'_>) -> RS {
    let show_type = opt(m, crate::pp::delab_options::get_pp_numeric_types)?;
    if opt(m, crate::pp::delab_options::get_pp_explicit)? {
        return failure(m);
    }
    if !opt(m, crate::pp::delab_options::get_pp_coercions)? {
        return failure(m);
    }
    with_over_app_fn(m, 3, move |m| {
        let st = show_type || opt(m, crate::pp::delab_options::get_pp_numeric_types)?;
        delab_of_nat_core(m, st)
    })
}

/// `delabNeg`.
pub fn delab_neg(m: &mut DelabM<'_>) -> RS {
    if opt(m, crate::pp::delab_options::get_pp_explicit)?
        || !opt(m, crate::pp::delab_options::get_pp_coercions)?
    {
        return failure(m);
    }
    let st = opt(m, crate::pp::delab_options::get_pp_numeric_types)?;
    delab_neg_int_core(m, st)
}

/// `delabHDiv`.
pub fn delab_h_div(m: &mut DelabM<'_>) -> RS {
    if opt(m, crate::pp::delab_options::get_pp_explicit)?
        || !opt(m, crate::pp::delab_options::get_pp_coercions)?
    {
        return failure(m);
    }
    let st = opt(m, crate::pp::delab_options::get_pp_numeric_types)?;
    delab_div_rat_core(m, st)
}

/// `delabOfScientific`: `OfScientific.ofScientific _ _ m s e` as a scientific literal.
pub fn delab_of_scientific(m: &mut DelabM<'_>) -> RS {
    if opt(m, crate::pp::delab_options::get_pp_explicit)?
        || !opt(m, crate::pp::delab_options::get_pp_coercions)?
    {
        return failure(m);
    }
    with_over_app_fn(m, 5, |m| {
        let expr = get_expr(m);
        let n = crate::data::vocab::expr::get_app_num_args(&expr);
        if n != Nat::small(5) {
            return failure(m);
        }
        let arg = |i: usize| {
            crate::data::vocab::expr_odb::more_entries::get_arg_bang(&expr, &Nat::small(i), &n)
        };
        let nat_lit = |e: Expr| match e.view() {
            ExprView::Lit { a0 } => match a0.view() {
                LiteralView::NatVal { val } => Some(val.clone()),
                _ => None,
            },
            _ => None,
        };
        let Some(mant) = nat_lit(arg(2)) else {
            return failure(m);
        };
        let Some(exp) = nat_lit(arg(4)) else {
            return failure(m);
        };
        let s = match arg(3).view() {
            ExprView::Const { decl_name, .. } if *decl_name == name(&["Bool", "true"]) => true,
            ExprView::Const { decl_name, .. } if *decl_name == name(&["Bool", "false"]) => false,
            _ => return failure(m),
        };
        let str = mant.to_string();
        let len = Nat::small(str.len());
        let lit = if s && exp == len {
            format!("0.{str}")
        } else if s && exp < len {
            let cut = str.len() - exp.to_small().unwrap_or(0);
            format!("{}.{}", &str[..cut], &str[cut..])
        } else {
            format!("{str}e{}{}", if s { "-" } else { "" }, exp)
        };
        Ok(
            slean_init::core_data::init::meta::defs::syntax_mk_scientific_lit(
                LString::new(&lit),
                none_info(),
            ),
        )
    })
}

/// Port entries of the numeral delaborators.
pub mod entries6 {
    use super::*;

    /// `delabOfNatCore`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabOfNatCore", boxed)]
    pub fn delab_of_nat_core(m: &mut DelabM<'_>, show_type: bool) -> RS {
        super::delab_of_nat_core(m, show_type)
    }
    /// `delabNegIntCore`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabNegIntCore", boxed)]
    pub fn delab_neg_int_core(m: &mut DelabM<'_>, show_type: bool) -> RS {
        super::delab_neg_int_core(m, show_type)
    }
    /// `delabDivRatCore`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabDivRatCore", boxed)]
    pub fn delab_div_rat_core(m: &mut DelabM<'_>, show_type: bool) -> RS {
        super::delab_div_rat_core(m, show_type)
    }
    /// `delabOfNat`.
    #[lean_obj::builtin_delab(
        "app.OfNat.ofNat",
        decl = "Lean.PrettyPrinter.Delaborator.delabOfNat",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1166"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabOfNat", boxed)]
    pub fn delab_of_nat(m: &mut DelabM<'_>) -> RS {
        super::delab_of_nat(m)
    }
    /// `delabNeg`.
    #[lean_obj::builtin_delab(
        "app.Neg.neg",
        decl = "Lean.PrettyPrinter.Delaborator.delabNeg",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1176"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabNeg", boxed)]
    pub fn delab_neg(m: &mut DelabM<'_>) -> RS {
        super::delab_neg(m)
    }
    /// `delabHDiv`.
    #[lean_obj::builtin_delab(
        "app.HDiv.hDiv",
        decl = "Lean.PrettyPrinter.Delaborator.delabHDiv",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1185"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabHDiv", boxed)]
    pub fn delab_h_div(m: &mut DelabM<'_>) -> RS {
        super::delab_h_div(m)
    }
    /// `delabOfScientific`.
    #[lean_obj::builtin_delab(
        "app.OfScientific.ofScientific",
        decl = "Lean.PrettyPrinter.Delaborator.delabOfScientific",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1190"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabOfScientific", boxed)]
    pub fn delab_of_scientific(m: &mut DelabM<'_>) -> RS {
        super::delab_of_scientific(m)
    }
}

// ---------------------------------------------------------------------------------------------
// `bif` and named patterns

/// `delabCond`: `bif c then t else e`.
pub fn delab_cond(m: &mut DelabM<'_>) -> RS {
    if opt(m, crate::pp::delab_options::get_pp_explicit)?
        || !opt(m, crate::pp::delab_options::get_pp_notation)?
    {
        return failure(m);
    }
    with_over_app_fn(m, 4, |m| {
        use crate::pp::delab_basic::{delab, with_app_arg, with_app_fn};
        if crate::data::vocab::expr::get_app_num_args(&get_expr(m)) != Nat::small(4) {
            return failure(m);
        }
        let c = with_app_fn(m, |m| with_app_fn(m, |m| with_app_arg(m, delab)))?;
        let t = with_app_fn(m, |m| with_app_arg(m, delab))?;
        let e = with_app_arg(m, delab)?;
        let info = ref_info(m);
        Ok(TSyntax::mk(node(
            &info,
            name(&["boolIfThenElse"]),
            vec![
                atom(&info, "bif"),
                c.raw().clone(),
                atom(&info, "then"),
                t.raw().clone(),
                atom(&info, "else"),
                e.raw().clone(),
            ],
        )))
    })
}

/// `delabNamedPattern`: `x@h:p` inside patterns.
pub fn delab_named_pattern(m: &mut DelabM<'_>) -> RS {
    use crate::pp::delab_basic::{delab, with_app_arg, with_app_fn};
    if !m.ctx().in_pattern() {
        return failure(m);
    }
    if crate::data::vocab::expr::get_app_num_args(&get_expr(m)) != Nat::small(4) {
        return failure(m);
    }
    let x = with_app_fn(m, |m| with_app_fn(m, |m| with_app_arg(m, delab)))?;
    let p = with_app_fn(m, |m| with_app_arg(m, delab))?;
    let h = with_app_arg(m, delab)?;
    if !matches!(
        x.raw().view(),
        lean_types::init::prelude::SyntaxView::Ident { .. }
    ) {
        return failure(m);
    }
    let info = ref_info(m);
    let hpart = node(
        &info,
        name(&["null"]),
        vec![h.raw().clone(), atom(&info, ":")],
    );
    Ok(TSyntax::mk(node(
        &info,
        term_kind("namedPattern"),
        vec![x.raw().clone(), atom(&info, "@"), hpart, p.raw().clone()],
    )))
}

/// Port entries of `delabCond` and `delabNamedPattern`.
pub mod entries7 {
    use super::*;

    /// `delabCond`.
    #[lean_obj::builtin_delab(
        "app.cond",
        decl = "Lean.PrettyPrinter.Delaborator.delabCond",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1280"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabCond", boxed)]
    pub fn delab_cond(m: &mut DelabM<'_>) -> RS {
        super::delab_cond(m)
    }
    /// `delabNamedPattern`.
    #[lean_obj::builtin_delab(
        "app.namedPattern",
        decl = "Lean.PrettyPrinter.Delaborator.delabNamedPattern",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1288"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabNamedPattern", boxed)]
    pub fn delab_named_pattern(m: &mut DelabM<'_>) -> RS {
        super::delab_named_pattern(m)
    }
}

// ---------------------------------------------------------------------------------------------
// Coercions and lazy binary operators

use lean_types::lean::meta::coe_attr::{CoeFnInfo, CoeFnInfoApi, CoeFnType};

/// `coeDelaborator.delabHead info nargs insertExplicit`.
fn coe_delab_head(m: &mut DelabM<'_>, info: &CoeFnInfo, nargs: usize, insert_explicit: bool) -> RS {
    use crate::pp::delab_basic::{delab, with_nary_arg, with_option_at_curr_pos};
    let cond = opt(m, crate::pp::delab_options::get_pp_coercions_types)?;
    let coercee = info.coercee().to_small().unwrap_or(usize::MAX);
    let ty = info.r#type();
    with_type_ascription(
        m,
        |m| {
            if insert_explicit {
                return failure(m);
            }
            if ty == CoeFnType::CoeFun && nargs > 0 {
                let tag = opt(m, crate::pp::delab_options::get_pp_tag_app_fns)?;
                return with_nary_arg(m, coercee, |m| {
                    use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
                    let v = DataValue::of_bool(tag);
                    with_option_at_curr_pos(m, name(&["pp", "tagAppFns"]), v, |m| {
                        delab(m).map(|s| s.into_obj())
                    })
                    .map(TSyntax::from_obj)
                });
            }
            let x = with_nary_arg(m, coercee, delab)?;
            let (kind, sym) = match ty {
                CoeFnType::Coe => ("coeNotation", "↑"),
                CoeFnType::CoeFun => ("coeFunNotation", "⇑"),
                CoeFnType::CoeSort => ("coeSortNotation", "↥"),
            };
            let info = ref_info(m);
            let stx = TSyntax::mk(node(
                &info,
                name(&[kind]),
                vec![atom(&info, sym), x.raw().clone()],
            ));
            crate::pp::delab_basic::annotate_term_info(m, stx)
        },
        cond,
    )
}

/// `coeDelaborator`: a known coercion function prints as `↑x`, `⇑x` or `↥x`.
pub fn coe_delaborator(m: &mut DelabM<'_>) -> RS {
    if !opt(m, crate::pp::delab_options::get_pp_coercions)? {
        return failure(m);
    }
    let e = get_expr(m);
    let head_fn = crate::data::vocab::expr::get_app_fn(&e);
    let ExprView::Const { decl_name, .. } = head_fn.view() else {
        return failure(m);
    };
    let decl_name = decl_name.clone();
    let Some(info) =
        crate::meta::coe_attr::exports::get_coe_fn_info_q(m.inner_mut().inner_mut(), &decl_name)?
            .get()
            .cloned()
    else {
        return failure(m);
    };
    let n = crate::data::vocab::expr::get_app_num_args(&e);
    if n < *info.num_args() {
        return failure(m);
    }
    if opt(m, crate::pp::delab_options::get_pp_explicit)? && *info.coercee() != Nat::small(0) {
        return failure(m);
    }
    if n == *info.num_args() {
        return coe_delab_head(m, &info, 0, false);
    }
    let nargs = n.sub(info.num_args()).to_small().unwrap_or(usize::MAX);
    delab_app_core(
        m,
        nargs,
        &mut |m, insert_explicit| coe_delab_head(m, &info, nargs, insert_explicit),
        false,
    )
}

/// `delabLazyBinop arity k` for the binary notation `kind` with operator `op`: `x op y` of
/// `f … x (fun _ : Unit => y)`.
pub fn delab_lazy_binop(
    m: &mut DelabM<'_>,
    arity: usize,
    kind: &'static str,
    op: &'static str,
) -> RS {
    if opt(m, crate::pp::delab_options::get_pp_explicit)?
        || !opt(m, crate::pp::delab_options::get_pp_notation)?
    {
        return failure(m);
    }
    with_over_app_fn(m, arity, move |m| {
        use crate::pp::delab_basic::{delab, with_app_arg, with_app_fn};
        let y = with_app_arg(m, |m| {
            let unit = lean_types::lean::expr::Expr::r#const(
                name(&["Unit", "unit"]),
                lean_types::List::from_vec(vec![]),
            );
            let b = crate::data::vocab::expr2::beta(get_expr(m), LArray::from_vec(vec![unit]));
            // `pushBindingBody`: child 1
            let pos = crate::pp::delab_basic::get_pos(m)
                .mul(&Nat::small(4))
                .add(&Nat::small(1));
            crate::pp::delab_basic::with_sub_expr_at(m, b, pos, delab)
        })?;
        let x = with_app_fn(m, |m| with_app_arg(m, delab))?;
        let info = ref_info(m);
        Ok(TSyntax::mk(node(
            &info,
            name(&[kind]),
            vec![x.raw().clone(), atom(&info, op), y.raw().clone()],
        )))
    })
}

/// Port entries of the coercion and lazy binary operator delaborators.
pub mod entries8 {
    use super::*;

    /// `coeDelaborator`.
    #[lean_obj::builtin_delab(
        "app",
        decl = "Lean.PrettyPrinter.Delaborator.coeDelaborator",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1230"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.coeDelaborator", boxed)]
    pub fn coe_delaborator(m: &mut DelabM<'_>) -> RS {
        super::coe_delaborator(m)
    }
    /// `delabHOrElse`.
    #[lean_obj::builtin_delab(
        "app.HOrElse.hOrElse",
        decl = "Lean.PrettyPrinter.Delaborator.delabHOrElse",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1490"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabHOrElse", boxed)]
    pub fn delab_h_or_else(m: &mut DelabM<'_>) -> RS {
        super::delab_lazy_binop(m, 6, "term_<|>_", "<|>")
    }
    /// `delabHAndThen`.
    #[lean_obj::builtin_delab(
        "app.HAndThen.hAndThen",
        decl = "Lean.PrettyPrinter.Delaborator.delabHAndThen",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1493"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabHAndThen", boxed)]
    pub fn delab_h_and_then(m: &mut DelabM<'_>) -> RS {
        super::delab_lazy_binop(m, 6, "term_>>_", ">>")
    }
    /// `delabSeq`.
    #[lean_obj::builtin_delab(
        "app.Seq.seq",
        decl = "Lean.PrettyPrinter.Delaborator.delabSeq",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1496"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabSeq", boxed)]
    pub fn delab_seq(m: &mut DelabM<'_>) -> RS {
        super::delab_lazy_binop(m, 6, "term_<*>_", "<*>")
    }
    /// `delabSeqLeft`.
    #[lean_obj::builtin_delab(
        "app.SeqLeft.seqLeft",
        decl = "Lean.PrettyPrinter.Delaborator.delabSeqLeft",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1499"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabSeqLeft", boxed)]
    pub fn delab_seq_left(m: &mut DelabM<'_>) -> RS {
        super::delab_lazy_binop(m, 6, "term_<*_", "<*")
    }
    /// `delabSeqRight`.
    #[lean_obj::builtin_delab(
        "app.SeqRight.seqRight",
        decl = "Lean.PrettyPrinter.Delaborator.delabSeqRight",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1502"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabSeqRight", boxed)]
    pub fn delab_seq_right(m: &mut DelabM<'_>) -> RS {
        super::delab_lazy_binop(m, 6, "term_*>_", "*>")
    }
}

// ---------------------------------------------------------------------------------------------
// Ranges

fn notation_and_not_explicit(m: &mut DelabM<'_>) -> Result<bool, Exception> {
    Ok(opt(m, crate::pp::delab_options::get_pp_notation)?
        && !opt(m, crate::pp::delab_options::get_pp_explicit)?)
}

fn has_num_args(m: &DelabM<'_>, n: usize) -> bool {
    crate::data::vocab::expr::get_app_num_args(&get_expr(m)) == Nat::small(n)
}

/// The two-bound range notations (`a...=b`, `a...b`, `a<...=b`, `a<...b`): `Std.«kind»`.
fn delab_range2(m: &mut DelabM<'_>, kind: &str, op: &str) -> RS {
    use crate::pp::delab_basic::{delab, with_app_arg, with_app_fn};
    if !notation_and_not_explicit(m)? || !has_num_args(m, 3) {
        return failure(m);
    }
    let a = with_app_fn(m, |m| with_app_arg(m, delab))?;
    let b = with_app_arg(m, delab)?;
    let info = ref_info(m);
    Ok(TSyntax::mk(node(
        &info,
        name(&["Std", kind]),
        vec![a.raw().clone(), atom(&info, op), b.raw().clone()],
    )))
}

/// The one-bound range notations: `b...*`, `b<...*` (lower) and `*...=b`, `*...b` (upper).
fn delab_range1(m: &mut DelabM<'_>, kind: &str, op: &str, lower: bool) -> RS {
    if !notation_and_not_explicit(m)? || !has_num_args(m, 2) {
        return failure(m);
    }
    let b = crate::pp::delab_basic::with_app_arg(m, crate::pp::delab_basic::delab)?;
    let info = ref_info(m);
    let args = if lower {
        vec![b.raw().clone(), atom(&info, op)]
    } else {
        vec![atom(&info, op), b.raw().clone()]
    };
    Ok(TSyntax::mk(node(&info, name(&["Std", kind]), args)))
}

/// `delabRii`: `*...*`.
pub fn delab_rii(m: &mut DelabM<'_>) -> RS {
    if !notation_and_not_explicit(m)? || !has_num_args(m, 1) {
        return failure(m);
    }
    let info = ref_info(m);
    Ok(TSyntax::mk(node(
        &info,
        name(&["Std", "term*...*"]),
        vec![atom(&info, "*...*")],
    )))
}

/// `delabRange`: `[start : stop : step]`, omitting a `0` start and a `1` step.
pub fn delab_range(m: &mut DelabM<'_>) -> RS {
    use crate::pp::delab_basic::{delab, with_nary_arg};
    if !opt(m, crate::pp::delab_options::get_pp_notation)? || !has_num_args(m, 4) {
        return failure(m);
    }
    let is = |m: &DelabM<'_>, v: usize| {
        crate::data::vocab::expr2::nat_q(get_expr(m)).get() == Some(&Nat::small(v))
    };
    let start = with_nary_arg(m, 0, |m| {
        if is(m, 0) {
            Ok(None)
        } else {
            delab(m).map(Some)
        }
    })?;
    let stop = with_nary_arg(m, 1, delab)?;
    let step = with_nary_arg(m, 2, |m| {
        if is(m, 1) {
            Ok(None)
        } else {
            delab(m).map(Some)
        }
    })?;
    let info = ref_info(m);
    let k = |s: &str| name(&["Std", "Legacy", "Range", s]);
    let (l, c, r) = (atom(&info, "["), atom(&info, ":"), atom(&info, "]"));
    let stop = stop.raw().clone();
    let stx = match (start, step) {
        (Some(a), Some(s)) => node(
            &info,
            k("term[_:_:_]"),
            vec![l, a.raw().clone(), c.clone(), stop, c, s.raw().clone(), r],
        ),
        (Some(a), None) => node(&info, k("term[_:_]"), vec![l, a.raw().clone(), c, stop, r]),
        (None, Some(s)) => node(
            &info,
            k("term[:_:_]"),
            vec![l, c.clone(), stop, c, s.raw().clone(), r],
        ),
        (None, None) => node(&info, k("term[:_]"), vec![l, c, stop, r]),
    };
    Ok(TSyntax::mk(stx))
}

/// Port entries of the range delaborators.
pub mod entries9 {
    use super::*;

    /// `delabRcc`.
    #[lean_obj::builtin_delab(
        "app.Std.Rcc.mk",
        decl = "Lean.PrettyPrinter.Delaborator.delabRcc",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1361"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabRcc", boxed)]
    pub fn delab_rcc(m: &mut DelabM<'_>) -> RS {
        super::delab_range2(m, "term_...=_", "...=")
    }
    /// `delabRco`.
    #[lean_obj::builtin_delab(
        "app.Std.Rco.mk",
        decl = "Lean.PrettyPrinter.Delaborator.delabRco",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1371"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabRco", boxed)]
    pub fn delab_rco(m: &mut DelabM<'_>) -> RS {
        super::delab_range2(m, "term_..._", "...")
    }
    /// `delabRoc`.
    #[lean_obj::builtin_delab(
        "app.Std.Roc.mk",
        decl = "Lean.PrettyPrinter.Delaborator.delabRoc",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1389"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabRoc", boxed)]
    pub fn delab_roc(m: &mut DelabM<'_>) -> RS {
        super::delab_range2(m, "term_<...=_", "<...=")
    }
    /// `delabRoo`.
    #[lean_obj::builtin_delab(
        "app.Std.Roo.mk",
        decl = "Lean.PrettyPrinter.Delaborator.delabRoo",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1399"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabRoo", boxed)]
    pub fn delab_roo(m: &mut DelabM<'_>) -> RS {
        super::delab_range2(m, "term_<..._", "<...")
    }
    /// `delabRci`.
    #[lean_obj::builtin_delab(
        "app.Std.Rci.mk",
        decl = "Lean.PrettyPrinter.Delaborator.delabRci",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1381"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabRci", boxed)]
    pub fn delab_rci(m: &mut DelabM<'_>) -> RS {
        super::delab_range1(m, "term_...*", "...*", true)
    }
    /// `delabRoi`.
    #[lean_obj::builtin_delab(
        "app.Std.Roi.mk",
        decl = "Lean.PrettyPrinter.Delaborator.delabRoi",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1409"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabRoi", boxed)]
    pub fn delab_roi(m: &mut DelabM<'_>) -> RS {
        super::delab_range1(m, "term_<...*", "<...*", true)
    }
    /// `delabRic`.
    #[lean_obj::builtin_delab(
        "app.Std.Ric.mk",
        decl = "Lean.PrettyPrinter.Delaborator.delabRic",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1417"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabRic", boxed)]
    pub fn delab_ric(m: &mut DelabM<'_>) -> RS {
        super::delab_range1(m, "term*...=_", "*...=", false)
    }
    /// `delabRio`.
    #[lean_obj::builtin_delab(
        "app.Std.Rio.mk",
        decl = "Lean.PrettyPrinter.Delaborator.delabRio",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1425"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabRio", boxed)]
    pub fn delab_rio(m: &mut DelabM<'_>) -> RS {
        super::delab_range1(m, "term*..._", "*...", false)
    }
    /// `delabRii`.
    #[lean_obj::builtin_delab(
        "app.Std.Rii.mk",
        decl = "Lean.PrettyPrinter.Delaborator.delabRii",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1433"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabRii", boxed)]
    pub fn delab_rii(m: &mut DelabM<'_>) -> RS {
        super::delab_rii(m)
    }
    /// `delabRange`.
    #[lean_obj::builtin_delab(
        "app.Std.Legacy.Range.mk",
        decl = "Lean.PrettyPrinter.Delaborator.delabRange",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1338"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabRange", boxed)]
    pub fn delab_range(m: &mut DelabM<'_>) -> RS {
        super::delab_range(m)
    }
}

// ---------------------------------------------------------------------------------------------
// Names and sorry

/// `mkNode ``Lean.Parser.Term.quotedName #[Syntax.mkNameLit s!"`{n}"]`.
fn quoted_name(n: &Name) -> Syntax {
    let s = format!(
        "`{}",
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
            .as_str()
    );
    let lit =
        slean_init::core_data::init::meta::defs::syntax_mk_name_lit(LString::new(&s), none_info());
    Syntax::node(
        none_info(),
        term_kind("quotedName"),
        LArray::from_vec(vec![lit.raw().clone()]),
    )
}

/// `delabNameMkStr` (and `delabNameMkNum`): a name literal.
pub fn delab_name_mk_str(m: &mut DelabM<'_>) -> RS {
    if !opt(m, crate::pp::delab_options::get_pp_notation)? {
        return failure(m);
    }
    match crate::data::util::recognizers::name_q(get_expr(m)).get() {
        Some(n) => Ok(TSyntax::mk(quoted_name(n))),
        None => failure(m),
    }
}

fn sorry_node(info: &SourceInfo) -> Syntax {
    node(info, term_kind("sorry"), vec![atom(info, "sorry")])
}

/// `delabSorry`: `sorry`, with its source position under `pp.sorrySource`.
pub fn delab_sorry(m: &mut DelabM<'_>) -> RS {
    use lean_types::lean::data::declaration_range::{DeclarationLocationApi, DeclarationRangeApi};
    use lean_types::lean::data::position::PositionApi;
    use lean_types::lean::meta::sorry::SorryLabelViewApi;
    if !opt(m, crate::pp::delab_options::get_pp_notation)?
        || opt(m, crate::pp::delab_options::get_pp_explicit)?
    {
        return failure(m);
    }
    if crate::data::vocab::expr::get_app_num_args(&get_expr(m)) < Nat::small(2) {
        return failure(m);
    }
    let sorry_source = opt(m, crate::pp::delab_options::get_pp_sorry_source)?;
    let Some(view) = crate::meta::sorry::exports::is_labeled_sorry_q(&get_expr(m))
        .get()
        .cloned()
    else {
        return with_over_app_fn(m, 2, |m| Ok(TSyntax::mk(sorry_node(&ref_info(m)))));
    };
    with_over_app_fn(m, 3, move |m| {
        let Some(loc) = view.module_q().get().cloned() else {
            return Ok(TSyntax::mk(sorry_node(&ref_info(m))));
        };
        let (stx, explicit) = if sorry_source
            || opt(m, crate::pp::delab_options::get_pp_sorry_source)?
        {
            let pos = loc.range().pos();
            let s = format!(
                "{}:{}:{}",
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    loc.module().clone(),
                    true
                )
                .as_str(),
                pos.line(),
                pos.column()
            );
            let pos_name = Name::str(Name::anonymous(), LString::new(&s));
            let src = crate::pp::delab_basic::with_app_arg(m, |m| {
                crate::pp::delab_basic::annotate_term_info(m, TSyntax::mk(quoted_name(&pos_name)))
            })?;
            let info = ref_info(m);
            let app = node(
                &info,
                term_kind("app"),
                vec![
                    sorry_node(&info),
                    node(&info, name(&["null"]), vec![src.raw().clone()]),
                ],
            );
            (TSyntax::mk(app), true)
        } else {
            (TSyntax::mk(sorry_node(&ref_info(m))), false)
        };
        let stx = crate::pp::delab_basic::annotate_cur_pos(m, stx)?;
        let p = crate::pp::delab_basic::get_pos(m);
        let e = get_expr(m);
        crate::pp::delab_basic::add_delab_term_info(
            m,
            p,
            stx.raw().clone(),
            e,
            false,
            lean_types::Option::some(loc),
            lean_types::Option::some(LString::new(
                "This is a `sorry` term associated to a source position. Use 'Go to definition' to go there.",
            )),
            lean_types::Option::none(),
            explicit,
        );
        Ok(stx)
    })
}

/// Port entries of the name and sorry delaborators.
pub mod entries10 {
    use super::*;

    /// `delabNameMkStr`.
    #[lean_obj::builtin_delab(
        "app.Lean.Name.str",
        decl = "Lean.PrettyPrinter.Delaborator.delabNameMkStr",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1507"
    )]
    #[lean_obj::builtin_delab(
        "app.Lean.Name.mkStr1",
        decl = "Lean.PrettyPrinter.Delaborator.delabNameMkStr",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1507",
        ordinal = "1"
    )]
    #[lean_obj::builtin_delab(
        "app.Lean.Name.mkStr2",
        decl = "Lean.PrettyPrinter.Delaborator.delabNameMkStr",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1507",
        ordinal = "2"
    )]
    #[lean_obj::builtin_delab(
        "app.Lean.Name.mkStr3",
        decl = "Lean.PrettyPrinter.Delaborator.delabNameMkStr",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1507",
        ordinal = "3"
    )]
    #[lean_obj::builtin_delab(
        "app.Lean.Name.mkStr4",
        decl = "Lean.PrettyPrinter.Delaborator.delabNameMkStr",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1507",
        ordinal = "4"
    )]
    #[lean_obj::builtin_delab(
        "app.Lean.Name.mkStr5",
        decl = "Lean.PrettyPrinter.Delaborator.delabNameMkStr",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1507",
        ordinal = "5"
    )]
    #[lean_obj::builtin_delab(
        "app.Lean.Name.mkStr6",
        decl = "Lean.PrettyPrinter.Delaborator.delabNameMkStr",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1507",
        ordinal = "6"
    )]
    #[lean_obj::builtin_delab(
        "app.Lean.Name.mkStr7",
        decl = "Lean.PrettyPrinter.Delaborator.delabNameMkStr",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1507",
        ordinal = "7"
    )]
    #[lean_obj::builtin_delab(
        "app.Lean.Name.mkStr8",
        decl = "Lean.PrettyPrinter.Delaborator.delabNameMkStr",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1507",
        ordinal = "8"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabNameMkStr", boxed)]
    pub fn delab_name_mk_str(m: &mut DelabM<'_>) -> RS {
        super::delab_name_mk_str(m)
    }
    /// `delabNameMkNum`: `delabNameMkStr`.
    #[lean_obj::builtin_delab(
        "app.Lean.Name.num",
        value = "Lean.PrettyPrinter.Delaborator.delabNameMkStr",
        decl = "Lean.PrettyPrinter.Delaborator.delabNameMkNum",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1513"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabNameMkNum", boxed)]
    pub fn delab_name_mk_num(m: &mut DelabM<'_>) -> RS {
        super::delab_name_mk_str(m)
    }
    /// `delabSorry`.
    #[lean_obj::builtin_delab(
        "app.sorryAx",
        decl = "Lean.PrettyPrinter.Delaborator.delabSorry",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1516"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabSorry", boxed)]
    pub fn delab_sorry(m: &mut DelabM<'_>) -> RS {
        super::delab_sorry(m)
    }
}

// ---------------------------------------------------------------------------------------------
// Parameter kinds

/// `getParamKinds f args`: the binder of each parameter of `f`, through the supplied arguments and
/// past them; `#[]` when the type cannot be followed.
/// `getParamKinds f args` (v4.38): returns `(complete, paramKinds)`.
pub fn get_param_kinds_ex(
    m: &mut lean_types::monad::MetaM<'_>,
    f: &Expr,
    args: &[Expr],
) -> Result<(bool, Vec<ParamKind>), Exception> {
    if crate::data::vocab::expr::has_loose_bvars(f) {
        return Ok((false, Vec::new()));
    }
    let args_arr = LArray::from_vec(args.to_vec());
    lean_obj::except::try_catch(
        m,
        |m| get_param_kinds_core_ex(m, f, args, &args_arr),
        |_, _| Ok((false, Vec::new())),
    )
}

pub fn get_param_kinds(
    m: &mut lean_types::monad::MetaM<'_>,
    f: &Expr,
    args: &[Expr],
) -> Result<Vec<ParamKind>, Exception> {
    Ok(get_param_kinds_ex(m, f, args)?.1)
}

fn param_kind(n: Name, bi: BinderInfo, def_val: Option<Expr>, auto: bool) -> ParamKind {
    let dv = match def_val {
        Some(e) => lean_types::Option::some(e),
        None => lean_types::Option::none(),
    };
    ParamKind::mk(n, bi, dv, auto)
}

fn collect_extra_params(
    m: &mut lean_types::monad::MetaM<'_>,
    mut result: Vec<ParamKind>,
    n: usize,
    fn_type: Expr,
) -> Result<(bool, Vec<ParamKind>), Exception> {
    use crate::meta::basic::MetaOps;
    if n >= 50 {
        return Ok((false, result));
    }
    m.forall_telescope(fn_type, false, |m, xs, fn_type2| {
        for x in xs {
            let fvar_id = crate::data::vocab::expr::fvar_id_bang(x);
            let l = crate::meta::meta_basic::exports::fvar_id_get_decl(m, fvar_id)?;
            let ty = crate::data::vocab::local_context::ty(&l);
            let bi =
                BinderInfo::from_repr(crate::data::vocab::local_context::binder_info(&l) as u8);
            result.push(param_kind(
                crate::data::vocab::local_context::user_name(&l),
                bi,
                crate::data::vocab::expr2::get_opt_param_default_q(&ty)
                    .get()
                    .cloned(),
                crate::data::vocab::expr2::is_auto_param(&ty),
            ));
        }
        let fn_type2 = crate::meta::whnf::whnf_core(m, fn_type2)?;
        if matches!(fn_type2.view(), ExprView::ForallE { .. }) {
            collect_extra_params(m, result, n, fn_type2)
        } else if let Some(u) = crate::meta::whnf::unfold_definition_q(m, &fn_type2, false)? {
            collect_extra_params(m, result, n + 1, u)
        } else {
            Ok((true, result))
        }
    })
}

fn get_param_kinds_core_ex(
    m: &mut lean_types::monad::MetaM<'_>,
    f: &Expr,
    args: &[Expr],
    args_arr: &LArray<Expr>,
) -> Result<(bool, Vec<ParamKind>), Exception> {
    use crate::meta::basic::MetaOps;
    let mut result: Vec<ParamKind> = Vec::with_capacity(args.len());
    let mut fn_type = match lean_obj::except::try_catch(
        m,
        |m| m.infer_type(f.clone()).map(Some),
        |_, _| Ok(None),
    )? {
        Some(t) => t,
        None => return Ok((false, Vec::new())),
    };
    let mut j = 0usize;
    let rev = |e: &Expr, a: usize, b: usize| {
        slean_leanobj::instantiate::instantiate_rev_range(
            e,
            &Nat::small(a),
            &Nat::small(b),
            args_arr,
        )
    };
    for i in 0..args.len() {
        if !matches!(fn_type.view(), ExprView::ForallE { .. }) {
            let t = rev(&fn_type, j, i);
            if crate::data::vocab::expr::has_loose_bvars(&t) {
                return Ok((false, result));
            }
            fn_type = match lean_obj::except::try_catch(
                m,
                |m| {
                    m.with_transparency(crate::meta::basic::TransparencyMode::All, |m| m.whnf(t))
                        .map(Some)
                },
                |_, _| Ok(None),
            )? {
                Some(t) => t,
                None => return Ok((false, result)),
            };
            j = i;
        }
        let ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = fn_type.view()
        else {
            return Ok((false, result));
        };
        let def_val = crate::data::vocab::expr2::get_opt_param_default_q(binder_type)
            .get()
            .map(|d| rev(d, j, i));
        let auto = crate::data::vocab::expr2::is_auto_param(binder_type);
        result.push(param_kind(binder_name.clone(), binder_info, def_val, auto));
        let b = body.clone();
        fn_type = b;
    }
    let fn_type = rev(&fn_type, j, args.len());
    if crate::data::vocab::expr::has_loose_bvars(&fn_type) {
        return Ok((false, result));
    }
    let fallback = result.clone();
    lean_obj::except::try_catch(
        m,
        |m| collect_extra_params(m, result, 0, fn_type),
        |_, _| Ok((false, fallback)),
    )
}

/// Port entries of `getParamKinds`.
pub mod entries11 {
    use super::*;

    /// `getParamKinds`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.getParamKinds", boxed)]
    pub fn get_param_kinds(
        m: &mut lean_types::monad::MetaM<'_>,
        f: Expr,
        args: &LArray<Expr>,
    ) -> Result<lean_types::Prod<lean_types::Boxed<bool>, LArray<ParamKind>>, Exception> {
        let v: Vec<Expr> = args.iter().cloned().collect();
        let (complete, ks) = super::get_param_kinds_ex(m, &f, &v)?;
        Ok(lean_types::Prod::new(
            lean_types::Boxed::new(complete),
            LArray::from_vec(ks),
        ))
    }
}

// ---------------------------------------------------------------------------------------------
// Dependent if-then-else and Σ types (binders)

fn empty_name_set() -> lean_types::lean_std::data::tree_set::basic::TreeSet<Name> {
    use slean_rt::containers::TreeSetExt;
    lean_types::lean_std::data::tree_set::basic::TreeSet::empty()
}

/// `delabDIte.delabBranch h?`: a branch `fun h => b`, under `h` or a fresh name.
fn dite_branch(m: &mut DelabM<'_>, h: Option<Name>) -> Result<(Syntax, Name), Exception> {
    use crate::pp::delab_basic::{delab, with_binding_body, with_binding_body_unused_name};
    if !matches!(get_expr(m).view(), ExprView::Lam { .. }) {
        return failure(m).map(|s| (s.raw().clone(), Name::anonymous()));
    }
    match h {
        Some(h) => {
            let b = with_binding_body(m, h.clone(), delab)?;
            Ok((b.raw().clone(), h))
        }
        None => with_binding_body_unused_name(m, false, &empty_name_set(), |m, h| {
            let b = delab(m)?;
            Ok((
                b.raw().clone(),
                slean_init::core_data::init::meta::defs::tsyntax_get_id(&h),
            ))
        }),
    }
}

/// `delabDIte`: `if h : c then t else e`.
pub fn delab_d_ite(m: &mut DelabM<'_>) -> RS {
    if opt(m, crate::pp::delab_options::get_pp_explicit)?
        || !opt(m, crate::pp::delab_options::get_pp_notation)?
    {
        return failure(m);
    }
    with_over_app_fn(m, 5, |m| {
        use crate::pp::delab_basic::{delab, with_app_arg, with_app_fn};
        if !has_num_args(m, 5) {
            return failure(m);
        }
        let c = with_app_fn(m, |m| {
            with_app_fn(m, |m| with_app_fn(m, |m| with_app_arg(m, delab)))
        })?;
        let (t, h) = with_app_fn(m, |m| with_app_arg(m, |m| dite_branch(m, None)))?;
        let (e, _) = with_app_arg(m, |m| dite_branch(m, Some(h.clone())))?;
        let info = ref_info(m);
        let id = slean_init::core_data::init::meta::defs::mk_ident(h)
            .raw()
            .clone();
        Ok(TSyntax::mk(node(
            &info,
            name(&["termDepIfThenElse"]),
            vec![
                atom(&info, "if"),
                node(&info, name(&["Lean", "binderIdent"]), vec![id]),
                atom(&info, ":"),
                c.raw().clone(),
                atom(&info, "then"),
                t,
                atom(&info, "else"),
                e,
            ],
        )))
    })
}

/// `delabSigmaCore sigma`: `(x : α) × β x` (`×'` for `PSigma`), `_` for an unused binder.
pub fn delab_sigma_core(m: &mut DelabM<'_>, sigma: bool) -> RS {
    use crate::pp::delab_basic::{
        delab, with_app_arg, with_binding_body_unused_name, with_binding_domain,
    };
    if opt(m, crate::pp::delab_options::get_pp_explicit)?
        || !opt(m, crate::pp::delab_options::get_pp_notation)?
    {
        return failure(m);
    }
    if !has_num_args(m, 2) {
        return failure(m);
    }
    if !matches!(
        crate::data::vocab::expr::app_arg_bang(&get_expr(m)).view(),
        ExprView::Lam { .. }
    ) {
        return failure(m);
    }
    with_app_arg(m, |m| {
        let alpha = with_binding_domain(m, delab)?;
        let body_expr = crate::data::vocab::expr::binding_body_bang(&get_expr(m));
        with_binding_body_unused_name(m, false, &empty_name_set(), |m, n| {
            let b = delab(m)?;
            let info = ref_info(m);
            let binder = if crate::data::vocab::expr::has_loose_bvars(&body_expr) {
                n.raw().clone()
            } else {
                node(&info, term_kind("hole"), vec![atom(&info, "_")])
            };
            let names = node(
                &info,
                name(&["null"]),
                vec![node(&info, name(&["Lean", "binderIdent"]), vec![binder])],
            );
            let bracketed = node(
                &info,
                name(&["Lean", "bracketedExplicitBinders"]),
                vec![
                    atom(&info, "("),
                    names,
                    atom(&info, ":"),
                    alpha.raw().clone(),
                    atom(&info, ")"),
                ],
            );
            let (kind, op) = if sigma {
                ("term_×__1", "×")
            } else {
                ("term_×'__1", "×'")
            };
            Ok(TSyntax::mk(node(
                &info,
                name(&[kind]),
                vec![bracketed, atom(&info, op), b.raw().clone()],
            )))
        })
    })
}

/// Port entries of `delabDIte` and the Σ delaborators.
pub mod entries12 {
    use super::*;

    /// `delabDIte`.
    #[lean_obj::builtin_delab(
        "app.dite",
        decl = "Lean.PrettyPrinter.Delaborator.delabDIte",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1263"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabDIte", boxed)]
    pub fn delab_d_ite(m: &mut DelabM<'_>) -> RS {
        super::delab_d_ite(m)
    }
    /// `delabSigmaCore`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabSigmaCore", boxed)]
    pub fn delab_sigma_core(m: &mut DelabM<'_>, sigma: bool) -> RS {
        super::delab_sigma_core(m, sigma)
    }
    /// `delabSigma`.
    #[lean_obj::builtin_delab(
        "app.Sigma",
        decl = "Lean.PrettyPrinter.Delaborator.delabSigma",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1314"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabSigma", boxed)]
    pub fn delab_sigma(m: &mut DelabM<'_>) -> RS {
        super::delab_sigma_core(m, true)
    }
    /// `delabPSigma`.
    #[lean_obj::builtin_delab(
        "app.PSigma",
        decl = "Lean.PrettyPrinter.Delaborator.delabPSigma",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1317"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabPSigma", boxed)]
    pub fn delab_p_sigma(m: &mut DelabM<'_>) -> RS {
        super::delab_sigma_core(m, false)
    }
}

// ---------------------------------------------------------------------------------------------
// let and have

/// `delabLetE`: `let x := v; b` (`have` for a nondependent let), with `: t` under
/// `pp.letVarTypes`.
pub fn delab_let_e(m: &mut DelabM<'_>) -> RS {
    use crate::pp::delab_basic::{
        delab, descend, get_unused_name, mk_annotated_ident, with_let_decl,
    };
    let e = get_expr(m);
    let ExprView::LetE {
        decl_name,
        r#type,
        value,
        body,
        nondep,
    } = e.view()
    else {
        return delab_panic(m, "Lean.PrettyPrinter.Delaborator.delabLetE", 1082, 43);
    };
    let (n, t, v, b, nondep) = (
        decl_name.clone(),
        r#type.clone(),
        value.clone(),
        body.clone(),
        nondep,
    );
    let n = get_unused_name(m, &n, &b, false, &empty_name_set())?;
    let stx_v = descend(m, v.clone(), 1, delab)?;
    let n2 = n.clone();
    let (stx_n, stx_b) = with_let_decl(m, n, t.clone(), v, nondep, move |m, fvar| {
        let b = slean_leanobj::instantiate::instantiate1(&b, &fvar);
        let id = mk_annotated_ident(m, n2, fvar)?;
        let body = descend(m, b, 2, delab)?;
        Ok((id, body))
    })?;
    let show_type = opt(m, crate::pp::delab_options::get_pp_let_var_types)?
        || opt(m, crate::pp::delab_options::get_pp_analysis_let_var_type)?;
    let stx_t = if show_type {
        Some(descend(m, t, 0, delab)?)
    } else {
        None
    };
    let info = ref_info(m);
    let empty = || node(&info, name(&["null"]), vec![]);
    let ty = match stx_t {
        Some(ty) => node(
            &info,
            name(&["null"]),
            vec![node(
                &info,
                term_kind("typeSpec"),
                vec![atom(&info, ":"), ty.raw().clone()],
            )],
        ),
        None => empty(),
    };
    let id_decl = node(
        &info,
        term_kind("letIdDecl"),
        vec![
            node(&info, term_kind("letId"), vec![stx_n.raw().clone()]),
            empty(),
            ty,
            atom(&info, ":="),
            stx_v.raw().clone(),
        ],
    );
    let (kind, kw) = if nondep {
        ("have", "have")
    } else {
        ("let", "let")
    };
    Ok(TSyntax::mk(node(
        &info,
        term_kind(kind),
        vec![
            atom(&info, kw),
            node(&info, term_kind("letConfig"), vec![empty()]),
            node(&info, term_kind("letDecl"), vec![id_decl]),
            atom(&info, ";"),
            stx_b.raw().clone(),
        ],
    )))
}

/// Port entries of `delabLetE`.
pub mod entries13 {
    use super::*;

    /// `delabLetE`.
    #[lean_obj::builtin_delab(
        "letE",
        decl = "Lean.PrettyPrinter.Delaborator.delabLetE",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1081"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabLetE", boxed)]
    pub fn delab_let_e(m: &mut DelabM<'_>) -> RS {
        super::delab_let_e(m)
    }
}

// ---------------------------------------------------------------------------------------------
// ∀ and → (Builtins.lean: shouldGroupWithNext, delabForallBinders, delabForall)

fn binder_info_of(e: &Expr) -> BinderInfo {
    match e.view() {
        ExprView::Lam { binder_info, .. } | ExprView::ForallE { binder_info, .. } => binder_info,
        _ => BinderInfo::Default,
    }
}

/// `shouldGroupWithNext.getPPBinderTypes e`.
fn pp_binder_types(e: &Expr, opts: &lean_types::lean::data::options::Options) -> bool {
    if matches!(e.view(), ExprView::ForallE { .. }) {
        crate::pp::delab_options::get_pp_pi_binder_types(opts)
    } else {
        crate::pp::delab_options::get_pp_fun_binder_types(opts)
    }
}

/// `shouldGroupWithNext`: whether this binder joins the next one in one group.
pub fn should_group_with_next(m: &mut DelabM<'_>) -> Result<bool, Exception> {
    let e = get_expr(m);
    let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
    let pp_e = pp_binder_types(&e, &opts);
    let next = match e.view() {
        ExprView::Lam { body, .. } if matches!(body.view(), ExprView::Lam { .. }) => body.clone(),
        ExprView::ForallE { body, .. } if matches!(body.view(), ExprView::ForallE { .. }) => {
            body.clone()
        }
        _ => return Ok(false),
    };
    let e2 = e.clone();
    let pp_next = crate::pp::delab_basic::with_binding_body(m, name(&["_"]), move |m| {
        let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
        Ok(pp_binder_types(&e2, &opts))
    })?;
    Ok(binder_info_of(&e) == binder_info_of(&next)
        && slean_leanobj::expr_eq::expr_eqv(
            &crate::data::vocab::expr::binding_domain_bang(&e),
            &crate::data::vocab::expr::binding_domain_bang(&next),
        )
        && binder_info_of(&next) != BinderInfo::InstImplicit
        && pp_e == pp_next)
}

/// `delabForallBinders prop delabGroup curNames curDep` with `delabForall`'s group.
fn delab_forall_binders(
    m: &mut DelabM<'_>,
    prop: bool,
    cur_names: Vec<Syntax>,
    cur_dep: bool,
) -> RS {
    delab_forall_binders_with(
        m,
        prop,
        &mut |m, names, dep, body| forall_group(m, prop, &names, dep, body),
        cur_names,
        cur_dep,
    )
}

/// The group of `delabForallBinders`: `delabGroup curNames dep stxBody`.
type ForallGroup<'g> = dyn FnMut(&mut DelabM<'_>, Vec<Syntax>, bool, TSyntax) -> RS + 'g;

/// `delabForallBinders prop delabGroup curNames curDep`.
fn delab_forall_binders_with(
    m: &mut DelabM<'_>,
    prop: bool,
    group: &mut ForallGroup<'_>,
    cur_names: Vec<Syntax>,
    cur_dep: bool,
) -> RS {
    use crate::pp::delab_basic::{delab, with_binding_body_unused_name};
    let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
    let e = get_expr(m);
    let mut dep = !crate::data::vocab::expr::is_arrow(&e)
        || (crate::pp::delab_options::get_pp_pi_binder_names(&opts)
            && (!slean_init::core_data::init::prelude::name_has_macro_scopes(
                &crate::data::vocab::expr::binding_name_bang(&e),
            ) || crate::pp::delab_options::get_pp_pi_binder_names_hygienic(&opts)));
    if !dep
        && prop
        && binder_info_of(&e) == BinderInfo::Default
        && opt(m, crate::pp::delab_options::get_pp_foralls)?
    {
        let dom = crate::data::vocab::expr::binding_domain_bang(&e);
        let dom_prop = lean_obj::except::try_catch(
            m,
            |m| crate::meta::infer_type::exports::is_prop(m.inner_mut(), dom),
            |_, _| Ok(false),
        )?;
        dep = !dom_prop;
    }
    if !cur_names.is_empty() && dep != cur_dep {
        let body = delab(m)?;
        return group(m, cur_names, cur_dep, body);
    }
    let preserve =
        crate::pp::delab_options::get_bool(&opts, &name(&["pp", "piPreserveNames"]), false);
    if should_group_with_next(m)? {
        with_binding_body_unused_name(m, preserve, &empty_name_set(), move |m, n| {
            let mut names = cur_names;
            names.push(n.raw().clone());
            delab_forall_binders_with(m, prop, group, names, dep)
        })
    } else {
        let (stx, n) = with_binding_body_unused_name(m, preserve, &empty_name_set(), |m, n| {
            Ok((delab(m)?, n))
        })?;
        let mut names = cur_names;
        names.push(n.raw().clone());
        group(m, names, dep, stx)
    }
}

fn null_node(info: &SourceInfo, args: Vec<Syntax>) -> Syntax {
    node(info, name(&["null"]), args)
}

/// `delabForall`'s group: one binder group in front of `stxBody`.
fn forall_group(
    m: &mut DelabM<'_>,
    prop: bool,
    cur_names: &[Syntax],
    dependent: bool,
    stx_body: TSyntax,
) -> RS {
    use crate::pp::delab_basic::{delab, with_binding_domain};
    let e = get_expr(m);
    let info = ref_info(m);
    let names = || null_node(&info, cur_names.to_vec());
    let type_spec = |t: &TSyntax| null_node(&info, vec![atom(&info, ":"), t.raw().clone()]);
    let group = match binder_info_of(&e) {
        BinderInfo::Implicit => {
            let t = with_binding_domain(m, delab)?;
            node(
                &info,
                term_kind("implicitBinder"),
                vec![atom(&info, "{"), names(), type_spec(&t), atom(&info, "}")],
            )
        }
        BinderInfo::StrictImplicit => {
            let t = with_binding_domain(m, delab)?;
            node(
                &info,
                term_kind("strictImplicitBinder"),
                vec![atom(&info, "⦃"), names(), type_spec(&t), atom(&info, "⦄")],
            )
        }
        BinderInfo::InstImplicit => {
            let named = dependent
                || !slean_init::core_data::init::prelude::name_has_macro_scopes(
                    &crate::data::vocab::expr::binding_name_bang(&e),
                );
            let t = with_binding_domain(m, delab)?;
            let id = if named {
                null_node(
                    &info,
                    vec![
                        cur_names.last().cloned().unwrap_or_else(Syntax::missing),
                        atom(&info, ":"),
                    ],
                )
            } else {
                null_node(&info, vec![])
            };
            node(
                &info,
                term_kind("instBinder"),
                vec![atom(&info, "["), id, t.raw().clone(), atom(&info, "]")],
            )
        }
        BinderInfo::Default => {
            let domain = match e.view() {
                ExprView::ForallE { binder_type, .. } => binder_type.clone(),
                _ => unreachable!(),
            };
            if crate::data::vocab::expr2::is_opt_param(&domain) {
                let (stx_t, stx_v) = with_binding_domain(m, |m| {
                    let stx_v = crate::pp::delab_basic::with_app_arg(m, delab)?;
                    let stx_t = crate::pp::delab_basic::with_app_fn(m, |m| {
                        crate::pp::delab_basic::with_app_arg(m, delab)
                    })?;
                    Ok((stx_t, stx_v))
                })?;
                node(
                    &info,
                    term_kind("explicitBinder"),
                    vec![
                        atom(&info, "("),
                        names(),
                        type_spec(&stx_t),
                        null_node(
                            &info,
                            vec![node(
                                &info,
                                term_kind("binderDefault"),
                                vec![atom(&info, ":="), stx_v.raw().clone()],
                            )],
                        ),
                        atom(&info, ")"),
                    ],
                )
            } else if let Some(tactic_decl) =
                crate::data::vocab::expr2::get_auto_param_tactic_q(&domain)
                    .get()
                    .and_then(|t| match t.view() {
                        ExprView::Const { decl_name, .. } => Some(decl_name.clone()),
                        _ => None,
                    })
            {
                let (stx_t, tac_stx) = with_binding_domain(m, |m| {
                    let env = crate::pp::delab_basic::env(m);
                    let opts = {
                        use lean_types::lean::core_m::ColdApi as _;
                        m.inner().inner().ctx().to_cold().options().clone()
                    };
                    let res = eval_syntax_constant(env, &opts, tactic_decl);
                    let tac_stx = of_except_delab_params_aux(m, res)?;
                    let stx_t = crate::pp::delab_basic::with_app_fn(m, |m| {
                        crate::pp::delab_basic::with_app_arg(m, delab)
                    })?;
                    Ok((stx_t, tac_stx))
                })?;
                node(
                    &info,
                    term_kind("explicitBinder"),
                    vec![
                        atom(&info, "("),
                        names(),
                        type_spec(&stx_t),
                        null_node(
                            &info,
                            vec![node(
                                &info,
                                term_kind("binderTactic"),
                                vec![atom(&info, ":="), atom(&info, "by"), tac_stx],
                            )],
                        ),
                        atom(&info, ")"),
                    ],
                )
            } else if dependent {
                if prop
                    && !opt(m, crate::pp::delab_options::get_pp_pi_binder_types)?
                    && opt(m, crate::pp::delab_options::get_pp_foralls)?
                {
                    return Ok(TSyntax::mk(node(
                        &info,
                        term_kind("forall"),
                        vec![
                            atom(&info, "∀"),
                            names(),
                            null_node(&info, vec![]),
                            atom(&info, ","),
                            stx_body.raw().clone(),
                        ],
                    )));
                }
                let t = with_binding_domain(m, delab)?;
                node(
                    &info,
                    term_kind("explicitBinder"),
                    vec![
                        atom(&info, "("),
                        names(),
                        type_spec(&t),
                        null_node(&info, vec![]),
                        atom(&info, ")"),
                    ],
                )
            } else {
                let t = with_binding_domain(m, delab)?;
                let mut body = stx_body.raw().clone();
                for _ in cur_names.iter().rev() {
                    body = node(
                        &info,
                        term_kind("arrow"),
                        vec![t.raw().clone(), atom(&info, "→"), body],
                    );
                }
                return Ok(TSyntax::mk(body));
            }
        }
    };
    if prop && opt(m, crate::pp::delab_options::get_pp_foralls)? {
        let b = stx_body.raw();
        let forall = term_kind("forall");
        if slean_init::core_data::init::prelude::syntax_get_kind(b.clone()) == forall {
            let args: Vec<Syntax> = match b.view() {
                lean_types::init::prelude::SyntaxView::Node { args, .. } => {
                    args.iter().cloned().collect()
                }
                _ => Vec::new(),
            };
            let ty_empty = args.get(2).is_some_and(|a| {
                slean_init::core_data::init::prelude::syntax_get_kind(a.clone()) == name(&["null"])
                    && matches!(a.view(), lean_types::init::prelude::SyntaxView::Node { args, .. } if args.len() == 0)
            });
            if args.len() == 5 && ty_empty {
                let mut groups = vec![group];
                if let lean_types::init::prelude::SyntaxView::Node { args: gs, .. } = args[1].view()
                {
                    groups.extend(gs.iter().cloned());
                }
                return Ok(TSyntax::mk(node(
                    &info,
                    forall,
                    vec![
                        atom(&info, "∀"),
                        null_node(&info, groups),
                        null_node(&info, vec![]),
                        atom(&info, ","),
                        args[4].clone(),
                    ],
                )));
            }
        }
        Ok(TSyntax::mk(node(
            &info,
            forall,
            vec![
                atom(&info, "∀"),
                null_node(&info, vec![group]),
                null_node(&info, vec![]),
                atom(&info, ","),
                b.clone(),
            ],
        )))
    } else {
        Ok(TSyntax::mk(node(
            &info,
            term_kind("depArrow"),
            vec![group, atom(&info, "→"), stx_body.raw().clone()],
        )))
    }
}

/// `delabForall`.
pub fn delab_forall(m: &mut DelabM<'_>) -> RS {
    let e = get_expr(m);
    let prop = lean_obj::except::try_catch(
        m,
        |m| crate::meta::infer_type::exports::is_prop(m.inner_mut(), e),
        |_, _| Ok(false),
    )?;
    delab_forall_binders(m, prop, Vec::new(), false)
}

/// Port entries of the ∀ delaborator.
pub mod entries14 {
    use super::*;

    /// `shouldGroupWithNext` (private).
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.shouldGroupWithNext",
        boxed
    )]
    pub fn should_group_with_next(m: &mut DelabM<'_>) -> Result<bool, Exception> {
        super::should_group_with_next(m)
    }
    /// `delabForall`.
    #[lean_obj::builtin_delab(
        "forallE",
        decl = "Lean.PrettyPrinter.Delaborator.delabForall",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1048"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabForall", boxed)]
    pub fn delab_forall(m: &mut DelabM<'_>) -> RS {
        super::delab_forall(m)
    }
}

// ---------------------------------------------------------------------------------------------
// λ (Builtins.lean: delabBinders, delabLamAux, delabLam)

type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;

fn syntax_args(s: &Syntax) -> Vec<Syntax> {
    match s.view() {
        lean_types::init::prelude::SyntaxView::Node { args, .. } => args.iter().cloned().collect(),
        _ => Vec::new(),
    }
}

fn is_kind(s: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_get_kind(s.clone()) == *k
}

/// `fun binders* => body` (`↦` under `pp.unicode.fun`).
fn fun_node(info: &SourceInfo, binders: Vec<Syntax>, body: Syntax, arrow: &str) -> Syntax {
    node(
        info,
        term_kind("fun"),
        vec![
            atom(info, "fun"),
            node(
                info,
                term_kind("basicFun"),
                vec![
                    null_node(info, binders),
                    null_node(info, vec![]),
                    atom(info, arrow),
                    body,
                ],
            ),
        ],
    )
}

/// `delabLamAux`'s group: the binder group in front of the body's own `fun` binders.
fn lam_group(
    m: &mut DelabM<'_>,
    cur_names: &[Syntax],
    dep: bool,
    pp_types: bool,
    stx_body: TSyntax,
) -> RS {
    use crate::pp::delab_basic::{delab, with_binding_domain};
    let e = get_expr(m);
    let info = ref_info(m);
    // `(fun $binderGroups* => $stxBody)`
    let body = stx_body.raw().clone();
    let (mut binders, body) = {
        let basic = syntax_args(&body).get(1).cloned();
        match basic {
            Some(b)
                if is_kind(&body, &term_kind("fun"))
                    && is_kind(&b, &term_kind("basicFun"))
                    && syntax_args(&b).get(1).is_some_and(|t| {
                        is_kind(t, &name(&["null"])) && syntax_args(t).is_empty()
                    }) =>
            {
                let bargs = syntax_args(&b);
                (syntax_args(&bargs[0]), bargs[3].clone())
            }
            _ => (Vec::new(), body),
        }
    };
    let bi = binder_info_of(&e);
    if bi == BinderInfo::Default && !pp_types {
        let mut v = cur_names.to_vec();
        v.extend(binders);
        binders = v;
    } else {
        let names = || null_node(&info, cur_names.to_vec());
        let type_spec = |t: &TSyntax| null_node(&info, vec![atom(&info, ":"), t.raw().clone()]);
        let new_binder = match (bi, pp_types) {
            (BinderInfo::Default, _) => {
                let head = TSyntax::mk(cur_names.first().cloned().unwrap_or_else(Syntax::missing));
                let rest =
                    LArray::from_vec(cur_names.iter().skip(1).cloned().collect::<Vec<Syntax>>());
                let cur =
                    slean_init::core_data::init::meta::defs::syntax_mk_app(head, rest.into_obj());
                let t = with_binding_domain(m, delab)?;
                crate::pp::delab_basic::type_ascription_with(m, cur, t, BUILTINS_OPENS)
                    .raw()
                    .clone()
            }
            (BinderInfo::Implicit, true) => {
                let t = with_binding_domain(m, delab)?;
                node(
                    &info,
                    term_kind("implicitBinder"),
                    vec![atom(&info, "{"), names(), type_spec(&t), atom(&info, "}")],
                )
            }
            (BinderInfo::Implicit, false) => node(
                &info,
                term_kind("implicitBinder"),
                vec![
                    atom(&info, "{"),
                    names(),
                    null_node(&info, vec![]),
                    atom(&info, "}"),
                ],
            ),
            (BinderInfo::StrictImplicit, true) => {
                let t = with_binding_domain(m, delab)?;
                node(
                    &info,
                    term_kind("strictImplicitBinder"),
                    vec![atom(&info, "⦃"), names(), type_spec(&t), atom(&info, "⦄")],
                )
            }
            (BinderInfo::StrictImplicit, false) => node(
                &info,
                term_kind("strictImplicitBinder"),
                vec![
                    atom(&info, "⦃"),
                    names(),
                    null_node(&info, vec![]),
                    atom(&info, "⦄"),
                ],
            ),
            (BinderInfo::InstImplicit, _) => {
                let named = dep
                    && cur_names.iter().any(|n| {
                        let id = slean_init::core_data::init::meta::defs::tsyntax_get_id(
                            &TSyntax::mk(n.clone()),
                        );
                        crate::data::vocab::syntax::has_ident(&id, &body)
                            || binders
                                .iter()
                                .any(|b| crate::data::vocab::syntax::has_ident(&id, b))
                    });
                let t = with_binding_domain(m, delab)?;
                let id = if named {
                    null_node(
                        &info,
                        vec![
                            cur_names.last().cloned().unwrap_or_else(Syntax::missing),
                            atom(&info, ":"),
                        ],
                    )
                } else {
                    null_node(&info, vec![])
                };
                node(
                    &info,
                    term_kind("instBinder"),
                    vec![atom(&info, "["), id, t.raw().clone(), atom(&info, "]")],
                )
            }
        };
        let mut v = vec![new_binder];
        v.extend(binders);
        binders = v;
    }
    let arrow = if opt(m, crate::pp::delab_options::get_pp_unicode_fun)? {
        "↦"
    } else {
        "=>"
    };
    let info = ref_info(m);
    Ok(TSyntax::mk(fun_node(&info, binders, body, arrow)))
}

/// `delabBinders allNames curNames dep ppTypes` for λ (`delabBody` is `delabLamAux`'s).
fn delab_lam_binders(
    m: &mut DelabM<'_>,
    all_names: NameSet,
    cur_names: Vec<Syntax>,
    dep: bool,
    pp_types: bool,
) -> RS {
    use crate::pp::delab_basic::with_binding_body_unused_name;
    let e = get_expr(m);
    let dep = dep
        || crate::data::vocab::expr::has_loose_bvars(&crate::data::vocab::expr::binding_body_bang(
            &e,
        ));
    let pp_types = pp_types || opt(m, crate::pp::delab_options::get_pp_fun_binder_types)?;
    if should_group_with_next(m)? {
        let avoid = all_names.clone();
        with_binding_body_unused_name(m, false, &avoid, move |m, n| {
            let id = slean_init::core_data::init::meta::defs::tsyntax_get_id(&n);
            let all = crate::data::data::name_map::basic::name_set_insert(all_names, id);
            let mut names = cur_names;
            names.push(n.raw().clone());
            delab_lam_binders(m, all, names, dep, pp_types)
        })
    } else {
        let avoid = all_names.clone();
        let (cur2, stx) = with_binding_body_unused_name(m, false, &avoid, move |m, n| {
            let id = slean_init::core_data::init::meta::defs::tsyntax_get_id(&n);
            let all = crate::data::data::name_map::basic::name_set_insert(all_names, id);
            let mut names = cur_names;
            names.push(n.raw().clone());
            // `delabBody allNames'`
            let body = if matches!(get_expr(m).view(), ExprView::Lam { .. }) {
                delab_lam_aux(m, all)?
            } else {
                crate::pp::delab_basic::delab(m)?
            };
            Ok((names, body))
        })?;
        lam_group(m, &cur2, dep, pp_types, stx)
    }
}

/// `delabLamAux allNames`.
fn delab_lam_aux(m: &mut DelabM<'_>, all_names: NameSet) -> RS {
    delab_lam_binders(m, all_names, Vec::new(), false, false)
}

/// `delabLam`.
pub fn delab_lam(m: &mut DelabM<'_>) -> RS {
    delab_lam_aux(m, empty_name_set())
}

/// Port entries of the λ delaborator.
pub mod entries15 {
    use super::*;

    /// `delabLamAux` (private).
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.delabLamAux",
        boxed
    )]
    pub fn delab_lam_aux(m: &mut DelabM<'_>, all_names: NameSet) -> RS {
        super::delab_lam_aux(m, all_names)
    }
    /// `delabLam`.
    #[lean_obj::builtin_delab(
        "lam",
        decl = "Lean.PrettyPrinter.Delaborator.delabLam",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1009"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabLam", boxed)]
    pub fn delab_lam(m: &mut DelabM<'_>) -> RS {
        super::delab_lam(m)
    }
}

// ---------------------------------------------------------------------------------------------
// mdata

/// `reflectDataValue t` (private, `Unhygienic.run`: no source information).
pub fn reflect_data_value(t: &lean_types::lean::data::kv_map::DataValue) -> Syntax {
    use lean_types::lean::data::kv_map::DataValueView;
    let none = none_info();
    let ident = |n: Name| {
        slean_init::core_data::init::meta::defs::mk_ident(n)
            .raw()
            .clone()
    };
    match t.view() {
        DataValueView::OfBool { v } => ident(name(&[if v { "true" } else { "false" }])),
        DataValueView::OfNat { v } => quote_nat(v),
        DataValueView::OfInt { v } => {
            let s = v.to_string();
            match s.strip_prefix('-') {
                None => slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
                    LString::new(&s),
                    none.clone(),
                )
                .raw()
                .clone(),
                Some(abs) => node(
                    &none,
                    name(&["term-_"]),
                    vec![
                        atom(&none, "-"),
                        slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
                            LString::new(abs),
                            none.clone(),
                        )
                        .raw()
                        .clone(),
                    ],
                ),
            }
        }
        DataValueView::OfString { v } => {
            slean_init::core_data::init::meta::defs::syntax_mk_str_lit(v.clone(), none)
                .raw()
                .clone()
        }
        DataValueView::OfName { v } => ident(v.clone()),
        DataValueView::OfSyntax { .. } => node(&none, term_kind("hole"), vec![atom(&none, "_")]),
    }
}

/// `delabMData`: the `[mdata k:v …] e` diagnostic under `pp.mdata`, `.(e)` for inaccessible
/// patterns, the goal of an LHS marker, or the expression with its `pp.*` options.
pub fn delab_m_data(m: &mut DelabM<'_>) -> RS {
    use crate::pp::delab_basic::{
        delab, with_app_arg, with_app_fn, with_mdata_expr, with_mdata_options,
    };
    let e = get_expr(m);
    if opt(m, crate::pp::delab_options::get_pp_mdata)? {
        let ExprView::Mdata { data_0: d, .. } = e.view() else {
            return delab_panic(m, "Lean.PrettyPrinter.Delaborator.delabMData", 880, 31);
        };
        use lean_types::ProdApi;
        use lean_types::lean::data::kv_map::KVMapApi;
        let entries: Vec<(Name, Syntax)> = d
            .entries()
            .iter()
            .map(|kv| (kv.fst().clone(), reflect_data_value(kv.snd())))
            .collect();
        let inner = with_mdata_options(m, delab)?;
        let info = ref_info(m);
        let groups: Vec<Syntax> = entries
            .into_iter()
            .map(|(k, v)| {
                let key = slean_init::core_data::init::meta::defs::mk_ident(k)
                    .raw()
                    .clone();
                node(
                    &info,
                    name(&["group"]),
                    vec![key, null_node(&info, vec![atom(&info, ":"), v])],
                )
            })
            .collect();
        let head = node(
            &info,
            name(&["group"]),
            vec![
                atom(&info, "["),
                atom(&info, "mdata"),
                null_node(&info, groups),
                atom(&info, "]"),
            ],
        );
        let stx = TSyntax::mk(node(
            &info,
            term_kind("mdataDiagnostic"),
            vec![head, inner.raw().clone()],
        ));
        return crate::pp::delab_basic::annotate_cur_pos(m, stx);
    }
    if crate::data::vocab::expr3::inaccessible_q(&e)
        .get()
        .is_some()
    {
        let s = with_mdata_expr(m, delab)?;
        if m.ctx().in_pattern() {
            let info = ref_info(m);
            return Ok(TSyntax::mk(node(
                &info,
                term_kind("inaccessible"),
                vec![atom(&info, ".("), s.raw().clone(), atom(&info, ")")],
            )));
        }
        return Ok(s);
    }
    if crate::data::vocab::expr3::is_lhs_goal_q(&e).get().is_some() {
        return with_mdata_expr(m, |m| with_app_fn(m, |m| with_app_arg(m, delab)));
    }
    with_mdata_options(m, delab)
}

/// Port entries of the mdata delaborator.
pub mod entries16 {
    use super::*;

    /// `reflectDataValue` (private).
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.reflectDataValue"
    )]
    pub fn reflect_data_value(t: lean_types::lean::data::kv_map::DataValue) -> TSyntax {
        TSyntax::mk(super::reflect_data_value(&t))
    }
    /// `delabMData`.
    #[lean_obj::builtin_delab(
        "mdata",
        decl = "Lean.PrettyPrinter.Delaborator.delabMData",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:878"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabMData", boxed)]
    pub fn delab_m_data(m: &mut DelabM<'_>) -> RS {
        super::delab_m_data(m)
    }
}

// ---------------------------------------------------------------------------------------------
// do notation

fn do_expr(info: &SourceInfo, t: Syntax) -> Syntax {
    node(info, term_kind("doExpr"), vec![t])
}

/// `let pat ← ma` (`doLetArrow` over `doPatDecl`).
fn do_let_arrow(info: &SourceInfo, pat: Syntax, ma: Syntax) -> Syntax {
    let empty = || null_node(info, vec![]);
    node(
        info,
        term_kind("doLetArrow"),
        vec![
            atom(info, "let"),
            empty(),
            node(info, term_kind("letConfig"), vec![empty()]),
            node(
                info,
                term_kind("doPatDecl"),
                vec![pat, empty(), atom(info, "←"), do_expr(info, ma), empty()],
            ),
        ],
    )
}

/// `letDecl` of `n : t := v`.
fn do_let_decl(info: &SourceInfo, n: Name, t: Syntax, v: Syntax) -> Syntax {
    let id = slean_init::core_data::init::meta::defs::mk_ident(n)
        .raw()
        .clone();
    node(
        info,
        term_kind("letDecl"),
        vec![node(
            info,
            term_kind("letIdDecl"),
            vec![
                node(info, term_kind("letId"), vec![id]),
                null_node(info, vec![]),
                null_node(
                    info,
                    vec![node(info, term_kind("typeSpec"), vec![atom(info, ":"), t])],
                ),
                atom(info, ":="),
                v,
            ],
        )],
    )
}

/// `delabDoElems.prependAndRec x`.
fn prepend_and_rec(m: &mut DelabM<'_>, x: Syntax) -> Result<Vec<Syntax>, Exception> {
    let mut v = vec![x];
    v.extend(delab_do_elems(m)?);
    Ok(v)
}

/// `delabDoElems`: the `do` elements of a chain of binds and lets.
pub fn delab_do_elems(m: &mut DelabM<'_>) -> Result<Vec<Syntax>, Exception> {
    use crate::pp::delab_basic::{
        delab, descend, get_unused_name, with_app_arg, with_app_fn, with_binding_body_unused_name,
        with_let_decl,
    };
    let e = get_expr(m);
    if crate::data::vocab::expr::is_app_of_arity(&e, &name(&["Bind", "bind"]), Nat::small(6)) {
        let n = crate::data::vocab::expr::get_app_num_args(&e);
        let alpha =
            crate::data::vocab::expr_odb::more_entries::get_arg_bang(&e, &Nat::small(2), &n);
        let ma = with_app_fn(m, |m| with_app_arg(m, delab))?;
        return with_app_arg(m, move |m| {
            let cur = get_expr(m);
            let ExprView::Lam { body, .. } = cur.view() else {
                return crate::pp::delab_basic::entries8::failure(m).map(|_| Vec::new());
            };
            let body = body.clone();
            with_binding_body_unused_name(m, false, &empty_name_set(), move |m, n| {
                let info = ref_info(m);
                let elem = if crate::data::vocab::expr::has_loose_bvars(&body) {
                    do_let_arrow(&info, n.raw().clone(), ma.raw().clone())
                } else if crate::data::vocab::expr::is_const_of(&alpha, &name(&["Unit"]))
                    || crate::data::vocab::expr::is_const_of(&alpha, &name(&["PUnit"]))
                {
                    do_expr(&info, ma.raw().clone())
                } else {
                    let hole = node(&info, term_kind("hole"), vec![atom(&info, "_")]);
                    do_let_arrow(&info, hole, ma.raw().clone())
                };
                prepend_and_rec(m, elem)
            })
        });
    }
    if let ExprView::LetE {
        decl_name,
        r#type,
        value,
        body,
        nondep,
    } = e.view()
    {
        let (n, t, v, b, nondep) = (
            decl_name.clone(),
            r#type.clone(),
            value.clone(),
            body.clone(),
            nondep,
        );
        let n = get_unused_name(m, &n, &b, false, &empty_name_set())?;
        let stx_t = descend(m, t.clone(), 0, delab)?;
        let stx_v = descend(m, v.clone(), 1, delab)?;
        let n2 = n.clone();
        return with_let_decl(m, n, t, v, nondep, move |m, fvar| {
            let b = slean_leanobj::instantiate::instantiate1(&b, &fvar);
            descend(m, b, 2, move |m| {
                let info = ref_info(m);
                let decl = do_let_decl(&info, n2, stx_t.raw().clone(), stx_v.raw().clone());
                let elem = if nondep {
                    node(
                        &info,
                        term_kind("doHave"),
                        vec![
                            atom(&info, "have"),
                            node(
                                &info,
                                term_kind("letConfig"),
                                vec![null_node(&info, vec![])],
                            ),
                            decl,
                        ],
                    )
                } else {
                    node(
                        &info,
                        term_kind("doLet"),
                        vec![
                            atom(&info, "let"),
                            null_node(&info, vec![]),
                            node(
                                &info,
                                term_kind("letConfig"),
                                vec![null_node(&info, vec![])],
                            ),
                            decl,
                        ],
                    )
                };
                prepend_and_rec(m, elem)
            })
        });
    }
    let stx = delab(m)?;
    let info = ref_info(m);
    Ok(vec![do_expr(&info, stx.raw().clone())])
}

/// `delabDo`: a chain of binds as a `do` block.
pub fn delab_do(m: &mut DelabM<'_>) -> RS {
    if opt(m, crate::pp::delab_options::get_pp_explicit)?
        || !opt(m, crate::pp::delab_options::get_pp_notation)?
    {
        return failure(m);
    }
    if !crate::data::vocab::expr::is_app_of_arity(
        &get_expr(m),
        &name(&["Bind", "bind"]),
        Nat::small(6),
    ) {
        return failure(m);
    }
    let elems = delab_do_elems(m)?;
    let info = ref_info(m);
    let items: Vec<Syntax> = elems
        .into_iter()
        .map(|el| {
            node(
                &info,
                term_kind("doSeqItem"),
                vec![el, null_node(&info, vec![])],
            )
        })
        .collect();
    Ok(TSyntax::mk(node(
        &info,
        term_kind("do"),
        vec![
            atom(&info, "do"),
            node(
                &info,
                term_kind("doSeqIndent"),
                vec![null_node(&info, items)],
            ),
        ],
    )))
}

/// Port entries of the `do` delaborator.
pub mod entries17 {
    use super::*;

    /// `delabDoElems`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabDoElems", boxed)]
    pub fn delab_do_elems(m: &mut DelabM<'_>) -> Result<lean_types::List<Syntax>, Exception> {
        Ok(lean_types::List::from_vec(super::delab_do_elems(m)?))
    }
    /// `delabDo`.
    #[lean_obj::builtin_delab(
        "app.Bind.bind",
        decl = "Lean.PrettyPrinter.Delaborator.delabDo",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1474"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabDo", boxed)]
    pub fn delab_do(m: &mut DelabM<'_>) -> RS {
        super::delab_do(m)
    }
}

// ---------------------------------------------------------------------------------------------
// PProd.mk / MProd.mk

/// `delabPProdMkCore mkName`: `⟨a, b⟩`, flattening a nested `⟨…⟩` on the right.
pub fn delab_p_prod_mk_core(m: &mut DelabM<'_>, mk_name: &Name) -> RS {
    use crate::pp::delab_basic::{delab, with_app_arg, with_app_fn};
    if opt(m, crate::pp::delab_options::get_pp_explicit)?
        || !opt(m, crate::pp::delab_options::get_pp_notation)?
    {
        return failure(m);
    }
    if !has_num_args(m, 4) {
        return failure(m);
    }
    let a = with_app_fn(m, |m| with_app_arg(m, delab))?;
    let b = with_app_arg(m, delab)?;
    let ctor = term_kind("anonymousCtor");
    let arg = crate::data::vocab::expr::app_arg_bang(&get_expr(m));
    if crate::data::vocab::expr::is_app_of_arity(&arg, mk_name, Nat::small(4))
        && is_kind(b.raw(), &ctor)
    {
        let xs = syntax_args(
            &syntax_args(b.raw())
                .get(1)
                .cloned()
                .unwrap_or_else(Syntax::missing),
        );
        let info = ref_info(m);
        let mut elems = vec![a.raw().clone(), atom(&info, ",")];
        elems.extend(xs);
        return Ok(TSyntax::mk(node(
            &info,
            ctor,
            vec![atom(&info, "⟨"), null_node(&info, elems), atom(&info, "⟩")],
        )));
    }
    let info = ref_info(m);
    Ok(TSyntax::mk(node(
        &info,
        ctor,
        vec![
            atom(&info, "⟨"),
            null_node(
                &info,
                vec![a.raw().clone(), atom(&info, ","), b.raw().clone()],
            ),
            atom(&info, "⟩"),
        ],
    )))
}

/// Port entries of the `PProd.mk`/`MProd.mk` delaborators.
pub mod entries18 {
    use super::*;

    /// `delabPProdMkCore`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabPProdMkCore", boxed)]
    pub fn delab_p_prod_mk_core(m: &mut DelabM<'_>, mk_name: Name) -> RS {
        super::delab_p_prod_mk_core(m, &mk_name)
    }
    /// `delabPProdMk`.
    #[lean_obj::builtin_delab(
        "app.PProd.mk",
        decl = "Lean.PrettyPrinter.Delaborator.delabPProdMk",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1332"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabPProdMk", boxed)]
    pub fn delab_p_prod_mk(m: &mut DelabM<'_>) -> RS {
        super::delab_p_prod_mk_core(m, &name(&["PProd", "mk"]))
    }
    /// `delabMProdMk`.
    #[lean_obj::builtin_delab(
        "app.MProd.mk",
        decl = "Lean.PrettyPrinter.Delaborator.delabMProdMk",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:1335"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabMProdMk", boxed)]
    pub fn delab_m_prod_mk(m: &mut DelabM<'_>) -> RS {
        super::delab_p_prod_mk_core(m, &name(&["MProd", "mk"]))
    }
}

// ---------------------------------------------------------------------------------------------
// Constants (Builtins.lean: delabConst)

/// `unresolveNameGlobalAvoidingLocals? n₀ (fullNames)` at `DelabM` (src/Lean/ResolveName.lean;
/// the compiled `delabConst`'s specialization): slean-env's port of the generic declaration over
/// `MetaM`'s dictionaries, run at the inner `MetaM` (`DelabM` lifts every class it uses from
/// `MetaM`). One delaboration computes each answer once (`crate::pp::delab_memo`).
fn unresolve_name_global_avoiding_locals_q(
    m: &mut DelabM<'_>,
    n: Name,
    full_names: bool,
) -> Result<lean_types::Option<Name>, Exception> {
    use lean_types::lean::core_m::ColdApi as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    let (env, lctx, opts, ns, open_decls) = {
        let cold = m.inner().inner().ctx().to_cold();
        (
            crate::pp::delab_basic::env(m),
            m.inner().ctx().lctx().clone(),
            cold.options().clone(),
            cold.curr_namespace().clone(),
            cold.open_decls().clone(),
        )
    };
    let objs = [
        env.clone().into_obj(),
        lctx.clone().into_obj(),
        opts.clone().into_obj(),
        ns.clone().into_obj(),
        open_decls.clone().into_obj(),
    ];
    crate::pp::delab_memo::unresolve(objs, &n.clone(), full_names, || {
        match crate::pp::unresolve::unresolve_avoiding_locals(
            &env,
            &opts,
            &ns,
            &open_decls,
            &lctx,
            &n,
            full_names,
        ) {
            Some(answer) => {
                if unresolve_check() {
                    let expected =
                        unresolve_name_global_avoiding_locals_q_uncached(m, n.clone(), full_names)?;
                    let show = |a: &lean_types::Option<Name>| {
                        a.get().map(|a| {
                            slean_init::core_data::init::data::to_string::name::name_to_string(
                                a.clone(),
                                true,
                            )
                            .as_str()
                            .to_owned()
                        })
                    };
                    let name = slean_init::core_data::init::data::to_string::name::name_to_string(
                        n.clone(),
                        true,
                    );
                    assert!(
                        show(&answer) == show(&expected),
                        "SLEAN_DEBUG=pp-unresolve-check: {} (fullNames {full_names}): {:?} vs {:?}",
                        name.as_str(),
                        show(&answer),
                        show(&expected),
                    );
                }
                Ok(answer)
            }
            None => unresolve_name_global_avoiding_locals_q_uncached(m, n, full_names),
        }
    })
}

/// `SLEAN_DEBUG=pp-unresolve-check`: each answer of [`crate::pp::unresolve`] is checked against the one
/// `MetaM` computes (a panic on a difference).
fn unresolve_check() -> bool {
    static CHECK: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *CHECK.get_or_init(|| slean_base::debug("pp-unresolve-check"))
}

fn unresolve_name_global_avoiding_locals_q_uncached(
    m: &mut DelabM<'_>,
    n: Name,
    full_names: bool,
) -> Result<lean_types::Option<Name>, Exception> {
    crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals_q(
        m.inner_mut(),
        &n,
        full_names,
    )
    .map(lean_types::Option::from_option)
}

/// `Name.modifyBase n privateToUserName`.
fn modify_base_private_to_user(n: &Name) -> Name {
    use lean_types::init::prelude::MacroScopesViewApi;
    if slean_init::core_data::init::prelude::name_has_macro_scopes(n) {
        let view = slean_init::core_data::init::prelude::extract_macro_scopes(n.clone());
        let base = crate::core::private_name::private_to_user_name(view.name().clone());
        slean_init::core_data::init::prelude::macro_scopes_view_review(view.with_name(base))
    } else {
        crate::core::private_name::private_to_user_name(n.clone())
    }
}

/// `reservedMacroScope`.
fn reserved_macro_scope() -> Nat {
    Nat::small(0)
}

/// `delabConst`: the shortest name that resolves to the constant (with a delaboration macro scope
/// when none can), its universes under `pp.universes`.
pub fn delab_const(m: &mut DelabM<'_>) -> RS {
    let e = get_expr(m);
    let ExprView::Const { decl_name, us } = e.view() else {
        return delab_panic(m, "Lean.PrettyPrinter.Delaborator.delabConst", 91, 35);
    };
    let (c0, ls) = (decl_name.clone(), us.clone());
    let env = crate::pp::delab_basic::env(m);
    let is_private = crate::core::private_name::is_private_name(&c0);
    let c = if is_private && opt(m, crate::pp::delab_options::get_pp_private_names)? {
        c0.clone()
    } else {
        let full = opt(m, crate::pp::delab_options::get_pp_full_names)?;
        match unresolve_name_global_avoiding_locals_q(m, c0.clone(), full)?.get() {
            Some(c) => c.clone(),
            None => {
                if !crate::env::environment::contains(env.clone(), c0.clone(), true) {
                    let erased = slean_init::core_data::init::prelude::name_erase_macro_scopes(&c0);
                    if is_private
                        && crate::core::modifiers::mk_private_name(
                            &env,
                            crate::core::private_name::private_to_user_name(erased.clone()),
                        ) == erased
                    {
                        modify_base_private_to_user(&c0)
                    } else {
                        c0.clone()
                    }
                } else {
                    let erased = slean_init::core_data::init::prelude::name_erase_macro_scopes(&c0);
                    let c = match crate::core::private_name::private_prefix_q(&erased).get() {
                        Some(p) => match p.view() {
                            lean_types::init::prelude::NameView::Num { pre, i }
                                if *i == Nat::small(0) =>
                            {
                                slean_init::core_data::init::prelude::add_macro_scope(
                                    pre.clone(),
                                    modify_base_private_to_user(&c0),
                                    reserved_macro_scope(),
                                )
                            }
                            _ => c0.clone(),
                        },
                        None => c0.clone(),
                    };
                    slean_init::core_data::init::prelude::add_macro_scope(
                        name(&["_delabConst"]),
                        c,
                        reserved_macro_scope(),
                    )
                }
            }
        }
    };
    let stx = if !lean_types::ListApi::is_nil(&ls)
        && opt(m, crate::pp::delab_options::get_pp_universes)?
    {
        let mut levels = Vec::new();
        for l in ls.iter() {
            levels.push(
                crate::pp::delab_basic::delab_level(m, l.clone(), &Nat::small(0))?
                    .raw()
                    .clone(),
            );
        }
        let info = ref_info(m);
        let sep = slean_init::core_data::init::meta::defs::sep_array_of_elems(
            LString::new(","),
            &LArray::from_vec(levels),
        );
        let elems: Vec<Syntax> = {
            use lean_types::init::prelude::SepArrayApi;
            sep.elems_and_seps().iter().cloned().collect()
        };
        node(
            &info,
            term_kind("explicitUniv"),
            vec![
                slean_init::core_data::init::meta::defs::mk_ident(c)
                    .raw()
                    .clone(),
                atom(&info, ".{"),
                null_node(&info, elems),
                atom(&info, "}"),
            ],
        )
    } else {
        slean_init::core_data::init::meta::defs::mk_ident(c)
            .raw()
            .clone()
    };
    let stx = maybe_add_block_implicit(m, stx)?;
    if opt(m, crate::pp::delab_options::get_pp_tag_app_fns)? {
        crate::pp::delab_basic::annotate_term_info(m, TSyntax::mk(stx))
    } else {
        Ok(TSyntax::mk(stx))
    }
}

/// Port entries of `delabConst`.
pub mod entries19 {
    use super::*;

    /// `delabConst`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabConst", boxed)]
    pub fn delab_const(m: &mut DelabM<'_>) -> RS {
        super::delab_const(m)
    }
}

/// `withRef ref x` at `DelabM`: Core's `ref` replaced (`replaceRef`) while `x` runs.
pub fn with_ref<T>(
    m: &mut DelabM<'_>,
    r: &Syntax,
    x: impl FnOnce(&mut DelabM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    let core_ctx = m.inner().inner().ctx();
    let r2 = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core2 = crate::core::rt::core_m::copy_of(core_ctx).with_ref(r2);
    m.with_inner(
        |meta| meta.map_inner(|core| core.reborrow_with_ctx(&core2)),
        x,
    )
}

/// `withFnRefWhenTagAppFns d`: under `pp.tagAppFns`, `d` with the head constant's syntax as
/// the ref.
pub fn with_fn_ref_when_tag_app_fns(
    m: &mut DelabM<'_>,
    d: impl FnOnce(&mut DelabM<'_>) -> RS,
) -> RS {
    let e = get_expr(m);
    if matches!(
        crate::data::vocab::expr::get_app_fn(&e).view(),
        ExprView::Const { .. }
    ) && opt(m, crate::pp::delab_options::get_pp_tag_app_fns)?
    {
        // `delabConst` itself, not `delab`: no step counted, no proof check of the head
        let head = crate::pp::delab_basic::with_nary_fn(m, delab_const)?;
        with_ref(m, head.raw(), d)
    } else {
        d(m)
    }
}

/// Port entries of `withFnRefWhenTagAppFns`.
pub mod entries20 {
    use super::*;

    /// `withFnRefWhenTagAppFns` (`d` a compiled `Delab` closure).
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.withFnRefWhenTagAppFns", boxed)]
    pub fn with_fn_ref_when_tag_app_fns(m: &mut DelabM<'_>, d: Obj) -> RS {
        super::with_fn_ref_when_tag_app_fns(m, move |m| match lean_obj::closure::Closure::from_obj(
            d,
        )
        .call(m, Vec::new())
        {
            Ok(v) => Ok(TSyntax::from_obj(v)),
            Err(e) => Err(Exception::from_obj(e)),
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Applications (Builtins.lean: withoutParentProjections, stripParentProjections,
// delabAppExplicitCore, delabAppImplicitCore, delabAppCore, delabApp; SubExpr.lean:
// withBoundedAppFnArgs)

/// `AppImplicitArg`: how an argument is delaborated in non-explicit mode.
#[derive(Clone)]
enum AppArg {
    Skip,
    Regular(Syntax),
    Optional(Syntax),
    Named(Syntax),
}

impl AppArg {
    /// `AppImplicitArg.canUnexpand`.
    fn can_unexpand(&self) -> bool {
        !matches!(self, AppArg::Named(_))
    }
    /// `AppImplicitArg.syntax?`.
    fn syntax(&self) -> Option<Syntax> {
        match self {
            AppArg::Skip => None,
            AppArg::Regular(s) | AppArg::Optional(s) | AppArg::Named(s) => Some(s.clone()),
        }
    }
}

fn syntaxes(args: &[AppArg]) -> Vec<Syntax> {
    args.iter().filter_map(AppArg::syntax).collect()
}

/// `Syntax.mkApp fn args`.
fn mk_app(f: TSyntax, args: Vec<Syntax>) -> TSyntax {
    slean_init::core_data::init::meta::defs::syntax_mk_app(f, LArray::from_vec(args).into_obj())
}

fn hole(m: &DelabM<'_>) -> Syntax {
    let info = ref_info(m);
    node(&info, term_kind("hole"), vec![atom(&info, "_")])
}

/// `$obj.$field` (`Term.proj`).
fn proj_node(info: &SourceInfo, obj: Syntax, field: Syntax) -> Syntax {
    node(info, term_kind("proj"), vec![obj, atom(info, "."), field])
}

/// `withBoundedAppFnArgs maxArgs xf xa`: `xf` at the head (up to `maxArgs` arguments in), then
/// `xa` at each argument from the first.
fn with_bounded_app_fn_args<A>(
    m: &mut DelabM<'_>,
    max_args: usize,
    xf: &mut dyn FnMut(&mut DelabM<'_>) -> Result<A, Exception>,
    xa: &mut dyn FnMut(&mut DelabM<'_>, A) -> Result<A, Exception>,
) -> Result<A, Exception> {
    use crate::pp::delab_basic::{with_app_arg, with_app_fn};
    if max_args > 0 && matches!(get_expr(m).view(), ExprView::App { .. }) {
        let acc = with_app_fn(m, |m| with_bounded_app_fn_args(m, max_args - 1, xf, xa))?;
        with_app_arg(m, |m| xa(m, acc))
    } else {
        xf(m)
    }
}

/// `withoutParentProjections explicit d`: `d` below the parent projections of the current
/// expression.
fn without_parent_projections<T>(
    m: &mut DelabM<'_>,
    explicit: bool,
    d: Box<dyn FnOnce(&mut DelabM<'_>) -> Result<T, Exception> + '_>,
) -> Result<T, Exception> {
    let e = get_expr(m);
    let is_parent = lean_obj::except::try_catch(
        m,
        |m| {
            crate::pp::delab_field_notation::parent_proj_q(m.inner_mut(), explicit, &e)
                .map(|p| p.is_some())
        },
        |_, _| Ok(false),
    )?;
    if is_parent {
        crate::pp::delab_basic::with_app_arg(m, move |m| without_parent_projections(m, explicit, d))
    } else {
        d(m)
    }
}

/// `stripParentProjections s`: `x.f` loses the parent projections `f` that the current expression
/// has.
pub fn strip_parent_projections(m: &mut DelabM<'_>, s: Syntax) -> Result<Syntax, Exception> {
    if !is_kind(&s, &term_kind("proj")) {
        return Ok(s);
    }
    let args = syntax_args(&s);
    if args.len() != 3 || !is_kind(&args[2], &name(&["ident"])) {
        return Ok(s);
    }
    let e = get_expr(m);
    let field = lean_obj::except::try_catch(
        m,
        |m| crate::pp::delab_field_notation::parent_proj_q(m.inner_mut(), false, &e),
        |_, _| Ok(None),
    )?;
    match field {
        Some(field)
            if slean_init::core_data::init::meta::defs::tsyntax_get_id(&TSyntax::mk(
                args[2].clone(),
            )) == field =>
        {
            let x = args[0].clone();
            crate::pp::delab_basic::with_app_arg(m, move |m| strip_parent_projections(m, x))
        }
        _ => Ok(s),
    }
}

/// The head of an application, when unexpanders and field notation may apply to it: a constant
/// (behind mdata unless `pp.mdata` shows it) whose universes `pp.universes` does not show.
fn head_allows(
    m: &mut DelabM<'_>,
    num_args: usize,
    explicit_mode: bool,
) -> Result<bool, Exception> {
    crate::pp::delab_basic::with_bounded_app_fn(m, num_args, |m| {
        let e = get_expr(m);
        let c = crate::data::vocab::expr::consume_mdata(&e);
        let ExprView::Const { us, .. } = c.view() else {
            return Ok(false);
        };
        let us_empty = lean_types::ListApi::is_nil(us);
        if crate::data::vocab::expr::is_mdata(&e) && opt(m, crate::pp::delab_options::get_pp_mdata)?
        {
            return Ok(false);
        }
        if explicit_mode {
            // `getPPOption getPPAnalysisBlockImplicit <|> …`: the first alternative never fails
            let b = crate::pp::delab_basic::with_mdatas_options(m, |m| {
                crate::pp::delab_basic::or_else(
                    m,
                    |m| opt(m, crate::pp::delab_options::get_pp_analysis_block_implicit),
                    |m| Ok(!us_empty && opt(m, crate::pp::delab_options::get_pp_universes)?),
                )
            })?;
            Ok(!b)
        } else {
            if us_empty {
                return Ok(true);
            }
            let u = crate::pp::delab_basic::with_mdatas_options(m, |m| {
                opt(m, crate::pp::delab_options::get_pp_universes)
            })?;
            Ok(!u)
        }
    })
}

/// `delabAppExplicitCore fieldNotation numArgs delabHead paramKindsComplete paramKinds` (v4.38).
pub fn delab_app_explicit_core_ex(
    m: &mut DelabM<'_>,
    field_notation: bool,
    num_args: usize,
    delab_head: &mut dyn FnMut(&mut DelabM<'_>, bool) -> RS,
    param_kinds_complete: bool,
    kinds: &[ParamKind],
) -> RS {
    use crate::pp::delab_basic::{annotate_term_info, delab, with_bounded_app_fn};
    use lean_types::lean::pretty_printer::delaborator::builtins::ParamKindApi;
    let e = get_expr(m);
    let f = crate::data::vocab::expr::get_bounded_app_fn(Nat::small(num_args), &e);
    let insert_explicit = needs_explicit_ex(&f, num_args, param_kinds_complete, kinds);
    let field_notation = field_notation
        && !insert_explicit
        && opt(m, crate::pp::delab_options::get_pp_field_notation)?
        && !opt(m, crate::pp::delab_options::get_pp_analysis_no_dot)?
        && head_allows(m, num_args, true)?;
    let field = if field_notation {
        app_field_notation_candidate_q(m)?
    } else {
        None
    };
    let field_idx = field.as_ref().map(|(i, _)| *i);
    let mut xf = |m: &mut DelabM<'_>| {
        Ok((
            delab_head(m, insert_explicit)?,
            0usize,
            Vec::<Syntax>::new(),
        ))
    };
    let mut xa = |m: &mut DelabM<'_>, (fn_stx, k, mut arg_stxs): (TSyntax, usize, Vec<Syntax>)| {
        let is_inst = kinds
            .get(k)
            .is_some_and(|p| p.b_info() == BinderInfo::InstImplicit);
        let arg_stx = if Some(arg_stxs.len()) == field_idx {
            without_parent_projections(m, true, Box::new(delab))?
                .raw()
                .clone()
        } else if opt(m, crate::pp::delab_options::get_pp_analysis_hole)? {
            hole(m)
        } else if is_inst {
            let cond = opt(m, crate::pp::delab_options::get_pp_instance_types)?;
            with_type_ascription(
                m,
                |m| {
                    if opt(m, crate::pp::delab_options::get_pp_instances)? {
                        delab(m)
                    } else {
                        Ok(TSyntax::mk(hole(m)))
                    }
                },
                cond,
            )?
            .raw()
            .clone()
        } else {
            delab(m)?.raw().clone()
        };
        arg_stxs.push(arg_stx);
        Ok((fn_stx, k + 1, arg_stxs))
    };
    let (fn_stx, _, mut arg_stxs) = with_bounded_app_fn_args(m, num_args, &mut xf, &mut xa)?;
    if let Some((idx, field)) = field {
        let obj = arg_stxs.get(idx).cloned().unwrap_or_else(Syntax::missing);
        let info = ref_info(m);
        let id = slean_init::core_data::init::meta::defs::mk_ident(field)
            .raw()
            .clone();
        let mut head = TSyntax::mk(proj_node(&info, obj, id));
        if idx == 0 {
            let h = head.clone();
            head = with_bounded_app_fn(m, num_args.saturating_sub(1), move |m| {
                annotate_term_info(m, h)
            })?;
        }
        if idx < arg_stxs.len() {
            arg_stxs.remove(idx);
        }
        return Ok(mk_app(head, arg_stxs));
    }
    Ok(mk_app(fn_stx, arg_stxs))
}

/// `delabAppImplicitCore.mkNamedArg name`: `(name := e)`.
fn mk_named_arg(m: &mut DelabM<'_>, n: &Name) -> Result<AppArg, Exception> {
    let v = crate::pp::delab_basic::delab(m)?;
    let info = ref_info(m);
    Ok(AppArg::Named(node(
        &info,
        term_kind("namedArgument"),
        vec![
            atom(&info, "("),
            slean_init::core_data::init::meta::defs::mk_ident(n.clone())
                .raw()
                .clone(),
            atom(&info, ":="),
            v.raw().clone(),
            atom(&info, ")"),
        ],
    )))
}

/// `delabAppImplicitCore.mkArg isFieldIdx param`: the current argument.
fn mk_arg(m: &mut DelabM<'_>, is_field_idx: bool, param: &ParamKind) -> Result<AppArg, Exception> {
    use crate::pp::delab_basic::delab;
    use lean_types::lean::pretty_printer::delaborator::builtins::ParamKindApi;
    let arg = get_expr(m);
    if opt(m, crate::pp::delab_options::get_pp_analysis_skip)? {
        return Ok(AppArg::Skip);
    }
    if opt(m, crate::pp::delab_options::get_pp_analysis_hole)? {
        return Ok(AppArg::Regular(hole(m)));
    }
    if opt(m, crate::pp::delab_options::get_pp_analysis_named_arg)? {
        return mk_named_arg(m, param.name());
    }
    if let Some(d) = param.def_val().get() {
        if slean_leanobj::expr_eq::expr_eqv(d, &arg) {
            return Ok(AppArg::Optional(delab(m)?.raw().clone()));
        }
    }
    if is_field_idx || param.b_info() == BinderInfo::Default {
        return Ok(AppArg::Regular(delab(m)?.raw().clone()));
    }
    if *param.name() == name(&["motive"]) {
        let opts = {
            use lean_types::lean::core_m::ColdApi as _;
            m.inner().inner().ctx().to_cold().options().clone()
        };
        if should_show_motive(m.inner_mut(), &arg, &opts)? {
            return mk_named_arg(m, param.name());
        }
    }
    Ok(AppArg::Skip)
}

/// `delabAppImplicitCore.tryUnexpand ref fs stx`: the first unexpander that applies, annotated.
pub fn try_unexpand(
    m: &mut DelabM<'_>,
    r: &Syntax,
    fs: &[Obj],
    stx: &Syntax,
) -> Result<Syntax, Exception> {
    for f in fs {
        let res = lean_obj::closure::Closure::from_obj(f.clone()).apply3(
            stx.clone().into_obj(),
            r.clone().into_obj(),
            Obj::boxed(0),
        );
        // `EStateM.Result.ok stx ()`
        if let Some(c) = res.ctor() {
            if c.tag() == 0 {
                let out = TSyntax::from_obj(c.field(0).clone());
                return Ok(
                    crate::pp::delab_basic::annotate_term_info_unless_annotated(m, out)?
                        .raw()
                        .clone(),
                );
            }
        }
    }
    failure(m).map(|s| s.raw().clone())
}

/// `delabAppImplicitCore.tryAppUnexpanders fnStx args`: an app unexpander on the longest prefix of
/// the arguments it applies to.
fn try_app_unexpanders(m: &mut DelabM<'_>, fn_stx: &TSyntax, args: &[AppArg]) -> RS {
    let head = crate::data::vocab::expr::consume_mdata(&crate::data::vocab::expr::get_app_fn(
        &get_expr(m),
    ));
    let ExprView::Const { decl_name, .. } = head.view() else {
        return delab_panic(
            m,
            "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.delabAppImplicitCore.tryAppUnexpanders",
            458,
            58,
        );
    };
    let c = decl_name.clone();
    let env = crate::pp::delab_basic::env(m);
    let attr =
        crate::lean_globals::lean::pretty_printer::delaborator::basic::APP_UNEXPANDER_ATTRIBUTE
            .get();
    let fs: Vec<Obj> = crate::env::keyed_decls_attribute::get_values(attr, env, &c)
        .iter()
        .cloned()
        .collect();
    if fs.is_empty() {
        return failure(m);
    }
    let max_unexpand = args
        .iter()
        .position(|a| !a.can_unexpand())
        .unwrap_or(args.len());
    let init = syntaxes(&args[..max_unexpand]);
    crate::pp::delab_basic::with_bounded_app_fn(m, args.len() - max_unexpand, |m| {
        unexpand_go(m, fn_stx, &fs, args, max_unexpand, 0, init)
    })
}

/// `tryAppUnexpanders.go i implicitArgs argStxs`.
fn unexpand_go(
    m: &mut DelabM<'_>,
    fn_stx: &TSyntax,
    fs: &[Obj],
    args: &[AppArg],
    i: usize,
    implicit_args: usize,
    mut arg_stxs: Vec<Syntax>,
) -> RS {
    if i == 0 {
        let stx = try_unexpand(m, fn_stx.raw(), fs, fn_stx.raw())?;
        return Ok(mk_app(TSyntax::mk(stx), syntaxes(args)));
    }
    let i2 = i - 1;
    if args.get(i2).and_then(AppArg::syntax).is_some() {
        let app = mk_app(fn_stx.clone(), arg_stxs.clone());
        let attempt = crate::pp::delab_basic::or_else(
            m,
            |m| {
                let stx = try_unexpand(m, fn_stx.raw(), fs, app.raw())?;
                Ok(Some(mk_app(
                    TSyntax::mk(stx),
                    syntaxes(&args[i.min(args.len())..]),
                )))
            },
            |_| Ok(None),
        )?;
        if let Some(stx) = attempt {
            return Ok(stx);
        }
        arg_stxs.pop();
        crate::pp::delab_basic::with_bounded_app_fn(m, implicit_args + 1, |m| {
            unexpand_go(m, fn_stx, fs, args, i2, 0, arg_stxs)
        })
    } else {
        unexpand_go(m, fn_stx, fs, args, i2, implicit_args + 1, arg_stxs)
    }
}

/// `delabAppImplicitCore unexpand numArgs delabHead paramKinds`.
pub fn delab_app_implicit_core(
    m: &mut DelabM<'_>,
    unexpand: bool,
    num_args: usize,
    delab_head: &mut dyn FnMut(&mut DelabM<'_>) -> RS,
    kinds: &[ParamKind],
) -> RS {
    use crate::pp::delab_basic::{annotate_term_info, with_bounded_app_fn, with_nary_arg};
    let unexpand = unexpand && head_allows(m, num_args, false)?;
    let field = if unexpand
        && opt(m, crate::pp::delab_options::get_pp_field_notation)?
        && !opt(m, crate::pp::delab_options::get_pp_analysis_no_dot)?
    {
        app_field_notation_candidate_q(m)?
    } else {
        None
    };
    let field_idx = field.as_ref().map(|(i, _)| *i);
    let mut xf = |m: &mut DelabM<'_>| Ok((delab_head(m)?, Vec::<AppArg>::new()));
    let mut xa = |m: &mut DelabM<'_>, (fn_stx, mut args): (TSyntax, Vec<AppArg>)| {
        let is_field_idx = Some(args.len()) == field_idx;
        let param = kinds.get(args.len()).cloned().unwrap_or_else(|| {
            ParamKind::mk(
                Name::anonymous(),
                BinderInfo::Default,
                lean_types::Option::none(),
                false,
            )
        });
        args.push(mk_arg(m, is_field_idx, &param)?);
        Ok((fn_stx, args))
    };
    let (fn_stx, mut args) = with_bounded_app_fn_args(m, num_args, &mut xf, &mut xa)?;
    while matches!(args.last(), Some(AppArg::Optional(_))) {
        args.pop();
    }
    if unexpand && opt(m, crate::pp::delab_options::get_pp_notation)? {
        let r = crate::pp::delab_basic::or_else(
            m,
            |m| try_app_unexpanders(m, &fn_stx, &args).map(Some),
            |_| Ok(None),
        )?;
        if let Some(stx) = r {
            return Ok(stx);
        }
    }
    if let Some((field_idx, field)) = field {
        if field_idx < args.len() {
            let obj = match &args[field_idx] {
                AppArg::Regular(s) => {
                    let s = s.clone();
                    Some(with_nary_arg(m, field_idx, move |m| {
                        strip_parent_projections(m, s)
                    })?)
                }
                _ => None,
            };
            if let Some(obj) = obj {
                let is_first = args[..field_idx].iter().all(|a| matches!(a, AppArg::Skip));
                let mut args2 = args.clone();
                args2[field_idx] = AppArg::Skip;
                let info = ref_info(m);
                let id = slean_init::core_data::init::meta::defs::mk_ident_from(
                    fn_stx.raw(),
                    field,
                    false,
                )
                .raw()
                .clone();
                let mut head = TSyntax::mk(proj_node(&info, obj, id));
                if is_first {
                    let obj_arity = args2
                        .iter()
                        .position(|a| !matches!(a, AppArg::Skip))
                        .unwrap_or(args2.len());
                    let h = head.clone();
                    head = with_bounded_app_fn(m, num_args.saturating_sub(obj_arity), move |m| {
                        annotate_term_info(m, h)
                    })?;
                }
                return Ok(mk_app(head, syntaxes(&args2)));
            }
        }
    }
    Ok(mk_app(fn_stx, syntaxes(&args)))
}

/// `delabAppCore maxArgs delabHead unexpand`.
pub fn delab_app_core(
    m: &mut DelabM<'_>,
    max_args: usize,
    delab_head: &mut dyn FnMut(&mut DelabM<'_>, bool) -> RS,
    unexpand: bool,
) -> RS {
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
    let tag_app_fn = opt(m, crate::pp::delab_options::get_pp_tag_app_fns)?;
    let mut head2 = |m: &mut DelabM<'_>, insert_explicit: bool| -> RS {
        let r = crate::pp::delab_basic::with_option_at_curr_pos(
            m,
            name(&["pp", "tagAppFns"]),
            DataValue::of_bool(tag_app_fn),
            |m| delab_head(m, insert_explicit).map(|s| s.into_obj()),
        )?;
        Ok(TSyntax::from_obj(r))
    };
    let e = get_expr(m);
    let f = crate::data::vocab::expr::get_bounded_app_fn(Nat::small(max_args), &e);
    let args: Vec<Expr> = crate::data::vocab::expr::get_bounded_app_args(Nat::small(max_args), e)
        .iter()
        .cloned()
        .collect();
    let (complete, kinds) = get_param_kinds_ex(m.inner_mut(), &f, &args)?;
    if !complete || use_app_explicit(m, args.len(), &kinds)? {
        delab_app_explicit_core_ex(
            m,
            unexpand && !tag_app_fn,
            args.len(),
            &mut head2,
            complete,
            &kinds,
        )
    } else {
        delab_app_implicit_core(m, unexpand, args.len(), &mut |m| head2(m, false), &kinds)
    }
}

/// `delabApp`'s head: the constant or fvar (through its mdata options), `@` when it must be explicit.
fn delab_app_fn(m: &mut DelabM<'_>, insert_explicit: bool) -> RS {
    let e = get_expr(m);
    let inner = crate::data::vocab::expr::consume_mdata(&e);
    let hide_mdata = !(crate::data::vocab::expr::is_mdata(&e)
        && opt(m, crate::pp::delab_options::get_pp_mdata)?);
    let stx = if matches!(inner.view(), ExprView::Const { .. }) && hide_mdata {
        crate::pp::delab_basic::with_mdatas_options(m, delab_const)?
    } else if matches!(inner.view(), ExprView::Fvar { .. }) && hide_mdata {
        crate::pp::delab_basic::with_mdatas_options(m, |m| {
            let stx = delab_fvar_core(m)?;
            crate::pp::delab_basic::annotate_term_info_unless_annotated(m, stx)
        })?
    } else {
        crate::pp::delab_basic::delab(m)?
    };
    if insert_explicit {
        Ok(add_block_implicit(m, stx))
    } else {
        Ok(stx)
    }
}

/// `delabApp`: the default application delaborator.
pub fn delab_app(m: &mut DelabM<'_>) -> RS {
    let n = crate::data::vocab::expr::get_app_num_args(&get_expr(m))
        .to_small()
        .unwrap_or(usize::MAX);
    delab_app_core(m, n, &mut delab_app_fn, true)
}

/// Runs a compiled `(insertExplicit : Bool) → Delab` closure.
fn run_head_closure(m: &mut DelabM<'_>, f: &Obj, insert_explicit: bool) -> RS {
    match lean_obj::closure::Closure::from_obj(f.clone())
        .call(m, vec![Obj::boxed(insert_explicit as usize)])
    {
        Ok(v) => Ok(TSyntax::from_obj(v)),
        Err(e) => Err(Exception::from_obj(e)),
    }
}

/// Runs a compiled `Delab` closure.
fn run_delab_closure(m: &mut DelabM<'_>, f: &Obj) -> RS {
    match lean_obj::closure::Closure::from_obj(f.clone()).call(m, Vec::new()) {
        Ok(v) => Ok(TSyntax::from_obj(v)),
        Err(e) => Err(Exception::from_obj(e)),
    }
}

/// Port entries of the application delaborator.
pub mod entries21 {
    use super::*;

    /// `stripParentProjections` (private).
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.stripParentProjections",
        boxed
    )]
    pub fn strip_parent_projections(m: &mut DelabM<'_>, s: TSyntax) -> RS {
        Ok(TSyntax::mk(super::strip_parent_projections(
            m,
            s.raw().clone(),
        )?))
    }
    /// `delabAppExplicitCore`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabAppExplicitCore", boxed)]
    pub fn delab_app_explicit_core(
        m: &mut DelabM<'_>,
        field_notation: bool,
        num_args: Nat,
        delab_head: Obj,
        param_kinds_complete: bool,
        param_kinds: LArray<ParamKind>,
    ) -> RS {
        let kinds: Vec<ParamKind> = param_kinds.iter().cloned().collect();
        let n = num_args.to_small().unwrap_or(usize::MAX);
        super::delab_app_explicit_core_ex(
            m,
            field_notation,
            n,
            &mut |m, b| run_head_closure(m, &delab_head, b),
            param_kinds_complete,
            &kinds,
        )
    }
    /// `delabAppImplicitCore`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabAppImplicitCore", boxed)]
    pub fn delab_app_implicit_core(
        m: &mut DelabM<'_>,
        unexpand: bool,
        num_args: Nat,
        delab_head: Obj,
        param_kinds: LArray<ParamKind>,
    ) -> RS {
        let kinds: Vec<ParamKind> = param_kinds.iter().cloned().collect();
        let n = num_args.to_small().unwrap_or(usize::MAX);
        super::delab_app_implicit_core(
            m,
            unexpand,
            n,
            &mut |m| run_delab_closure(m, &delab_head),
            &kinds,
        )
    }
    /// `delabAppCore`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabAppCore", boxed)]
    pub fn delab_app_core(
        m: &mut DelabM<'_>,
        max_args: Nat,
        delab_head: Obj,
        unexpand: bool,
    ) -> RS {
        let n = max_args.to_small().unwrap_or(usize::MAX);
        super::delab_app_core(
            m,
            n,
            &mut |m, b| run_head_closure(m, &delab_head, b),
            unexpand,
        )
    }
    /// `delabApp`.
    #[lean_obj::builtin_delab(
        "app",
        decl = "Lean.PrettyPrinter.Delaborator.delabApp",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:532"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabApp", boxed)]
    pub fn delab_app(m: &mut DelabM<'_>) -> RS {
        super::delab_app(m)
    }
}

// ---------------------------------------------------------------------------------------------
// Structure instances (Builtins.lean: collectStructFields, delabStructureInstance)

static N_ID_FN: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    lean_obj::Shared::new(crate::core::rt::names::name(&["id"])).into_inner()
});

/// `instantiateStructDefaultValueFn? defaultFn levels? params fieldVal?` at `DelabM`
/// (src/Lean/Meta/Structure.lean; the compiled `collectStructFields`' specialization): the
/// default-value function instantiated at `levels?` (fresh universe metavariables when none, the
/// parameters' types then unified), applied to `params`, then to each field value `fieldVal?`
/// (a `DelabM` action) gives (`none` when one is missing or ill-typed), its `id` marker dropped;
/// `some (usedFields, value)` as a Lean object.
fn instantiate_struct_default_value_fn_q(
    m: &mut DelabM<'_>,
    default_fn: Name,
    levels: lean_types::Option<lean_types::List<Level>>,
    params: &LArray<Expr>,
    field_val: Obj,
) -> Result<Obj, Exception> {
    use lean_types::lean::expr::ExprView;
    use slean_rt::containers::TreeSetExt as _;
    let none = || Ok(lean_types::Option::<Obj>::none().into_obj());
    let cinfo = crate::core::rt::monad_env::get_const_info(m.inner_mut(), default_fn)?;
    let us = match levels.get() {
        Some(us) => us.clone(),
        None => crate::meta::meta_basic::exports::mk_fresh_level_mvars_for(m.inner_mut(), &cinfo)?,
    };
    let n_params = crate::data::vocab::declaration::level_params(&cinfo)
        .iter()
        .count();
    if us.iter().count() != n_params {
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &LString::new("Lean.Meta.Structure"),
            &LString::new("Lean.Meta.instantiateStructDefaultValueFn?"),
            lean_obj::Nat::from_u64(202),
            lean_obj::Nat::from_u64(2),
            &LString::new("assertion violation: us.length == cinfo.levelParams.length\n  "),
        );
        // `assert!`'s `panic!` returns `DelabM`'s default: `throw default`
        lean_types::externs::init::prelude::panic_core::<Obj>(
            &lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0)),
            msg,
        );
        // `Inhabited` is a one-field structure: its default
        return Err(Exception::from_obj(
            crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                .get()
                .clone()
                .into_obj(),
        ));
    }
    let mut val = crate::env::core_m_ops::instantiate_value_level_params(
        m.inner_mut().inner_mut(),
        &cinfo,
        us,
        false,
    )?;
    for param in params.iter() {
        let ExprView::Lam {
            binder_type, body, ..
        } = val.view()
        else {
            return none();
        };
        let (t, b) = (binder_type.clone(), body.clone());
        // without levels, unification solves the universe metavariables
        if levels.get().is_none() {
            let pty =
                crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), param.clone())?;
            if !crate::meta::meta_basic::exports::is_expr_def_eq(m.inner_mut(), pty, t)? {
                return none();
            }
        }
        val = slean_leanobj::instantiate::instantiate1(&b, param);
    }
    // `go? {} val`
    let mut used = lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::empty();
    loop {
        match val.view() {
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                ..
            } => {
                let (n, d, b) = (binder_name.clone(), binder_type.clone(), body.clone());
                let r = lean_obj::closure::Closure::cast_ref(&field_val)
                    .call(m, vec![n.clone().into_obj()])
                    .map_err(Exception::from_obj)?;
                let Some(v) = lean_types::Option::<Expr>::from_obj(r).get().cloned() else {
                    return none();
                };
                let vty =
                    crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), v.clone())?;
                if !crate::meta::meta_basic::exports::is_expr_def_eq(m.inner_mut(), vty, d)? {
                    return none();
                }
                used = used.insert(slean_rt::containers::name::quick_cmp, n);
                val = slean_leanobj::instantiate::instantiate1(&b, &v);
            }
            _ => {
                // `let_expr id _ a := e | return some (usedFields, e)`
                let c = crate::data::vocab::expr2::cleanup_annotations(val.clone());
                let mut result = val.clone();
                if let ExprView::App { arg, .. } = c.view() {
                    let f = crate::data::vocab::expr::app_fn_cleanup(c.clone());
                    if matches!(f.view(), ExprView::App { .. })
                        && crate::data::vocab::expr::is_const_of(
                            &crate::data::vocab::expr::app_fn_cleanup(f.clone()),
                            N_ID_FN.get(),
                        )
                    {
                        result = arg.clone();
                    }
                }
                let pair = lean_types::Prod::<Obj, Expr>::new(used.into_obj(), result);
                return Ok(lean_types::Option::some(pair.into_obj()).into_obj());
            }
        }
    }
}

/// `withNewMCtxDepth x` at `DelabM` (`withNewMCtxDepthImp false`): the metavariable context one
/// depth deeper, restored afterwards.
fn with_new_mctx_depth<T>(
    m: &mut DelabM<'_>,
    x: impl FnOnce(&mut DelabM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use lean_types::lean::meta::basic::StateApi as _;
    let (saved_mctx, saved_postponed) = m
        .inner()
        .with_state(|s| (s.mctx().clone(), s.postponed().clone()));
    m.inner_mut().state().update(|s| {
        let mctx = s.mctx().clone();
        s.with_mctx(crate::meta::imports::metavar_context_inc_depth(mctx, false))
            .with_postponed(crate::core::rt::imports::persistent_array_empty())
    });
    let r = x(m);
    m.inner_mut()
        .state()
        .update(|s| s.with_mctx(saved_mctx).with_postponed(saved_postponed));
    r
}

fn field_value(values: &[(Name, Expr)], n: &Name) -> Option<Expr> {
    values.iter().find(|(k, _)| k == n).map(|(_, v)| v.clone())
}

fn insert_field_value(values: &mut Vec<(Name, Expr)>, n: Name, v: Expr) {
    match values.iter_mut().find(|(k, _)| *k == n) {
        Some(slot) => slot.1 = v,
        None => values.push((n, v)),
    }
}

/// `$fieldId:ident := $value` (`Term.structInstField`).
fn struct_inst_field(info: &SourceInfo, field_id: Syntax, value: Syntax) -> Syntax {
    let empty = || null_node(info, vec![]);
    node(
        info,
        term_kind("structInstField"),
        vec![
            node(info, term_kind("structInstLVal"), vec![field_id, empty()]),
            null_node(
                info,
                vec![
                    empty(),
                    empty(),
                    node(
                        info,
                        term_kind("structInstFieldDef"),
                        vec![atom(info, ":="), empty(), value],
                    ),
                ],
            ),
        ],
    )
}

/// `collectStructFields structName levels params fields fieldValues s`: the fields of the
/// constructor application `s`, flattening subobjects and omitting fields at their default
/// values, as `pp.structureInstances.flatten` and `pp.structureInstances.defaults` say.
fn collect_struct_fields(
    m: &mut DelabM<'_>,
    struct_name: &Name,
    levels: &lean_types::List<Level>,
    params: &LArray<Expr>,
    fields: Vec<Syntax>,
    field_values: Vec<(Name, Expr)>,
    s: &lean_types::lean::declaration::ConstructorVal,
) -> Result<(Vec<(Name, Expr)>, Vec<Syntax>), Exception> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::declaration::ConstructorValApi;
    use lean_types::lean::structure::StructureFieldInfoApi;
    let env = crate::pp::delab_basic::env(m);
    let induct = s.induct().clone();
    let field_names: Vec<Name> =
        crate::env::structure::get_structure_fields(env.clone(), induct.clone())
            .iter()
            .cloned()
            .collect();
    let num_fields = s.num_fields().to_small().unwrap_or(usize::MAX);
    let mut init = Some((0usize, field_values, fields));
    let mut xf = |_: &mut DelabM<'_>| Ok(init.take().unwrap_or_default());
    let mut xa = |m: &mut DelabM<'_>,
                  (i, mut fv, mut fs): (usize, Vec<(Name, Expr)>, Vec<Syntax>)| {
        let field_name = field_names.get(i).cloned().unwrap_or_else(Name::anonymous);
        let env = crate::pp::delab_basic::env(m);
        let Some(field_info) = crate::env::structure::get_field_info_q(
            env.clone(),
            induct.clone(),
            field_name.clone(),
        )
        .get()
        .cloned() else {
            return crate::pp::delab_basic::entries8::failure(m).map(|_| (i, fv, fs));
        };
        let e = get_expr(m);
        insert_field_value(&mut fv, field_name.clone(), e.clone());
        if let Some(parent) = field_info.subobject_q().get() {
            if opt(
                m,
                crate::pp::delab_options::get_pp_structure_instances_flatten,
            )? {
                if let Some(s2) =
                    crate::meta::dec_level::exports::is_constructor_app_q(m.inner_mut(), e.clone())?
                        .get()
                {
                    if s2.induct() == parent {
                        let s2 = s2.clone();
                        let (fv2, fs2) =
                            collect_struct_fields(m, struct_name, levels, params, fs, fv, &s2)?;
                        return Ok((i + 1, fv2, fs2));
                    }
                }
            }
        }
        let in_pattern = m.ctx().in_pattern();
        if !(in_pattern
            || opt(
                m,
                crate::pp::delab_options::get_pp_structure_instances_defaults,
            )?)
        {
            let def_fn = crate::env::structure::get_effective_default_fn_for_field_q(
                env.clone(),
                struct_name.clone(),
                field_name.clone(),
            );
            if let Some(def_fn) = def_fn.get() {
                let values = fv.clone();
                // `values` holds Lean values; the default-value function applies `lookup`
                // synchronously on this thread, so a thread-local closure (spec 003 FR13).
                let lookup = lean_obj::closure::Closure::from_monadic_fn_local::<
                    lean_types::monad::DelabFamily,
                >(1, move |_m, args| {
                    let n = Name::from_obj(args[0].clone());
                    let v = match field_value(&values, &n) {
                        Some(v) => lean_types::Option::some(v),
                        None => lean_types::Option::none(),
                    };
                    Ok(v.into_obj())
                });
                let r = with_new_mctx_depth(m, |m| {
                    instantiate_struct_default_value_fn_q(
                        m,
                        def_fn.clone(),
                        lean_types::Option::some(levels.clone()),
                        params,
                        lookup.into_obj(),
                    )
                })?;
                // `some (_, defValue)`
                let def_value = r
                    .ctor()
                    .map(|c| c.field(0).clone())
                    .and_then(|p| p.ctor().map(|c| Expr::from_obj(c.field(1).clone())));
                if let Some(def_value) = def_value {
                    let cur = get_expr(m);
                    let eq = m.inner_mut().with_reducible(|mm| {
                        mm.with_new_mctx_depth(false, |mm| mm.is_def_eq(def_value, cur))
                    })?;
                    if eq {
                        return Ok((i + 1, fv, fs));
                    }
                }
            }
        }
        let value = if opt(m, crate::pp::delab_options::get_pp_analysis_hole)? {
            hole(m)
        } else {
            crate::pp::delab_basic::delab(m)?.raw().clone()
        };
        let field_pos = crate::pp::delab_basic::next_extra_pos(m);
        let field_id = crate::pp::delab_basic::annotate_pos(
            &field_pos,
            slean_init::core_data::init::meta::defs::mk_ident(field_name.clone()).raw(),
        );
        let cur = get_expr(m);
        crate::pp::delab_basic::add_field_info(
            m,
            field_pos,
            field_info.proj_fn().clone(),
            field_name,
            field_id.clone(),
            cur,
        );
        let info = ref_info(m);
        fs.push(struct_inst_field(&info, field_id, value));
        Ok((i + 1, fv, fs))
    };
    let (_, fv, fs) = with_bounded_app_fn_args(m, num_fields, &mut xf, &mut xa)?;
    Ok((fv, fs))
}

/// `delabStructureInstance`: a structure constructor application as `{ x := a, … }`, or as
/// `⟨a, …⟩` for a type with `@[pp_using_anonymous_constructor]`.
pub fn delab_structure_instance(m: &mut DelabM<'_>) -> RS {
    use crate::meta::basic::MetaOps;
    use crate::pp::delab_basic::{delab, with_app_fn, with_type};
    use lean_types::lean::declaration::{ConstantValApi, ConstructorValApi};
    let env = crate::pp::delab_basic::env(m);
    let e = get_expr(m);
    let Some(s) = crate::meta::dec_level::exports::is_constructor_app_q(m.inner_mut(), e.clone())?
        .get()
        .cloned()
    else {
        return failure(m);
    };
    let induct = s.induct().clone();
    if !crate::env::structure::is_structure(env.clone(), induct.clone()) {
        return failure(m);
    }
    if !opt(m, crate::pp::delab_options::get_pp_structure_instances)? {
        return failure(m);
    }
    let attr =
        crate::lean_globals::lean::pretty_printer::delaborator::basic::APP_UNEXPANDER_ATTRIBUTE
            .get();
    let cval = s.to_constant_val().clone();
    if !lean_types::ListApi::is_nil(&crate::env::keyed_decls_attribute::get_values(
        attr,
        env.clone(),
        cval.name(),
    )) {
        return failure(m);
    }
    if !lean_types::ListApi::is_nil(cval.level_params())
        && with_app_fn(m, |m| opt(m, crate::pp::delab_options::get_pp_universes))?
    {
        return failure(m);
    }
    let explicit = opt(m, crate::pp::delab_options::get_pp_explicit)?;
    let num_params = s.num_params().to_small().unwrap_or(usize::MAX);
    if explicit && num_params != 0 {
        return failure(m);
    }
    {
        let mut xf = |_: &mut DelabM<'_>| Ok(());
        let mut xa = |m: &mut DelabM<'_>, (): ()| {
            if opt(m, crate::pp::delab_options::get_pp_analysis_named_arg)? {
                return crate::pp::delab_basic::entries8::failure(m).map(|_| ());
            }
            Ok(())
        };
        with_bounded_app_fn_args(m, usize::MAX, &mut xf, &mut xa)?;
    }
    let num_fields = s.num_fields().to_small().unwrap_or(usize::MAX);
    if crate::env::pp_attributes::has_pp_using_anonymous_constructor_attribute(
        env.clone(),
        induct.clone(),
    ) {
        let ty = cval.r#type().clone();
        let bis: Vec<BinderInfo> = m.inner_mut().forall_telescope(ty, false, |mm, xs, _| {
            let mut v = Vec::with_capacity(xs.len());
            for x in xs {
                let id = crate::data::vocab::expr::fvar_id_bang(x);
                v.push(BinderInfo::from_repr(
                    crate::meta::meta_basic::exports::fvar_id_get_binder_info(mm, id)?,
                ));
            }
            Ok(v)
        })?;
        if explicit
            && !bis
                .iter()
                .skip(num_params)
                .all(|b| *b == BinderInfo::Default)
        {
            return failure(m);
        }
        let mut xf = |_: &mut DelabM<'_>| Ok((0usize, Vec::<Syntax>::new()));
        let mut xa = |m: &mut DelabM<'_>, (i, mut args): (usize, Vec<Syntax>)| {
            if opt(m, crate::pp::delab_options::get_pp_analysis_hole)? {
                args.push(hole(m));
            } else if bis
                .get(num_params + i)
                .copied()
                .unwrap_or(BinderInfo::Default)
                == BinderInfo::Default
            {
                args.push(delab(m)?.raw().clone());
            }
            Ok((i + 1, args))
        };
        let (_, args) = with_bounded_app_fn_args(m, num_fields, &mut xf, &mut xa)?;
        let cond = with_type(m, |m| {
            opt(m, crate::pp::delab_options::get_pp_structure_instance_type)
        })?;
        return with_type_ascription(
            m,
            move |m| {
                with_fn_ref_when_tag_app_fns(m, move |m| {
                    let info = ref_info(m);
                    // `$[$args],*` separates with `mkAtom ","` (no source information)
                    let sep = atom(&none_info(), ",");
                    let elems: Vec<Syntax> = slean_init::core_data::init::meta::defs::mk_sep_array(
                        &LArray::from_vec(args),
                        sep,
                    )
                    .iter()
                    .cloned()
                    .collect();
                    Ok(TSyntax::mk(node(
                        &info,
                        term_kind("anonymousCtor"),
                        vec![atom(&info, "⟨"), null_node(&info, elems), atom(&info, "⟩")],
                    )))
                })
            },
            cond,
        );
    }
    let head = crate::data::vocab::expr::get_app_fn(&get_expr(m));
    let ExprView::Const { us: levels, .. } = head.view() else {
        return failure(m);
    };
    let levels = levels.clone();
    let all_args = crate::data::vocab::expr::get_app_args(get_expr(m));
    let params = LArray::from_vec(
        all_args
            .iter()
            .take(num_params)
            .cloned()
            .collect::<Vec<Expr>>(),
    );
    let (_, fields) =
        collect_struct_fields(m, &induct, &levels, &params, Vec::new(), Vec::new(), &s)?;
    let ty_stx = with_type(m, |m| {
        if opt(m, crate::pp::delab_options::get_pp_structure_instance_type)? {
            Ok(Some(delab(m)?))
        } else {
            Ok(None)
        }
    })?;
    with_fn_ref_when_tag_app_fns(m, move |m| {
        let info = ref_info(m);
        let sep = slean_init::core_data::init::meta::defs::sep_array_of_elems(
            LString::new(","),
            &LArray::from_vec(fields),
        );
        let elems: Vec<Syntax> = {
            use lean_types::init::prelude::SepArrayApi;
            sep.elems_and_seps().iter().cloned().collect()
        };
        let ty = match ty_stx {
            Some(t) => vec![atom(&info, ":"), t.raw().clone()],
            None => Vec::new(),
        };
        Ok(TSyntax::mk(node(
            &info,
            term_kind("structInst"),
            vec![
                atom(&info, "{"),
                null_node(&info, vec![]),
                node(
                    &info,
                    term_kind("structInstFields"),
                    vec![null_node(&info, elems)],
                ),
                node(
                    &info,
                    term_kind("optEllipsis"),
                    vec![null_node(&info, vec![])],
                ),
                null_node(&info, ty),
                atom(&info, "}"),
            ],
        )))
    })
}

/// Port entries of the structure instance delaborator.
pub mod entries22 {
    use super::*;

    /// `delabStructureInstance`.
    #[lean_obj::builtin_delab(
        "app",
        decl = "Lean.PrettyPrinter.Delaborator.delabStructureInstance",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:639"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabStructureInstance", boxed)]
    pub fn delab_structure_instance(m: &mut DelabM<'_>) -> RS {
        super::delab_structure_instance(m)
    }
}

// ---------------------------------------------------------------------------------------------
// Signatures (Builtins.lean: delabForallParamsWithSignature, delabForallWithSignature,
// delabConstWithSignature)

/// `withOptions f x` at `DelabM` (CoreM's `MonadWithOptions`): `withOptionsUnrestricted`, or the
/// options unchanged (after `reportViolation`'s panic) inside a computation recording its
/// dependencies.
pub fn with_options<T>(
    m: &mut DelabM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
    x: impl FnOnce(&mut DelabM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::core_m::ColdApi as _;
    let core_ctx = m.inner().inner().ctx();
    let old = core_ctx.to_cold().options().clone();
    let options = if core_ctx.is_recording_deps() {
        crate::env::globals::core_report_violation(old)
    } else {
        f(old)
    };
    let flags = crate::core::rt::imports::option_flags_of_options(&options);
    let diag = flags & crate::core::rt::core_m::OPTION_FLAG_DIAG != 0;
    let env = m.inner().inner().env();
    if crate::core::rt::imports::kernel_is_diagnostics_enabled(&env) != diag {
        m.inner_mut()
            .inner_mut()
            .modify_env(|env| crate::core::rt::imports::kernel_enable_diag(env, diag));
    }
    let (rec_name, rec_default) = crate::core::rt::imports::max_rec_depth_option();
    let max_rec_depth = crate::core::rt::options::get_nat(&options, &rec_name, rec_default);
    let core_ctx = m.inner().inner().ctx();
    let cold = core_ctx
        .to_cold()
        .clone()
        .with_options(options)
        .with_max_rec_depth(Nat::small(max_rec_depth));
    let core2 = lean_types::lean::core_m::ContextApi::with_option_flags(
        crate::core::rt::core_m::copy_of(core_ctx).with_to_cold(cold),
        flags,
    );
    m.with_inner(
        |meta| meta.map_inner(|core| core.reborrow_with_ctx(&core2)),
        x,
    )
}

fn set_bool_option(
    opts: lean_types::lean::data::options::Options,
    n: Name,
    v: bool,
) -> lean_types::lean::data::options::Options {
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
    crate::data::data::options::insert(opts, n, DataValue::of_bool(v))
}

/// `withFreshMacroScope <| MonadQuotation.addMacroScope n` over Core's state and context.
fn fresh_macro_scoped(
    core_ctx: &lean_types::lean::core_m::Context,
    next: &mut Nat,
    n: Name,
) -> Name {
    use lean_types::lean::core_m::ColdApi as _;
    let fresh = next.clone();
    *next = fresh.add(&Nat::small(1));
    slean_init::core_data::init::prelude::add_macro_scope(
        core_ctx.to_cold().quot_context().clone(),
        n,
        fresh,
    )
}

fn delab_fresh_macro_scoped(m: &mut DelabM<'_>, n: Name) -> Name {
    use lean_types::lean::core_m::StateApi as _;
    let mut next = m
        .inner()
        .inner()
        .with_state(|s| s.next_macro_scope().clone());
    let r = fresh_macro_scoped(m.inner().inner().ctx(), &mut next, n);
    m.inner_mut()
        .inner_mut()
        .state()
        .update(|s| s.with_next_macro_scope(next));
    r
}

/// `delabForallParamsWithSignature.delabTy`: the delaborated type with `pp.piBinderTypes` on.
fn delab_ty(m: &mut DelabM<'_>) -> RS {
    with_options(
        m,
        |o| set_bool_option(o, name(&["pp", "piBinderTypes"]), true),
        crate::pp::delab_basic::delab,
    )
}

/// `delabForallParamsWithSignature.shouldGroupWithNext bindingNames e e'`.
fn sig_should_group_with_next(binding_names: &NameSet, e: &Expr, e2: &Expr) -> bool {
    use slean_rt::containers::TreeSetExt;
    let ExprView::ForallE {
        binder_name: n2,
        binder_type: d2,
        binder_info: i2,
        ..
    } = e2.view()
    else {
        return false;
    };
    let ExprView::ForallE {
        binder_type: d1,
        binder_info: i1,
        ..
    } = e.view()
    else {
        return false;
    };
    (!crate::data::vocab::expr::is_arrow(e2)
        || !(slean_init::core_data::init::prelude::name_has_macro_scopes(n2)
            || binding_names.contains(
                |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b),
                n2,
            )))
        && i1 == i2
        && slean_leanobj::expr_eq::expr_eqv(d1, d2)
        && i2 != BinderInfo::InstImplicit
}

type SigK<'k, T = TSyntax> =
    dyn FnMut(&mut DelabM<'_>, Vec<Syntax>, TSyntax) -> Result<T, Exception> + 'k;

type OptionsPerPos = lean_types::lean_std::data::tree_map::basic::TreeMap<
    Nat,
    lean_types::lean::data::options::Options,
>;

/// `delabForallParamsWithSignature.processSpine opts subExpr`: the rest of the type with its
/// binders renamed apart and `pp.piPreserveNames`/`pp.piBinderNames` set along the spine.
fn process_spine(
    m: &mut lean_types::monad::MetaM<'_>,
    opts: OptionsPerPos,
    e: Expr,
    pos: Nat,
) -> Result<(OptionsPerPos, Expr), Exception> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    else {
        return Ok((opts, e));
    };
    let (n, t, b, bi) = (
        binder_name.clone(),
        binder_type.clone(),
        body.clone(),
        binder_info,
    );
    let used = crate::data::vocab::local_context::uses_user_name(m.lctx(), &n);
    m.with_local_decl(n.clone(), bi, t.clone(), |m, fvar| {
        let b1 = slean_leanobj::instantiate::instantiate1(&b, &fvar);
        let (opts, b2) = process_spine(m, opts, b1, pos.mul(&Nat::small(4)).add(&Nat::small(1)))?;
        let b2 = slean_leanobj::abstract_::abstract_(&b2, &LArray::from_vec(vec![fvar.clone()]));
        let insert_at = |o: OptionsPerPos, k: Name| {
            crate::pp::delab_consts::options_per_pos_insert_at(
                o,
                pos.clone(),
                k,
                DataValue::of_bool(true),
            )
        };
        let opts = insert_at(opts, name(&["pp", "piPreserveNames"]));
        if slean_init::core_data::init::prelude::name_has_macro_scopes(&n) {
            Ok((opts, Expr::forall_e(n, t, b2, bi)))
        } else if !used {
            let opts = insert_at(opts, name(&["pp", "piBinderNames"]));
            Ok((opts, Expr::forall_e(n, t, b2, bi)))
        } else {
            use lean_types::lean::core_m::StateApi as _;
            let mut next = m.inner().with_state(|s| s.next_macro_scope().clone());
            let n2 = fresh_macro_scoped(m.inner().ctx(), &mut next, n);
            m.inner_mut()
                .state()
                .update(|s| s.with_next_macro_scope(next));
            Ok((opts, Expr::forall_e(n2, t, b2, bi)))
        }
    })
}

/// `delabForallParamsWithSignature.delabParams bindingNames groups`.
fn delab_params<T: lean_obj::Value>(
    m: &mut DelabM<'_>,
    binding_names: NameSet,
    mut groups: Vec<Syntax>,
    k: &mut SigK<'_, T>,
) -> Result<T, Exception> {
    use crate::pp::delab_basic::{with_binding_body, with_binding_domain};
    use lean_types::lean::pretty_printer::delaborator::basic::ContextApi as _;
    use lean_types::lean::sub_expr::{SubExpr, SubExprApi};
    use slean_rt::containers::TreeSetExt;
    let e = get_expr(m);
    if let ExprView::ForallE {
        binder_name,
        binder_info: BinderInfo::InstImplicit,
        ..
    } = e.view()
    {
        if slean_init::core_data::init::prelude::name_has_macro_scopes(binder_name) {
            let bn = binder_name.clone();
            let group = with_binding_domain(m, |m| {
                let ty = delab_ty(m)?;
                let info = ref_info(m);
                Ok(node(
                    &info,
                    term_kind("instBinder"),
                    vec![
                        atom(&info, "["),
                        null_node(&info, vec![]),
                        ty.raw().clone(),
                        atom(&info, "]"),
                    ],
                ))
            })?;
            groups.push(group);
            return with_binding_body(m, bn, move |m| delab_params(m, binding_names, groups, k));
        }
    }
    if let ExprView::ForallE { binder_name, .. } = e.view() {
        let fresh = !slean_init::core_data::init::prelude::name_has_macro_scopes(binder_name)
            && !binding_names.contains(
                |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b),
                binder_name,
            );
        if !crate::data::vocab::expr::is_arrow(&e) || fresh {
            return delab_params_aux(m, binding_names, groups, Vec::new(), k);
        }
    }
    let pos = crate::pp::delab_basic::get_pos(m);
    let empty: OptionsPerPos = {
        use slean_rt::containers::TreeMapExt;
        lean_types::lean_std::data::tree_map::basic::TreeMap::empty()
    };
    let (opts2, e2) = process_spine(m.inner_mut(), empty, e, pos)?;
    let sub = m.ctx().sub_expr().clone();
    let ctx2 = m
        .ctx()
        .clone()
        .with_options_per_pos(opts2)
        .with_sub_expr(SubExpr::mk(e2, sub.pos().clone()));
    m.with_ctx(&ctx2, |m| {
        let ty = delab_ty(m)?;
        k(m, groups, ty)
    })
}

/// `delabForallParamsWithSignature.delabParamsAux bindingNames groups curIds`.
fn delab_params_aux<T: lean_obj::Value>(
    m: &mut DelabM<'_>,
    binding_names: NameSet,
    groups: Vec<Syntax>,
    cur_ids: Vec<Syntax>,
    k: &mut SigK<'_, T>,
) -> Result<T, Exception> {
    use crate::pp::delab_basic::{
        mk_annotated_ident, with_app_arg, with_app_fn, with_binding_body_prime, with_binding_domain,
    };
    use slean_rt::containers::TreeSetExt;
    let e = get_expr(m);
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    else {
        return delab_panic_t(
            m,
            "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.delabForallParamsWithSignature.delabParamsAux",
            1592,
            42,
            "unreachable code has been reached",
        );
    };
    let (n, d, e2, i) = (
        binder_name.clone(),
        binder_type.clone(),
        body.clone(),
        binder_info,
    );
    let cmp = |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b);
    let n = if binding_names.contains(cmp, &n) {
        delab_fresh_macro_scoped(m, n)
    } else {
        n
    };
    let binding_names =
        crate::data::data::name_map::basic::name_set_insert(binding_names, n.clone());
    if sig_should_group_with_next(&binding_names, &e, &e2) {
        let n2 = n.clone();
        return with_binding_body_prime(
            m,
            n,
            move |m, fvar| mk_annotated_ident(m, n2, fvar),
            move |m, stx_n| {
                let mut ids = cur_ids;
                ids.push(stx_n.raw().clone());
                delab_params_aux(m, binding_names, groups, ids, k)
            },
        );
    }
    // `mkGroup`: the binder type is delaborated outside the binder, the group built inside it
    enum Group {
        Implicit(Syntax),
        StrictImplicit(Syntax),
        Inst(Syntax),
        Default(Syntax, Option<Syntax>),
        Tactic(Syntax, Syntax),
        Plain(Syntax),
    }
    let group = with_binding_domain(m, |m| {
        Ok(match i {
            BinderInfo::Implicit => Group::Implicit(delab_ty(m)?.raw().clone()),
            BinderInfo::StrictImplicit => Group::StrictImplicit(delab_ty(m)?.raw().clone()),
            BinderInfo::InstImplicit => Group::Inst(delab_ty(m)?.raw().clone()),
            _ => {
                if crate::data::vocab::expr2::is_opt_param(&d) {
                    let ty = with_app_fn(m, |m| with_app_arg(m, delab_ty))?;
                    let val = with_app_arg(m, delab_ty)?;
                    Group::Default(ty.raw().clone(), Some(val.raw().clone()))
                } else if let Some(tactic_decl) =
                    crate::data::vocab::expr2::get_auto_param_tactic_q(&d)
                        .get()
                        .and_then(|t| match t.view() {
                            ExprView::Const { decl_name, .. } => Some(decl_name.clone()),
                            _ => None,
                        })
                {
                    let ty = with_app_fn(m, |m| with_app_arg(m, delab_ty))?;
                    let env = crate::pp::delab_basic::env(m);
                    let opts = {
                        use lean_types::lean::core_m::ColdApi as _;
                        m.inner().inner().ctx().to_cold().options().clone()
                    };
                    let r = eval_syntax_constant(env, &opts, tactic_decl);
                    let tac = of_except_delab_params_aux(m, r)?;
                    Group::Tactic(ty.raw().clone(), tac)
                } else {
                    Group::Plain(delab_ty(m)?.raw().clone())
                }
            }
        })
    })?;
    let n2 = n.clone();
    with_binding_body_prime(
        m,
        n,
        move |m, fvar| mk_annotated_ident(m, n2, fvar),
        move |m, stx_n| {
            let mut ids = cur_ids;
            ids.push(stx_n.raw().clone());
            let info = ref_info(m);
            let names = || null_node(&info, ids.clone());
            let type_spec = |t: &Syntax| null_node(&info, vec![atom(&info, ":"), t.clone()]);
            let explicit = |t: &Syntax, default: Syntax| {
                node(
                    &info,
                    term_kind("explicitBinder"),
                    vec![
                        atom(&info, "("),
                        names(),
                        type_spec(t),
                        default,
                        atom(&info, ")"),
                    ],
                )
            };
            let g = match &group {
                Group::Implicit(t) => node(
                    &info,
                    term_kind("implicitBinder"),
                    vec![atom(&info, "{"), names(), type_spec(t), atom(&info, "}")],
                ),
                Group::StrictImplicit(t) => node(
                    &info,
                    term_kind("strictImplicitBinder"),
                    vec![atom(&info, "⦃"), names(), type_spec(t), atom(&info, "⦄")],
                ),
                Group::Inst(t) => node(
                    &info,
                    term_kind("instBinder"),
                    vec![
                        atom(&info, "["),
                        null_node(
                            &info,
                            vec![
                                ids.first().cloned().unwrap_or_else(Syntax::missing),
                                atom(&info, ":"),
                            ],
                        ),
                        t.clone(),
                        atom(&info, "]"),
                    ],
                ),
                Group::Default(t, Some(v)) => explicit(
                    t,
                    null_node(
                        &info,
                        vec![node(
                            &info,
                            term_kind("binderDefault"),
                            vec![atom(&info, ":="), v.clone()],
                        )],
                    ),
                ),
                Group::Default(t, None) | Group::Plain(t) => explicit(t, null_node(&info, vec![])),
                Group::Tactic(t, tac) => explicit(
                    t,
                    null_node(
                        &info,
                        vec![node(
                            &info,
                            term_kind("binderTactic"),
                            vec![atom(&info, ":="), atom(&info, "by"), tac.clone()],
                        )],
                    ),
                ),
            };
            let mut groups = groups;
            groups.push(g);
            delab_params(m, binding_names, groups, k)
        },
    )
}

fn eval_syntax_constant(
    env: lean_types::lean::environment::LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    const_name: Name,
) -> Obj {
    entries_sig::eval_syntax_constant_unsafe_entry(env, opts, const_name)
}

/// `ofExcept x` at `DelabM` for a `String` error: the value, or `throwError` of the message (at
/// `MetaM`, whose message context and reference `DelabM` lifts).
fn of_except_delab_params_aux(m: &mut DelabM<'_>, x: Obj) -> Result<Syntax, Exception> {
    use lean_types::init::prelude::{Except, ExceptView};
    let x = Except::<LString, Syntax>::from_obj(x);
    match x.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => crate::meta::imports::throw_error_meta(
            m.inner_mut(),
            crate::data::vocab::message_format::string_to_message_data_port(a0.clone()),
        ),
    }
}

/// `delabForallParamsWithSignature delabForall`.
pub fn delab_forall_params_with_signature<T: lean_obj::Value>(
    m: &mut DelabM<'_>,
    k: &mut SigK<'_, T>,
) -> Result<T, Exception> {
    delab_params(m, empty_name_set(), Vec::new(), k)
}

/// `delabForallWithSignature`: a `∀` with all its named parameters.
pub fn delab_forall_with_signature(m: &mut DelabM<'_>) -> RS {
    let e = get_expr(m);
    let is_prop = lean_obj::except::try_catch(
        m,
        |m| crate::meta::infer_type::exports::is_prop(m.inner_mut(), e),
        |_, _| Ok(false),
    )?;
    delab_forall_params_with_signature(m, &mut |m, groups, ty| {
        if groups.is_empty() {
            return Ok(ty);
        }
        let info = ref_info(m);
        if is_prop && opt(m, crate::pp::delab_options::get_pp_foralls)? {
            return Ok(TSyntax::mk(node(
                &info,
                term_kind("forall"),
                vec![
                    atom(&info, "∀"),
                    null_node(&info, groups),
                    null_node(&info, vec![]),
                    atom(&info, ","),
                    ty.raw().clone(),
                ],
            )));
        }
        let mut acc = ty.raw().clone();
        for g in groups.into_iter().rev() {
            acc = node(&info, term_kind("depArrow"), vec![g, atom(&info, "→"), acc]);
        }
        Ok(TSyntax::mk(acc))
    })
}

/// `delabConstWithSignature universes`: `c.{u} params : type`.
pub fn delab_const_with_signature(m: &mut DelabM<'_>, universes: bool) -> RS {
    use crate::pp::delab_basic::descend;
    let e = get_expr(m);
    let id_stx = descend(m, e.clone(), 0, |m| {
        with_options(
            m,
            |o| {
                set_bool_option(
                    set_bool_option(o, name(&["pp", "universes"]), universes),
                    name(&["pp", "fullNames"]),
                    true,
                )
            },
            delab_const,
        )
    })?;
    let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e)?;
    descend(m, ty, 1, move |m| {
        delab_forall_params_with_signature(m, &mut |m, groups, ty| {
            let info = ref_info(m);
            Ok(TSyntax::mk(node(
                &info,
                name(&["Lean", "PrettyPrinter", "Delaborator", "declSigWithId"]),
                vec![
                    id_stx.raw().clone(),
                    node(
                        &info,
                        name(&["Lean", "Parser", "Command", "declSig"]),
                        vec![
                            null_node(&info, groups),
                            node(
                                &info,
                                term_kind("typeSpec"),
                                vec![atom(&info, ":"), ty.raw().clone()],
                            ),
                        ],
                    ),
                ],
            )))
        })
    })
}

/// Port entries of the signature delaborators.
pub mod entries23 {
    use super::*;

    /// `delabForallWithSignature`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabForallWithSignature", boxed)]
    pub fn delab_forall_with_signature(m: &mut DelabM<'_>) -> RS {
        super::delab_forall_with_signature(m)
    }
    /// `delabConstWithSignature`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabConstWithSignature", boxed)]
    pub fn delab_const_with_signature(m: &mut DelabM<'_>, universes: bool) -> RS {
        super::delab_const_with_signature(m, universes)
    }
}

// ---------------------------------------------------------------------------------------------
// match (Builtins.lean: skippingBinders, delabAppMatch)

/// `getConstVal c` at `DelabM` (Meta's, at the `MetaM` that `DelabM` lifts).
fn get_const_val_delab(
    m: &mut DelabM<'_>,
    c: Name,
) -> Result<lean_types::lean::declaration::ConstantVal, Exception> {
    crate::meta::imports::get_const_val(m.inner_mut(), c)
}

/// `AppMatchState`.
#[derive(Clone)]
struct AppMatchState {
    matcher_ty: (Expr, Nat),
    motive: Option<(TSyntax, Expr)>,
    motive_named: bool,
    discrs: Vec<TSyntax>,
    h_names: Vec<Option<Name>>,
    alts: Vec<(Expr, Nat)>,
    var_names: Vec<Vec<Name>>,
    rhss: Vec<TSyntax>,
}

/// Runs `x` with the current `SubExpr` replaced (`withTheReader SubExpr`).
fn with_sub_expr<T>(
    m: &mut DelabM<'_>,
    e: Expr,
    pos: Nat,
    x: impl FnOnce(&mut DelabM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use lean_types::lean::sub_expr::{SubExpr, SubExprApi};
    let ctx2 = m.ctx().clone().with_sub_expr(SubExpr::mk(e, pos));
    m.with_ctx(&ctx2, x)
}

/// `skippingBinders numParams hNames x`: past `numParams` binders (eta-expanding a non-lambda),
/// naming the pattern variables apart and the last ones by `hNames`.
fn skipping_binders<T: lean_obj::Value>(
    m: &mut DelabM<'_>,
    num_params: usize,
    h_names: &[Name],
    i: usize,
    var_names: Vec<Name>,
    x: &mut dyn FnMut(&mut DelabM<'_>, Vec<Name>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use crate::meta::basic::MetaOps;
    if i >= num_params {
        return x(m, var_names);
    }
    let e = get_expr(m);
    if matches!(e.view(), ExprView::Lam { .. }) {
        return skipping_visit_lambda(m, num_params, h_names, i, var_names, x);
    }
    // eta expand `e`
    let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
    let e2 = m
        .inner_mut()
        .forall_telescope_reducing(ty, false, false, |mm, xs, _| {
            let xs_arr = LArray::from_vec(xs.to_vec());
            let unit_thunk = xs.len() == 1 && {
                let t = crate::meta::infer_type::exports::infer_type_imp(mm, xs[0].clone())?;
                crate::data::vocab::expr::is_const_of(&t, &name(&["Unit"]))
            };
            let body = if unit_thunk {
                Expr::app(
                    e.clone(),
                    Expr::r#const(name(&["Unit", "unit"]), lean_types::List::nil()),
                )
            } else {
                crate::data::vocab::expr::mk_app_n(e.clone(), &xs_arr)
            };
            crate::meta::binding::exports::mk_lambda_fvars(
                mm,
                &xs_arr,
                body,
                false,
                true,
                false,
                true,
                BinderInfo::Implicit,
            )
        })?;
    let pos = crate::pp::delab_basic::get_pos(m);
    with_sub_expr(m, e2, pos, |m| {
        skipping_visit_lambda(m, num_params, h_names, i, var_names, x)
    })
}

/// `skippingBinders.loop.visitLambda`.
fn skipping_visit_lambda<T: lean_obj::Value>(
    m: &mut DelabM<'_>,
    num_params: usize,
    h_names: &[Name],
    i: usize,
    mut var_names: Vec<Name>,
    x: &mut dyn FnMut(&mut DelabM<'_>, Vec<Name>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use crate::pp::delab_basic::{with_binding_body, with_binding_body_unused_name};
    let e = get_expr(m);
    let var_name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &crate::data::vocab::expr::binding_name_bang(&e),
    );
    if num_params.saturating_sub(h_names.len()) <= i {
        // an `h :` annotation: the name already chosen
        let v = h_names
            .get(i + h_names.len() - num_params)
            .cloned()
            .unwrap_or_else(Name::anonymous);
        var_names.push(v.clone());
        return with_binding_body(m, v, move |m| {
            skipping_binders(m, num_params, h_names, i + 1, var_names, x)
        });
    }
    if var_names.contains(&var_name) {
        let v = crate::data::vocab::local_context::odb_entries::get_unused_name(
            &crate::pp::delab_basic::lctx(m),
            &var_name,
        );
        var_names.push(v.clone());
        return with_binding_body(m, v, move |m| {
            skipping_binders(m, num_params, h_names, i + 1, var_names, x)
        });
    }
    with_binding_body_unused_name(m, false, &empty_name_set(), move |m, id| {
        var_names.push(slean_init::core_data::init::meta::defs::tsyntax_get_id(&id));
        skipping_binders(m, num_params, h_names, i + 1, var_names, x)
    })
}

/// `delabAppMatch.withDummyBinders hNames? body m acc`: local declarations reserving the `h :`
/// names.
fn with_dummy_binders(
    m: &mut DelabM<'_>,
    h_names: &[Option<Name>],
    body: &Expr,
    acc: Vec<Option<Name>>,
    k: &mut dyn FnMut(&mut DelabM<'_>, Vec<Option<Name>>) -> Result<AppMatchState, Exception>,
) -> Result<AppMatchState, Exception> {
    let i = acc.len();
    if i >= h_names.len() {
        return k(m, acc);
    }
    match &h_names[i] {
        Some(n) => {
            let n2 = crate::pp::delab_basic::get_unused_name(m, n, body, false, &empty_name_set())?;
            let mut acc = acc;
            acc.push(Some(n2.clone()));
            // `kind := .implDetail`
            crate::pp::delab_basic::with_local_decl_kind(
                m,
                n2,
                BinderInfo::Default,
                Expr::sort(Level::zero()),
                1,
                move |m, _| with_dummy_binders(m, h_names, body, acc, k),
            )
        }
        None => {
            let mut acc = acc;
            acc.push(None);
            with_dummy_binders(m, h_names, body, acc, k)
        }
    }
}

/// `delabAppMatch.usingNames varNames x`.
fn using_names<T>(
    m: &mut DelabM<'_>,
    var_names: &[Name],
    x: impl FnOnce(&mut DelabM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    match var_names.split_first() {
        Some((n, rest)) => crate::pp::delab_basic::with_binding_body(m, n.clone(), move |m| {
            using_names(m, rest, x)
        }),
        None => x(m),
    }
}

/// `delabAppMatch`'s body under `withOverApp`.
fn delab_app_match_core(
    m: &mut DelabM<'_>,
    c: &Name,
    us: &lean_types::List<Level>,
    info: &lean_types::lean::meta::r#match::matcher_info::MatcherInfo,
) -> RS {
    use crate::meta::basic::MetaOps;
    use crate::pp::delab_basic::delab;
    use lean_types::lean::meta::r#match::matcher_info::{
        AltParamInfoApi, DiscrInfoApi, MatcherInfoApi,
    };
    use lean_types::lean::sub_expr::SubExprApi;
    let num_discrs = info.num_discrs().to_small().unwrap_or(usize::MAX);
    let num_alts = info.alt_infos().len();
    // first pass: the motive, the discriminants and the alternatives
    let mut xf = |m: &mut DelabM<'_>| -> Result<AppMatchState, Exception> {
        let e = get_expr(m);
        let params = crate::data::vocab::expr::get_app_args(e.clone());
        let cval = get_const_val_delab(m, c.clone())?;
        let ty0 = crate::env::core_m_ops::instantiate_type_level_params(
            m.inner_mut().inner_mut(),
            cval,
            us.clone(),
        )?;
        let mty =
            crate::meta::basic_misc::exports::instantiate_forall(m.inner_mut(), ty0, &params)?;
        let pos = crate::pp::delab_basic::get_pos(m)
            .mul(&Nat::small(4))
            .add(&Nat::small(3));
        let ety = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e)?;
        if !m.inner_mut().is_def_eq(mty.clone(), ety)? {
            return crate::pp::delab_basic::entries8::failure(m).map(|_| unreachable_state());
        }
        Ok(AppMatchState {
            matcher_ty: (mty, pos),
            motive: None,
            motive_named: false,
            discrs: Vec::new(),
            h_names: Vec::new(),
            alts: Vec::new(),
            var_names: Vec::new(),
            rhss: Vec::new(),
        })
    };
    let mut xa = |m: &mut DelabM<'_>, mut st: AppMatchState| -> Result<AppMatchState, Exception> {
        if st.motive.is_none() {
            let lam_motive = get_expr(m);
            // `lambdaTelescope lamMotive fun xs body => mkForallFVars xs body (binderInfoForMVars :=
            // .implicit)`, at the `MetaM` that `DelabM` lifts (the body only uses `MetaM`)
            let pi_motive = crate::meta::imports::lambda_telescope_imp(
                m.inner_mut(),
                lam_motive.clone(),
                true,
                false,
                true,
                false,
                None,
                false,
                |m, xs, body| {
                    crate::meta::binding::exports::mk_forall_fvars(
                        m,
                        &LArray::from_vec(xs.to_vec()),
                        body,
                        false,
                        true,
                        true,
                        BinderInfo::Implicit,
                    )
                },
            )?;
            let pos = crate::pp::delab_basic::get_pos(m);
            let pi_stx = with_sub_expr(m, pi_motive, pos, delab)?;
            let named = opt(m, crate::pp::delab_options::get_pp_analysis_named_arg)?;
            st.motive = Some((pi_stx, lam_motive));
            st.motive_named = named;
        } else if st.discrs.len() < num_discrs {
            st.discrs.push(delab(m)?);
        } else if st.alts.len() < num_alts {
            let sub = m.ctx().sub_expr().clone();
            st.alts.push((sub.expr().clone(), sub.pos().clone()));
        } else {
            return delab_panic_t(
                m,
                "Lean.PrettyPrinter.Delaborator.delabAppMatch",
                799,
                10,
                "impossible, number of arguments does not match arity",
            )
            .map(|_: TSyntax| st);
        }
        Ok(st)
    };
    let st = with_bounded_app_fn_args(m, 1 + num_discrs + num_alts, &mut xf, &mut xa)?;
    // second pass: names for the `h :` annotations, pattern variables, right-hand sides
    let h_names_q: Vec<Option<Name>> = info
        .discr_infos()
        .iter()
        .map(|d| d.h_name_q().get().cloned())
        .collect();
    let num_discr_eqs = h_names_q.iter().filter(|h| h.is_some()).count();
    let alt_num_params: Vec<usize> = info
        .alt_infos()
        .iter()
        .map(|a| {
            a.num_fields().to_small().unwrap_or(0)
                + a.num_overlaps().to_small().unwrap_or(0)
                + usize::from(a.has_unit_thunk())
                + num_discr_eqs
        })
        .collect();
    let body = get_expr(m);
    let mut st0 = Some(st);
    let st = with_dummy_binders(m, &h_names_q, &body, Vec::new(), &mut |m, h_names_q2| {
        let mut st = st0
            .take()
            .ok_or_else(|| Exception::from_obj(Obj::boxed(0)))?;
        let h_names: Vec<Name> = h_names_q2.iter().filter_map(|h| h.clone()).collect();
        st.h_names = h_names_q2;
        for i in 0..st.alts.len() {
            let (ae, ap) = st.alts[i].clone();
            let np = alt_num_params.get(i).copied().unwrap_or(0);
            let mut out: Option<(TSyntax, Vec<Name>)> = None;
            with_sub_expr(m, ae, ap, |m| {
                skipping_binders(m, np, &h_names, 0, Vec::new(), &mut |m, var_names| {
                    let rhs = delab(m)?;
                    out = Some((rhs.clone(), var_names));
                    Ok(rhs)
                })
            })?;
            if let Some((rhs, vars)) = out {
                st.rhss.push(rhs);
                st.var_names.push(vars);
            }
        }
        Ok(st)
    })?;
    let info_src = ref_info(m);
    let _ = info_src;
    if st.rhss.is_empty() {
        let info = ref_info(m);
        let sep = slean_init::core_data::init::meta::defs::sep_array_of_elems(
            LString::new(","),
            &LArray::from_vec(
                st.discrs
                    .iter()
                    .map(|d| d.raw().clone())
                    .collect::<Vec<Syntax>>(),
            ),
        );
        let elems: Vec<Syntax> = {
            use lean_types::init::prelude::SepArrayApi;
            sep.elems_and_seps().iter().cloned().collect()
        };
        return Ok(TSyntax::mk(node(
            &info,
            term_kind("nomatch"),
            vec![atom(&info, "nomatch"), null_node(&info, elems)],
        )));
    }
    // third pass: the patterns, from the motive applications in the matcher type
    let (mty, mpos) = st.matcher_ty.clone();
    let n_discrs = st.discrs.len();
    let var_names = st.var_names.clone();
    let pats: Vec<Vec<Syntax>> = {
        let ctx2 = {
            use lean_types::lean::sub_expr::SubExpr;
            m.ctx()
                .clone()
                .with_in_pattern(true)
                .with_sub_expr(SubExpr::mk(mty.clone(), mpos.clone()))
        };
        m.with_ctx(&ctx2, |m| {
            let e = get_expr(m);
            crate::pp::delab_basic::forall_telescope_reducing(m, e, |m, after_params, _| {
                let mut all = Vec::new();
                for (idx, alt) in after_params.iter().skip(1 + n_discrs).enumerate() {
                    let alt_ty = crate::meta::infer_type::exports::infer_type_imp(
                        m.inner_mut(),
                        alt.clone(),
                    )?;
                    // `pos.pushNthBindingDomain (1 + discrs.size + idx)`
                    let mut p = crate::pp::delab_basic::get_pos(m);
                    for _ in 0..(1 + n_discrs + idx) {
                        p = p.mul(&Nat::small(4)).add(&Nat::small(1));
                    }
                    let p = p.mul(&Nat::small(4));
                    let vars = var_names.get(idx).cloned().unwrap_or_default();
                    let pats = with_sub_expr(m, alt_ty, p, |m| {
                        using_names(m, &vars, |m| {
                            let mut xf = |_: &mut DelabM<'_>| Ok(Vec::<Syntax>::new());
                            let mut xa = |m: &mut DelabM<'_>, mut pats: Vec<Syntax>| {
                                pats.push(delab(m)?.raw().clone());
                                Ok(pats)
                            };
                            with_bounded_app_fn_args(m, usize::MAX, &mut xf, &mut xa)
                        })
                    })?;
                    all.push(pats);
                }
                Ok(all)
            })
        })?
    };
    // assemble
    let info = ref_info(m);
    let discrs: Vec<Syntax> = st
        .h_names
        .iter()
        .zip(st.discrs.iter())
        .map(|(h, d)| match h {
            None => node(
                &info,
                term_kind("matchDiscr"),
                vec![null_node(&info, vec![]), d.raw().clone()],
            ),
            Some(h) => node(
                &info,
                term_kind("matchDiscr"),
                vec![
                    null_node(
                        &info,
                        vec![
                            slean_init::core_data::init::meta::defs::mk_ident(h.clone())
                                .raw()
                                .clone(),
                            atom(&info, ":"),
                        ],
                    ),
                    d.raw().clone(),
                ],
            ),
        })
        .collect();
    // `st.motive.get!`: `Option.get!`'s panic (Init/Data/Option/BasicAux.lean), then `default`.
    let (pi_stx, lam_motive) = match st.motive.clone() {
        Some(motive) => motive,
        None => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Init.Data.Option.BasicAux"),
                &LString::new("Option.get!"),
                Nat::from_u64(22),
                Nat::from_u64(14),
                &LString::new("value is none"),
            );
            let _: Obj = lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(Obj::boxed(0)),
                msg,
            );
            (
                TSyntax::mk(Syntax::missing()),
                crate::data::vocab::expr_consts::inst_inhabited_expr(),
            )
        }
    };
    let opts = {
        use lean_types::lean::core_m::ColdApi as _;
        m.inner().inner().ctx().to_cold().options().clone()
    };
    let show_motive = st.motive_named || should_show_motive(m.inner_mut(), &lam_motive, &opts)?;
    let info = ref_info(m);
    let discr_elems: Vec<Syntax> = slean_init::core_data::init::meta::defs::mk_sep_array(
        &LArray::from_vec(discrs),
        atom(&none_info(), ","),
    )
    .iter()
    .cloned()
    .collect();
    let alts: Vec<Syntax> = pats
        .into_iter()
        .zip(st.rhss.iter())
        .map(|(ps, rhs)| {
            let sep = slean_init::core_data::init::meta::defs::sep_array_of_elems(
                LString::new(","),
                &LArray::from_vec(ps),
            );
            let elems: Vec<Syntax> = {
                use lean_types::init::prelude::SepArrayApi;
                sep.elems_and_seps().iter().cloned().collect()
            };
            node(
                &info,
                term_kind("matchAlt"),
                vec![
                    atom(&info, "|"),
                    null_node(&info, vec![null_node(&info, elems)]),
                    atom(&info, "=>"),
                    rhs.raw().clone(),
                ],
            )
        })
        .collect();
    let motive = if show_motive {
        null_node(
            &info,
            vec![node(
                &info,
                term_kind("motive"),
                vec![
                    atom(&info, "("),
                    atom(&info, "motive"),
                    atom(&info, ":="),
                    pi_stx.raw().clone(),
                    atom(&info, ")"),
                ],
            )],
        )
    } else {
        null_node(&info, vec![])
    };
    Ok(TSyntax::mk(node(
        &info,
        term_kind("match"),
        vec![
            atom(&info, "match"),
            null_node(&info, vec![]),
            motive,
            null_node(&info, discr_elems),
            atom(&info, "with"),
            node(&info, term_kind("matchAlts"), vec![null_node(&info, alts)]),
        ],
    )))
}

fn unreachable_state() -> AppMatchState {
    AppMatchState {
        matcher_ty: (Expr::sort(Level::zero()), Nat::small(0)),
        motive: None,
        motive_named: false,
        discrs: Vec::new(),
        h_names: Vec::new(),
        alts: Vec::new(),
        var_names: Vec::new(),
        rhss: Vec::new(),
    }
}

/// `delabAppMatch`: matcher applications as `match` (or `nomatch`) notation.
pub fn delab_app_match(m: &mut DelabM<'_>) -> RS {
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
    if opt(m, crate::pp::delab_options::get_pp_explicit)?
        || !opt(m, crate::pp::delab_options::get_pp_notation)?
        || !opt(m, crate::pp::delab_options::get_pp_match)?
    {
        return failure(m);
    }
    let head = crate::data::vocab::expr::get_app_fn(&get_expr(m));
    let ExprView::Const { decl_name, us } = head.view() else {
        return failure(m);
    };
    let (c, us) = (decl_name.clone(), us.clone());
    let env = crate::pp::delab_basic::env(m);
    let Some(info) =
        crate::meta_match::match_::matcher_info::env_entries::extension_get_matcher_info_q(
            env,
            c.clone(),
        )
        .get()
        .cloned()
    else {
        return failure(m);
    };
    let arity = info.num_params().to_small().unwrap_or(usize::MAX)
        + 1
        + info.num_discrs().to_small().unwrap_or(usize::MAX)
        + info.alt_infos().len();
    with_over_app_fn(m, arity, move |m| delab_app_match_core(m, &c, &us, &info))
}

/// Port entries of the `match` delaborator.
pub mod entries24 {
    use super::*;

    /// `delabAppMatch`.
    #[lean_obj::builtin_delab(
        "app",
        decl = "Lean.PrettyPrinter.Delaborator.delabAppMatch",
        lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:767"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabAppMatch", boxed)]
    pub fn delab_app_match(m: &mut DelabM<'_>) -> RS {
        super::delab_app_match(m)
    }
}

/// Port entries of `delabForallParamsWithSignature` and its `where` functions, the private
/// `ppPiPreserveNames` and `evalSyntaxConstantUnsafe`, and `withoutParentProjections` (elab-decl:
/// the module whole). The continuation `delabForall` is the caller's `DelabM` action at any result
/// type.
pub mod entries_sig {
    use super::*;
    use lean_obj::closure::Closure;

    /// The Lean continuation `delabForall groups type` as the Rust one.
    fn sig_k(
        k: &Obj,
    ) -> impl FnMut(&mut DelabM<'_>, Vec<Syntax>, TSyntax) -> Result<Obj, Exception> + '_ {
        move |m, groups, ty| {
            Closure::cast_ref(k)
                .call(m, vec![LArray::from_vec(groups).into_obj(), ty.into_obj()])
                .map_err(Exception::from_obj)
        }
    }

    /// `delabForallParamsWithSignature delabForall`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabForallParamsWithSignature", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn delab_forall_params_with_signature_entry(
        m: &mut DelabM<'_>,
        delab_forall: Obj,
    ) -> Result<Obj, Exception> {
        let mut k = sig_k(&delab_forall);
        delab_forall_params_with_signature(m, &mut k)
    }

    /// `delabForallParamsWithSignature.delabParams delabForall bindingNames groups`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.delabForallParamsWithSignature.delabParams", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn delab_params_entry(
        m: &mut DelabM<'_>,
        delab_forall: Obj,
        binding_names: NameSet,
        groups: Obj,
    ) -> Result<Obj, Exception> {
        let mut k = sig_k(&delab_forall);
        let groups = LArray::<Syntax>::from_obj(groups);
        delab_params(m, binding_names, groups.iter().cloned().collect(), &mut k)
    }

    /// `delabForallParamsWithSignature.delabParamsAux delabForall bindingNames groups curIds`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.delabForallParamsWithSignature.delabParamsAux", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn delab_params_aux_entry(
        m: &mut DelabM<'_>,
        delab_forall: Obj,
        binding_names: NameSet,
        groups: Obj,
        cur_ids: LArray<TSyntax>,
    ) -> Result<Obj, Exception> {
        let mut k = sig_k(&delab_forall);
        let groups = LArray::<Syntax>::from_obj(groups);
        delab_params_aux(
            m,
            binding_names,
            groups.iter().cloned().collect(),
            cur_ids.iter().map(|t| t.raw().clone()).collect(),
            &mut k,
        )
    }

    /// `delabForallParamsWithSignature.delabTy`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.delabForallParamsWithSignature.delabTy",
        boxed
    )]
    pub fn delab_ty_entry(m: &mut DelabM<'_>) -> RS {
        delab_ty(m)
    }

    /// `delabForallParamsWithSignature.processSpine opts subExpr` (`MetaM`).
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.delabForallParamsWithSignature.processSpine",
        boxed
    )]
    pub fn process_spine_entry(
        m: &mut lean_types::monad::MetaM<'_>,
        opts: OptionsPerPos,
        sub_expr: SubExpr,
    ) -> Result<lean_types::Prod<OptionsPerPos, Expr>, Exception> {
        let (o, e) = process_spine(m, opts, sub_expr.expr().clone(), sub_expr.pos().clone())?;
        Ok(lean_types::Prod::new(o, e))
    }

    /// `ppPiPreserveNames`: `` `pp.piPreserveNames ``.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.ppPiPreserveNames",
        module = "Lean.PrettyPrinter.Delaborator.Builtins"
    )]
    pub fn pp_pi_preserve_names_entry() -> Name {
        name(&["pp", "piPreserveNames"])
    }

    /// `evalSyntaxConstantUnsafe env opts constName`: `env.evalConstCheck Syntax opts ``Syntax
    /// constName` (internal Rust helper; removed from IR in v4.38).
    pub fn eval_syntax_constant_unsafe_entry(
        env: lean_types::lean::environment::LeanEnvironment,
        opts: &lean_types::lean::data::options::Options,
        const_name: Name,
    ) -> Obj {
        crate::env::environment::eval_const_check(env, opts, name(&["Lean", "Syntax"]), const_name)
    }

    /// `withoutParentProjections explicit d` (any result type).
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.withoutParentProjections", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn without_parent_projections_entry(
        m: &mut DelabM<'_>,
        explicit: bool,
        d: Obj,
    ) -> Result<Obj, Exception> {
        without_parent_projections(
            m,
            explicit,
            Box::new(move |m: &mut DelabM<'_>| {
                Closure::cast_ref(&d)
                    .call(m, Vec::new())
                    .map_err(Exception::from_obj)
            }),
        )
    }
}

/// Port entry of `collectStructFields` (elab-decl: the module whole).
pub mod entries_collect_struct_fields {
    use super::*;

    type NameMapExpr = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Expr>;

    /// `collectStructFields structName levels params fields fieldValues s`: the field values
    /// (`NameMap Expr`: the given map with the values collectStructFields inserts, as Lean inserts
    /// them) and the fields.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.collectStructFields",
        boxed
    )]
    pub fn collect_struct_fields_entry(
        m: &mut DelabM<'_>,
        struct_name: Name,
        levels: lean_types::List<Level>,
        params: LArray<Expr>,
        fields: LArray<TSyntax>,
        field_values: Obj,
        s: lean_types::lean::declaration::ConstructorVal,
    ) -> Result<lean_types::Prod<Obj, LArray<TSyntax>>, Exception> {
        use slean_rt::containers::TreeMapExt;
        let cmp = |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b);
        let map = NameMapExpr::from_obj(field_values);
        let given: Vec<(Name, Expr)> = map.foldl(Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        });
        let n = given.len();
        let (fv, fs) = collect_struct_fields(
            m,
            &struct_name,
            &levels,
            &params,
            fields.iter().map(|t| t.raw().clone()).collect(),
            given.clone(),
            &s,
        )?;
        // the values of given keys replaced in place (no change to the tree's shape), then the new
        // keys inserted in their order
        let mut out = map;
        for (i, (k, v)) in fv.into_iter().enumerate() {
            if i >= n || !v.as_obj().ptr_eq(given[i].1.as_obj()) {
                out = out.insert(cmp, k, v);
            }
        }
        let fs: Vec<TSyntax> = fs.into_iter().map(TSyntax::mk).collect();
        Ok(lean_types::Prod::new(out.into_obj(), LArray::from_vec(fs)))
    }
}

/// Port entries of the binder delaborators' generic helpers: `delabForallBinders`,
/// `skippingBinders` (and its `loop`/`visitLambda`), `delabBinders` and `delabLazyBinop`
/// (elab-decl: the module whole), their continuations the callers' `DelabM` actions.
pub mod entries_binders {
    use super::*;
    use lean_obj::closure::Closure;

    fn call(k: &Obj, m: &mut DelabM<'_>, args: Vec<Obj>) -> Result<Obj, Exception> {
        Closure::cast_ref(k)
            .call(m, args)
            .map_err(Exception::from_obj)
    }

    fn names_array(xs: Vec<Name>) -> Obj {
        LArray::from_vec(xs).into_obj()
    }

    /// `delabForallBinders prop delabGroup curNames curDep`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.delabForallBinders",
        boxed
    )]
    pub fn delab_forall_binders_entry(
        m: &mut DelabM<'_>,
        prop: bool,
        delab_group: Obj,
        cur_names: LArray<Syntax>,
        cur_dep: bool,
    ) -> RS {
        delab_forall_binders_with(
            m,
            prop,
            &mut |m, names, dep, body| {
                let r = call(
                    &delab_group,
                    m,
                    vec![
                        LArray::from_vec(names).into_obj(),
                        Obj::boxed(dep as usize),
                        body.into_obj(),
                    ],
                )?;
                Ok(TSyntax::from_obj(r))
            },
            cur_names.iter().cloned().collect(),
            cur_dep,
        )
    }

    /// `skippingBinders numParams hNames x` (any result type).
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.skippingBinders", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn skipping_binders_entry(
        m: &mut DelabM<'_>,
        num_params: Nat,
        h_names: LArray<Name>,
        x: Obj,
    ) -> Result<Obj, Exception> {
        skipping_binders_loop_entry(m, num_params, h_names, x, Nat::small(0), LArray::new())
    }

    /// `skippingBinders.loop numParams hNames x i varNames`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.skippingBinders.loop", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn skipping_binders_loop_entry(
        m: &mut DelabM<'_>,
        num_params: Nat,
        h_names: LArray<Name>,
        x: Obj,
        i: Nat,
        var_names: LArray<Name>,
    ) -> Result<Obj, Exception> {
        let hs: Vec<Name> = h_names.iter().cloned().collect();
        skipping_binders(
            m,
            num_params.to_small().unwrap_or(usize::MAX),
            &hs,
            i.to_small().unwrap_or(usize::MAX),
            var_names.iter().cloned().collect(),
            &mut |m, vs| call(&x, m, vec![names_array(vs)]),
        )
    }

    /// `skippingBinders.loop.visitLambda numParams hNames x i varNames`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.skippingBinders.loop.visitLambda", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn skipping_binders_visit_lambda_entry(
        m: &mut DelabM<'_>,
        num_params: Nat,
        h_names: LArray<Name>,
        x: Obj,
        i: Nat,
        var_names: LArray<Name>,
    ) -> Result<Obj, Exception> {
        let hs: Vec<Name> = h_names.iter().cloned().collect();
        skipping_visit_lambda(
            m,
            num_params.to_small().unwrap_or(usize::MAX),
            &hs,
            i.to_small().unwrap_or(usize::MAX),
            var_names.iter().cloned().collect(),
            &mut |m, vs| call(&x, m, vec![names_array(vs)]),
        )
    }

    /// `delabBinders allNames curNames dep ppTypes delabBody delabGroup`: the current binder
    /// grouped with the next one (`shouldGroupWithNext`), else the body delaborated (`delabBody`)
    /// and the group built in front of it (`delabGroup`); binder names unused in `allNames`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.delabBinders",
        boxed
    )]
    pub fn delab_binders_entry(
        m: &mut DelabM<'_>,
        all_names: NameSet,
        cur_names: LArray<Syntax>,
        dep: bool,
        pp_types: bool,
        delab_body: Obj,
        delab_group: Obj,
    ) -> RS {
        use crate::pp::delab_basic::with_binding_body_unused_name;
        use slean_rt::containers::TreeSetExt;
        let cmp = |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b);
        let e = get_expr(m);
        let dep = dep
            || crate::data::vocab::expr::has_loose_bvars(
                &crate::data::vocab::expr::binding_body_bang(&e),
            );
        let pp_types = pp_types || opt(m, crate::pp::delab_options::get_pp_fun_binder_types)?;
        if should_group_with_next(m)? {
            let avoid = all_names.clone();
            with_binding_body_unused_name(m, false, &avoid, move |m, stx_n| {
                let all = all_names.insert(
                    cmp,
                    slean_init::core_data::init::prelude::syntax_get_id(stx_n.raw()),
                );
                let cur = cur_names.push(stx_n.raw().clone());
                delab_binders_entry(m, all, cur, dep, pp_types, delab_body, delab_group)
            })
        } else {
            let avoid = all_names.clone();
            let (all2, cur2, stx) = with_binding_body_unused_name(m, false, &avoid, |m, stx_n| {
                let all2 = all_names.insert(
                    cmp,
                    slean_init::core_data::init::prelude::syntax_get_id(stx_n.raw()),
                );
                let cur2 = cur_names.push(stx_n.raw().clone());
                let body = call(&delab_body, m, vec![all2.clone().into_obj()])?;
                Ok((all2, cur2, body))
            })?;
            let r = call(
                &delab_group,
                m,
                vec![
                    all2.into_obj(),
                    cur2.into_obj(),
                    Obj::boxed(dep as usize),
                    Obj::boxed(pp_types as usize),
                    stx,
                ],
            )?;
            Ok(TSyntax::from_obj(r))
        }
    }

    /// `delabLazyBinop arity k`: `k x y` of `f … x (fun _ : Unit => y)`, unless `pp.explicit` or no
    /// `pp.notation`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabLazyBinop", boxed)]
    pub fn delab_lazy_binop_entry(m: &mut DelabM<'_>, arity: Nat, k: Obj) -> RS {
        if opt(m, crate::pp::delab_options::get_pp_explicit)?
            || !opt(m, crate::pp::delab_options::get_pp_notation)?
        {
            return failure(m);
        }
        with_over_app_fn(m, arity.to_small().unwrap_or(usize::MAX), move |m| {
            use crate::pp::delab_basic::{delab, with_app_arg, with_app_fn};
            let y = with_app_arg(m, |m| {
                let unit = lean_types::lean::expr::Expr::r#const(
                    name(&["Unit", "unit"]),
                    lean_types::List::from_vec(vec![]),
                );
                let b = crate::data::vocab::expr2::beta(get_expr(m), LArray::from_vec(vec![unit]));
                // `pushBindingBody`: child 1
                let pos = crate::pp::delab_basic::get_pos(m)
                    .mul(&Nat::small(4))
                    .add(&Nat::small(1));
                crate::pp::delab_basic::with_sub_expr_at(m, b, pos, delab)
            })?;
            let x = with_app_fn(m, |m| with_app_arg(m, delab))?;
            let r = call(&k, m, vec![x.into_obj(), y.into_obj()])?;
            Ok(TSyntax::from_obj(r))
        })
    }
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.getParamKinds.MAX_EXTRA_REDUCTIONS", module = "Lean.PrettyPrinter.Delaborator.Builtins")] pub c_l_private_lean_prettyprinter_delaborator_builtins_0_lean_prettyprinter_delaborator_getparamkinds_max_extra_reductions "_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.getParamKinds.MAX_EXTRA_REDUCTIONS" = {
        let x_1 = boxed(50);
        x_1
    } }
}
