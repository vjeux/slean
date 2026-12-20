//! Port of Lean v4.38.0-rc2's `src/Lean/Elab/RawTerm/Delab.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): raw Lean delaborator printing an `Expr` DAG into
//! `raw⟦ … ⟧` syntax with `raw_let $m` sharing, literal-pattern parametric sharing, `case`,
//! `<|` chains, and `inlineNewConsts`.

#![forbid(unsafe_code)]

use crate::core::aux_recursor::is_sparse_cases_on;
use crate::core::rt::core_m::CoreOps as _;
use crate::core::rt::names::name;
use crate::data::vocab::expr as ev;
use crate::data::vocab::message_format::string_to_message_data_port;
use crate::elab::raw_term::case::{CaseView, case_view_q};
use crate::elab::raw_term::lexer::{is_id_first, is_id_rest};
use crate::elab::raw_term::subst::{
    strip_mdata, update_app_bang, update_mdata_bang, update_proj_bang,
};
use crate::env::resolve_name::is_reserved_name;
use crate::meta::basic::MetaOps as _;
use crate::meta::imports::{expr_instantiate_level_params, instantiate_mvars_core};
use crate::tactic::calls::{
    erase_macro_scopes, expr_eqv, has_macro_scopes, instantiate1, lctx_decls,
};
use lean_obj::{LArray, LByteArray, LString, Nat, Value as _};
use lean_types::init::prelude::{Name, NameApi as _, NameView};
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::{Exception, ExceptionApi as _};
use lean_types::lean::expr::{
    BinderInfo, Expr, ExprApi as _, ExprView, FVarId, FVarIdApi as _, Literal, LiteralApi as _,
    LiteralView,
};
use lean_types::lean::level::{Level, LevelView};
use lean_types::lean::local_context::LocalDeclApi as _;
use lean_types::lean::metavar_context::{DelayedMetavarAssignmentApi as _, MetavarDeclApi as _};
use lean_types::monad::{CoreM, MetaM};
use lean_types::{List, ListApi as _, OptionApi as _, ProdApi as _};
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};

pub type MetaR<T> = Result<T, Exception>;

const KEYWORDS: &[&str] = &[
    "fun", "forall", "let", "have", "raw_let", "proj", "Sort", "Type", "Prop", "case", "as",
    "with", "return", "then", "else", "_",
];

fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

fn name_replace_prefix(n: &Name, p: &Name, new_p: &Name) -> Name {
    if n == p {
        return new_p.clone();
    }
    match n.view() {
        NameView::Anonymous => Name::anonymous(),
        NameView::Str { pre, str: s } => Name::str(name_replace_prefix(pre, p, new_p), s.clone()),
        NameView::Num { pre, i } => Name::num(name_replace_prefix(pre, p, new_p), i.clone()),
    }
}

pub fn is_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    is_id_first(first) && chars.all(is_id_rest)
}

fn component_to_raw(s: &str) -> String {
    if is_ident(s) {
        s.to_string()
    } else {
        format!("«{s}»")
    }
}

pub fn name_to_raw(n: &Name) -> String {
    match n.view() {
        NameView::Anonymous => "«»".to_string(),
        NameView::Str { pre, str: s } => {
            if matches!(pre.view(), NameView::Anonymous) {
                component_to_raw(s.as_str())
            } else {
                format!("{}.{}", name_to_raw(pre), component_to_raw(s.as_str()))
            }
        }
        NameView::Num { pre, i } => {
            if matches!(pre.view(), NameView::Anonymous) {
                format!("«{i}»")
            } else {
                format!("{}.{}", name_to_raw(pre), i)
            }
        }
    }
}

fn name_root_is_num(n: &Name) -> bool {
    match n.view() {
        NameView::Anonymous => false,
        NameView::Num { pre, .. } => {
            if matches!(pre.view(), NameView::Anonymous) {
                true
            } else {
                name_root_is_num(pre)
            }
        }
        NameView::Str { pre, .. } => {
            if matches!(pre.view(), NameView::Anonymous) {
                false
            } else {
                name_root_is_num(pre)
            }
        }
    }
}

fn name_any_bad_str(n: &Name) -> bool {
    match n.view() {
        NameView::Anonymous => false,
        NameView::Num { pre, .. } => name_any_bad_str(pre),
        NameView::Str { pre, str: s } => {
            s.as_str().contains('⟧') || s.as_str().contains('»') || name_any_bad_str(pre)
        }
    }
}

pub fn is_printable_name(n: &Name) -> bool {
    !matches!(n.view(), NameView::Anonymous) && !name_root_is_num(n) && !name_any_bad_str(n)
}

fn err_msg<T>(m: &MetaM<'_>, msg: &str) -> MetaR<T> {
    Err(Exception::error(
        m.inner().ref_().clone(),
        string_to_message_data_port(LString::new(msg)),
    ))
}

fn check_printable_name(m: &MetaM<'_>, n: &Name) -> MetaR<()> {
    if !is_printable_name(n) {
        let ns =
            slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true);
        return err_msg(
            m,
            &format!(
                "raw delab: raw terms cannot express the name `{}`: it contains `⟧` or `»`, starts with a number or is anonymous",
                ns.as_str()
            ),
        );
    }
    Ok(())
}

fn check_printable_level(m: &MetaM<'_>, l: &Level) -> MetaR<()> {
    match l.view() {
        LevelView::Param { a0 } => check_printable_name(m, a0),
        LevelView::Succ { a0 } => check_printable_level(m, a0),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            check_printable_level(m, a0)?;
            check_printable_level(m, a1)
        }
        _ => Ok(()),
    }
}

fn local_to_raw(n: &Name) -> String {
    match n.view() {
        NameView::Str { pre, str: s } if matches!(pre.view(), NameView::Anonymous) => {
            if is_keyword(s.as_str()) {
                format!("«{}»", s.as_str())
            } else {
                component_to_raw(s.as_str())
            }
        }
        _ => name_to_raw(n),
    }
}

fn level_offset(l: &Level) -> (Level, usize) {
    let mut cur = l.clone();
    let mut k = 0usize;
    while let LevelView::Succ { a0 } = cur.view() {
        cur = a0.clone();
        k += 1;
    }
    (cur, k)
}

fn append_level(acc: &mut String, l: &Level) {
    let (base, k) = level_offset(l);
    if matches!(base.view(), LevelView::Zero) {
        acc.push_str(&k.to_string());
        return;
    }
    match base.view() {
        LevelView::Param { a0 } => acc.push_str(&name_to_raw(a0)),
        LevelView::Max { a0, a1 } => {
            acc.push_str("(max ");
            append_level(acc, a0);
            acc.push(' ');
            append_level(acc, a1);
            acc.push(')');
        }
        LevelView::Imax { a0, a1 } => {
            acc.push_str("(imax ");
            append_level(acc, a0);
            acc.push(' ');
            append_level(acc, a1);
            acc.push(')');
        }
        LevelView::Mvar { .. } => acc.push_str("?u"),
        _ => acc.push('0'),
    }
    if k > 0 {
        acc.push('+');
        acc.push_str(&k.to_string());
    }
}

fn append_levels(acc: &mut String, ls: &[Level]) {
    acc.push_str(".{");
    for (i, l) in ls.iter().enumerate() {
        if i > 0 {
            acc.push_str(", ");
        }
        append_level(acc, l);
    }
    acc.push('}');
}

fn str_lit_to_raw(s: &str) -> String {
    let mut r = String::with_capacity(s.len() + 2);
    r.push('"');
    for c in s.chars() {
        match c {
            '"' => r.push_str("\\\""),
            '\\' => r.push_str("\\\\"),
            '\n' => r.push_str("\\n"),
            '\t' => r.push_str("\\t"),
            '\r' => r.push_str("\\r"),
            _ if (c as u32) < 32 || c == '⟧' => {
                r.push_str(&format!("\\u{:04x}", c as u32));
            }
            _ => r.push(c),
        }
    }
    r.push('"');
    r
}

fn byte_array_quote(bs: &[u8]) -> String {
    let mut r = String::with_capacity(bs.len() + 3);
    r.push_str("b\"");
    for &b in bs {
        match b {
            b'"' => r.push_str("\\\""),
            b'\\' => r.push_str("\\\\"),
            b'\n' => r.push_str("\\n"),
            b'\t' => r.push_str("\\t"),
            b'\r' => r.push_str("\\r"),
            0x20..=0x7E => r.push(b as char),
            _ => r.push_str(&format!("\\x{b:02x}")),
        }
    }
    r.push('"');
    r
}

// ---- Structural Expr key (exact `BEq Expr` + `Expr.hash`) ----

#[derive(Clone)]
struct ExprKey(Expr);

impl PartialEq for ExprKey {
    fn eq(&self, other: &Self) -> bool {
        expr_eqv(&self.0, &other.0)
    }
}
impl Eq for ExprKey {}
impl Hash for ExprKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        ev::hash(&self.0).hash(state);
    }
}

fn is_atomic(e: &Expr) -> bool {
    matches!(
        e.view(),
        ExprView::Bvar { .. }
            | ExprView::Fvar { .. }
            | ExprView::Mvar { .. }
            | ExprView::Sort { .. }
            | ExprView::Const { .. }
            | ExprView::Lit { .. }
    )
}

fn is_unshared(e: &Expr) -> bool {
    is_atomic(e) && !matches!(e.view(), ExprView::Mvar { .. })
}

// ---- Literal skeleton patterns ----

fn lit_marker_name() -> Name {
    Name::str(Name::anonymous(), LString::new("_raw_lit"))
}

fn lit_marker() -> Expr {
    Expr::r#const(lit_marker_name(), List::nil())
}

struct LitSkeleton {
    skeleton: Expr,
    lits: Vec<Nat>,
    nodes: usize,
}

fn abstract_lits(e: &Expr, budget: usize) -> Option<LitSkeleton> {
    fn go(e: &Expr, lits: &mut Vec<Nat>, rem: &mut usize, marker: &Name) -> Option<Expr> {
        if *rem == 0 {
            return None;
        }
        *rem -= 1;
        match e.view() {
            ExprView::Lit { a0: lit } => {
                if let LiteralView::NatVal { val } = lit.view() {
                    lits.push(val.clone());
                    return Some(lit_marker());
                }
                Some(e.clone())
            }
            ExprView::App { r#fn: fn_, arg } => {
                let f = go(fn_, lits, rem, marker)?;
                let a = go(arg, lits, rem, marker)?;
                Some(Expr::app(f, a))
            }
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let t = go(binder_type, lits, rem, marker)?;
                let b = go(body, lits, rem, marker)?;
                Some(Expr::lam(binder_name.clone(), t, b, binder_info))
            }
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let t = go(binder_type, lits, rem, marker)?;
                let b = go(body, lits, rem, marker)?;
                Some(Expr::forall_e(binder_name.clone(), t, b, binder_info))
            }
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let t = go(r#type, lits, rem, marker)?;
                let v = go(value, lits, rem, marker)?;
                let b = go(body, lits, rem, marker)?;
                Some(Expr::let_e(decl_name.clone(), t, v, b, nondep))
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                let s = go(r#struct, lits, rem, marker)?;
                Some(Expr::proj(type_name.clone(), idx.clone(), s))
            }
            ExprView::Const { decl_name, us } => {
                if decl_name == marker && us.iter().next().is_none() {
                    None
                } else {
                    Some(e.clone())
                }
            }
            _ => Some(e.clone()),
        }
    }
    let marker = lit_marker_name();
    let mut lits = Vec::new();
    let mut rem = budget;
    let sk = go(e, &mut lits, &mut rem, &marker)?;
    if lits.is_empty() {
        return None;
    }
    Some(LitSkeleton {
        skeleton: sk,
        nodes: budget.saturating_sub(rem).saturating_sub(lits.len()),
        lits,
    })
}

#[derive(Clone, PartialEq, Eq)]
enum LitPos {
    Const(Nat),
    Param(usize),
}

#[derive(Clone)]
struct LitPattern {
    pos: Vec<LitPos>,
    nparams: usize,
}

fn fill_lits(sk: &Expr, pos: &[LitPos], np: usize) -> Expr {
    fn go(e: &Expr, pos: &[LitPos], np: usize, d: usize, i: &mut usize, marker: &Name) -> Expr {
        match e.view() {
            ExprView::Const { decl_name, us }
                if decl_name == marker && us.iter().next().is_none() =>
            {
                let idx = *i;
                *i += 1;
                match &pos[idx] {
                    LitPos::Const(v) => Expr::lit(Literal::nat_val(v.clone())),
                    LitPos::Param(p) => Expr::bvar(Nat::from_u64((d + np - 1 - p) as u64)),
                }
            }
            ExprView::App { r#fn: fn_, arg } => {
                let f = go(fn_, pos, np, d, i, marker);
                let a = go(arg, pos, np, d, i, marker);
                Expr::app(f, a)
            }
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let t = go(binder_type, pos, np, d, i, marker);
                let b = go(body, pos, np, d + 1, i, marker);
                Expr::lam(binder_name.clone(), t, b, binder_info)
            }
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let t = go(binder_type, pos, np, d, i, marker);
                let b = go(body, pos, np, d + 1, i, marker);
                Expr::forall_e(binder_name.clone(), t, b, binder_info)
            }
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let t = go(r#type, pos, np, d, i, marker);
                let v = go(value, pos, np, d, i, marker);
                let b = go(body, pos, np, d + 1, i, marker);
                Expr::let_e(decl_name.clone(), t, v, b, nondep)
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => Expr::proj(
                type_name.clone(),
                idx.clone(),
                go(r#struct, pos, np, d, i, marker),
            ),
            _ => e.clone(),
        }
    }
    let marker = lit_marker_name();
    let mut i = 0;
    go(sk, pos, np, 0, &mut i, &marker)
}

fn mk_lit_pattern(vs: &[Vec<Nat>]) -> LitPattern {
    let len = vs[0].len();
    let col = |i: usize| -> Vec<Nat> { vs.iter().map(|v| v[i].clone()).collect() };
    let mut pos = Vec::with_capacity(len);
    let mut np = 0usize;
    for i in 0..len {
        let c = col(i);
        if c.iter().all(|v| v == &c[0]) {
            pos.push(LitPos::Const(c[0].clone()));
        } else if let Some(j) = (0..i).find(|&j| col(j) == c) {
            pos.push(pos[j].clone());
        } else {
            pos.push(LitPos::Param(np));
            np += 1;
        }
    }
    LitPattern { pos, nparams: np }
}

// ---- Locally nameless height markers ----

fn marker_prefix() -> Name {
    Name::str(Name::anonymous(), LString::new("_raw_hgt"))
}

fn mk_marker(k: usize) -> Expr {
    Expr::fvar(FVarId::mk(Name::num(
        marker_prefix(),
        Nat::from_u64(k as u64),
    )))
}

fn marker_height_q(e: &Expr) -> Option<usize> {
    if let ExprView::Fvar { fvar_id } = e.view() {
        if let NameView::Num { pre, i } = fvar_id.name().view() {
            if pre == &marker_prefix() {
                return Some(i.to_u64().unwrap_or(0) as usize);
            }
        }
    }
    None
}

#[derive(Default)]
struct Memo {
    homes: HashMap<usize, Option<usize>>,
    bodies: HashMap<(usize, usize), Expr>,
    keep: Vec<Expr>,
}

fn max_opt(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.max(y)),
        (a, None) => a,
        (None, b) => b,
    }
}

impl Memo {
    fn home_of(&mut self, e: &Expr) -> Option<usize> {
        if !ev::has_fvar(e) {
            return None;
        }
        let addr = e.as_obj().addr();
        if let Some(&h) = self.homes.get(&addr) {
            return h;
        }
        let h = match e.view() {
            ExprView::Fvar { .. } => marker_height_q(e),
            ExprView::App { r#fn: fn_, arg } => max_opt(self.home_of(fn_), self.home_of(arg)),
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => max_opt(self.home_of(binder_type), self.home_of(body)),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let ht = self.home_of(r#type);
                let hv = self.home_of(value);
                let hb = self.home_of(body);
                max_opt(ht, max_opt(hv, hb))
            }
            ExprView::Mdata { expr, .. } => self.home_of(expr),
            ExprView::Proj { r#struct, .. } => self.home_of(r#struct),
            _ => None,
        };
        self.keep.push(e.clone());
        self.homes.insert(addr, h);
        h
    }

    fn height_of(&mut self, e: &Expr) -> usize {
        self.home_of(e).map(|k| k + 1).unwrap_or(0)
    }

    fn body_of(&mut self, e: &Expr, b: &Expr) -> Expr {
        let h = self.height_of(e);
        let key = (b.as_obj().addr(), h);
        if let Some(r) = self.bodies.get(&key) {
            return r.clone();
        }
        let r = instantiate1(b, &mk_marker(h));
        self.keep.push(b.clone());
        self.bodies.insert(key, r.clone());
        r
    }
}

fn count_occ(
    e: &Expr,
    lit_patterns: bool,
    ctx: &mut HashMap<usize, usize>,
    counts: &mut HashMap<(ExprKey, usize), usize>,
    skeletons: &mut HashMap<ExprKey, Vec<Vec<Nat>>>,
    memo: &mut Memo,
) {
    if is_unshared(e) {
        return;
    }
    let home = memo.home_of(e);
    let inst = home.and_then(|k| ctx.get(&k).copied()).unwrap_or(0);
    let key = (ExprKey(e.clone()), inst);
    let c = counts.entry(key).or_insert(0);
    *c += 1;
    if *c > 1 {
        return;
    }
    if lit_patterns && home.is_none() {
        if let Some(sk) = abstract_lits(e, 200) {
            if sk.nodes >= 4 {
                let entry = skeletons.entry(ExprKey(sk.skeleton)).or_default();
                if !entry.contains(&sk.lits) {
                    entry.push(sk.lits);
                }
            }
        }
    }
    match e.view() {
        ExprView::App { r#fn: fn_, arg } => {
            count_occ(fn_, lit_patterns, ctx, counts, skeletons, memo);
            count_occ(arg, lit_patterns, ctx, counts, skeletons, memo);
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            count_occ(binder_type, lit_patterns, ctx, counts, skeletons, memo);
            let h = memo.height_of(e);
            let b = memo.body_of(e, body);
            let prev = ctx.insert(h, e.as_obj().addr());
            count_occ(&b, lit_patterns, ctx, counts, skeletons, memo);
            match prev {
                Some(p) => {
                    ctx.insert(h, p);
                }
                None => {
                    ctx.remove(&h);
                }
            }
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            count_occ(r#type, lit_patterns, ctx, counts, skeletons, memo);
            count_occ(value, lit_patterns, ctx, counts, skeletons, memo);
            let h = memo.height_of(e);
            let b = memo.body_of(e, body);
            let prev = ctx.insert(h, e.as_obj().addr());
            count_occ(&b, lit_patterns, ctx, counts, skeletons, memo);
            match prev {
                Some(p) => {
                    ctx.insert(h, p);
                }
                None => {
                    ctx.remove(&h);
                }
            }
        }
        ExprView::Mdata { expr, .. } => count_occ(expr, lit_patterns, ctx, counts, skeletons, memo),
        ExprView::Proj { r#struct, .. } => {
            count_occ(r#struct, lit_patterns, ctx, counts, skeletons, memo)
        }
        _ => {}
    }
}

// ---- Printer ----

#[derive(Default)]
struct Frame {
    out: String,
    def_out: String,
    lead_kw: Option<String>,
    defs: HashMap<ExprKey, String>,
}

impl Frame {
    fn text(self) -> String {
        let mut s = self.def_out;
        if let Some(kw) = self.lead_kw {
            s.push_str(&kw);
        }
        s.push_str(&self.out);
        s
    }
}

struct Printer<'a, 'm> {
    m: &'a mut MetaM<'m>,
    frames: Vec<Frame>,
    names: Vec<String>,
    height_pos: HashMap<usize, Vec<usize>>,
    binders: Vec<usize>,
    used: HashSet<String>,
    name_next: HashMap<String, usize>,
    name_free: HashMap<String, Vec<usize>>,
    name_suffix: Vec<Option<(String, usize)>>,
    counts: HashMap<(ExprKey, usize), usize>,
    def_names: HashSet<String>,
    def_next: HashMap<String, usize>,
    patterns: HashMap<ExprKey, LitPattern>,
    memo: Memo,
    size: usize,
    max_bytes: usize,
}

fn base_name(n: &Name) -> String {
    let n = erase_macro_scopes(n);
    match n.view() {
        NameView::Str { str: s, .. } if is_ident(s.as_str()) && !is_keyword(s.as_str()) => {
            s.as_str().to_string()
        }
        _ => "x".to_string(),
    }
}

fn share_base(e: &Expr) -> String {
    let head = ev::get_app_fn(e);
    match head.view() {
        ExprView::Const { decl_name, .. } => match decl_name.view() {
            NameView::Str { str: s, .. } if is_ident(s.as_str()) => s.as_str().to_string(),
            _ => "s".to_string(),
        },
        ExprView::Lam { .. } => "fn".to_string(),
        ExprView::ForallE { .. } => "ty".to_string(),
        _ => "s".to_string(),
    }
}

impl<'a, 'm> Printer<'a, 'm> {
    fn check_size(&self) -> MetaR<()> {
        if self.max_bytes != 0 && self.size > self.max_bytes {
            return err_msg(
                self.m,
                &format!("raw delab: output exceeds {} bytes", self.max_bytes),
            );
        }
        Ok(())
    }

    fn emit(&mut self, s: &str) -> MetaR<()> {
        self.frames.last_mut().unwrap().out.push_str(s);
        self.size += s.len();
        self.check_size()
    }

    fn emit_moved(&mut self, s: &str) {
        self.frames.last_mut().unwrap().out.push_str(s);
    }

    fn emit_lead_kw(&mut self, kw: &str) -> MetaR<()> {
        let top = self.frames.last_mut().unwrap();
        if top.lead_kw.is_none() && top.out.is_empty() {
            top.lead_kw = Some(kw.to_string());
            self.size += kw.len();
            self.check_size()
        } else {
            self.emit(kw)
        }
    }

    fn capture(&mut self, f: impl FnOnce(&mut Self) -> MetaR<()>) -> MetaR<String> {
        let top = self.frames.last_mut().unwrap();
        let saved_out = std::mem::take(&mut top.out);
        let saved_kw = top.lead_kw.take();
        f(self)?;
        let top = self.frames.last_mut().unwrap();
        let mut text = top.lead_kw.take().unwrap_or_default();
        text.push_str(&std::mem::replace(&mut top.out, saved_out));
        top.lead_kw = saved_kw;
        Ok(text)
    }

    fn fresh_name(&mut self, n: &Name) -> (String, Option<(String, usize)>) {
        let base = base_name(n);
        if !self.used.contains(&base) {
            return (base, None);
        }
        let mut free = self.name_free.remove(&base).unwrap_or_default();
        let idx = loop {
            if let Some(j) = free.pop() {
                if !self.used.contains(&format!("{base}_{j}")) {
                    break j;
                }
            } else {
                let mut i = self.name_next.get(&base).copied().unwrap_or(1);
                while self.used.contains(&format!("{base}_{i}")) {
                    i += 1;
                }
                self.name_next.insert(base.clone(), i + 1);
                break i;
            }
        };
        self.name_free.insert(base.clone(), free);
        (format!("{base}_{idx}"), Some((base, idx)))
    }

    fn push_binder(&mut self, nm: String, suf: Option<(String, usize)>, hgt: usize, binder: &Expr) {
        let pos = self.names.len();
        self.height_pos.entry(hgt).or_default().push(pos);
        self.binders.push(binder.as_obj().addr());
        self.used.insert(nm.clone());
        self.names.push(nm);
        self.name_suffix.push(suf);
        self.frames.push(Frame::default());
    }

    fn pop_binder(&mut self, hgt: usize) -> Frame {
        let f = self.frames.pop().unwrap();
        if let Some(ps) = self.height_pos.get_mut(&hgt) {
            ps.pop();
        }
        let nm = self.names.pop().unwrap();
        self.used.remove(&nm);
        if let Some((base, idx)) = self.name_suffix.pop().flatten() {
            self.name_free.entry(base).or_default().push(idx);
        }
        self.binders.pop();
        f
    }

    fn share_name(&mut self, e: &Expr, base_opt: Option<&str>) -> String {
        let base = base_opt
            .map(str::to_string)
            .unwrap_or_else(|| share_base(e));
        let mut cand = base.clone();
        if self.def_names.contains(&base) {
            let mut i = self.def_next.get(&base).copied().unwrap_or(1);
            while self.def_names.contains(&format!("{base}_{i}")) {
                i += 1;
            }
            cand = format!("{base}_{i}");
            self.def_next.insert(base, i + 1);
        }
        self.def_names.insert(cand.clone());
        cand
    }

    fn instance_of(&self, k: usize) -> MetaR<usize> {
        let Some(&p) = self.height_pos.get(&k).and_then(|v| v.last()) else {
            return err_msg(self.m, &format!("raw delab: unbound height {k}"));
        };
        Ok(self.binders[p])
    }

    fn is_shared(&mut self, e: &Expr) -> MetaR<bool> {
        if is_unshared(e) || ev::has_loose_bvars(e) {
            return Ok(false);
        }
        let inst = match self.memo.home_of(e) {
            None => 0,
            Some(k) => self.instance_of(k)?,
        };
        Ok(self
            .counts
            .get(&(ExprKey(e.clone()), inst))
            .copied()
            .unwrap_or(0)
            >= 2)
    }

    fn home_frame(&mut self, e: &Expr) -> MetaR<usize> {
        match self.memo.home_of(e) {
            None => Ok(0),
            Some(k) => {
                let Some(&p) = self.height_pos.get(&k).and_then(|v| v.last()) else {
                    return err_msg(self.m, &format!("raw delab: unbound height {k}"));
                };
                Ok(p + 1)
            }
        }
    }

    fn pattern_use_q(&self, e: &Expr) -> Option<(Expr, Vec<Nat>)> {
        if self.patterns.is_empty() || is_atomic(e) || ev::has_loose_bvars(e) {
            return None;
        }
        let sk = abstract_lits(e, 200)?;
        let pat = self.patterns.get(&ExprKey(sk.skeleton.clone()))?;
        let mut args: Vec<Option<Nat>> = vec![None; pat.nparams];
        for (i, v) in sk.lits.iter().enumerate() {
            match &pat.pos[i] {
                LitPos::Const(cv) => {
                    if v != cv {
                        return None;
                    }
                }
                LitPos::Param(p) => match &args[*p] {
                    Some(prev) => {
                        if prev != v {
                            return None;
                        }
                    }
                    None => args[*p] = Some(v.clone()),
                },
            }
        }
        let concrete: Vec<Nat> = args.into_iter().collect::<Option<Vec<_>>>()?;
        let nat_ty = Expr::r#const(name(&["Nat"]), List::nil());
        let n_name = Name::str(Name::anonymous(), LString::new("n"));
        let mut fn_ = fill_lits(&sk.skeleton, &pat.pos, pat.nparams);
        for _ in 0..pat.nparams {
            fn_ = Expr::lam(n_name.clone(), nat_ty.clone(), fn_, BinderInfo::Default);
        }
        Some((fn_, concrete))
    }

    fn is_plain_app(&mut self, e: &Expr) -> MetaR<bool> {
        if !matches!(e.view(), ExprView::App { .. }) {
            return Ok(false);
        }
        if matches!(ev::get_app_fn(e).view(), ExprView::Mvar { .. }) {
            return Ok(false);
        }
        if self.is_shared(e)? {
            return Ok(false);
        }
        if self.pattern_use_q(e).is_some() {
            return Ok(false);
        }
        Ok(case_view_q(self.m, e)?.is_none())
    }

    fn is_app_chain(&mut self, e: &Expr, n: usize) -> MetaR<bool> {
        let mut cur = e.clone();
        for _ in 0..n {
            if !self.is_plain_app(&cur)? {
                return Ok(false);
            }
            cur = match cur.view() {
                ExprView::App { arg, .. } => arg.clone(),
                _ => return Ok(false),
            };
        }
        Ok(true)
    }

    fn split_app(&mut self, e: &Expr) -> MetaR<(Expr, Vec<Expr>)> {
        let mut args = Vec::new();
        let mut cur = e.clone();
        loop {
            match cur.view() {
                ExprView::App { r#fn: fn_, arg } => {
                    args.push(arg.clone());
                    let f = fn_.clone();
                    if !matches!(f.view(), ExprView::App { .. }) || self.is_shared(&f)? {
                        args.reverse();
                        return Ok((f, args));
                    }
                    cur = f;
                }
                _ => {
                    args.reverse();
                    return Ok((cur, args));
                }
            }
        }
    }

    fn def_of(&mut self, e: &Expr, base_opt: Option<&str>) -> MetaR<String> {
        let fi = self.home_frame(e)?;
        let key = ExprKey(e.clone());
        if let Some(n) = self.frames[fi].defs.get(&key) {
            return Ok(n.clone());
        }
        let nm = self.share_name(e, base_opt);
        let text = self.capture(|p| p.pr_core(e))?;
        let def_text = format!("raw_let ${nm} := {text};\n");
        self.size += nm.len() + 14;
        self.check_size()?;
        let home = &mut self.frames[fi];
        home.def_out.push_str(&def_text);
        home.defs.insert(key, nm.clone());
        Ok(nm)
    }

    fn pr(&mut self, e: &Expr) -> MetaR<()> {
        if self.is_shared(e)? {
            let nm = self.def_of(e, None)?;
            return self.emit(&format!("${nm}"));
        }
        if let Some((fn_, args)) = self.pattern_use_q(e) {
            let sb = share_base(e);
            let nm = self.def_of(&fn_, Some(&sb))?;
            self.emit(&format!("(${nm}"))?;
            for a in args {
                self.emit(&format!(" {a}"))?;
            }
            return self.emit(")");
        }
        self.pr_core(e)
    }

    fn pr_arg(&mut self, e: &Expr) -> MetaR<()> {
        match e.view() {
            ExprView::Lam { .. }
            | ExprView::ForallE { .. }
            | ExprView::LetE { .. }
            | ExprView::Proj { .. } => {
                if self.is_shared(e)? {
                    self.pr(e)
                } else {
                    self.emit("(")?;
                    self.pr(e)?;
                    self.emit(")")
                }
            }
            _ => self.pr(e),
        }
    }

    fn pr_binder(
        &mut self,
        e: &Expr,
        is_lam: bool,
        n: &Name,
        t: &Expr,
        b: &Expr,
        bi: BinderInfo,
    ) -> MetaR<()> {
        let (o, c) = match bi {
            BinderInfo::Default => ("(", ")"),
            BinderInfo::Implicit => ("{", "}"),
            BinderInfo::InstImplicit => ("[", "]"),
            BinderInfo::StrictImplicit => ("⦃", "⦄"),
        };
        let kw = if is_lam { "fun " } else { "∀ " };
        self.emit_lead_kw(kw)?;
        self.emit(o)?;
        let ty = self.capture(|p| p.pr(t))?;
        let (nm, suf) = self.fresh_name(n);
        self.emit(&format!("{nm} : "))?;
        self.emit_moved(&ty);
        self.emit(c)?;
        let hgt = self.memo.height_of(e);
        let body = self.memo.body_of(e, b);
        self.push_binder(nm, suf, hgt, e);
        let body_shared = self.is_shared(&body)?;
        self.pr(&body)?;
        let f = self.pop_binder(hgt);
        if f.def_out.is_empty() && f.lead_kw.as_deref() == Some(kw) && !body_shared {
            self.emit(" ")?;
            self.emit_moved(&f.out);
        } else {
            self.emit(if is_lam { " => " } else { ", " })?;
            self.emit_moved(&f.text());
        }
        Ok(())
    }

    fn pr_app(&mut self, e: &Expr) -> MetaR<()> {
        self.emit("(")?;
        let mut cur = e.clone();
        let mut chain = false;
        loop {
            let (f, mut args) = self.split_app(&cur)?;
            if matches!(f.view(), ExprView::Lam { .. }) {
                self.emit("(")?;
                self.pr_core(&f)?;
                self.emit(")")?;
            } else {
                self.pr(&f)?;
            }
            let last = args.pop().unwrap();
            for a in &args {
                self.emit(" ")?;
                self.pr_arg(a)?;
            }
            let keep_chain = if chain {
                self.is_plain_app(&last)?
            } else {
                self.is_app_chain(&last, 4)?
            };
            if keep_chain {
                self.emit(" <| ")?;
                chain = true;
                cur = last;
            } else {
                self.emit(" ")?;
                self.pr_arg(&last)?;
                break;
            }
        }
        self.emit(")")
    }

    fn pr_case(&mut self, v: &CaseView) -> MetaR<()> {
        if !v.extra.is_empty() {
            self.emit("(")?;
        }
        self.emit("case")?;
        if let Some(ref l) = v.motive_lvl {
            check_printable_level(self.m, l)?;
            let mut s = String::new();
            append_levels(&mut s, std::slice::from_ref(l));
            self.emit(&s)?;
        }
        self.emit(" ")?;
        self.pr(&v.major)?;
        self.emit(" : ")?;
        self.pr(&v.major_ty)?;
        let nb = v.ind.num_indices().to_u64().unwrap_or(0) as usize + 1;
        if v.nondep {
            let mut body = v.motive_fn.clone();
            for _ in 0..nb {
                body = match body.view() {
                    ExprView::Lam { body, .. } => body.clone(),
                    _ => break,
                };
            }
            self.emit(" returns ")?;
            self.pr(&body)?;
        } else {
            self.emit(" motive ")?;
            self.pr(&v.motive_fn)?;
        }
        self.emit(" {")?;
        let ind_name = v.ind.to_constant_val().name().clone();
        let env = self.m.inner().env();
        for (i, (minor, ctor)) in v.minors.iter().zip(v.ctors.iter()).enumerate() {
            self.emit(if i == 0 { " " } else { " | " })?;
            let short = name_replace_prefix(ctor, &ind_name, &Name::anonymous());
            let cstr = match short.view() {
                NameView::Str { pre, str: s }
                    if matches!(pre.view(), NameView::Anonymous)
                        && is_ident(s.as_str())
                        && !is_keyword(s.as_str()) =>
                {
                    s.as_str().to_string()
                }
                _ => format!("@{}", name_to_raw(ctor)),
            };
            self.emit(&cstr)?;
            let cci = crate::env::environment::find_q(env.clone(), ctor.clone(), false)
                .get()
                .cloned()
                .expect("ctor");
            let nf = match cci.view() {
                ConstantInfoView::CtorInfo { val } => {
                    val.num_fields().to_u64().unwrap_or(0) as usize
                }
                _ => 0,
            };
            self.pr_alt_binders(minor, nf)?;
        }
        if let Some(ref el) = v.else_alt {
            self.emit(" | _")?;
            if let ExprView::Lam { body, .. } = el.view() {
                if ev::has_loose_bvars(body) {
                    self.pr_alt_binders(el, 1)?;
                } else {
                    self.emit(" => ")?;
                    self.pr(body)?;
                }
            }
        }
        self.emit(" }")?;
        if !v.extra.is_empty() {
            for a in &v.extra {
                self.emit(" ")?;
                self.pr_arg(a)?;
            }
            self.emit(")")?;
        }
        Ok(())
    }

    fn pr_alt_binders(&mut self, e: &Expr, n: usize) -> MetaR<()> {
        if n == 0 {
            self.emit(" => ")?;
            return self.pr(e);
        }
        let mut cur = e.clone();
        let mut names = Vec::with_capacity(n);
        let mut hgts = Vec::with_capacity(n);
        for _ in 0..n {
            let (x, b) = match cur.view() {
                ExprView::Lam {
                    binder_name, body, ..
                } => (binder_name.clone(), body.clone()),
                _ => return err_msg(self.m, &format!("raw delab: expected {n} binders")),
            };
            let (nm, suf) = self.fresh_name(&x);
            let hgt = self.memo.height_of(&cur);
            let body = self.memo.body_of(&cur, &b);
            self.push_binder(nm.clone(), suf, hgt, &cur);
            names.push(nm);
            hgts.push(hgt);
            cur = body;
        }
        self.pr(&cur)?;
        let mut text = String::new();
        for (i, &hgt) in hgts.iter().rev().enumerate() {
            let f = self.pop_binder(hgt);
            text = f.text();
            if i + 1 < n {
                self.emit_moved(&text);
            }
        }
        for nm in &names {
            self.emit(&format!(" {nm}"))?;
        }
        self.emit(" => ")?;
        self.emit_moved(&text);
        Ok(())
    }

    fn pr_hole(&mut self, e: &Expr) -> MetaR<()> {
        let head = ev::get_app_fn(e);
        let mvar_id = match head.view() {
            ExprView::Mvar { mvar_id } => mvar_id.clone(),
            _ => unreachable!(),
        };
        let mctx = self.m.mctx();
        let goal = match crate::data::vocab::metavar_context::get_delayed_mvar_assignment_core_q(
            &mctx, &mvar_id,
        )
        .get()
        {
            Some(d) => d.mvar_id_pending().clone(),
            None => mvar_id.clone(),
        };
        let user_name = crate::data::vocab::metavar_context::mctx_get_decl(&mctx, goal)
            .user_name()
            .clone();
        let mty = crate::data::vocab::metavar_context::mctx_get_decl(&mctx, mvar_id)
            .r#type()
            .clone();
        let inst_pair = instantiate_mvars_core(mctx, mty);
        self.m.set_mctx(inst_pair.snd().clone());
        let mty_inst = inst_pair.fst().clone();
        let args = ev::get_app_args(e.clone());
        let ty = crate::meta::basic_misc::exports::instantiate_forall(self.m, mty_inst, &args)?;
        if ev::has_level_mvar(&ty) {
            return err_msg(
                self.m,
                "raw delab: the term contains universe metavariables, which raw terms cannot express",
            );
        }
        let mut ctx = HashMap::new();
        for (&k, ps) in &self.height_pos {
            if let Some(&p) = ps.last() {
                ctx.insert(k, self.binders[p]);
            }
        }
        let mut dummy_sk = HashMap::new();
        self.memo.keep.push(ty.clone());
        count_occ(
            &ty,
            false,
            &mut ctx,
            &mut self.counts,
            &mut dummy_sk,
            &mut self.memo,
        );

        let nm = if matches!(user_name.view(), NameView::Anonymous)
            || has_macro_scopes(&user_name)
            || !is_printable_name(&user_name)
        {
            "_".to_string()
        } else {
            local_to_raw(&user_name)
        };
        self.emit(&format!("(?{nm} : "))?;
        self.pr(&ty)?;
        self.emit(")")
    }

    fn pr_core(&mut self, e: &Expr) -> MetaR<()> {
        match e.view() {
            ExprView::Bvar { de_bruijn_index } => self.emit(&format!("#{de_bruijn_index}")),
            ExprView::Fvar { fvar_id } => {
                if let Some(k) = marker_height_q(e) {
                    let Some(&p) = self.height_pos.get(&k).and_then(|v| v.last()) else {
                        return err_msg(self.m, &format!("raw delab: unbound height {k}"));
                    };
                    let nm = self.names[p].clone();
                    self.emit(&nm)
                } else {
                    let lctx = self.m.lctx().clone();
                    let Some(decl) =
                        crate::data::vocab::local_context::find_q(lctx, fvar_id.clone())
                            .get()
                            .cloned()
                    else {
                        return err_msg(self.m, "raw delab: unknown free variable");
                    };
                    let un = crate::data::vocab::local_context::user_name(&decl);
                    check_printable_name(self.m, &un)?;
                    self.emit(&local_to_raw(&un))
                }
            }
            ExprView::Mvar { .. } => self.pr_hole(e),
            ExprView::Sort { u } => match u.view() {
                LevelView::Zero => self.emit("Prop"),
                LevelView::Succ { a0 } if matches!(a0.view(), LevelView::Zero) => self.emit("Type"),
                LevelView::Succ { a0 } => {
                    check_printable_level(self.m, a0)?;
                    let mut s = "Type".to_string();
                    append_levels(&mut s, std::slice::from_ref(a0));
                    self.emit(&s)
                }
                _ => {
                    check_printable_level(self.m, u)?;
                    let mut s = "Sort".to_string();
                    append_levels(&mut s, std::slice::from_ref(u));
                    self.emit(&s)
                }
            },
            ExprView::Const { decl_name, us } => {
                check_printable_name(self.m, decl_name)?;
                let ls: Vec<Level> = us.iter().cloned().collect();
                for l in &ls {
                    check_printable_level(self.m, l)?;
                }
                let mut s = format!("@{}", name_to_raw(decl_name));
                if !ls.is_empty() {
                    append_levels(&mut s, &ls);
                }
                self.emit(&s)
            }
            ExprView::Lit { a0: lit } => match lit.view() {
                LiteralView::NatVal { val } => self.emit(&val.to_string()),
                LiteralView::StrVal { val } => self.emit(&str_lit_to_raw(val.as_str())),
                LiteralView::ByteArrayVal { val } => self.emit(&byte_array_quote(
                    LByteArray::cast_ref(val.as_obj()).as_slice(),
                )),
            },
            ExprView::Mdata { expr, .. } => self.pr(expr),
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                check_printable_name(self.m, type_name)?;
                self.emit(&format!("proj @{} {} ", name_to_raw(type_name), idx))?;
                self.pr(r#struct)
            }
            ExprView::App { .. } => {
                if matches!(ev::get_app_fn(e).view(), ExprView::Mvar { .. }) {
                    return self.pr_hole(e);
                }
                if let Some(cv) = case_view_q(self.m, e)? {
                    return self.pr_case(&cv);
                }
                self.pr_app(e)
            }
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => self.pr_binder(e, true, binder_name, binder_type, body, binder_info),
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => self.pr_binder(e, false, binder_name, binder_type, body, binder_info),
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                self.emit(if nondep { "have " } else { "let " })?;
                let t_doc = self.capture(|p| p.pr(r#type))?;
                let v_doc = self.capture(|p| p.pr(value))?;
                let (nm, suf) = self.fresh_name(decl_name);
                self.emit(&format!("{nm} : "))?;
                self.emit_moved(&t_doc);
                self.emit(" := ")?;
                self.emit_moved(&v_doc);
                self.emit("; ")?;
                let hgt = self.memo.height_of(e);
                let b = self.memo.body_of(e, body);
                self.push_binder(nm, suf, hgt, e);
                self.pr(&b)?;
                let f = self.pop_binder(hgt);
                self.emit_moved(&f.text());
                Ok(())
            }
        }
    }
}

/// Inline constants created since `old_env` (excluding sparse `casesOn` and reserved names).
pub fn inline_new_consts(c: &mut CoreM<'_>, old_env: &LeanEnvironment, e: &Expr) -> MetaR<Expr> {
    let env = c.env();
    let is_new = |n: &Name| -> bool {
        crate::env::environment::find_q(old_env.clone(), n.clone(), false)
            .get()
            .is_none()
            && crate::env::environment::find_q(env.clone(), n.clone(), false)
                .get()
                .is_some()
            && !is_sparse_cases_on(env.clone(), n.clone())
            && !is_reserved_name(env.clone(), n.clone())
    };
    fn go(
        env: &LeanEnvironment,
        is_new: &dyn Fn(&Name) -> bool,
        e: &Expr,
        memo: &mut HashMap<usize, Expr>,
        keep: &mut Vec<Expr>,
    ) -> Expr {
        let addr = e.as_obj().addr();
        if let Some(r) = memo.get(&addr) {
            return r.clone();
        }
        let head = ev::get_app_fn(e);
        if let ExprView::Const { decl_name, us } = head.view() {
            if is_new(decl_name) {
                if let Some(ci) =
                    crate::env::environment::find_q(env.clone(), decl_name.clone(), false)
                        .get()
                        .cloned()
                {
                    if let Some(val) = crate::data::vocab::declaration::value_q(ci.clone(), true)
                        .get()
                        .cloned()
                    {
                        let cv = crate::data::vocab::declaration::to_constant_val(&ci);
                        let v = expr_instantiate_level_params(&val, cv.level_params(), us);
                        let args: Vec<Expr> = ev::get_app_args(e.clone()).iter().cloned().collect();
                        let mut k = 0usize;
                        let mut body = v;
                        while k < args.len() {
                            if let ExprView::Lam { body: b2, .. } = body.view() {
                                body = b2.clone();
                                k += 1;
                            } else {
                                break;
                            }
                        }
                        let args_arr = LArray::from_vec(args.clone());
                        let inst = crate::meta::infer_type::instantiate_beta_rev_range(
                            &body, 0, k, &args_arr,
                        );
                        let next = ev::mk_app_n(inst, &LArray::from_vec(args[k..].to_vec()));
                        let res = go(env, is_new, &next, memo, keep);
                        keep.push(e.clone());
                        memo.insert(addr, res.clone());
                        return res;
                    }
                }
            }
        }
        let res = match e.view() {
            ExprView::App { r#fn: fn_, arg } => {
                let f = go(env, is_new, fn_, memo, keep);
                let a = go(env, is_new, arg, memo, keep);
                update_app_bang(e.clone(), f, a)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let t = go(env, is_new, binder_type, memo, keep);
                let b = go(env, is_new, body, memo, keep);
                crate::data::vocab::expr3::update_lambda_e_bang(e.clone(), t, b)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let t = go(env, is_new, binder_type, memo, keep);
                let b = go(env, is_new, body, memo, keep);
                crate::data::vocab::expr3::update_forall_e_bang(e.clone(), t, b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = go(env, is_new, r#type, memo, keep);
                let v = go(env, is_new, value, memo, keep);
                let b = go(env, is_new, body, memo, keep);
                crate::data::vocab::expr3::update_let_e_bang(e.clone(), t, v, b)
            }
            ExprView::Mdata { expr, .. } => {
                let b = go(env, is_new, expr, memo, keep);
                update_mdata_bang(e.clone(), b)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = go(env, is_new, r#struct, memo, keep);
                update_proj_bang(e.clone(), b)
            }
            _ => e.clone(),
        };
        keep.push(e.clone());
        memo.insert(addr, res.clone());
        res
    }
    let mut memo = HashMap::new();
    let mut keep = Vec::new();
    Ok(go(&env, &is_new, e, &mut memo, &mut keep))
}

/// Print `e` in raw syntax (`Lean.Elab.RawTerm.Delab.exprToRaw`).
pub fn expr_to_raw(
    m: &mut MetaM<'_>,
    e: &Expr,
    share: bool,
    max_bytes: usize,
    lit_patterns: bool,
) -> MetaR<String> {
    if ev::has_level_mvar(e) {
        return err_msg(
            m,
            "raw delab: the term contains universe metavariables, which raw terms cannot express",
        );
    }
    let e = strip_mdata(e);
    let mut counts = HashMap::new();
    let mut skeletons = HashMap::new();
    let mut memo = Memo::default();
    if share {
        let mut ctx = HashMap::new();
        count_occ(
            &e,
            lit_patterns,
            &mut ctx,
            &mut counts,
            &mut skeletons,
            &mut memo,
        );
    }
    let mut patterns = HashMap::new();
    for (sk, vs) in skeletons {
        if vs.len() >= 2 {
            patterns.insert(sk, mk_lit_pattern(&vs));
        }
    }
    let mut used = HashSet::new();
    let lctx = m.lctx();
    for decl in lctx_decls(lctx) {
        let fvar_e = Expr::fvar(crate::data::vocab::local_context::fvar_id(&decl));
        if marker_height_q(&fvar_e).is_some() {
            return err_msg(
                m,
                "raw delab: local has a free variable id reserved by the raw term printer",
            );
        }
        used.insert(local_to_raw(&crate::data::vocab::local_context::user_name(
            &decl,
        )));
    }
    let mut pr = Printer {
        m,
        frames: vec![Frame::default()],
        names: Vec::new(),
        height_pos: HashMap::new(),
        binders: Vec::new(),
        used,
        name_next: HashMap::new(),
        name_free: HashMap::new(),
        name_suffix: Vec::new(),
        counts,
        def_names: HashSet::new(),
        def_next: HashMap::new(),
        patterns,
        memo,
        size: 0,
        max_bytes,
    };
    pr.pr(&e)?;
    Ok(pr.frames.remove(0).text())
}
