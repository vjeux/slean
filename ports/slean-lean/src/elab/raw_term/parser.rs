//! Port of Lean v4.38.0-rc2's `src/Lean/Elab/RawTerm/Parser.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): fast recursive-descent parser for `raw⟦ … ⟧` directly
//! into `Expr` (with `raw_let $m`, holes `?h : T`, tactic holes `?(tac) : T`, instance holes
//! `?[] : T`, `case`, `<|`, `proj`, literals, and optional `raw.check`).

#![forbid(unsafe_code)]

use crate::core::rt::core_m::CoreOps as _;
use crate::data::vocab::expr as ev;
use crate::data::vocab::message_format::string_to_message_data_port;
use crate::elab::raw_term::case::{
    catch_all_hyp_type, minor_domains, mk_cases_on_name, mk_ctor_idx_name, motive_binders,
};
use crate::elab::raw_term::check::{check_term, fresh_fvar, locate_error};
use crate::elab::raw_term::lexer::{
    self, LexError, binder_bracket_at_q, byte_at, decode_at, is_digit_b, is_id_first, is_kw_at,
    is_tok_at, is_underscore_at, meta_name_at_q, mk_name_of, scan_byte_array_lit, scan_name,
    scan_name_at_q, scan_nat, scan_str_lit, skip_ws, substr,
};
use crate::elab::raw_term::subst::{
    LiftCache, beta_memo, instantiate_slice, lift_memo, loose_bvar_range,
};
use crate::meta::basic::MetaOps as _;
use crate::meta::imports::{
    expr_instantiate_level_params, expr_instantiate_rev, instantiate_mvars_core,
};
use crate::tactic::calls::{abstract_, lctx_decls, name_append, synth_instance};
use lean_obj::{LArray, LByteArray, LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{
    Name, NameApi as _, PosRaw, PosRawApi as _, Syntax, SyntaxApi as _,
};
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
use lean_types::lean::data::position::FileMapApi as _;
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi as _, ConstructorVal, ConstructorValApi as _, InductiveVal,
    InductiveValApi as _,
};
use lean_types::lean::exception::{Exception, ExceptionApi as _};
use lean_types::lean::expr::{
    BinderInfo, Expr, ExprApi as _, ExprView, FVarId, Literal, LiteralApi as _, MVarId,
};
use lean_types::lean::level::{Level, LevelApi as _};
use lean_types::lean::local_context::{LocalContext, LocalDeclApi as _, LocalDeclKind};
use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi as _, MetavarKind};
use lean_types::lean::syntax::{Range, RangeApi as _};
use lean_types::monad::MetaM;
use lean_types::{ByteArray, List, ListApi as _, OptionApi as _, ProdApi as _};
use std::collections::HashMap;

pub type MetaR<T> = Result<T, Exception>;

#[derive(Clone)]
pub struct TacHole {
    pub mvar_id: MVarId,
    pub tac: Syntax,
}

pub struct ParseResult {
    pub expr: Expr,
    pub holes: Vec<MVarId>,
    pub tac_holes: Vec<TacHole>,
}

#[derive(Clone)]
struct Binder {
    name: Name,
    ty: Expr,
    value: Option<Expr>,
    nondep: bool,
    bi: BinderInfo,
    shadowed: Option<usize>,
}

#[derive(Clone)]
struct MetaLet {
    value: Expr,
    depth: usize,
    id: usize,
    def_pos: usize,
}

#[derive(Clone)]
struct HoleTeleEntry {
    ty: Expr,
    let_tv: Option<(Expr, Expr)>,
}

struct Parser<'a, 'm> {
    m: &'a mut MetaM<'m>,
    inp: &'a [u8],
    pos: usize,
    src_offset: usize,
    allow_holes: bool,
    prep: &'a mut dyn FnMut(&mut MetaM<'m>, Expr) -> MetaR<Expr>,
    record: bool,
    meta_let_def: Option<(Name, usize)>,

    stack: Vec<Binder>,
    names: HashMap<Name, usize>,
    metas: HashMap<Name, MetaLet>,
    next_meta_id: usize,
    meta_copies: HashMap<(usize, usize), Expr>,
    fvars: Vec<Expr>,
    lctxs: Vec<LocalContext>,
    linsts: Vec<LArray<LocalInstance>>,
    holes: Vec<MVarId>,
    tac_holes: Vec<TacHole>,
    outer_locals: Option<HashMap<Name, Expr>>,
    dep_lets: Vec<usize>,
    hole_tele: Vec<HoleTeleEntry>,
    positions: HashMap<usize, usize>,
    keep: Vec<Expr>,
    meta_uses: HashMap<usize, (Name, usize)>,
    lift_cache: LiftCache,
}

fn ref_at(src_offset: usize, p: usize) -> Syntax {
    let r = Range::mk(
        PosRaw::mk(Nat::from_u64((src_offset + p) as u64)),
        PosRaw::mk(Nat::from_u64((src_offset + p + 1) as u64)),
    );
    crate::data::vocab::syntax::of_range(r, false)
}

fn name_str(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

fn mk_lambdas(bs: &[Binder], body: Expr) -> Expr {
    bs.iter().rev().fold(body, |e, b| {
        Expr::lam(b.name.clone(), b.ty.clone(), e, b.bi)
    })
}

fn mk_foralls(bs: &[Binder], body: Expr) -> Expr {
    bs.iter().rev().fold(body, |e, b| {
        Expr::forall_e(b.name.clone(), b.ty.clone(), e, b.bi)
    })
}

fn shift_for_lets(
    cache: &mut LiftCache,
    dep_lets: &[usize],
    k: usize,
    extra: usize,
    e: &Expr,
) -> Expr {
    let range = loose_bvar_range(e);
    if range == 0 {
        return e.clone();
    }
    let subst: Vec<Expr> = (0..range)
        .map(|i| {
            let idx = i + extra + dep_lets[k] - dep_lets[k - i];
            Expr::bvar(Nat::from_u64(idx as u64))
        })
        .collect();
    instantiate_slice(cache, e, &subst)
}

impl<'a, 'm> Parser<'a, 'm> {
    fn err_at<T>(&self, p: usize, msg: &str) -> MetaR<T> {
        Err(Exception::error(
            ref_at(self.src_offset, p),
            string_to_message_data_port(LString::new(msg)),
        ))
    }

    fn err<T>(&self, msg: &str) -> MetaR<T> {
        self.err_at(self.pos, msg)
    }

    fn lift_lex<T>(&self, r: Result<T, LexError>) -> MetaR<T> {
        match r {
            Ok(v) => Ok(v),
            Err(e) => {
                let mut md = string_to_message_data_port(LString::new(&e.msg));
                if let Some(h) = e.hint {
                    md = crate::m!(
                        md,
                        crate::data::vocab::message::message_hint_prime(
                            string_to_message_data_port(LString::new(&h))
                        )
                    );
                }
                Err(Exception::error(ref_at(self.src_offset, e.pos), md))
            }
        }
    }

    #[inline]
    fn peek(&self) -> u8 {
        byte_at(self.inp, self.pos)
    }

    #[inline]
    fn advance(&mut self, n: usize) {
        self.pos = skip_ws(self.inp, self.pos + n);
    }

    #[inline]
    fn next_is_tok(&self, tok: &str) -> bool {
        is_tok_at(self.inp, self.pos, tok)
    }

    fn expect_tok(&mut self, tok: &str) -> MetaR<()> {
        if self.next_is_tok(tok) {
            self.advance(tok.len());
            Ok(())
        } else {
            self.err(&format!("expected `{tok}`"))
        }
    }

    #[inline]
    fn next_is_kw(&self, kw: &str) -> bool {
        is_kw_at(self.inp, self.pos, kw)
    }

    fn read_binder_name(&mut self) -> MetaR<Name> {
        if is_underscore_at(self.inp, self.pos) {
            self.advance(1);
            return Ok(Name::anonymous());
        }
        let Some(l) = scan_name_at_q(self.inp, self.pos) else {
            return self.err("expected identifier");
        };
        self.pos = skip_ws(self.inp, l.stop);
        Ok(l.val)
    }

    fn read_name(&mut self, msg: &str) -> MetaR<Name> {
        let Some(l) = scan_name_at_q(self.inp, self.pos) else {
            return self.err(msg);
        };
        self.pos = skip_ws(self.inp, l.stop);
        Ok(l.val)
    }

    fn read_nat(&mut self) -> MetaR<Nat> {
        let Some(l) = scan_nat(self.inp, self.pos) else {
            return self.err("expected numeral");
        };
        self.pos = skip_ws(self.inp, l.stop);
        Ok(l.val)
    }

    fn depth(&self) -> usize {
        self.stack.len()
    }

    fn push_binder(&mut self, mut b: Binder) {
        let i = self.stack.len();
        if !matches!(
            b.name.view(),
            lean_types::init::prelude::NameView::Anonymous
        ) {
            b.shadowed = self.names.insert(b.name.clone(), i);
        }
        self.stack.push(b);
    }

    fn pop_binder(&mut self) -> Binder {
        let b = self.stack.pop().expect("pop_binder");
        if !matches!(
            b.name.view(),
            lean_types::init::prelude::NameView::Anonymous
        ) {
            match b.shadowed {
                Some(j) => {
                    self.names.insert(b.name.clone(), j);
                }
                None => {
                    self.names.remove(&b.name);
                }
            }
        }
        if self.dep_lets.len() > self.stack.len() + 1 {
            self.dep_lets.pop();
        }
        if self.hole_tele.len() > self.stack.len() {
            self.hole_tele.pop();
        }
        if self.fvars.len() > self.stack.len() {
            self.fvars.pop();
            self.lctxs.pop();
            self.linsts.pop();
        }
        b
    }

    fn pop_binders(&mut self, n: usize) -> Vec<Binder> {
        let mut bs = Vec::with_capacity(n);
        for _ in 0..n {
            bs.push(self.pop_binder());
        }
        bs.reverse();
        bs
    }

    fn materialize(&mut self, d: usize) -> MetaR<()> {
        if self.fvars.len() >= d {
            return Ok(());
        }
        for i in self.fvars.len()..d {
            let b = self.stack[i].clone();
            let fvars_arr = LArray::from_vec(self.fvars.clone());
            let ty_inst = expr_instantiate_rev(&b.ty, &fvars_arr);
            let ty = (self.prep)(self.m, ty_inst)?;
            let fid: FVarId = fresh_fvar(self.m);
            let lctx = self.lctxs.last().unwrap().clone();
            let nm = if matches!(
                b.name.view(),
                lean_types::init::prelude::NameView::Anonymous
            ) {
                Name::str(Name::anonymous(), LString::new("x✝"))
            } else {
                b.name.clone()
            };
            let new_lctx = match b.value {
                Some(ref v) => {
                    let v_inst = expr_instantiate_rev(v, &fvars_arr);
                    let pv = (self.prep)(self.m, v_inst)?;
                    crate::data::vocab::local_context::mk_let_decl(
                        lctx,
                        fid.clone(),
                        nm,
                        ty.clone(),
                        pv,
                        b.nondep,
                        LocalDeclKind::Default,
                    )
                }
                None => crate::data::vocab::local_context::mk_local_decl(
                    lctx,
                    fid.clone(),
                    nm,
                    ty.clone(),
                    b.bi,
                    LocalDeclKind::Default,
                ),
            };
            let mut li = self.linsts.last().unwrap().clone();
            if matches!(b.bi, BinderInfo::InstImplicit) {
                let cls_opt = crate::meta::basic_misc::exports::is_class_q(self.m, ty.clone())?;
                if let Some(class_name) = cls_opt.get().cloned() {
                    li = li.push(LocalInstance::mk(class_name, Expr::fvar(fid.clone())));
                }
            }
            self.fvars.push(Expr::fvar(fid));
            self.lctxs.push(new_lctx);
            self.linsts.push(li);
        }
        Ok(())
    }

    fn outer_local_q(&mut self, n: &Name) -> Option<Expr> {
        if self.outer_locals.is_none() {
            let mut map = HashMap::new();
            let lctx0 = &self.lctxs[0];
            for decl in lctx_decls(lctx0) {
                let e = Expr::fvar(crate::data::vocab::local_context::fvar_id(&decl));
                map.insert(crate::data::vocab::local_context::user_name(&decl), e);
            }
            self.outer_locals = Some(map);
        }
        self.outer_locals.as_ref().unwrap().get(n).cloned()
    }

    fn hole_type(&mut self, ty: &Expr) -> Expr {
        let d = self.depth();
        while self.dep_lets.len() <= d {
            let k = self.dep_lets.len() - 1;
            let b = &self.stack[k];
            let inc = usize::from(b.value.is_some() && !b.nondep);
            self.dep_lets.push(self.dep_lets[k] + inc);
        }
        if self.dep_lets[d] == 0 {
            return self.stack.iter().rev().fold(ty.clone(), |e, b| {
                let bi = if b.value.is_some() {
                    BinderInfo::Default
                } else {
                    b.bi
                };
                Expr::forall_e(b.name.clone(), b.ty.clone(), e, bi)
            });
        }
        while self.hole_tele.len() < d {
            let k = self.hole_tele.len();
            let b = &self.stack[k];
            let let_tv = match (&b.value, b.nondep) {
                (Some(v), false) => Some((
                    shift_for_lets(&mut self.lift_cache, &self.dep_lets, k, 1, &b.ty),
                    shift_for_lets(&mut self.lift_cache, &self.dep_lets, k, 1, v),
                )),
                _ => None,
            };
            self.hole_tele.push(HoleTeleEntry {
                ty: shift_for_lets(&mut self.lift_cache, &self.dep_lets, k, 0, &b.ty),
                let_tv,
            });
        }
        let mut e = shift_for_lets(&mut self.lift_cache, &self.dep_lets, d, 0, ty);
        for k in (0..d).rev() {
            let b = &self.stack[k];
            let te = &self.hole_tele[k];
            e = match &te.let_tv {
                Some((t2, v2)) => Expr::forall_e(
                    b.name.clone(),
                    te.ty.clone(),
                    Expr::let_e(b.name.clone(), t2.clone(), v2.clone(), e, false),
                    BinderInfo::Default,
                ),
                None => {
                    let bi = if b.value.is_some() {
                        BinderInfo::Default
                    } else {
                        b.bi
                    };
                    Expr::forall_e(b.name.clone(), te.ty.clone(), e, bi)
                }
            };
        }
        e
    }

    fn mk_hole(&mut self, name: Name, ty: Expr, tac: Option<Syntax>) -> MetaR<Expr> {
        if !self.allow_holes {
            return self.err("holes are not allowed here");
        }
        let d = self.depth();
        self.materialize(d)?;
        let xs = LArray::from_vec(self.fvars[..d].to_vec());
        let lctx = self.lctxs[d].clone();
        let linst = self.linsts[d].clone();
        let ty_inst = expr_instantiate_rev(&ty, &xs);
        let prepped_ty = (self.prep)(self.m, ty_inst)?;
        let mvar = crate::meta::meta_basic::mk_fresh_expr_mvar_at(
            self.m,
            lctx,
            linst,
            prepped_ty,
            MetavarKind::SyntheticOpaque as u8,
            name,
            Nat::small(0),
        );
        let mvar_id = match mvar.view() {
            ExprView::Mvar { mvar_id } => mvar_id.clone(),
            _ => unreachable!("mk_fresh_expr_mvar_at returns MVar"),
        };
        match tac {
            Some(t) => self.tac_holes.push(TacHole {
                mvar_id: mvar_id.clone(),
                tac: t,
            }),
            None => self.holes.push(mvar_id.clone()),
        }
        if d == 0 {
            return Ok(mvar);
        }
        let aux_ty = self.hole_type(&ty);
        let aux = crate::meta::meta_basic::mk_fresh_expr_mvar_at(
            self.m,
            self.lctxs[0].clone(),
            self.linsts[0].clone(),
            aux_ty,
            MetavarKind::SyntheticOpaque as u8,
            Name::anonymous(),
            Nat::from_u64(d as u64),
        );
        let aux_id = match aux.view() {
            ExprView::Mvar { mvar_id } => mvar_id.clone(),
            _ => unreachable!(),
        };
        let mctx = self.m.mctx();
        let new_mctx = {
            lean_obj::import! {
                fn f_delayed_lam_0(fvars: Obj, pending: Obj, b: Obj, h: Obj, m: Obj, mctx: Obj) -> Obj
                    = "l_Lean_assignDelayedMVar___redArg___lam__0";
            }
            lean_types::lean::metavar_context::MetavarContext::from_obj(f_delayed_lam_0(
                xs.into_obj(),
                mvar_id.into_obj(),
                Obj::boxed(0),
                Obj::boxed(0),
                aux_id.into_obj(),
                mctx.into_obj(),
            ))
        };
        self.m.set_mctx(new_mctx);
        let bvars: Vec<Expr> = (0..d)
            .rev()
            .map(|i| Expr::bvar(Nat::from_u64(i as u64)))
            .collect();
        Ok(ev::mk_app_n(aux, &LArray::from_vec(bvars)))
    }

    // ---- Levels ----

    fn parse_level(&mut self) -> MetaR<Level> {
        let b = self.peek();
        let mut l = if is_digit_b(b) {
            let n = self.read_nat()?;
            crate::data::vocab::level::of_nat(&n)
        } else if b == b'(' {
            self.advance(1);
            let l = if self.next_is_kw("max") {
                self.advance(3);
                let a = self.parse_level()?;
                let b = self.parse_level()?;
                crate::data::vocab::level::mk_level_max(a, b)
            } else if self.next_is_kw("imax") {
                self.advance(4);
                let a = self.parse_level()?;
                let b = self.parse_level()?;
                crate::data::vocab::level::mk_level_imax(a, b)
            } else if self.next_is_kw("succ") {
                self.advance(4);
                let a = self.parse_level()?;
                crate::data::vocab::level::mk_level_succ(a)
            } else {
                return self.err("expected `max`, `imax` or `succ`");
            };
            self.expect_tok(")")?;
            l
        } else {
            let n = self.read_name("expected universe level")?;
            Level::param(n)
        };
        while self.peek() == b'+' {
            self.advance(1);
            let n = self.read_nat()?.to_u64().unwrap_or(0);
            for _ in 0..n {
                l = crate::data::vocab::level::mk_level_succ(l);
            }
        }
        Ok(l)
    }

    fn parse_levels_opt(&mut self, after_name: usize) -> MetaR<Vec<Level>> {
        if is_tok_at(self.inp, after_name, ".{") {
            self.pos = skip_ws(self.inp, after_name + 2);
            let mut ls = Vec::new();
            if self.peek() != b'}' {
                ls.push(self.parse_level()?);
                while self.peek() == b',' {
                    self.advance(1);
                    ls.push(self.parse_level()?);
                }
            }
            self.expect_tok("}")?;
            Ok(ls)
        } else {
            self.pos = skip_ws(self.inp, after_name);
            Ok(Vec::new())
        }
    }

    // ---- Recording ----

    fn record_pos(&mut self, e: &Expr, p: usize) {
        if self.record {
            let addr = e.as_obj().addr();
            if !self.positions.contains_key(&addr) {
                self.positions.insert(addr, p);
                self.keep.push(e.clone());
            }
        }
    }

    fn record_meta_use(&mut self, e: &Expr, n: Name, def_pos: usize) {
        if self.record {
            self.meta_uses.insert(e.as_obj().addr(), (n, def_pos));
            self.keep.push(e.clone());
        }
    }

    // ---- Terms ----

    fn parse_term(&mut self) -> MetaR<Expr> {
        if !self.record {
            return self.parse_term_core();
        }
        let p = self.pos;
        let e = self.parse_term_core()?;
        self.record_pos(&e, p);
        Ok(e)
    }

    fn parse_term_core(&mut self) -> MetaR<Expr> {
        let p = self.pos;
        let b = byte_at(self.inp, p);
        if b == b'(' {
            return self.parse_app();
        }
        if b == b'@' {
            return self.parse_const();
        }
        if b == b'$' {
            return self.parse_meta();
        }
        if b == b'?' {
            return self.parse_hole();
        }
        if b == b'#' {
            self.advance(1);
            let n = self.read_nat()?;
            return Ok(Expr::bvar(n));
        }
        if is_digit_b(b) {
            let n = self.read_nat()?;
            return Ok(Expr::lit(Literal::nat_val(n)));
        }
        if b == b'"' {
            let l = self.lift_lex(scan_str_lit(self.inp, self.pos))?;
            self.pos = skip_ws(self.inp, l.stop);
            return Ok(Expr::lit(Literal::str_val(LString::new(&l.val))));
        }
        if is_tok_at(self.inp, p, "b\"") {
            let l = self.lift_lex(scan_byte_array_lit(self.inp, self.pos))?;
            self.pos = skip_ws(self.inp, l.stop);
            let ba = ByteArray::from_obj(LByteArray::from_slice(&l.val).into_obj());
            return Ok(Expr::lit(Literal::byte_array_val(ba)));
        }
        let (c, n) = decode_at(self.inp, p);
        if c == '∀' {
            self.advance(n);
            return self.parse_forall();
        }
        if c == 'λ' {
            self.advance(n);
            return self.parse_fun();
        }
        if b != 0 && (is_id_first(c) || c == '«') {
            let e = scan_name(self.inp, p);
            match substr(self.inp, p, e) {
                "fun" => {
                    self.advance(3);
                    self.parse_fun()
                }
                "forall" => {
                    self.advance(6);
                    self.parse_forall()
                }
                "let" => {
                    self.advance(3);
                    self.parse_let(false)
                }
                "raw_let" => {
                    self.advance(7);
                    self.parse_meta_let()
                }
                "have" => {
                    self.advance(4);
                    self.parse_let(true)
                }
                "proj" => {
                    self.advance(4);
                    self.parse_proj()
                }
                "Prop" => {
                    self.advance(4);
                    Ok(Expr::sort(Level::zero()))
                }
                "Sort" => {
                    let ls = self.parse_levels_opt(e)?;
                    Ok(Expr::sort(
                        ls.into_iter().next().unwrap_or_else(Level::zero),
                    ))
                }
                "Type" => {
                    let ls = self.parse_levels_opt(e)?;
                    let l = ls.into_iter().next().unwrap_or_else(Level::zero);
                    Ok(Expr::sort(crate::data::vocab::level::mk_level_succ(l)))
                }
                "case" => {
                    let ls = self.parse_levels_opt(e)?;
                    self.parse_case(ls)
                }
                _ => {
                    let nm = mk_name_of(self.inp, p, e);
                    self.pos = skip_ws(self.inp, e);
                    if let Some(&idx) = self.names.get(&nm) {
                        return Ok(Expr::bvar(Nat::from_u64(
                            (self.stack.len() - 1 - idx) as u64,
                        )));
                    }
                    if let Some(x) = self.outer_local_q(&nm) {
                        return Ok(x);
                    }
                    self.err_at(
                        p,
                        &format!(
                            "unknown local `{}` (use `@{}` for constants)",
                            name_str(&nm),
                            name_str(&nm)
                        ),
                    )
                }
            }
        } else if b == 0 {
            self.err("unexpected end of input")
        } else {
            self.err(&format!("unexpected character `{c}`"))
        }
    }

    fn parse_args(&mut self) -> MetaR<Vec<Expr>> {
        let mut args = Vec::new();
        while self.peek() != b')' {
            if self.peek() == 0 {
                return self.err("expected `)`");
            }
            if self.next_is_tok("<|") {
                break;
            }
            args.push(self.parse_term()?);
        }
        Ok(args)
    }

    fn mk_app_seg(&mut self, pos: usize, f: Expr, args: Vec<Expr>) -> Expr {
        if !(byte_at(self.inp, pos) == b'$' && matches!(f.view(), ExprView::Lam { .. })) {
            return ev::mk_app_n(f, &LArray::from_vec(args));
        }
        let r = beta_memo(&mut self.lift_cache, &f, &args);
        if self.record {
            if let Some(n) = meta_name_at_q(self.inp, pos) {
                if let Some(def_pos) = self.metas.get(&n).map(|ml| ml.def_pos) {
                    if !args.iter().any(|a| a.as_obj().addr() == r.as_obj().addr()) {
                        self.record_meta_use(&r, n, def_pos);
                    }
                }
            }
        }
        r
    }

    fn parse_app(&mut self) -> MetaR<Expr> {
        self.advance(1);
        let seg_pos = self.pos;
        let f = self.parse_term()?;
        let args = self.parse_args()?;
        if self.peek() == b')' {
            self.advance(1);
            return Ok(self.mk_app_seg(seg_pos, f, args));
        }
        let mut segs = vec![(seg_pos, f, args)];
        loop {
            self.advance(2); // `<|`
            let sp = self.pos;
            let sf = self.parse_term()?;
            let sa = self.parse_args()?;
            segs.push((sp, sf, sa));
            if self.peek() == b')' {
                break;
            }
        }
        self.advance(1);
        let (lp, lf, la) = segs.pop().unwrap();
        let mut r = self.mk_app_seg(lp, lf, la);
        self.record_pos(&r, lp);
        for (sp, sf, mut sa) in segs.into_iter().rev() {
            sa.push(r);
            r = self.mk_app_seg(sp, sf, sa);
            self.record_pos(&r, sp);
        }
        Ok(r)
    }

    fn parse_const(&mut self) -> MetaR<Expr> {
        let p = self.pos + 1;
        let Some(l) = scan_name_at_q(self.inp, p) else {
            return self.err_at(p, "expected constant name after `@`");
        };
        let n = l.val;
        let ls = self.parse_levels_opt(l.stop)?;
        let env = self.m.inner().env();
        if crate::env::environment::find_q(env.clone(), n.clone(), false)
            .get()
            .is_none()
            && crate::env::resolve_name::is_reserved_name(env, n.clone())
        {
            crate::meta::reserved_name_action::execute_reserved_name_action(
                self.m.inner_mut(),
                n.clone(),
            )?;
        }
        let env = self.m.inner().env();
        let Some(ci) = crate::env::environment::find_q(env, n.clone(), false)
            .get()
            .cloned()
        else {
            return self.err_at(p, &format!("unknown constant `{}`", name_str(&n)));
        };
        let cv = crate::data::vocab::declaration::to_constant_val(&ci);
        let expected = cv.level_params().iter().count();
        if expected != ls.len() {
            return self.err_at(
                p,
                &format!(
                    "constant `{}` expects {} universe levels, got {}",
                    name_str(&n),
                    expected,
                    ls.len()
                ),
            );
        }
        Ok(Expr::r#const(n, List::from_vec(ls)))
    }

    fn parse_meta(&mut self) -> MetaR<Expr> {
        let p = self.pos + 1;
        let Some(l) = scan_name_at_q(self.inp, p) else {
            return self.err_at(p, "expected name after `$`");
        };
        let n = l.val;
        self.pos = skip_ws(self.inp, l.stop);
        let Some(ml) = self.metas.get(&n).cloned() else {
            return self.err_at(p, &format!("unknown meta-let `${}`", name_str(&n)));
        };
        let d = self.depth();
        if !ev::has_loose_bvars(&ml.value) || d == ml.depth {
            return Ok(ml.value);
        }
        if let Some(c) = self.meta_copies.get(&(ml.id, d)) {
            return Ok(c.clone());
        }
        let c = lift_memo(&mut self.lift_cache, &ml.value, d - ml.depth, 0);
        self.meta_copies.insert((ml.id, d), c.clone());
        self.record_meta_use(&c, n, ml.def_pos);
        Ok(c)
    }

    fn parse_hole(&mut self) -> MetaR<Expr> {
        let p = self.pos;
        self.advance(1);
        if self.peek() == b'(' {
            return self.parse_tac_hole(p);
        }
        if self.peek() == b'[' {
            return self.parse_inst_hole(p);
        }
        let name = self.read_binder_name()?;
        let ty = if self.next_is_tok(":") && !self.next_is_tok(":=") {
            self.advance(1);
            self.parse_term()?
        } else {
            return self.err_at(p, "missing type annotation for this hole, use `?h : T`");
        };
        self.mk_hole(name, ty, None)
    }

    fn parse_tac_hole(&mut self, p: usize) -> MetaR<Expr> {
        self.advance(1); // `(`
        let cold = self.m.core().context().to_cold();
        let file_map = cold.file_map().clone();
        let file_src = file_map.source().as_str().to_string();
        let source = std::str::from_utf8(self.inp).unwrap_or("").to_string();
        let stop = self.src_offset + self.inp.len();
        let file_name = cold.file_name().clone();
        let (ictx, base) = if stop <= file_src.len()
            && file_src.is_char_boundary(self.src_offset)
            && file_src.is_char_boundary(stop)
            && &file_src[self.src_offset..stop] == source
        {
            use lean_types::lean::parser::types::{InputContext, InputContextApi as _};
            let ic = InputContext::mk(
                file_map.source().clone(),
                file_name,
                file_map.clone(),
                PosRaw::mk(Nat::from_u64(stop as u64)),
            );
            (ic, self.src_offset)
        } else {
            let src_l = LString::new(&source);
            let end_p = PosRaw::mk(Nat::from_u64(source.len() as u64));
            let ic =
                crate::parser::safe::extension::mk_input_context(&src_l, &file_name, false, &end_p);
            (ic, 0usize)
        };
        let env = self.m.core().env();
        use lean_types::lean::parser::types::{
            CacheableParserContext, CacheableParserContextApi as _, InputContextApi as _,
            ParserApi as _, ParserContext, ParserContextApi as _, ParserContextCore,
            ParserContextCoreApi as _, ParserModuleContext, ParserModuleContextApi as _,
            ParserStateApi as _, SyntaxStackApi as _,
        };
        let pmctx = ParserModuleContext::mk(
            env.clone(),
            cold.options().clone(),
            cold.curr_namespace().clone(),
            cold.open_decls().clone(),
        );
        let tokens = crate::parser::safe::extension::get_token_table(&env);
        let init_ps = crate::parser::safe::extension::mk_parser_state(ictx.input_string())
            .with_pos(PosRaw::mk(Nat::from_u64((base + self.pos) as u64)));
        let cc = CacheableParserContext::mk(
            Nat::small(0),
            Nat::small(0),
            false,
            lean_types::Option::none(),
            LArray::new(),
        );
        let pc = ParserContext::mk(ParserContextCore::mk(ictx, pmctx, cc, tokens));
        let ps = crate::parser::safe::basic::whitespace(&pc, init_ps);
        let tac_parser = crate::grammar::term_basic::tactic_tactic_seq();
        let ps_obj = lean_obj::closure::Closure::from_obj(tac_parser.r#fn().clone())
            .apply(vec![pc.into_obj(), ps.into_obj()]);
        let ps = lean_types::lean::parser::types::ParserState::from_obj(ps_obj);
        if let Some(err) = ps.error_msg().get() {
            let err_pos = ps.pos().byte_idx().to_u64().unwrap_or(0) as usize;
            let err_str = crate::parser::safe::entries::error_to_string(err.clone());
            return self.err_at(
                err_pos.saturating_sub(base),
                &format!("cannot parse tactic: {}", err_str.as_str()),
            );
        }
        let end_pos = ps.pos().byte_idx().to_u64().unwrap_or(0) as usize;
        self.pos = skip_ws(self.inp, end_pos.saturating_sub(base));
        if self.peek() != b')' {
            return self.err("expected `)` after the tactics of `?(…)`");
        }
        self.advance(1);
        let ty = if self.next_is_tok(":") && !self.next_is_tok(":=") {
            self.advance(1);
            self.parse_term()?
        } else {
            return self.err_at(p, "missing type annotation for this hole, use `?(tac) : T`");
        };
        let tac = ps
            .stx_stack()
            .raw()
            .iter()
            .last()
            .cloned()
            .unwrap_or_else(Syntax::missing);
        self.mk_hole(Name::anonymous(), ty, Some(tac))
    }

    fn parse_inst_hole(&mut self, p: usize) -> MetaR<Expr> {
        self.advance(1);
        self.expect_tok("]")?;
        let ty = if self.next_is_tok(":") && !self.next_is_tok(":=") {
            self.advance(1);
            self.parse_term()?
        } else {
            return self.err_at(
                p,
                "missing type annotation for this instance, use `?[] : T`",
            );
        };
        let d = self.depth();
        // Lean v4.38: in a meta-let's value, with a type mentioning the meta-let's parameters
        let note = match &self.meta_let_def {
            Some((m_name, m_depth)) => {
                let n_params = d.saturating_sub(*m_depth);
                let mentions_param =
                    (0..n_params).any(|i| crate::tactic::calls::has_loose_bvar(&ty, i));
                if mentions_param {
                    let ns = slean_init::core_data::init::data::to_string::name::name_to_string(
                        m_name.clone(),
                        true,
                    );
                    let body = crate::m!(
                        "`?[]` is solved once, where the meta-let `$",
                        ns.as_str(),
                        "` is defined, so its parameters are variables here; if the instance depends on their values, write the `?[]` where the meta-let is used, or make the instance a parameter of the meta-let."
                    );
                    Some(crate::data::vocab::message::message_note(body))
                } else {
                    None
                }
            }
            None => None,
        };
        self.materialize(d)?;
        let xs_vec = self.fvars[..d].to_vec();
        let xs = LArray::from_vec(xs_vec.clone());
        let lctx = self.lctxs[d].clone();
        let linst = self.linsts[d].clone();
        let ty_inst = expr_instantiate_rev(&ty, &xs);
        let r = ref_at(self.src_offset, p);
        let inst = self.m.with_local_context(lctx, linst, |m| {
            let core_ctx = m.core().ctx().clone();
            let new_ref = slean_init::core_data::init::prelude::replace_ref(&r, core_ctx.r#ref());
            let new_ctx = core_ctx.with_ref(new_ref);
            m.with_inner(
                |core| core.rebind(&new_ctx),
                |m| {
                    let raw = match synth_instance(m, ty_inst) {
                        Ok(v) => v,
                        Err(ex) => {
                            if let Some(note_md) = note {
                                if !matches!(
                                    ex.view(),
                                    lean_types::lean::exception::ExceptionView::Internal { .. }
                                ) {
                                    let md = crate::m!(
                                        crate::env::exception::to_message_data(ex),
                                        note_md
                                    );
                                    return Err(Exception::error(
                                        m.core().ctx().r#ref().clone(),
                                        md,
                                    ));
                                }
                            }
                            return Err(ex);
                        }
                    };
                    let mc = m.mctx();
                    let pair = instantiate_mvars_core(mc, raw);
                    m.set_mctx(pair.snd().clone());
                    Ok(abstract_(pair.fst(), &xs_vec))
                },
            )
        })?;
        Ok(inst)
    }

    fn parse_binders(&mut self, term: &str) -> MetaR<usize> {
        let mut n = 0usize;
        loop {
            if self.next_is_tok(term) {
                self.advance(term.len());
                break;
            }
            let Some(br) = binder_bracket_at_q(self.inp, self.pos) else {
                let name = self.read_binder_name()?;
                self.expect_tok(":")?;
                let ty = self.parse_term()?;
                self.push_binder(Binder {
                    name,
                    ty,
                    value: None,
                    nondep: false,
                    bi: BinderInfo::Default,
                    shadowed: None,
                });
                n += 1;
                continue;
            };
            let bi = match br {
                lexer::BinderBracket::Paren => BinderInfo::Default,
                lexer::BinderBracket::Brace => BinderInfo::Implicit,
                lexer::BinderBracket::Bracket => BinderInfo::InstImplicit,
                lexer::BinderBracket::Strict => BinderInfo::StrictImplicit,
            };
            let (opening, close) = br.tokens();
            self.advance(opening.len());
            let mut names = Vec::new();
            while !self.next_is_tok(":") {
                names.push(self.read_binder_name()?);
            }
            if names.is_empty() {
                return self.err("expected binder name");
            }
            self.advance(1);
            let ty = self.parse_term()?;
            self.expect_tok(close)?;
            for (i, nm) in names.into_iter().enumerate() {
                let lifted = lift_memo(&mut self.lift_cache, &ty, i, 0);
                self.push_binder(Binder {
                    name: nm,
                    ty: lifted,
                    value: None,
                    nondep: false,
                    bi,
                    shadowed: None,
                });
                n += 1;
            }
        }
        Ok(n)
    }

    fn parse_fun(&mut self) -> MetaR<Expr> {
        let n = self.parse_binders("=>")?;
        let body = self.parse_term()?;
        let bs = self.pop_binders(n);
        Ok(mk_lambdas(&bs, body))
    }

    fn parse_forall(&mut self) -> MetaR<Expr> {
        let n = self.parse_binders(",")?;
        let body = self.parse_term()?;
        let bs = self.pop_binders(n);
        Ok(mk_foralls(&bs, body))
    }

    fn parse_meta_let(&mut self) -> MetaR<Expr> {
        if self.peek() != b'$' {
            return self.err("expected `$` and the name of the meta-let");
        }
        let p = self.pos + 1;
        let Some(l) = scan_name_at_q(self.inp, p) else {
            return self.err_at(p, "expected name after `$`");
        };
        let n = l.val;
        self.pos = skip_ws(self.inp, l.stop);
        self.expect_tok(":=")?;
        let prev_def = self.meta_let_def.replace((n.clone(), self.depth()));
        let v = self.parse_term()?;
        self.meta_let_def = prev_def;
        self.expect_tok(";")?;
        let d = self.depth();
        let id = self.next_meta_id;
        self.next_meta_id += 1;
        let old = self.metas.insert(
            n.clone(),
            MetaLet {
                value: v,
                depth: d,
                id,
                def_pos: p - 1,
            },
        );
        let body = self.parse_term()?;
        match old {
            Some(o) => {
                self.metas.insert(n, o);
            }
            None => {
                self.metas.remove(&n);
            }
        }
        Ok(body)
    }

    fn parse_let(&mut self, nondep: bool) -> MetaR<Expr> {
        let name = self.read_binder_name()?;
        if self.next_is_tok(":=") {
            return self.err("`let`/`have` needs a type: `let x : T := v; b`");
        }
        self.expect_tok(":")?;
        let ty = self.parse_term()?;
        self.expect_tok(":=")?;
        let val = self.parse_term()?;
        self.expect_tok(";")?;
        self.push_binder(Binder {
            name: name.clone(),
            ty: ty.clone(),
            value: Some(val.clone()),
            nondep,
            bi: BinderInfo::Default,
            shadowed: None,
        });
        let body = self.parse_term()?;
        self.pop_binder();
        Ok(Expr::let_e(name, ty, val, body, nondep))
    }

    fn parse_proj(&mut self) -> MetaR<Expr> {
        if self.peek() != b'@' {
            return self.err("expected `@StructName`");
        }
        let p = self.pos + 1;
        let Some(l) = scan_name_at_q(self.inp, p) else {
            return self.err_at(p, "expected structure name after `@`");
        };
        let n = l.val;
        self.pos = skip_ws(self.inp, l.stop);
        let i = self.read_nat()?;
        let t = self.parse_term()?;
        Ok(Expr::proj(n, i, t))
    }

    fn resolve_ctor(&self, ind: &InductiveVal, n: &Name) -> MetaR<ConstructorVal> {
        let ctors: Vec<Name> = ind.ctors().iter().cloned().collect();
        let full = if ctors.contains(n) {
            n.clone()
        } else {
            name_append(ind.to_constant_val().name(), n)
        };
        if !ctors.contains(&full) {
            return self.err(&format!(
                "`{}` is not a constructor of `{}`",
                name_str(n),
                name_str(ind.to_constant_val().name())
            ));
        }
        let env = self.m.inner().env();
        let Some(ci) = crate::env::environment::find_q(env, full.clone(), false)
            .get()
            .cloned()
        else {
            return self.err(&format!("unknown constructor `{}`", name_str(&full)));
        };
        match ci.view() {
            ConstantInfoView::CtorInfo { val } => Ok(val.clone()),
            _ => self.err(&format!("`{}` is not a constructor", name_str(&full))),
        }
    }

    fn parse_case(&mut self, ls: Vec<Level>) -> MetaR<Expr> {
        let major = self.parse_term()?;
        self.expect_tok(":")?;
        let ty = self.parse_term()?;

        let head = ev::get_app_fn(&ty);
        let (ind_name, us) = match head.view() {
            ExprView::Const { decl_name, us } => (decl_name.clone(), us.clone()),
            _ => {
                return self.err(
                    "case: the type of the major premise must be an inductive type applied to its parameters and indices",
                );
            }
        };
        let env = self.m.inner().env();
        let Some(ci) = crate::env::environment::find_q(env.clone(), ind_name.clone(), false)
            .get()
            .cloned()
        else {
            return self.err(&format!(
                "case: `{}` is not an inductive type",
                name_str(&ind_name)
            ));
        };
        let ConstantInfoView::InductInfo { val: ind } = ci.view() else {
            return self.err(&format!(
                "case: `{}` is not an inductive type",
                name_str(&ind_name)
            ));
        };
        let ind = ind.clone();
        let np = ind.num_params().to_u64().unwrap_or(0) as usize;
        let ni = ind.num_indices().to_u64().unwrap_or(0) as usize;
        let args: Vec<Expr> = ev::get_app_args(ty.clone()).iter().cloned().collect();
        if args.len() != np + ni {
            return self.err(&format!(
                "case: `{}` expects {} parameters and {} indices, got {} arguments",
                name_str(&ind_name),
                np,
                ni,
                args.len()
            ));
        }
        let params = &args[..np];
        let idxs = &args[np..];
        let Some(mbs) = motive_binders(&mut self.lift_cache, &ind, &us, params) else {
            return self.err("case: unexpected inductive type");
        };
        let nb = mbs.len();
        let motive = if self.next_is_kw("returns") {
            self.advance(7);
            let r = self.parse_term()?;
            for (nm, bty) in &mbs {
                self.push_binder(Binder {
                    name: nm.clone(),
                    ty: bty.clone(),
                    value: None,
                    nondep: false,
                    bi: BinderInfo::Default,
                    shadowed: None,
                });
            }
            let bs = self.pop_binders(nb);
            let lifted = lift_memo(&mut self.lift_cache, &r, nb, 0);
            mk_lambdas(&bs, lifted)
        } else if self.next_is_kw("motive") {
            self.advance(6);
            self.parse_term()?
        } else {
            return self.err("expected `returns R` or `motive …`");
        };

        let cases_name = mk_cases_on_name(&ind_name);
        let Some(cases_info) =
            crate::env::environment::find_q(env.clone(), cases_name.clone(), false)
                .get()
                .cloned()
        else {
            return self.err(&format!("unknown constant `{}`", name_str(&cases_name)));
        };
        let cases_cv = crate::data::vocab::declaration::to_constant_val(&cases_info);
        let us_vec: Vec<Level> = us.iter().cloned().collect();
        let cases_lp_len = cases_cv.level_params().iter().count();
        let lvls_vec = if cases_lp_len == us_vec.len() + 1 {
            if ls.len() != 1 {
                return self.err(&format!(
                    "`{}` needs the motive's universe: `case.{{u}}`",
                    name_str(&cases_name)
                ));
            }
            let mut v = vec![ls[0].clone()];
            v.extend(us_vec.iter().cloned());
            v
        } else {
            if !ls.is_empty() {
                return self.err(&format!(
                    "`{}` only eliminates into `Prop`, omit the universe",
                    name_str(&ind_name)
                ));
            }
            us_vec.clone()
        };
        let lvls = List::from_vec(lvls_vec.clone());

        let mut head_args = Vec::with_capacity(np + 1 + ni + 1);
        head_args.extend_from_slice(params);
        head_args.push(motive);
        head_args.extend_from_slice(idxs);
        head_args.push(major);
        let head = ev::mk_app_n(
            Expr::r#const(cases_name, lvls.clone()),
            &LArray::from_vec(head_args.clone()),
        );
        let all_ctors: Vec<Name> = ind.ctors().iter().cloned().collect();
        let nc = all_ctors.len();
        let cases_ty =
            expr_instantiate_level_params(cases_cv.r#type(), cases_cv.level_params(), &lvls);
        let Some(minor_tys) = minor_domains(&mut self.lift_cache, &cases_ty, &head_args, nc) else {
            return self.err("unexpected type of `casesOn`");
        };

        self.expect_tok("{")?;
        if self.peek() == b'|' {
            self.advance(1);
        }
        let mut alts: Vec<(ConstructorVal, Expr)> = Vec::new();
        loop {
            if self.peek() == b'}' {
                self.advance(1);
                break;
            }
            let p = self.pos;
            if is_underscore_at(self.inp, p) {
                self.advance(1);
                let h = if self.next_is_tok("=>") {
                    Name::anonymous()
                } else {
                    self.read_binder_name()?
                };
                self.expect_tok("=>")?;
                if alts.len() == nc {
                    return self.err_at(
                        p,
                        &format!(
                            "all constructors of `{}` have an alternative, so there is no catch-all; use `case` without `_`",
                            name_str(&ind_name)
                        ),
                    );
                }
                if lvls_vec.len() != us_vec.len() + 1 {
                    return self.err_at(
                        p,
                        &format!(
                            "a catch-all needs `{}` to eliminate into any universe",
                            name_str(&ind_name)
                        ),
                    );
                }
                let ctor_idx_name = mk_ctor_idx_name(&ind_name);
                if crate::env::environment::find_q(
                    self.m.inner().env(),
                    ctor_idx_name.clone(),
                    false,
                )
                .get()
                .is_none()
                {
                    return self.err_at(
                        p,
                        &format!(
                            "a catch-all needs `{}`, which does not exist",
                            name_str(&ctor_idx_name)
                        ),
                    );
                }
                let alt_ctor_names: Vec<Name> = alts
                    .iter()
                    .map(|(c, _)| c.to_constant_val().name().clone())
                    .collect();
                let sp_name =
                    crate::meta_match::constructions::sparse_cases_on::mk_sparse_cases_on(
                        self.m,
                        &ind_name,
                        &alt_ctor_names,
                    )?;
                let sp_ci =
                    crate::env::environment::find_q(self.m.inner().env(), sp_name.clone(), false)
                        .get()
                        .cloned()
                        .expect("sparseCasesOn exists");
                let sp_cv = crate::data::vocab::declaration::to_constant_val(&sp_ci);
                let sp_ty =
                    expr_instantiate_level_params(sp_cv.r#type(), sp_cv.level_params(), &lvls);
                let Some(h_ty) =
                    catch_all_hyp_type(&mut self.lift_cache, &sp_ty, &head_args, alts.len())
                else {
                    return self.err_at(p, &format!("unexpected type of `{}`", name_str(&sp_name)));
                };
                self.push_binder(Binder {
                    name: h,
                    ty: h_ty,
                    value: None,
                    nondep: false,
                    bi: BinderInfo::Default,
                    shadowed: None,
                });
                let body = self.parse_term()?;
                let bs = self.pop_binders(1);
                let else_alt = mk_lambdas(&bs, body);
                self.expect_tok("}")?;
                let sp_head =
                    ev::mk_app_n(Expr::r#const(sp_name, lvls), &LArray::from_vec(head_args));
                let mut sp_args: Vec<Expr> = alts.into_iter().map(|(_, e)| e).collect();
                sp_args.push(else_alt);
                return Ok(ev::mk_app_n(sp_head, &LArray::from_vec(sp_args)));
            }
            if self.peek() == b'@' {
                self.advance(1);
            }
            let ctor_name = self.read_binder_name()?;
            let ctor = self.resolve_ctor(&ind, &ctor_name)?;
            let mut field_names = Vec::new();
            while !self.next_is_tok("=>") {
                field_names.push(self.read_binder_name()?);
            }
            self.advance(2);
            let nf = ctor.num_fields().to_u64().unwrap_or(0) as usize;
            if field_names.len() != nf {
                return self.err_at(
                    p,
                    &format!(
                        "constructor `{}` has {} fields, got {} names",
                        name_str(ctor.to_constant_val().name()),
                        nf,
                        field_names.len()
                    ),
                );
            }
            let cidx = ctor.cidx().to_u64().unwrap_or(0) as usize;
            let mut t = minor_tys[cidx].clone();
            for fn_ in &field_names {
                match t.view() {
                    ExprView::ForallE {
                        binder_type, body, ..
                    } => {
                        self.push_binder(Binder {
                            name: fn_.clone(),
                            ty: binder_type.clone(),
                            value: None,
                            nondep: false,
                            bi: BinderInfo::Default,
                            shadowed: None,
                        });
                        t = body.clone();
                    }
                    _ => return self.err_at(p, "case: unexpected minor premise type"),
                }
            }
            let body = self.parse_term()?;
            let bs = self.pop_binders(nf);
            let alt = mk_lambdas(&bs, body);
            if alts.iter().any(|(c, _)| c.cidx() == ctor.cidx()) {
                return self.err_at(
                    p,
                    &format!(
                        "duplicate alternative for `{}`",
                        name_str(ctor.to_constant_val().name())
                    ),
                );
            }
            alts.push((ctor, alt));
            if self.peek() == b'|' {
                self.advance(1);
            }
        }
        let mut ms = Vec::with_capacity(nc);
        for (j, cname) in all_ctors.iter().enumerate() {
            let Some((_, alt)) = alts
                .iter()
                .find(|(c, _)| c.cidx().to_u64().unwrap_or(usize::MAX as u64) as usize == j)
            else {
                return self.err(&format!(
                    "case: missing alternative for `{}`; add it, or a catch-all `_`",
                    name_str(cname)
                ));
            };
            ms.push(alt.clone());
        }
        Ok(ev::mk_app_n(head, &LArray::from_vec(ms)))
    }
}

/// Parse `input` into an `Expr` (no type inference; optional `check := true` runs `checkTerm`
/// and on error re-parses with source positions and runs `locateError`).
pub fn parse<'m>(
    m: &mut MetaM<'m>,
    input: &str,
    src_offset: usize,
    allow_holes: bool,
    prep: &mut dyn FnMut(&mut MetaM<'m>, Expr) -> MetaR<Expr>,
    check: bool,
) -> MetaR<ParseResult> {
    let inp = input.as_bytes();
    let run = |m: &mut MetaM<'m>,
               prep: &mut dyn FnMut(&mut MetaM<'m>, Expr) -> MetaR<Expr>,
               record: bool|
     -> MetaR<(
        Expr,
        Vec<MVarId>,
        Vec<TacHole>,
        HashMap<usize, usize>,
        HashMap<usize, (Name, usize)>,
        Vec<Expr>,
    )> {
        let lctx0 = m.lctx().clone();
        let linst0 = m.local_instances().clone();
        let mut p = Parser {
            m,
            inp,
            pos: skip_ws(inp, 0),
            src_offset,
            allow_holes,
            prep,
            record,
            meta_let_def: None,
            stack: Vec::new(),
            names: HashMap::new(),
            metas: HashMap::new(),
            next_meta_id: 0,
            meta_copies: HashMap::new(),
            fvars: Vec::new(),
            lctxs: vec![lctx0],
            linsts: vec![linst0],
            holes: Vec::new(),
            tac_holes: Vec::new(),
            outer_locals: None,
            dep_lets: vec![0],
            hole_tele: Vec::new(),
            positions: HashMap::new(),
            keep: Vec::new(),
            meta_uses: HashMap::new(),
            lift_cache: LiftCache::default(),
        };
        let e = p.parse_term()?;
        if !(p.peek() == 0 && p.pos >= inp.len()) {
            return p.err("unexpected input after term");
        }
        Ok((e, p.holes, p.tac_holes, p.positions, p.meta_uses, p.keep))
    };

    let (e, holes, tac_holes, _, _, _) = run(m, prep, false)?;
    if check {
        if let Err(ex) = check_term(m, &e) {
            let (e2, _, _, positions, meta_uses, _keep) = run(m, prep, true)?;
            locate_error(m, src_offset, &positions, &meta_uses, &e2, skip_ws(inp, 0))?;
            return Err(ex);
        }
    }
    Ok(ParseResult {
        expr: e,
        holes,
        tac_holes,
    })
}

#[allow(dead_code)]
fn _keep() {
    let _: Option<Obj> = None;
}
