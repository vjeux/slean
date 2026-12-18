//! spec 017 DEC-9 (P1): a module pack's parts as Lean objects built from its rows. `lean`'s import
//! of a module held in its own `.slean` written as a module pack reads no `.olean` bytes and maps
//! no region: every row is built once, in id order (children first: a row refers only to earlier
//! rows of its table, checked where it is read); names, levels and expressions through
//! lean-types' constructors, which compute Lean's cached hashes and data words as Lean does; the
//! other values as the objects they were (`Obj::new_ctor_from`); each part's `ModuleData` from the
//! pack's part rows, with a region of no bytes (nothing to map, nothing to free).

use lean_obj::{Int, LArray, LScalarArray, LString, Nat, Obj, Value};
use lean_types::computed as c;
use lean_types::init::core::NonScalar;
use lean_types::init::prelude::{
    Name, PosRaw, PosRawApi, Preresolved, PreresolvedApi, SourceInfo, SourceInfoApi, SubstringRaw,
    SubstringRawApi, Syntax, SyntaxApi,
};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::{CompactedRegion, CompactedRegionApi};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, KVMap, KVMapApi};
use lean_types::lean::declaration::{
    AxiomVal, AxiomValApi, ConstantInfo, ConstantInfoApi, ConstantVal, ConstantValApi,
    ConstructorVal, ConstructorValApi, DefinitionSafety, DefinitionVal, DefinitionValApi,
    InductiveVal, InductiveValApi, OpaqueVal, OpaqueValApi, QuotKind, QuotVal, QuotValApi,
    RecursorRule, RecursorRuleApi, RecursorVal, RecursorValApi, ReducibilityHints,
    ReducibilityHintsApi, TheoremVal, TheoremValApi,
};
use lean_types::lean::environment::ModuleData;
use lean_types::lean::expr::{
    BinderInfo, Expr, FVarId, FVarIdApi, Literal, LiteralApi, MVarId, MVarIdApi,
};
use lean_types::lean::level::{Level, LevelMVarId, LevelMVarIdApi};
use lean_types::{List, ListApi, Prod, ProdApi};
use slean_olean::decode as od;
use slean_pack::format::{Ref, value_kind};
use slean_pack::raw::Pack;
use slean_pack::terms::TermTables;
use std::collections::HashMap;
use std::path::Path;

type Parts = LArray<Prod<ModuleData, CompactedRegion>>;

/// What a pack's rows were built into, by id.
struct Mat<'a> {
    tt: TermTables<'a>,
    strs: Vec<Option<LString>>,
    nats: Vec<Option<Nat>>,
    names: Vec<Name>,
    levels: Vec<Level>,
    level_lists: HashMap<u32, List<Level>>,
    mdatas: HashMap<u32, KVMap>,
    syntax: HashMap<u32, Syntax>,
    exprs: Vec<Expr>,
    values: Vec<Obj>,
    /// The rows the parts asked for reach ([`marks`]): only those are built.
    marks: Marks,
}

/// Which rows of each table the parts read reach.
#[derive(Default)]
struct Marks {
    names: Vec<bool>,
    levels: Vec<bool>,
    exprs: Vec<bool>,
    values: Vec<bool>,
    syntax: Vec<bool>,
}

fn fail(path: &Path, e: &dyn std::fmt::Display) -> IoError {
    crate::env::module_data::user_error(&format!("failed to read '{}': {e}", path.display()))
}

impl<'a> Mat<'a> {
    fn str(&mut self, id: u32) -> Result<LString, slean_pack::raw::Error> {
        if let Some(Some(s)) = self.strs.get(id as usize) {
            return Ok(s.clone());
        }
        let s = LString::new(self.tt.str(id)?);
        if let Some(slot) = self.strs.get_mut(id as usize) {
            *slot = Some(s.clone());
        }
        Ok(s)
    }

    fn big_nat(&mut self, id: u32) -> Result<Nat, slean_pack::raw::Error> {
        if let Some(Some(n)) = self.nats.get(id as usize) {
            return Ok(n.clone());
        }
        let n = Nat::from_limbs(&self.tt.nat(id)?.to_u64_digits());
        if let Some(slot) = self.nats.get_mut(id as usize) {
            *slot = Some(n.clone());
        }
        Ok(n)
    }

    fn nat_value(&mut self, v: slean_term::NatValue) -> Result<Nat, slean_pack::raw::Error> {
        Ok(match v {
            slean_term::NatValue::Small(n) => Nat::from_u64(n),
            slean_term::NatValue::Big(id) => self.big_nat(id.0)?,
        })
    }

    fn name(&self, id: u32) -> Name {
        self.names[id as usize].clone()
    }

    fn names(&mut self) -> Result<(), slean_pack::raw::Error> {
        for id in 0..self.tt.n_names {
            if !self.marks.names[id as usize] {
                self.names.push(c::name_anonymous());
                continue;
            }
            let n = match self.tt.name(id)?.view() {
                slean_term::NameView::Anonymous => c::name_anonymous(),
                slean_term::NameView::Str(p, s) => {
                    let s = self.str(s.0)?;
                    c::name_str(self.name(p.0), s)
                }
                slean_term::NameView::Num(p, k) => c::name_num(self.name(p.0), Nat::from_u64(k)),
            };
            self.names.push(n);
        }
        Ok(())
    }

    fn levels(&mut self) -> Result<(), slean_pack::raw::Error> {
        use slean_term::LevelView as V;
        let unread = c::level_zero();
        for id in 0..self.tt.n_levels {
            if !self.marks.levels[id as usize] {
                self.levels.push(unread.clone());
                continue;
            }
            let l = |m: &Self, i: slean_term::LevelId| m.levels[i.0 as usize].clone();
            let u = match self.tt.level(id)? {
                V::Zero => c::level_zero(),
                V::Succ(a) => c::level_succ(l(self, a)),
                V::Max(a, b) => c::level_max(l(self, a), l(self, b)),
                V::IMax(a, b) => c::level_imax(l(self, a), l(self, b)),
                V::Param(n) => c::level_param(self.name(n.0)),
                V::MVar(n) => c::level_mvar(LevelMVarId::mk(self.name(n.0))),
            };
            self.levels.push(u);
        }
        Ok(())
    }

    fn level_list(&mut self, id: u32) -> Result<List<Level>, slean_pack::raw::Error> {
        if let Some(l) = self.level_lists.get(&id) {
            return Ok(l.clone());
        }
        let ls: Vec<Level> = self
            .tt
            .levels(id)?
            .into_iter()
            .map(|l| self.levels[l.0 as usize].clone())
            .collect();
        let l = List::from_vec(ls);
        self.level_lists.insert(id, l.clone());
        Ok(l)
    }

    fn substring(
        &mut self,
        s: slean_term::Substring,
    ) -> Result<SubstringRaw, slean_pack::raw::Error> {
        Ok(SubstringRaw::mk(
            self.str(s.str.0)?,
            PosRaw::mk(Nat::from_u64(s.start)),
            PosRaw::mk(Nat::from_u64(s.stop)),
        ))
    }

    fn source_info(
        &mut self,
        i: slean_term::SourceInfo,
    ) -> Result<SourceInfo, slean_pack::raw::Error> {
        Ok(match i {
            slean_term::SourceInfo::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => SourceInfo::original(
                self.substring(leading)?,
                PosRaw::mk(Nat::from_u64(pos)),
                self.substring(trailing)?,
                PosRaw::mk(Nat::from_u64(end_pos)),
            ),
            slean_term::SourceInfo::Synthetic {
                pos,
                end_pos,
                canonical,
            } => SourceInfo::synthetic(
                PosRaw::mk(Nat::from_u64(pos)),
                PosRaw::mk(Nat::from_u64(end_pos)),
                canonical,
            ),
            slean_term::SourceInfo::None => SourceInfo::none(),
        })
    }

    /// Syntax node `id` (its arguments earlier nodes, built first).
    fn syntax(&mut self, id: u32) -> Result<Syntax, slean_pack::raw::Error> {
        if let Some(s) = self.syntax.get(&id) {
            return Ok(s.clone());
        }
        let s = match self.tt.syntax(id)? {
            slean_term::SyntaxNode::Missing => Syntax::missing(),
            slean_term::SyntaxNode::Node { info, kind, args } => {
                let info = self.source_info(info)?;
                let mut xs = Vec::with_capacity(args.len());
                for a in args {
                    xs.push(self.syntax(a.0)?);
                }
                Syntax::node(info, self.name(kind.0), LArray::from_vec(xs))
            }
            slean_term::SyntaxNode::Atom { info, val } => {
                let info = self.source_info(info)?;
                Syntax::atom(info, self.str(val.0)?)
            }
            slean_term::SyntaxNode::Ident {
                info,
                raw_val,
                val,
                preresolved,
            } => {
                let info = self.source_info(info)?;
                let raw = self.substring(raw_val)?;
                let mut ps = Vec::with_capacity(preresolved.len());
                for p in preresolved {
                    ps.push(match p {
                        slean_term::Preresolved::Namespace(n) => {
                            Preresolved::namespace(self.name(n.0))
                        }
                        slean_term::Preresolved::Decl(n, fields) => {
                            let mut fs = Vec::with_capacity(fields.len());
                            for f in fields {
                                fs.push(self.str(f.0)?);
                            }
                            Preresolved::decl(self.name(n.0), List::from_vec(fs))
                        }
                    });
                }
                Syntax::ident(info, raw, self.name(val.0), List::from_vec(ps))
            }
        };
        self.syntax.insert(id, s.clone());
        Ok(s)
    }

    fn mdata(&mut self, id: u32) -> Result<KVMap, slean_pack::raw::Error> {
        if let Some(m) = self.mdatas.get(&id) {
            return Ok(m.clone());
        }
        let kv = self.tt.mdata(id)?;
        let mut entries = Vec::with_capacity(kv.0.len());
        for (k, v) in kv.0 {
            let v = match v {
                slean_term::DataValue::String(s) => DataValue::of_string(self.str(s.0)?),
                slean_term::DataValue::Bool(b) => DataValue::of_bool(b),
                slean_term::DataValue::Name(n) => DataValue::of_name(self.name(n.0)),
                slean_term::DataValue::Nat(n) => DataValue::of_nat(self.nat_value(n)?),
                slean_term::DataValue::Int { neg, mag } => {
                    let m = self.nat_value(mag)?;
                    let i = Int::of_nat(&m);
                    DataValue::of_int(if neg { i.neg() } else { i })
                }
                slean_term::DataValue::Syntax(s) => DataValue::of_syntax(self.syntax(s.0)?),
            };
            entries.push(Prod::new(self.name(k.0), v));
        }
        let m = KVMap::mk(List::from_vec(entries));
        self.mdatas.insert(id, m.clone());
        Ok(m)
    }

    fn exprs(&mut self) -> Result<(), slean_pack::raw::Error> {
        use slean_term::ExprView as V;
        let bi = |b: slean_term::BinderInfo| match b {
            slean_term::BinderInfo::Default => BinderInfo::Default,
            slean_term::BinderInfo::Implicit => BinderInfo::Implicit,
            slean_term::BinderInfo::StrictImplicit => BinderInfo::StrictImplicit,
            slean_term::BinderInfo::InstImplicit => BinderInfo::InstImplicit,
        };
        let unread = c::expr_bvar(Nat::from_u64(0));
        for id in 0..self.tt.n_exprs {
            if !self.marks.exprs[id as usize] {
                self.exprs.push(unread.clone());
                continue;
            }
            let e = |m: &Self, i: slean_term::ExprId| m.exprs[i.0 as usize].clone();
            let x = match self.tt.expr(id)? {
                V::BVar(i) => c::expr_bvar(Nat::from_u64(i as u64)),
                V::FVar(f) => c::expr_fvar(FVarId::mk(self.name(f.0))),
                V::MVar(n) => c::expr_mvar(MVarId::mk(self.name(n.0))),
                V::Sort(l) => c::expr_sort(self.levels[l.0 as usize].clone()),
                V::Const(n, ls) => {
                    let ls = self.level_list(ls.0)?;
                    c::expr_const(self.name(n.0), ls)
                }
                V::App(f, a) => c::expr_app(e(self, f), e(self, a)),
                V::Lam(n, t, b, i) => c::expr_lam(self.name(n.0), e(self, t), e(self, b), bi(i)),
                V::Pi(n, t, b, i) => {
                    c::expr_forall_e(self.name(n.0), e(self, t), e(self, b), bi(i))
                }
                V::Let(n, t, v, b, nondep) => {
                    c::expr_let_e(self.name(n.0), e(self, t), e(self, v), e(self, b), nondep)
                }
                V::NatSmall(n) => c::expr_lit(Literal::nat_val(Nat::from_u64(n))),
                V::NatBig(n) => {
                    let n = self.big_nat(n.0)?;
                    c::expr_lit(Literal::nat_val(n))
                }
                V::Str(s) => {
                    let s = self.str(s.0)?;
                    c::expr_lit(Literal::str_val(s))
                }
                V::MData(m, x) => {
                    let m = self.mdata(m.0)?;
                    c::expr_mdata(m, e(self, x))
                }
                V::Proj(n, i, x) => {
                    c::expr_proj(self.name(n.0), Nat::from_u64(i as u64), e(self, x))
                }
            };
            self.exprs.push(x);
        }
        Ok(())
    }

    fn obj(&mut self, r: Ref) -> Result<Obj, slean_pack::raw::Error> {
        Ok(match r {
            Ref::Scalar(v) => Obj::boxed(v as usize),
            Ref::Value(v) | Ref::Nat(v) => self.values[v as usize].clone(),
            Ref::Name(n) => self.names[n as usize].clone().into_obj(),
            Ref::Level(l) => self.levels[l as usize].clone().into_obj(),
            Ref::Expr(e) => self.exprs[e as usize].clone().into_obj(),
            Ref::Str(s) => self.str(s)?.into_obj(),
        })
    }

    fn values(&mut self, pack: &Pack) -> Result<(), slean_pack::raw::Error> {
        let values = pack.values()?;
        for id in 0..values.len() {
            if !self.marks.values[id as usize] {
                self.values.push(Obj::boxed(0));
                continue;
            }
            let v = values.get(id)?;
            let mut fields = Vec::with_capacity(v.len());
            for f in v.fields() {
                fields.push(self.obj(f?)?);
            }
            let o = match v.kind {
                value_kind::CTOR => Obj::new_ctor_from(v.tag, fields, v.scalars),
                value_kind::ARRAY => LArray::<Obj>::from_vec(fields).into_obj(),
                value_kind::SARRAY => match v.tag {
                    8 => LScalarArray::<f64>::from_slice(
                        &v.scalars
                            .chunks_exact(8)
                            .map(|b| f64::from_le_bytes(b.try_into().unwrap()))
                            .collect::<Vec<_>>(),
                    )
                    .into_obj(),
                    4 => LScalarArray::<f32>::from_slice(
                        &v.scalars
                            .chunks_exact(4)
                            .map(|b| f32::from_le_bytes(b.try_into().unwrap()))
                            .collect::<Vec<_>>(),
                    )
                    .into_obj(),
                    _ => LScalarArray::<u8>::from_slice(v.scalars).into_obj(),
                },
                value_kind::NAT => {
                    let limbs: Vec<u64> = v
                        .scalars
                        .chunks_exact(8)
                        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
                        .collect();
                    if v.tag != 0 {
                        Int::from_parts(true, &limbs).into_obj()
                    } else {
                        Nat::from_limbs(&limbs).into_obj()
                    }
                }
                value_kind::THUNK => {
                    let x = fields.into_iter().next().unwrap_or_else(|| Obj::boxed(0));
                    if v.tag == slean_olean::image::TAG_TASK {
                        lean_obj::LTask::<Obj>::pure(x).into_obj()
                    } else {
                        lean_obj::LThunk::<Obj>::pure(x).into_obj()
                    }
                }
                k => {
                    return Err(slean_pack::raw::Error::Directory(format!(
                        "a value row of kind {k}"
                    )));
                }
            };
            self.values.push(o);
        }
        Ok(())
    }

    fn names_list(&self, ns: &[slean_term::NameId]) -> List<Name> {
        List::from_vec(ns.iter().map(|n| self.name(n.0)).collect())
    }

    fn constant(
        &self,
        ci: &od::ConstantInfo<slean_term::NameId, slean_term::ExprId>,
    ) -> ConstantInfo {
        let e = |x: &slean_term::ExprId| self.exprs[x.0 as usize].clone();
        let n = |x: &slean_term::NameId| self.name(x.0);
        let cv = ci.cv();
        let cv = ConstantVal::mk(n(&cv.name), self.names_list(&cv.level_params), e(&cv.ty));
        let nat = Nat::from_u64;
        match ci {
            od::ConstantInfo::Axiom { is_unsafe, .. } => {
                ConstantInfo::axiom_info(AxiomVal::mk(cv, *is_unsafe))
            }
            od::ConstantInfo::Defn {
                value,
                hints,
                safety,
                all,
                ..
            } => ConstantInfo::defn_info(DefinitionVal::mk(
                cv,
                e(value),
                match hints {
                    od::ReducibilityHints::Opaque => ReducibilityHints::opaque(),
                    od::ReducibilityHints::Abbrev => ReducibilityHints::abbrev(),
                    od::ReducibilityHints::Regular(h) => ReducibilityHints::regular(*h),
                },
                match safety {
                    od::DefinitionSafety::Unsafe => DefinitionSafety::Unsafe,
                    od::DefinitionSafety::Safe => DefinitionSafety::Safe,
                    od::DefinitionSafety::Partial => DefinitionSafety::Partial,
                },
                self.names_list(all),
            )),
            od::ConstantInfo::Thm { value, all, .. } => {
                ConstantInfo::thm_info(TheoremVal::mk(cv, e(value), self.names_list(all)))
            }
            od::ConstantInfo::Opaque {
                value,
                is_unsafe,
                all,
                ..
            } => ConstantInfo::opaque_info(OpaqueVal::mk(
                cv,
                e(value),
                *is_unsafe,
                self.names_list(all),
            )),
            od::ConstantInfo::Quot { kind, .. } => ConstantInfo::quot_info(QuotVal::mk(
                cv,
                match kind {
                    od::QuotKind::Type => QuotKind::Type,
                    od::QuotKind::Ctor => QuotKind::Ctor,
                    od::QuotKind::Lift => QuotKind::Lift,
                    od::QuotKind::Ind => QuotKind::Ind,
                },
            )),
            od::ConstantInfo::Induct {
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                is_rec,
                is_unsafe,
                is_reflexive,
                ..
            } => ConstantInfo::induct_info(InductiveVal::mk(
                cv,
                nat(*num_params),
                nat(*num_indices),
                self.names_list(all),
                self.names_list(ctors),
                nat(*num_nested),
                *is_rec,
                *is_unsafe,
                *is_reflexive,
            )),
            od::ConstantInfo::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
                is_unsafe,
                ..
            } => ConstantInfo::ctor_info(ConstructorVal::mk(
                cv,
                n(induct),
                nat(*cidx),
                nat(*num_params),
                nat(*num_fields),
                *is_unsafe,
            )),
            od::ConstantInfo::Rec {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
                is_unsafe,
                ..
            } => ConstantInfo::rec_info(RecursorVal::mk(
                cv,
                self.names_list(all),
                nat(*num_params),
                nat(*num_indices),
                nat(*num_motives),
                nat(*num_minors),
                List::from_vec(
                    rules
                        .iter()
                        .map(|r| RecursorRule::mk(n(&r.ctor), nat(r.nfields), e(&r.rhs)))
                        .collect(),
                ),
                *k,
                *is_unsafe,
            )),
        }
    }
}

/// The parts of the module pack at `path` (its data parts, or with `ir` its IR parts, the first
/// `limit`), named as the module's files beside `stem` (its `.olean` path without extension) would
/// be.
pub fn read_parts(path: &Path, stem: &Path, ir: bool, limit: usize) -> Result<Parts, IoError> {
    // Mapped read-only (written under a temporary name and renamed into place, never modified
    // under its readers), read through the pack's checked views only.
    let map =
        slean_olean::archive::map_readonly(path).ok_or_else(|| fail(path, &"cannot be mapped"))?;
    let pack = Pack::open(std::sync::Arc::new(Mapped(map))).map_err(|e| fail(path, &e))?;
    build(&pack, stem, ir, limit).map_err(|e| fail(path, &e))
}

/// The rows the parts `chosen` read reach: from their imports, entries, constants and extra names,
/// each table swept once from its last row down (a row refers only to earlier rows of its own
/// table, and values to terms, terms to nothing else), so that a part is built alone (a module's
/// data parts without its IR parts, and the other way round).
fn marks(
    pack: &Pack,
    tt: &TermTables<'_>,
    chosen: &[&slean_pack::adapter::PartInfo],
) -> Result<Marks, slean_pack::raw::Error> {
    use slean_term::ExprView as V;
    let values = pack.values()?;
    let consts = pack.consts()?;
    let lists = pack.lists()?;
    let [_, _, _, _, n_syntax] = tt.side_counts();
    let mut m = Marks {
        names: vec![false; tt.n_names as usize],
        levels: vec![false; tt.n_levels as usize],
        exprs: vec![false; tt.n_exprs as usize],
        values: vec![false; values.len() as usize],
        syntax: vec![false; n_syntax as usize],
    };
    fn set(v: &mut [bool], i: u32) {
        if let Some(b) = v.get_mut(i as usize) {
            *b = true;
        }
    }
    for p in chosen {
        set(&mut m.values, p.imports);
        set(&mut m.values, p.entries);
        for n in lists.get(p.extra)? {
            set(&mut m.names, n);
        }
        for i in p.consts.0..p.consts.1 {
            let row = consts.get(i)?;
            let ci = slean_pack::adapter::const_info(&row, &lists, &values)
                .map_err(|e| slean_pack::raw::Error::Directory(e.to_string()))?;
            let cv = ci.cv();
            set(&mut m.names, cv.name.0);
            for n in &cv.level_params {
                set(&mut m.names, n.0);
            }
            set(&mut m.exprs, cv.ty.0);
            match &ci {
                od::ConstantInfo::Axiom { .. } | od::ConstantInfo::Quot { .. } => {}
                od::ConstantInfo::Defn { value, all, .. }
                | od::ConstantInfo::Thm { value, all, .. }
                | od::ConstantInfo::Opaque { value, all, .. } => {
                    set(&mut m.exprs, value.0);
                    for n in all {
                        set(&mut m.names, n.0);
                    }
                }
                od::ConstantInfo::Induct { all, ctors, .. } => {
                    for n in all.iter().chain(ctors) {
                        set(&mut m.names, n.0);
                    }
                }
                od::ConstantInfo::Ctor { induct, .. } => set(&mut m.names, induct.0),
                od::ConstantInfo::Rec { all, rules, .. } => {
                    for n in all {
                        set(&mut m.names, n.0);
                    }
                    for r in rules {
                        set(&mut m.names, r.ctor.0);
                        set(&mut m.exprs, r.rhs.0);
                    }
                }
            }
        }
    }
    for id in (0..values.len()).rev() {
        if !m.values[id as usize] {
            continue;
        }
        for f in values.get(id)?.fields() {
            match f? {
                Ref::Value(v) | Ref::Nat(v) => set(&mut m.values, v),
                Ref::Name(n) => set(&mut m.names, n),
                Ref::Level(l) => set(&mut m.levels, l),
                Ref::Expr(e) => set(&mut m.exprs, e),
                Ref::Scalar(_) | Ref::Str(_) => {}
            }
        }
    }
    // A syntax tree's names (metadata of expressions), its children first marked.
    fn syntax(tt: &TermTables<'_>, m: &mut Marks, id: u32) -> Result<(), slean_pack::raw::Error> {
        let mut stack = vec![id];
        while let Some(s) = stack.pop() {
            if m.syntax.get(s as usize).copied().unwrap_or(true) {
                continue;
            }
            m.syntax[s as usize] = true;
            match tt.syntax(s)? {
                slean_term::SyntaxNode::Missing | slean_term::SyntaxNode::Atom { .. } => {}
                slean_term::SyntaxNode::Node { kind, args, .. } => {
                    set(&mut m.names, kind.0);
                    stack.extend(args.iter().map(|a| a.0));
                }
                slean_term::SyntaxNode::Ident {
                    val, preresolved, ..
                } => {
                    set(&mut m.names, val.0);
                    for p in preresolved {
                        match p {
                            slean_term::Preresolved::Namespace(n)
                            | slean_term::Preresolved::Decl(n, _) => set(&mut m.names, n.0),
                        }
                    }
                }
            }
        }
        Ok(())
    }
    for id in (0..tt.n_exprs).rev() {
        if !m.exprs[id as usize] {
            continue;
        }
        match tt.expr(id)? {
            V::BVar(_) | V::NatSmall(_) | V::NatBig(_) | V::Str(_) => {}
            V::FVar(f) => set(&mut m.names, f.0),
            V::MVar(n) => set(&mut m.names, n.0),
            V::Sort(l) => set(&mut m.levels, l.0),
            V::Const(n, ls) => {
                set(&mut m.names, n.0);
                for l in tt.levels(ls.0)? {
                    set(&mut m.levels, l.0);
                }
            }
            V::App(f, a) => {
                set(&mut m.exprs, f.0);
                set(&mut m.exprs, a.0);
            }
            V::Lam(n, t, b, _) | V::Pi(n, t, b, _) => {
                set(&mut m.names, n.0);
                set(&mut m.exprs, t.0);
                set(&mut m.exprs, b.0);
            }
            V::Let(n, t, v, b, _) => {
                set(&mut m.names, n.0);
                set(&mut m.exprs, t.0);
                set(&mut m.exprs, v.0);
                set(&mut m.exprs, b.0);
            }
            V::MData(md, e) => {
                set(&mut m.exprs, e.0);
                for (k, v) in tt.mdata(md.0)?.0 {
                    set(&mut m.names, k.0);
                    match v {
                        slean_term::DataValue::Name(n) => set(&mut m.names, n.0),
                        slean_term::DataValue::Syntax(s) => syntax(tt, &mut m, s.0)?,
                        _ => {}
                    }
                }
            }
            V::Proj(n, _, e) => {
                set(&mut m.names, n.0);
                set(&mut m.exprs, e.0);
            }
        }
    }
    for id in (0..tt.n_levels).rev() {
        if !m.levels[id as usize] {
            continue;
        }
        match tt.level(id)? {
            slean_term::LevelView::Zero => {}
            slean_term::LevelView::Succ(a) => set(&mut m.levels, a.0),
            slean_term::LevelView::Max(a, b) | slean_term::LevelView::IMax(a, b) => {
                set(&mut m.levels, a.0);
                set(&mut m.levels, b.0);
            }
            slean_term::LevelView::Param(n) | slean_term::LevelView::MVar(n) => {
                set(&mut m.names, n.0)
            }
        }
    }
    for id in (0..tt.n_names).rev() {
        if !m.names[id as usize] {
            continue;
        }
        match tt.name(id)?.view() {
            slean_term::NameView::Anonymous => {}
            slean_term::NameView::Str(p, _) | slean_term::NameView::Num(p, _) => {
                set(&mut m.names, p.0)
            }
        }
    }
    Ok(m)
}

/// A mapped pack file, as the pack's bytes.
struct Mapped(slean_olean::archive::ReadOnlyMap);

impl AsRef<[u8]> for Mapped {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

fn build(
    pack: &Pack,
    stem: &Path,
    ir: bool,
    limit: usize,
) -> Result<Parts, slean_pack::raw::Error> {
    let tt = TermTables::of(pack)?;
    let [n_strs, _, n_nats, _, _] = tt.side_counts();
    let infos = slean_pack::adapter::part_infos(pack)
        .map_err(|e| slean_pack::raw::Error::Directory(e.to_string()))?;
    let chosen: Vec<&slean_pack::adapter::PartInfo> = infos
        .iter()
        .filter(|p| (p.level >= 3) == ir)
        .take(limit)
        .collect();
    let marks = marks(pack, &tt, &chosen)?;
    let mut m = Mat {
        marks,
        strs: vec![None; n_strs as usize],
        nats: vec![None; n_nats as usize],
        names: Vec::with_capacity(tt.n_names as usize),
        levels: Vec::with_capacity(tt.n_levels as usize),
        exprs: Vec::with_capacity(tt.n_exprs as usize),
        level_lists: HashMap::new(),
        mdatas: HashMap::new(),
        syntax: HashMap::new(),
        values: Vec::new(),
        tt,
    };
    m.names()?;
    m.levels()?;
    m.exprs()?;
    m.values(pack)?;
    let consts = pack.consts()?;
    let lists = pack.lists()?;
    let values = pack.values()?;
    let mut parts = LArray::new();
    for p in chosen {
        let mut const_names = Vec::new();
        let mut constants = Vec::new();
        for i in p.consts.0..p.consts.1 {
            let row = consts.get(i)?;
            let ci = slean_pack::adapter::const_info(&row, &lists, &values)
                .map_err(|e| slean_pack::raw::Error::Directory(e.to_string()))?;
            const_names.push(m.name(row.name));
            constants.push(m.constant(&ci));
        }
        let extra: Vec<Name> = lists.get(p.extra)?.map(|n| m.name(n)).collect();
        let imports = m.values[p.imports as usize].clone();
        let entries = m.values[p.entries as usize].clone();
        // v4.37's constant tries are not packed: built here from the part's names
        // (`ModuleData.setupTries`, as the writers do before saving). `finalizeImport` reads
        // `constTrie?.get!`, and without them would import none of the part's constants.
        use lean_types::OptionApi as _;
        use lean_types::lean::environment::ModuleDataApi as _;
        let md =
            crate::env::module_data::setup_tries(&lean_types::lean::environment::ModuleData::mk(
                p.is_module,
                LArray::from_obj(imports),
                LArray::from_vec(const_names),
                LArray::from_vec(constants),
                LArray::from_vec(extra),
                LArray::from_obj(entries),
                lean_types::Option::none(),
                lean_types::Option::none(),
            ));
        let suffix = slean_pack::adapter::part_suffix(p.level).unwrap_or(".olean");
        let file = FilePath::mk(LString::new(&format!("{}{suffix}", stem.to_string_lossy())));
        // A region of no bytes: nothing mapped, nothing to free (slean-olean-abi's
        // `CompactedRegion.free` leaves one alone).
        let region = CompactedRegion::mk(
            file,
            0,
            false,
            0,
            0,
            NonScalar::from_obj(md.clone().into_obj()),
        );
        parts = parts.push(Prod::new(md, region));
    }
    m.release();
    Ok(parts)
}

impl Mat<'_> {
    /// Lets go of the references the tables hold without releasing them: what the parts hold
    /// (every row) is marked persistent by the import (`markPersistent`), which never counts
    /// references again; releasing each first would only walk them all once more.
    fn release(self) {
        self.names.into_iter().for_each(std::mem::forget);
        self.levels.into_iter().for_each(std::mem::forget);
        self.exprs.into_iter().for_each(std::mem::forget);
        self.values.into_iter().for_each(std::mem::forget);
        self.strs.into_iter().flatten().for_each(std::mem::forget);
        self.nats.into_iter().flatten().for_each(std::mem::forget);
        self.level_lists.into_values().for_each(std::mem::forget);
        self.mdatas.into_values().for_each(std::mem::forget);
        self.syntax.into_values().for_each(std::mem::forget);
    }
}
