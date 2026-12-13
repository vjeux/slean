//! Prototype of spec 038 FR6: a content-addressed cache of theorem proof terms.
//!
//! Opt-in with `SLEAN_PROOF_CACHE=<dir>` (`SLEAN_PROOF_CACHE_LOG=1` writes one line per theorem
//! to standard error). A theorem's body is keyed by its type (the binder telescope it is
//! elaborated under, closed with `mkForallFVars`) and the syntax of its proof (positions left
//! out); the value is the elaborated proof term abstracted over that telescope. On a hit, the
//! cached term is submitted to the kernel against the current theorem type under an auxiliary
//! name; it replaces the elaboration only when the kernel accepts it, and otherwise the proof is
//! elaborated as usual, so soundness rests on the kernel alone (the declaration is checked again
//! when it is added).
//!
//! Not output-identical in general (spec 001): a hit gives the term an earlier elaboration
//! gave, which can differ from what elaborating it now gives when something the elaboration read
//! changed, and a hit records no info trees for the proof (linters that read them, `.ilean`).
//! Only proofs whose elaboration logged no message, left no metavariable, `sorry` or free
//! variable outside the telescope, and lifted no `let rec` are stored.

use lean_obj::{LArray, LString, Nat, Obj};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, SyntaxView};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView, KVMap, KVMapApi};
use lean_types::lean::expr::{
    BinderInfo, Expr, ExprApi, ExprView, Literal, LiteralApi, LiteralView,
};
use lean_types::lean::level::{Level, LevelApi, LevelView};
use lean_types::{List, ListApi, Prod, ProdApi};
use slean_leanobj::fx::FxHashMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// The cache directory (`SLEAN_PROOF_CACHE`), when the cache is on.
pub fn dir() -> Option<&'static Path> {
    static DIR: OnceLock<Option<PathBuf>> = OnceLock::new();
    DIR.get_or_init(|| {
        std::env::var_os("SLEAN_PROOF_CACHE")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    })
    .as_deref()
}

/// Whether a hit is kernel-checked under an auxiliary name before it replaces the elaboration
/// (`SLEAN_PROOF_CACHE_PRECHECK=1`); otherwise the declaration's own check is the only one.
pub fn precheck() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("SLEAN_PROOF_CACHE_PRECHECK").is_some_and(|v| v != "0"))
}

/// Whether to log each theorem's outcome (`SLEAN_PROOF_CACHE_LOG`).
pub fn log_enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("SLEAN_PROOF_CACHE_LOG").is_some_and(|v| v != "0"))
}

/// One line on standard error, when logging is on.
pub fn log(what: &str, decl: &Name, us: u128) {
    if log_enabled() {
        eprintln!("proof-cache {what} {} {us}us", name_string(decl));
    }
}

fn name_string(n: &Name) -> String {
    match n.view() {
        NameView::Anonymous => String::new(),
        NameView::Str { pre, str } => {
            let p = name_string(pre);
            if p.is_empty() {
                str.as_str().to_string()
            } else {
                format!("{p}.{}", str.as_str())
            }
        }
        NameView::Num { pre, i } => format!("{}.{}", name_string(pre), i),
        _ => String::new(),
    }
}

// -------------------------------------------------------------------------------------------------
// The term encoding: records in post-order (children first), each a tag byte then varints; a
// reference is the index of an earlier record. Shared objects are written once.

const T_NAME_ANON: u8 = 0;
const T_NAME_STR: u8 = 1;
const T_NAME_NUM: u8 = 2;
const T_LVL_ZERO: u8 = 3;
const T_LVL_SUCC: u8 = 4;
const T_LVL_MAX: u8 = 5;
const T_LVL_IMAX: u8 = 6;
const T_LVL_PARAM: u8 = 7;
const T_BVAR: u8 = 10;
const T_SORT: u8 = 11;
const T_CONST: u8 = 12;
const T_APP: u8 = 13;
const T_LAM: u8 = 14;
const T_PI: u8 = 15;
const T_LET: u8 = 16;
const T_LIT_NAT: u8 = 17;
const T_LIT_STR: u8 = 18;
const T_MDATA: u8 = 19;
const T_PROJ: u8 = 20;

const MAGIC: &[u8] = b"slean-fr6-v2\n";
const T_TRAILER: u8 = 0xff;

/// What the encoding does not represent: free variables, metavariables, metadata holding
/// syntax.
#[derive(Debug)]
pub struct Unsupported;

struct Enc {
    out: Vec<u8>,
    ids: FxHashMap<usize, u32>,
    // Every encoded object stays alive until the encoding ends: an address is a key only while
    // its object lives.
    keep: Vec<Obj>,
    next: u32,
}

impl Enc {
    fn new() -> Enc {
        Enc {
            out: Vec::new(),
            ids: FxHashMap::default(),
            keep: Vec::new(),
            next: 0,
        }
    }
    fn var(&mut self, mut v: u64) {
        while v >= 0x80 {
            self.out.push((v as u8) | 0x80);
            v >>= 7;
        }
        self.out.push(v as u8);
    }
    fn bytes(&mut self, b: &[u8]) {
        self.var(b.len() as u64);
        self.out.extend_from_slice(b);
    }
    fn seen(&self, o: &Obj) -> Option<u32> {
        self.ids.get(&o.addr()).copied()
    }
    fn done(&mut self, o: &Obj) -> u32 {
        let id = self.next;
        self.next += 1;
        self.ids.insert(o.addr(), id);
        self.keep.push(o.clone());
        id
    }
    fn nat(&mut self, n: &Nat) {
        match n.to_u64() {
            Some(v) => {
                self.var(0);
                self.var(v);
            }
            None => {
                let limbs = n.limbs().unwrap_or(&[]).to_vec();
                self.var(1);
                self.var(limbs.len() as u64);
                for l in limbs {
                    self.var(l);
                }
            }
        }
    }
    fn name(&mut self, n: &Name) -> u32 {
        if let Some(i) = self.seen(n.obj()) {
            return i;
        }
        match n.view() {
            NameView::Str { pre, str } => {
                let p = self.name(pre);
                self.out.push(T_NAME_STR);
                self.var(p as u64);
                self.bytes(str.as_str().as_bytes());
            }
            NameView::Num { pre, i } => {
                let p = self.name(pre);
                self.out.push(T_NAME_NUM);
                self.var(p as u64);
                self.nat(i);
            }
            _ => self.out.push(T_NAME_ANON),
        }
        self.done(n.obj())
    }
    fn level(&mut self, l: &Level) -> Result<u32, Unsupported> {
        if let Some(i) = self.seen(l.obj()) {
            return Ok(i);
        }
        match l.view() {
            LevelView::Zero => self.out.push(T_LVL_ZERO),
            LevelView::Succ { a0 } => {
                let a = self.level(a0)?;
                self.out.push(T_LVL_SUCC);
                self.var(a as u64);
            }
            LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
                let tag = if matches!(l.view(), LevelView::Max { .. }) {
                    T_LVL_MAX
                } else {
                    T_LVL_IMAX
                };
                let (a, b) = (self.level(a0)?, self.level(a1)?);
                self.out.push(tag);
                self.var(a as u64);
                self.var(b as u64);
            }
            LevelView::Param { a0 } => {
                let n = self.name(a0);
                self.out.push(T_LVL_PARAM);
                self.var(n as u64);
            }
            _ => return Err(Unsupported),
        }
        Ok(self.done(l.obj()))
    }
    fn data_value(&mut self, v: &DataValue) -> Result<(), Unsupported> {
        match v.view() {
            DataValueView::OfString { v } => {
                self.var(0);
                self.bytes(v.as_str().as_bytes());
            }
            DataValueView::OfBool { v } => {
                self.var(1);
                self.var(v as u64);
            }
            DataValueView::OfName { v } => {
                let n = self.name(v);
                self.var(2);
                self.var(n as u64);
            }
            DataValueView::OfNat { v } => {
                self.var(3);
                self.nat(v);
            }
            DataValueView::OfInt { v } => match v.to_i64() {
                Some(i) => {
                    self.var(4);
                    self.var(i as u64);
                }
                None => return Err(Unsupported),
            },
            _ => return Err(Unsupported),
        }
        Ok(())
    }
    /// Writes the records of `root` and the objects it holds (iteratively: proof terms nest
    /// deeply).
    fn expr(&mut self, root: &Expr) -> Result<u32, Unsupported> {
        let mut stack: Vec<(Expr, bool)> = vec![(root.clone(), false)];
        while let Some((e, expanded)) = stack.pop() {
            if self.seen(e.obj()).is_some() {
                continue;
            }
            if !expanded {
                stack.push((e.clone(), true));
                let push = |c: &Expr, stack: &mut Vec<(Expr, bool)>| {
                    if self.seen(c.obj()).is_none() {
                        stack.push((c.clone(), false));
                    }
                };
                match e.view() {
                    ExprView::App { r#fn, arg } => {
                        push(arg, &mut stack);
                        push(r#fn, &mut stack);
                    }
                    ExprView::Lam {
                        binder_type, body, ..
                    }
                    | ExprView::ForallE {
                        binder_type, body, ..
                    } => {
                        push(body, &mut stack);
                        push(binder_type, &mut stack);
                    }
                    ExprView::LetE {
                        r#type,
                        value,
                        body,
                        ..
                    } => {
                        push(body, &mut stack);
                        push(value, &mut stack);
                        push(r#type, &mut stack);
                    }
                    ExprView::Mdata { expr, .. } => push(expr, &mut stack),
                    ExprView::Proj { r#struct, .. } => push(r#struct, &mut stack),
                    ExprView::Fvar { .. } | ExprView::Mvar { .. } => return Err(Unsupported),
                    _ => {}
                }
                continue;
            }
            let id = |enc: &Enc, c: &Expr| enc.seen(c.obj()).expect("a child is written first");
            match e.view() {
                ExprView::Bvar { de_bruijn_index } => {
                    self.out.push(T_BVAR);
                    self.nat(de_bruijn_index);
                }
                ExprView::Sort { u } => {
                    let l = self.level(u)?;
                    self.out.push(T_SORT);
                    self.var(l as u64);
                }
                ExprView::Const { decl_name, us } => {
                    let n = self.name(decl_name);
                    let mut ls = Vec::new();
                    for u in us.iter() {
                        ls.push(self.level(u)?);
                    }
                    self.out.push(T_CONST);
                    self.var(n as u64);
                    self.var(ls.len() as u64);
                    for l in ls {
                        self.var(l as u64);
                    }
                }
                ExprView::App { r#fn, arg } => {
                    let (f, a) = (id(self, r#fn), id(self, arg));
                    self.out.push(T_APP);
                    self.var(f as u64);
                    self.var(a as u64);
                }
                ExprView::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                }
                | ExprView::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let tag = if matches!(e.view(), ExprView::Lam { .. }) {
                        T_LAM
                    } else {
                        T_PI
                    };
                    let n = self.name(binder_name);
                    let (t, b) = (id(self, binder_type), id(self, body));
                    self.out.push(tag);
                    self.var(n as u64);
                    self.var(t as u64);
                    self.var(b as u64);
                    self.var(binder_info as u8 as u64);
                }
                ExprView::LetE {
                    decl_name,
                    r#type,
                    value,
                    body,
                    nondep,
                } => {
                    let n = self.name(decl_name);
                    let (t, v, b) = (id(self, r#type), id(self, value), id(self, body));
                    self.out.push(T_LET);
                    self.var(n as u64);
                    self.var(t as u64);
                    self.var(v as u64);
                    self.var(b as u64);
                    self.var(nondep as u64);
                }
                ExprView::Lit { a0 } => match a0.view() {
                    LiteralView::NatVal { val } => {
                        self.out.push(T_LIT_NAT);
                        self.nat(val);
                    }
                    LiteralView::StrVal { val } => {
                        self.out.push(T_LIT_STR);
                        self.bytes(val.as_str().as_bytes());
                    }
                    _ => return Err(Unsupported),
                },
                ExprView::Mdata { data_0, expr } => {
                    let entries: Vec<Prod<Name, DataValue>> =
                        data_0.entries().iter().cloned().collect();
                    let mut keys = Vec::new();
                    for kv in &entries {
                        keys.push(self.name(kv.fst()));
                    }
                    let x = id(self, expr);
                    self.out.push(T_MDATA);
                    self.var(x as u64);
                    self.var(entries.len() as u64);
                    for (kv, k) in entries.iter().zip(keys) {
                        self.var(k as u64);
                        self.data_value(kv.snd())?;
                    }
                }
                ExprView::Proj {
                    type_name,
                    idx,
                    r#struct,
                } => {
                    let n = self.name(type_name);
                    let s = id(self, r#struct);
                    self.out.push(T_PROJ);
                    self.var(n as u64);
                    self.nat(idx);
                    self.var(s as u64);
                }
                _ => return Err(Unsupported),
            }
            self.done(e.obj());
        }
        Ok(self.seen(root.obj()).expect("the root is written"))
    }
}

/// `e`'s encoding.
pub fn encode(e: &Expr) -> Result<Vec<u8>, Unsupported> {
    let mut enc = Enc::new();
    enc.expr(e)?;
    Ok(enc.out)
}

struct Dec<'a> {
    b: &'a [u8],
    at: usize,
    objs: Vec<Obj>,
}

impl Dec<'_> {
    fn byte(&mut self) -> Option<u8> {
        let v = *self.b.get(self.at)?;
        self.at += 1;
        Some(v)
    }
    fn var(&mut self) -> Option<u64> {
        let mut v = 0u64;
        let mut shift = 0;
        loop {
            let b = self.byte()?;
            v |= ((b & 0x7f) as u64) << shift;
            if b & 0x80 == 0 {
                return Some(v);
            }
            shift += 7;
            if shift > 63 {
                return None;
            }
        }
    }
    fn bytes(&mut self) -> Option<&[u8]> {
        let n = self.var()? as usize;
        let s = self.b.get(self.at..self.at + n)?;
        self.at += n;
        Some(s)
    }
    fn string(&mut self) -> Option<LString> {
        let s = std::str::from_utf8(self.bytes()?).ok()?;
        Some(LString::new(s))
    }
    fn nat(&mut self) -> Option<Nat> {
        match self.var()? {
            0 => Some(Nat::from_u64(self.var()?)),
            1 => {
                let n = self.var()? as usize;
                let mut limbs = Vec::with_capacity(n);
                for _ in 0..n {
                    limbs.push(self.var()?);
                }
                Some(Nat::from_limbs(&limbs))
            }
            _ => None,
        }
    }
    fn obj(&mut self) -> Option<Obj> {
        let i = self.var()? as usize;
        self.objs.get(i).cloned()
    }
    fn name(&mut self) -> Option<Name> {
        self.obj().map(Name::from_obj)
    }
    fn level(&mut self) -> Option<Level> {
        self.obj().map(Level::from_obj)
    }
    fn expr(&mut self) -> Option<Expr> {
        self.obj().map(Expr::from_obj)
    }
    fn binder_info(&mut self) -> Option<BinderInfo> {
        Some(match self.var()? {
            0 => BinderInfo::Default,
            1 => BinderInfo::Implicit,
            2 => BinderInfo::StrictImplicit,
            3 => BinderInfo::InstImplicit,
            _ => return None,
        })
    }
    fn record(&mut self) -> Option<Obj> {
        Some(match self.byte()? {
            T_NAME_ANON => Name::anonymous().into_obj(),
            T_NAME_STR => {
                let p = self.name()?;
                Name::str(p, self.string()?).into_obj()
            }
            T_NAME_NUM => {
                let p = self.name()?;
                Name::num(p, self.nat()?).into_obj()
            }
            T_LVL_ZERO => Level::zero().into_obj(),
            T_LVL_SUCC => Level::succ(self.level()?).into_obj(),
            T_LVL_MAX => {
                let a = self.level()?;
                Level::max(a, self.level()?).into_obj()
            }
            T_LVL_IMAX => {
                let a = self.level()?;
                Level::imax(a, self.level()?).into_obj()
            }
            T_LVL_PARAM => Level::param(self.name()?).into_obj(),
            T_BVAR => Expr::bvar(self.nat()?).into_obj(),
            T_SORT => Expr::sort(self.level()?).into_obj(),
            T_CONST => {
                let n = self.name()?;
                let k = self.var()? as usize;
                let mut us = Vec::with_capacity(k);
                for _ in 0..k {
                    us.push(self.level()?);
                }
                Expr::r#const(n, List::from_vec(us)).into_obj()
            }
            T_APP => {
                let f = self.expr()?;
                Expr::app(f, self.expr()?).into_obj()
            }
            t @ (T_LAM | T_PI) => {
                let n = self.name()?;
                let ty = self.expr()?;
                let b = self.expr()?;
                let bi = self.binder_info()?;
                if t == T_LAM {
                    Expr::lam(n, ty, b, bi).into_obj()
                } else {
                    Expr::forall_e(n, ty, b, bi).into_obj()
                }
            }
            T_LET => {
                let n = self.name()?;
                let ty = self.expr()?;
                let v = self.expr()?;
                let b = self.expr()?;
                let nondep = self.var()? != 0;
                Expr::let_e(n, ty, v, b, nondep).into_obj()
            }
            T_LIT_NAT => Expr::lit(Literal::nat_val(self.nat()?)).into_obj(),
            T_LIT_STR => Expr::lit(Literal::str_val(self.string()?)).into_obj(),
            T_MDATA => {
                let x = self.expr()?;
                let k = self.var()? as usize;
                let mut entries = Vec::with_capacity(k);
                for _ in 0..k {
                    let key = self.name()?;
                    let v = match self.var()? {
                        0 => DataValue::of_string(self.string()?),
                        1 => DataValue::of_bool(self.var()? != 0),
                        2 => DataValue::of_name(self.name()?),
                        3 => DataValue::of_nat(self.nat()?),
                        4 => DataValue::of_int(lean_obj::Int::from_i64(self.var()? as i64)),
                        _ => return None,
                    };
                    entries.push(Prod::new(key, v));
                }
                Expr::mdata(KVMap::mk(List::from_vec(entries)), x).into_obj()
            }
            T_PROJ => {
                let n = self.name()?;
                let i = self.nat()?;
                Expr::proj(n, i, self.expr()?).into_obj()
            }
            _ => return None,
        })
    }
}

/// The expression `bytes` encodes (its last record), or `None` for a malformed encoding.
pub fn decode(bytes: &[u8]) -> Option<Expr> {
    let mut d = Dec {
        b: bytes,
        at: 0,
        objs: Vec::new(),
    };
    while d.at < bytes.len() {
        let o = d.record()?;
        d.objs.push(o);
    }
    d.objs.last().cloned().map(Expr::from_obj)
}

/// A declaration the proof's elaboration added that the proof names: an auxiliary theorem
/// (`mkAuxTheorem`'s `_proof_i`, `abel`'s `_abel_i`, ...) or a reserved name it realized (an
/// equation lemma).
pub enum Aux {
    Thm {
        name: Name,
        lparams: Vec<Name>,
        ty: Expr,
        val: Expr,
    },
    Realize(Name),
}

/// A cache entry: the auxiliary declarations (dependencies first) and the proof body.
pub struct Entry {
    pub aux: Vec<Aux>,
    pub body: Expr,
}

/// `entry`'s encoding: the records, then the trailer naming the auxiliary declarations' parts
/// and the body.
pub fn encode_entry(entry: &Entry) -> Result<Vec<u8>, Unsupported> {
    let mut enc = Enc::new();
    let mut parts: Vec<(u8, Vec<u32>)> = Vec::new();
    for a in &entry.aux {
        match a {
            Aux::Thm {
                name,
                lparams,
                ty,
                val,
            } => {
                let mut ids = vec![enc.name(name)];
                ids.push(lparams.len() as u32);
                for l in lparams {
                    ids.push(enc.name(l));
                }
                ids.push(enc.expr(ty)?);
                ids.push(enc.expr(val)?);
                parts.push((0, ids));
            }
            Aux::Realize(n) => parts.push((1, vec![enc.name(n)])),
        }
    }
    let body = enc.expr(&entry.body)?;
    enc.out.push(T_TRAILER);
    enc.var(parts.len() as u64);
    for (kind, ids) in parts {
        enc.var(kind as u64);
        enc.var(ids.len() as u64);
        for i in ids {
            enc.var(i as u64);
        }
    }
    enc.var(body as u64);
    Ok(enc.out)
}

/// The entry `bytes` encodes.
pub fn decode_entry(bytes: &[u8]) -> Option<Entry> {
    let mut d = Dec {
        b: bytes,
        at: 0,
        objs: Vec::new(),
    };
    while *bytes.get(d.at)? != T_TRAILER {
        let o = d.record()?;
        d.objs.push(o);
    }
    d.at += 1;
    let n = d.var()? as usize;
    let mut aux = Vec::with_capacity(n);
    for _ in 0..n {
        let kind = d.var()?;
        let k = d.var()? as usize;
        let mut ids = Vec::with_capacity(k);
        for _ in 0..k {
            ids.push(d.var()? as usize);
        }
        let get = |i: usize| d.objs.get(*ids.get(i)?).cloned();
        match kind {
            0 => {
                let name = Name::from_obj(get(0)?);
                let nl = *ids.get(1)?;
                let mut lparams = Vec::with_capacity(nl);
                for j in 0..nl {
                    lparams.push(Name::from_obj(get(2 + j)?));
                }
                let ty = Expr::from_obj(get(2 + nl)?);
                let val = Expr::from_obj(get(3 + nl)?);
                aux.push(Aux::Thm {
                    name,
                    lparams,
                    ty,
                    val,
                });
            }
            1 => aux.push(Aux::Realize(Name::from_obj(get(0)?))),
            _ => return None,
        }
    }
    let bi = d.var()? as usize;
    let body = Expr::from_obj(d.objs.get(bi)?.clone());
    Some(Entry { aux, body })
}

// -------------------------------------------------------------------------------------------------
// Keys and the store.

/// A cache key: blake3 of the theorem's closed type and of its proof's syntax.
#[derive(Clone, Copy)]
pub struct Key([u8; 32]);

impl Key {
    fn hex(&self) -> String {
        self.0.iter().map(|b| format!("{b:02x}")).collect()
    }
    fn path(&self, dir: &Path) -> PathBuf {
        let h = self.hex();
        dir.join(&h[..2]).join(&h[2..])
    }
}

fn hash_name(h: &mut blake3::Hasher, n: &Name) {
    match n.view() {
        NameView::Str { pre, str } => {
            hash_name(h, pre);
            h.update(&[1]);
            h.update(&(str.as_str().len() as u64).to_le_bytes());
            h.update(str.as_str().as_bytes());
        }
        NameView::Num { pre, i } => {
            hash_name(h, pre);
            h.update(&[2]);
            h.update(i.to_string().as_bytes());
            h.update(&[0]);
        }
        _ => {
            h.update(&[0]);
        }
    }
}

fn hash_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

/// The proof's syntax: kinds, atoms and identifiers (with their macro scopes and pre-resolved
/// names), not positions.
fn hash_syntax(h: &mut blake3::Hasher, root: &Syntax) {
    let mut stack = vec![root.clone()];
    while let Some(s) = stack.pop() {
        match s.view() {
            SyntaxView::Node { kind, args, .. } => {
                h.update(&[1]);
                hash_name(h, kind);
                h.update(&(args.len() as u64).to_le_bytes());
                let children: Vec<Syntax> = args.iter().cloned().collect();
                for a in children.into_iter().rev() {
                    stack.push(a);
                }
            }
            SyntaxView::Atom { val, .. } => {
                h.update(&[2]);
                hash_str(h, val.as_str());
            }
            SyntaxView::Ident {
                val, preresolved, ..
            } => {
                h.update(&[3]);
                hash_name(h, val);
                for p in preresolved.iter() {
                    use lean_types::init::prelude::PreresolvedView;
                    match p.view() {
                        PreresolvedView::Namespace { ns } => {
                            h.update(&[4]);
                            hash_name(h, ns);
                        }
                        PreresolvedView::Decl { n, fields } => {
                            h.update(&[5]);
                            hash_name(h, n);
                            for f in fields.iter() {
                                hash_str(h, f.as_str());
                            }
                        }
                        _ => {}
                    }
                }
                h.update(&[6]);
            }
            _ => {
                h.update(&[0]);
            }
        }
    }
}

/// The key of a proof `stx` of the closed theorem type `ty` (`None` when the type holds what the
/// encoding does not represent).
pub fn key(ty: &Expr, stx: &Syntax) -> Option<Key> {
    let enc = encode(ty).ok()?;
    let mut h = blake3::Hasher::new();
    h.update(MAGIC);
    h.update(&(enc.len() as u64).to_le_bytes());
    h.update(&enc);
    hash_syntax(&mut h, stx);
    Some(Key(*h.finalize().as_bytes()))
}

/// The cache entry under `key` (its body abstracted over the theorem's telescope).
pub fn lookup(dir: &Path, key: &Key) -> Option<Entry> {
    let bytes = std::fs::read(key.path(dir)).ok()?;
    let body = bytes.strip_prefix(MAGIC)?;
    decode_entry(body)
}

/// Writes `entry` under `key`; a failure leaves the cache as it was (the write goes to a
/// temporary file renamed into place).
pub fn store(dir: &Path, key: &Key, entry: &Entry) -> bool {
    let Ok(enc) = encode_entry(entry) else {
        return false;
    };
    let path = key.path(dir);
    let Some(parent) = path.parent() else {
        return false;
    };
    if std::fs::create_dir_all(parent).is_err() {
        return false;
    }
    let tmp = parent.join(format!(
        ".{}.{}.tmp",
        path.file_name().and_then(|s| s.to_str()).unwrap_or("x"),
        std::process::id()
    ));
    let mut data = Vec::with_capacity(MAGIC.len() + enc.len());
    data.extend_from_slice(MAGIC);
    data.extend_from_slice(&enc);
    std::fs::write(&tmp, &data).is_ok() && std::fs::rename(&tmp, &path).is_ok()
}

/// The telescope as one array (section variables first).
pub fn telescope(vars: &LArray<Expr>, xs: &LArray<Expr>) -> LArray<Expr> {
    let mut all = LArray::new();
    for v in vars.iter().chain(xs.iter()) {
        all = all.push(v.clone());
    }
    all
}

// -------------------------------------------------------------------------------------------------
// The elaborator's side.

use lean_types::lean::declaration::{
    ConstantVal, ConstantValApi, Declaration, DeclarationApi, TheoremVal, TheoremValApi,
};
use lean_types::monad::TermM;
use std::time::Instant;

/// A theorem body about to be elaborated, with its cache key.
pub struct Probe {
    key: Key,
    fvars: LArray<Expr>,
    closed_ty: Expr,
    decl: Name,
    lparams: List<Name>,
    // The environment before the body is elaborated: what its elaboration adds is what is not
    // here.
    env_before: lean_types::lean::environment::LeanEnvironment,
}

/// What `store` compares against: the messages and lifted `let rec`s before the elaboration.
pub struct Marks {
    messages: usize,
    let_recs: usize,
    start: Instant,
}

fn message_count(m: &mut TermM<'_>) -> usize {
    use lean_types::lean::core_m::StateApi as _;
    use slean_core::rt::CoreOps as _;
    let core = m.inner_mut().inner_mut();
    let _ = core.env();
    core.with_state(|s| slean_data::vocab::message::to_array(s.messages()).len())
}

fn let_rec_count(m: &mut TermM<'_>) -> usize {
    use lean_types::lean::elab::term::term_elab_m::TermStateApi as _;
    m.with_state(|s| s.let_recs_to_lift().iter().count())
}

/// The probe of a theorem `decl` (universe parameters `lparams`) whose body `stx` is elaborated
/// against `ty` under the section variables `vars` and its binders `xs`; `None` when the cache
/// is off or the type holds what the key does not represent.
pub fn probe(
    m: &mut TermM<'_>,
    decl: &Name,
    lparams: &List<Name>,
    vars: &LArray<Expr>,
    xs: &LArray<Expr>,
    ty: &Expr,
    stx: &Syntax,
) -> Option<Probe> {
    use lean_types::expr_data::ExprDataApi as _;
    dir()?;
    let fvars = telescope(vars, xs);
    let closed_ty = slean_meta::binding::mk_forall_fvars(
        m.inner_mut(),
        &fvars,
        ty.clone(),
        false,
        true,
        false,
        BinderInfo::Default,
    )
    .ok()?;
    let closed_ty = {
        use slean_meta::basic::MetaOps as _;
        m.inner_mut().instantiate_mvars(closed_ty)
    };
    if closed_ty.has_fvar() || closed_ty.has_expr_mvar() || closed_ty.has_level_mvar() {
        if log_enabled() {
            let what = if closed_ty.has_fvar() {
                "skip-type-fvar"
            } else if closed_ty.has_expr_mvar() {
                "skip-type-mvar"
            } else {
                "skip-type-level-mvar"
            };
            log(what, decl, 0);
        }
        return None;
    }
    let key = key(&closed_ty, stx)?;
    let env_before = {
        use slean_core::rt::CoreOps as _;
        m.inner_mut().inner_mut().env()
    };
    Some(Probe {
        key,
        fvars,
        closed_ty,
        decl: decl.clone(),
        lparams: lparams.clone(),
        env_before,
    })
}

impl Probe {
    /// The cached proof over the telescope, when there is one and the kernel accepts it against
    /// the current type.
    pub fn hit(&self, m: &mut TermM<'_>) -> Option<Expr> {
        use lean_types::expr_data::ExprDataApi as _;
        use lean_types::init::prelude::ExceptView;
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        use slean_core::rt::CoreOps as _;
        let start = Instant::now();
        let Some(entry) = lookup(dir()?, &self.key) else {
            log("miss", &self.decl, start.elapsed().as_micros());
            return None;
        };
        let decoded = start.elapsed().as_micros();
        // The auxiliary declarations the proof names, as its elaboration added them: realized
        // reserved names, and auxiliary theorems added (and so kernel-checked) as `mkAuxTheorem`
        // adds them.
        for a in &entry.aux {
            let core = m.inner_mut().inner_mut();
            let env = core.env();
            match a {
                Aux::Realize(n) => {
                    if !slean_env::environment::contains(env, n.clone(), false)
                        && slean_meta::reserved_name_action::execute_reserved_name_action(
                            core,
                            n.clone(),
                        )
                        .is_err()
                    {
                        log("miss-realize", &self.decl, start.elapsed().as_micros());
                        return None;
                    }
                }
                Aux::Thm {
                    name,
                    lparams,
                    ty,
                    val,
                } => {
                    if !slean_env::environment::contains(env, name.clone(), true) {
                        let d = Declaration::thm_decl(TheoremVal::mk(
                            ConstantVal::mk(
                                name.clone(),
                                List::from_vec(lparams.clone()),
                                ty.clone(),
                            ),
                            val.clone(),
                            List::from_vec(vec![name.clone()]),
                        ));
                        if slean_env::add_decl::add_decl(core, d, false).is_err() {
                            log("miss-aux-add", &self.decl, start.elapsed().as_micros());
                            return None;
                        }
                    }
                }
            }
        }
        let body = entry.body;
        if body.loose_bvar_range() as usize > self.fvars.len() {
            log("reject-shape", &self.decl, decoded);
            return None;
        }
        let val = slean_leanobj::instantiate::instantiate_rev(&body, &self.fvars);
        // A constant the cached proof names that this environment lacks (an auxiliary lemma its
        // elaboration created, `_proof_i`, `_abel_i`, ...): elaborate instead.
        {
            use slean_core::rt::CoreOps as _;
            let env = m.inner_mut().inner_mut().env();
            let missing = missing_constants(&val, &env);
            if !missing.is_empty() {
                log(
                    &format!("miss-aux({})", missing.join(",")),
                    &self.decl,
                    start.elapsed().as_micros(),
                );
                return None;
            }
        }
        if !precheck() {
            // The declaration's own kernel check (when it is added) is the only check.
            log("hit", &self.decl, start.elapsed().as_micros());
            return Some(val);
        }
        let closed_val = slean_meta::binding::mk_lambda_fvars(
            m.inner_mut(),
            &self.fvars,
            val.clone(),
            false,
            true,
            false,
            false,
            BinderInfo::Default,
        )
        .ok()?;
        let aux = Name::str(self.decl.clone(), LString::new("_sleanProofCache"));
        let decl = Declaration::thm_decl(TheoremVal::mk(
            ConstantVal::mk(aux.clone(), self.lparams.clone(), self.closed_ty.clone()),
            closed_val,
            List::from_vec(vec![aux]),
        ));
        let core = m.inner_mut().inner_mut();
        let env = core.env();
        let opts = core.options();
        let max_hb = slean_data::data::options::get_nat(
            opts,
            &Name::str(Name::anonymous(), LString::new("maxHeartbeats")),
            200000,
        )
        .to_u64()
        .map_or(usize::MAX, |n| (n as usize).saturating_mul(1000));
        let max_rec = slean_data::data::options::get_nat(
            opts,
            &Name::str(Name::anonymous(), LString::new("maxRecDepth")),
            512,
        )
        .to_u64()
        .map_or(usize::MAX, |n| n as usize);
        let tk = core.ctx().to_cold().cancel_tk_q().clone();
        let r = lean_calls::lean::environment::add_decl_check(env, max_hb, max_rec, &decl, &tk);
        match r.view() {
            ExceptView::Ok { .. } => {
                log("hit", &self.decl, start.elapsed().as_micros());
                Some(val)
            }
            ExceptView::Error { a0 } => {
                if log_enabled() {
                    let missing = missing_constants(&val, &core.env());
                    log(
                        &format!(
                            "reject-kernel({}; missing: {})",
                            exception_summary(a0),
                            missing.join(",")
                        ),
                        &self.decl,
                        start.elapsed().as_micros(),
                    );
                }
                None
            }
            _ => None,
        }
    }

    /// The marks `store` compares against, taken before elaborating the body.
    pub fn marks(&self, m: &mut TermM<'_>) -> Marks {
        Marks {
            messages: message_count(m),
            let_recs: let_rec_count(m),
            start: Instant::now(),
        }
    }

    /// Stores the elaborated `val` when its elaboration logged nothing, lifted no `let rec`, and
    /// left no metavariable, `sorry` or free variable outside the telescope.
    pub fn store(&self, m: &mut TermM<'_>, val: &Expr, marks: Marks) {
        use lean_types::expr_data::ExprDataApi as _;
        let us = marks.start.elapsed().as_micros();
        if message_count(m) != marks.messages {
            log("skip-messages", &self.decl, us);
            return;
        }
        if let_rec_count(m) != marks.let_recs {
            log("skip-letrec", &self.decl, us);
            return;
        }
        if val.has_expr_mvar() || val.has_level_mvar() || slean_data::util::sorry::has_sorry(val) {
            log("skip-mvar-sorry", &self.decl, us);
            return;
        }
        let body = slean_leanobj::abstract_::abstract_(val, &self.fvars);
        if body.has_fvar() {
            log("skip-fvar", &self.decl, us);
            return;
        }
        let env_after = {
            use slean_core::rt::CoreOps as _;
            m.inner_mut().inner_mut().env()
        };
        let aux = match collect_aux(&self.env_before, &env_after, val) {
            Ok(aux) => aux,
            Err(why) => {
                log(why, &self.decl, us);
                return;
            }
        };
        let Some(dir) = dir() else {
            return;
        };
        if store(dir, &self.key, &Entry { aux, body }) {
            log("store", &self.decl, us);
        } else {
            log("skip-encode", &self.decl, us);
        }
    }
}

/// The constants `e` names that `env` does not hold (for the log).
fn missing_constants(
    e: &Expr,
    env: &lean_types::lean::environment::LeanEnvironment,
) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut stack = vec![e.clone()];
    while let Some(e) = stack.pop() {
        match e.view() {
            ExprView::Const { decl_name, .. } => {
                let s = name_string(decl_name);
                if seen.insert(s.clone())
                    && !slean_env::environment::contains(env.clone(), decl_name.clone(), true)
                    && !(slean_env::resolve_name::is_reserved_name(env.clone(), decl_name.clone())
                        && slean_env::environment::contains(env.clone(), decl_name.clone(), false))
                {
                    out.push(s);
                }
            }
            ExprView::App { r#fn, arg } => {
                stack.push(r#fn.clone());
                stack.push(arg.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type.clone());
                stack.push(body.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(r#type.clone());
                stack.push(value.clone());
                stack.push(body.clone());
            }
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            _ => {}
        }
        if out.len() >= 5 {
            break;
        }
    }
    out
}

/// A kernel exception's kind, and the constant of an unknown-constant error (for the log).
fn exception_summary(e: &lean_types::lean::environment::Exception) -> String {
    use lean_types::lean::environment::ExceptionView as V;
    match e.view() {
        V::UnknownConstant { name, .. } => format!("unknownConstant {}", name_string(name)),
        V::AlreadyDeclared { name, .. } => format!("alreadyDeclared {}", name_string(name)),
        V::DeclTypeMismatch { .. } => "declTypeMismatch".into(),
        V::DeclHasMVars { .. } => "declHasMVars".into(),
        V::DeclHasFVars { .. } => "declHasFVars".into(),
        V::FunExpected { .. } => "funExpected".into(),
        V::TypeExpected { .. } => "typeExpected".into(),
        V::LetTypeMismatch { .. } => "letTypeMismatch".into(),
        V::ExprTypeMismatch { .. } => "exprTypeMismatch".into(),
        V::AppTypeMismatch { .. } => "appTypeMismatch".into(),
        V::Other { msg } => format!("other: {}", msg.as_str()),
        V::DeterministicTimeout => "deterministicTimeout".into(),
        V::Interrupted => "interrupted".into(),
        _ => "other".into(),
    }
}

/// The constants `e` names, each once, in the order met.
fn constants_of(e: &Expr, out: &mut Vec<Name>, seen: &mut std::collections::HashSet<String>) {
    let mut stack = vec![e.clone()];
    let mut visited: FxHashMap<usize, ()> = FxHashMap::default();
    let mut keep: Vec<Expr> = Vec::new();
    while let Some(e) = stack.pop() {
        if visited.insert(e.obj().addr(), ()).is_some() {
            continue;
        }
        keep.push(e.clone());
        match e.view() {
            ExprView::Const { decl_name, .. } => {
                if seen.insert(name_string(decl_name)) {
                    out.push(decl_name.clone());
                }
            }
            ExprView::App { r#fn, arg } => {
                stack.push(r#fn.clone());
                stack.push(arg.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type.clone());
                stack.push(body.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(r#type.clone());
                stack.push(value.clone());
                stack.push(body.clone());
            }
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            _ => {}
        }
    }
}

/// The declarations the elaboration of `val` added (in `after`, not in `before`) that it names,
/// dependencies first: reserved names it realized, and auxiliary theorems (their own auxiliary
/// declarations before them). Another kind of added declaration (an auxiliary definition, a
/// matcher) is not stored.
fn collect_aux(
    before: &lean_types::lean::environment::LeanEnvironment,
    after: &lean_types::lean::environment::LeanEnvironment,
    val: &Expr,
) -> Result<Vec<Aux>, &'static str> {
    use lean_types::OptionApi as _;
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, TheoremValApi as _,
    };
    fn go(
        before: &lean_types::lean::environment::LeanEnvironment,
        after: &lean_types::lean::environment::LeanEnvironment,
        e: &Expr,
        seen: &mut std::collections::HashSet<String>,
        out: &mut Vec<Aux>,
        depth: usize,
    ) -> Result<(), &'static str> {
        if depth > 64 {
            return Err("skip-aux-depth");
        }
        let mut names = Vec::new();
        let mut local_seen = std::collections::HashSet::new();
        constants_of(e, &mut names, &mut local_seen);
        for n in names {
            if slean_env::environment::contains(before.clone(), n.clone(), true) {
                continue;
            }
            if !seen.insert(name_string(&n)) {
                continue;
            }
            if slean_env::resolve_name::is_reserved_name(after.clone(), n.clone()) {
                out.push(Aux::Realize(n));
                continue;
            }
            let info = slean_env::environment::find_q(after.clone(), n.clone(), true);
            let Some(info) = info.get() else {
                return Err("skip-aux-unknown");
            };
            match info.view() {
                ConstantInfoView::ThmInfo { val } => {
                    let cv = val.to_constant_val();
                    go(before, after, cv.r#type(), seen, out, depth + 1)?;
                    go(before, after, val.value(), seen, out, depth + 1)?;
                    out.push(Aux::Thm {
                        name: n.clone(),
                        lparams: cv.level_params().iter().cloned().collect(),
                        ty: cv.r#type().clone(),
                        val: val.value().clone(),
                    });
                }
                _ => return Err("skip-aux-kind"),
            }
        }
        Ok(())
    }
    let mut out = Vec::new();
    let mut seen = std::collections::HashSet::new();
    go(before, after, val, &mut seen, &mut out, 0)?;
    Ok(out)
}
