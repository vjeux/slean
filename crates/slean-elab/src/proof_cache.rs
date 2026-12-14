//! spec 038 FR6 (DEC-3): a machine-local, content-addressed cache of theorem proof terms, on by
//! default in batch elaboration (`dir`: `SLEAN_PROOF_CACHE=<dir>` moves it, `SLEAN_PROOF_CACHE=0`
//! or `--no-proof-cache` turns it off; `SLEAN_PROOF_CACHE_LOG=1` writes one line per theorem to
//! standard error).
//!
//! A theorem's body is keyed by its instantiated type closed over the telescope it is elaborated
//! under (section variables, then its binders), the syntax of its whole declaration (positions
//! left out) and the elaboration scope (options, namespace, open declarations). An entry holds
//! the elaborated proof abstracted over that telescope and what its elaboration added that a
//! hit must replay: the reserved names it realized, its auxiliary theorems and its
//! `extraModUses` entries. It is written only once the command's linters have run, if the
//! command logged nothing inside the body and its linters nothing inside the declaration.
//!
//! A hit is kernel-checked against the current type on a scratch kernel environment and used
//! only when accepted; anything else elaborates the body as without the cache, so soundness
//! rests on the kernel alone (the declaration is checked again when it is added). Messages and
//! the `.olean` stay those of an uncached build; the body's info trees do not (a hit records
//! only its `BodyInfo` node), which is why the cache is off in the language server and in the
//! oracle's parity runs.

use lean_obj::{LArray, LString, Nat, Obj};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, SyntaxView};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView, KVMap, KVMapApi};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::{
    BinderInfo, Expr, ExprApi, ExprView, Literal, LiteralApi, LiteralView,
};
use lean_types::lean::level::{Level, LevelApi, LevelView};
use lean_types::{List, ListApi, Prod, ProdApi};
use slean_leanobj::fx::FxHashMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

static DISABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `--no-proof-cache` (read by the driver before anything elaborates): the cache off for this
/// process.
pub fn disable() {
    DISABLED.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// The cache directory, when the cache is on (spec 038 DEC-3): on by default in
/// `$XDG_CACHE_HOME/slean/proofs` (else `~/.cache/slean/proofs`), `SLEAN_PROOF_CACHE=<dir>`
/// elsewhere; off with `SLEAN_PROOF_CACHE=0` (`off`, `false`, empty), `--no-proof-cache`, inside
/// `lake check`, or with a directory this process cannot write.
pub fn dir() -> Option<&'static Path> {
    static DIR: OnceLock<Option<PathBuf>> = OnceLock::new();
    DIR.get_or_init(|| {
        if DISABLED.load(std::sync::atomic::Ordering::Relaxed) {
            return None;
        }
        // `lake check`'s sandboxed half (`LAKE_CHECK_EXPORT`, under `bwrap --clearenv`, which
        // drops `SLEAN_PROOF_CACHE`): an audit elaborates every proof, and its `.ilean` files
        // are compared with Lean's.
        if std::env::var_os("LAKE_CHECK_EXPORT").is_some() {
            return None;
        }
        let d = match std::env::var_os("SLEAN_PROOF_CACHE") {
            Some(v) => {
                if matches!(v.to_string_lossy().trim(), "" | "0" | "off" | "false") {
                    return None;
                }
                PathBuf::from(v)
            }
            None => default_dir()?,
        };
        writable(&d).then_some(d)
    })
    .as_deref()
}

/// `$XDG_CACHE_HOME/slean/proofs`, else `$HOME/.cache/slean/proofs` (the root rule of
/// `slean_db::native::cache_dir`).
fn default_dir() -> Option<PathBuf> {
    let base = std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME")
                .filter(|v| !v.is_empty())
                .map(|h| PathBuf::from(h).join(".cache"))
        })?;
    Some(base.join("slean").join("proofs"))
}

/// Whether entries can be written in `d` (created if missing): a read-only home or sandbox
/// turns the cache off rather than failing.
fn writable(d: &Path) -> bool {
    if std::fs::create_dir_all(d).is_err() {
        return false;
    }
    let probe = d.join(format!(".probe.{}", std::process::id()));
    let ok = std::fs::write(&probe, b"").is_ok();
    let _ = std::fs::remove_file(&probe);
    ok
}

/// Whether a hit is kernel-checked before it replaces the elaboration, so that a rejected
/// entry falls back to elaborating (spec 038 FR6; on unless `SLEAN_PROOF_CACHE_PRECHECK=0`,
/// which leaves the declaration's own check as the only one, for measurements).
fn precheck() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("SLEAN_PROOF_CACHE_PRECHECK").is_none_or(|v| v != "0"))
}

slean_core::static_name! {
    ELAB_ASYNC = "Elab.async";
    ELAB_IN_SERVER = "Elab.inServer";
}

/// Whether to log each theorem's outcome (`SLEAN_PROOF_CACHE_LOG`).
fn log_enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("SLEAN_PROOF_CACHE_LOG").is_some_and(|v| v != "0"))
}

/// One line on standard error, when logging is on.
fn log(what: &str, decl: &Name, us: u128) {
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
struct Unsupported;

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
fn encode(e: &Expr) -> Result<Vec<u8>, Unsupported> {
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

/// A declaration the proof's elaboration added that the proof names: an auxiliary theorem
/// (`mkAuxTheorem`'s `_proof_i`, `abel`'s `_abel_i`, ...) or a reserved name it realized (an
/// equation lemma).
enum Aux {
    Thm {
        name: Name,
        lparams: Vec<Name>,
        ty: Expr,
        val: Expr,
    },
    Realize(Name),
    /// An `extraModUses` entry the elaboration recorded (module, exported, meta).
    ModUse(Name, bool, bool),
}

/// A cache entry: the auxiliary declarations (dependencies first) and the proof body.
struct Entry {
    aux: Vec<Aux>,
    body: Expr,
}

/// `entry`'s encoding: the records, then the trailer naming the auxiliary declarations' parts
/// and the body.
fn encode_entry(entry: &Entry) -> Result<Vec<u8>, Unsupported> {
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
            Aux::ModUse(n, exported, meta) => parts.push((
                2,
                vec![enc.name(n), (*exported as u32) | ((*meta as u32) << 1)],
            )),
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
fn decode_entry(bytes: &[u8]) -> Option<Entry> {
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
            2 => {
                let flags = *ids.get(1)?;
                aux.push(Aux::ModUse(
                    Name::from_obj(get(0)?),
                    flags & 1 != 0,
                    flags & 2 != 0,
                ));
            }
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
struct Key([u8; 32]);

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
fn key(ty: &Expr, stx: &Syntax, scope: &[u8]) -> Option<Key> {
    let mut h = blake3::Hasher::new();
    h.update(MAGIC);
    h.update(&encode(ty).ok()?);
    hash_syntax(&mut h, stx);
    h.update(&(scope.len() as u64).to_le_bytes());
    h.update(scope);
    Some(Key(*h.finalize().as_bytes()))
}

/// The cache entry under `key` (its body abstracted over the theorem's telescope).
fn lookup(dir: &Path, key: &Key) -> Option<Entry> {
    if let Some(e) = std::fs::read(key.path(dir))
        .ok()
        .and_then(|bytes| entry_of_file(&bytes))
    {
        return Some(e);
    }
    // The second tier: the entries an imported module's `.slean` ships (olean/db's
    // `VALUES_PROOF_CACHE`), copied into the first on use.
    let bytes = slean_env::native_slean::proof_entry(&key.0)?;
    let e = entry_of_file(&bytes)?;
    if let Some(enc) = bytes.get(MAGIC.len() + 32..) {
        write_entry(&key.path(dir), enc);
    }
    Some(e)
}

/// The entry an entry file's bytes hold: `MAGIC`, the blake3 checksum of the rest, the
/// encoding. A damaged entry (its checksum does not match) is none.
fn entry_of_file(bytes: &[u8]) -> Option<Entry> {
    let rest = bytes.strip_prefix(MAGIC)?;
    let (sum, enc) = rest.split_at_checked(32)?;
    if blake3::hash(enc).as_bytes() != sum {
        return None;
    }
    decode_entry(enc)
}

/// An entry file's bytes: `MAGIC`, the checksum, the encoding `enc`.
fn file_bytes(enc: &[u8]) -> Vec<u8> {
    let mut data = Vec::with_capacity(MAGIC.len() + 32 + enc.len());
    data.extend_from_slice(MAGIC);
    data.extend_from_slice(blake3::hash(enc).as_bytes());
    data.extend_from_slice(enc);
    data
}

/// Writes an encoded entry at `path`; a failure leaves the cache as it was (the write goes to a
/// temporary file renamed into place).
fn write_entry(path: &Path, enc: &[u8]) -> bool {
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
    std::fs::write(&tmp, file_bytes(enc)).is_ok() && std::fs::rename(&tmp, path).is_ok()
}

/// The telescope as one array (section variables first).
fn telescope(vars: &LArray<Expr>, xs: &LArray<Expr>) -> LArray<Expr> {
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
    // The body: no message may fall inside it for an entry to be written.
    stx: Syntax,
    // The declaration: its linters' messages are dropped on a hit, and must be none for an
    // entry to be written.
    decl_stx: Syntax,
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
    decl_stx: &Syntax,
) -> Option<Probe> {
    use lean_types::expr_data::ExprDataApi as _;
    dir()?;
    // Under slean-record (spec 030 queries) the elaboration's reads are what is recorded.
    if slean_record::recording_enabled() {
        return None;
    }
    // Without `Elab.async` the linters do not see the messages of the body's snapshots, which
    // decide whether an entry is written.
    {
        use slean_core::rt::CoreOps as _;
        let opts = m.inner_mut().inner_mut().options().clone();
        if !slean_data::data::options::get_bool(&opts, ELAB_ASYNC.get(), false) {
            return None;
        }
        // In the language server a hit's missing info trees would show (hovers, references).
        if slean_data::data::options::get_bool(&opts, ELAB_IN_SERVER.get(), false) {
            return None;
        }
    }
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
    // The elaboration's scope: options, namespace and open declarations.
    let scope = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        let cold = m.inner().inner().ctx().to_cold();
        scope_bytes(cold.options(), cold.curr_namespace(), cold.open_decls())?
    };
    // The whole declaration (its header, attributes and doc comment with the body): the
    // command's linters see all of it.
    let key = key(&closed_ty, decl_stx, &scope)?;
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
        stx: stx.clone(),
        decl_stx: decl_stx.clone(),
    })
}

impl Probe {
    /// The cached proof over the telescope, when there is one and the kernel accepts it against
    /// the current type (spec 038 FR6); `None` sends the caller to elaborate the body.
    pub fn hit(&self, m: &mut TermM<'_>) -> Option<Expr> {
        use lean_types::expr_data::ExprDataApi as _;
        use slean_core::rt::CoreOps as _;
        let start = Instant::now();
        let Some(entry) = lookup(dir()?, &self.key) else {
            log("miss", &self.decl, start.elapsed().as_micros());
            return None;
        };
        let body = &entry.body;
        if body.loose_bvar_range() as usize > self.fvars.len() {
            log("reject-shape", &self.decl, start.elapsed().as_micros());
            return None;
        }
        // The reserved names the elaboration realized (equation lemmas): realized as it did.
        for a in &entry.aux {
            if let Aux::Realize(n) = a {
                let core = m.inner_mut().inner_mut();
                if !slean_env::environment::contains(core.env(), n.clone(), false) {
                    if log_enabled() {
                        log(
                            &format!("realize({})", name_string(n)),
                            &self.decl,
                            start.elapsed().as_micros(),
                        );
                    }
                    if slean_meta::reserved_name_action::execute_reserved_name_action(
                        core,
                        n.clone(),
                    )
                    .is_err()
                    {
                        log("miss-realize", &self.decl, start.elapsed().as_micros());
                        return None;
                    }
                }
            }
        }
        let val = slean_leanobj::instantiate::instantiate_rev(body, &self.fvars);
        // A proof naming a constant deprecated since it was stored: elaborating it warns.
        {
            use slean_core::rt::CoreOps as _;
            let env = m.inner_mut().inner_mut().env();
            let mut names = Vec::new();
            let mut seen = std::collections::HashSet::new();
            constants_of(&val, &mut names, &mut seen);
            if let Some(n) = names.iter().find(|n| {
                lean_calls::lean::linter::deprecated::is_deprecated(env.clone(), (*n).clone()) // lean-calls: `Linter.isDeprecated`'s port (slean-linter) depends on slean-elab
            }) {
                log(
                    &format!("miss-deprecated({})", name_string(n)),
                    &self.decl,
                    start.elapsed().as_micros(),
                );
                return None;
            }
        }
        if precheck() {
            if let Err(why) = self.kernel_precheck(m, &val, &entry.aux) {
                log(&why, &self.decl, start.elapsed().as_micros());
                return None;
            }
        }
        // The auxiliary theorems, added (and kernel-checked) as `mkAuxTheorem` adds them.
        for a in &entry.aux {
            if let Aux::Thm {
                name,
                lparams,
                ty,
                val,
            } = a
            {
                let core = m.inner_mut().inner_mut();
                if !slean_env::environment::contains(core.env(), name.clone(), true) {
                    let d = Declaration::thm_decl(TheoremVal::mk(
                        ConstantVal::mk(name.clone(), List::from_vec(lparams.clone()), ty.clone()),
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
        for a in &entry.aux {
            if let Aux::ModUse(module, exported, meta) = a {
                replay_mod_use(m.inner_mut().inner_mut(), module, *exported, *meta);
            }
        }
        // Every constant the proof names must be there now (else: elaborate).
        let missing = missing_constants(&val, &m.inner_mut().inner_mut().env());
        if !missing.is_empty() {
            log(
                &format!("miss-aux({})", missing.join(",")),
                &self.decl,
                start.elapsed().as_micros(),
            );
            return None;
        }
        if !register(m, &self.stx, &self.decl_stx, PendingKind::Hit) {
            log("miss-range", &self.decl, start.elapsed().as_micros());
            return None;
        }
        log("hit", &self.decl, start.elapsed().as_micros());
        Some(val)
    }

    /// The kernel's verdict on the cached proof `val` against the theorem's type, on a scratch
    /// kernel environment: the elaboration environment's base (imports and the declarations
    /// added synchronously) plus what the proof needs from this file, read from the
    /// elaboration's view without waiting on other declarations' checks (theorems as axioms of
    /// their statements, definitions with their values, the entry's auxiliary theorems as
    /// axioms). The theorem's own `addDecl` checks it again against the real environment.
    fn kernel_precheck(&self, m: &mut TermM<'_>, val: &Expr, aux: &[Aux]) -> Result<(), String> {
        use lean_types::init::prelude::ExceptView;
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        use slean_core::rt::CoreOps as _;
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
        .map_err(|_| "reject-binders".to_string())?;
        let closed_val = {
            use slean_meta::basic::MetaOps as _;
            m.inner_mut().instantiate_mvars(closed_val)
        };
        let aux_name = Name::str(self.decl.clone(), LString::new("_sleanProofCache"));
        let decl = Declaration::thm_decl(TheoremVal::mk(
            ConstantVal::mk(
                aux_name.clone(),
                self.lparams.clone(),
                self.closed_ty.clone(),
            ),
            closed_val.clone(),
            List::from_vec(vec![aux_name]),
        ));
        let core = m.inner_mut().inner_mut();
        let env = core.env();
        let kenv = scratch_kernel_env(&env, &[&self.closed_ty, &closed_val], aux)?;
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
        let add_decl = lean_calls::lean::environment::environment_add_decl_core_; // lean-calls: the kernel's entry (`lean_add_decl`), which SLEAN_KERNEL routes
        let r = add_decl(kenv, max_hb, max_rec, &decl, &tk);
        match r.view() {
            ExceptView::Ok { .. } => Ok(()),
            ExceptView::Error { a0 } => Err(format!("reject-kernel({})", exception_summary(a0))),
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
    pub fn store(&self, m: &mut TermM<'_>, val: &Expr, marks: Marks, realized: &[Name]) {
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
        let added = match added_theorems(&self.env_before, &env_after) {
            Ok(aux) => aux,
            Err(why) => {
                log(why, &self.decl, us);
                return;
            }
        };
        // What the elaboration realized (equation and congruence lemmas, in order), then the
        // theorems it added (auxiliary lemmas, in order), then the module uses it recorded.
        let mut aux: Vec<Aux> = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for n in realized {
            if !seen.insert(name_string(n)) {
                continue;
            }
            if !slean_env::resolve_name::is_reserved_name(env_after.clone(), n.clone()) {
                log("skip-realize-unreserved", &self.decl, us);
                return;
            }
            if is_matcher_realization(n) {
                log("skip-realize-matcher", &self.decl, us);
                return;
            }
            aux.push(Aux::Realize(n.clone()));
        }
        aux.extend(added);
        aux.extend(new_mod_uses(&self.env_before, &env_after));
        if log_enabled() {
            let realized: Vec<String> = aux
                .iter()
                .filter_map(|a| match a {
                    Aux::Realize(n) => Some(name_string(n)),
                    _ => None,
                })
                .collect();
            if !realized.is_empty() {
                log(
                    &format!("aux-realize({})", realized.join(",")),
                    &self.decl,
                    us,
                );
            }
        }
        let Some(dir) = dir() else {
            return;
        };
        let Ok(enc) = encode_entry(&Entry { aux, body }) else {
            log("skip-encode", &self.decl, us);
            return;
        };
        // Written once the command's linters have run (`after_linters`).
        let path = self.key.path(dir);
        if register(
            m,
            &self.stx,
            &self.decl_stx,
            PendingKind::Store {
                key: self.key.0,
                path,
                data: enc,
            },
        ) {
            log("pend", &self.decl, us);
        } else {
            log("skip-range", &self.decl, us);
        }
    }
}

/// The constants `e` names that `env` does not hold (realized reserved names count as held).
fn missing_constants(
    e: &Expr,
    env: &lean_types::lean::environment::LeanEnvironment,
) -> Vec<String> {
    let mut names = Vec::new();
    let mut seen = std::collections::HashSet::new();
    constants_of(e, &mut names, &mut seen);
    names
        .into_iter()
        .filter(|n| {
            !slean_env::environment::contains(env.clone(), n.clone(), true)
                && !(slean_env::resolve_name::is_reserved_name(env.clone(), n.clone())
                    && slean_env::environment::contains(env.clone(), n.clone(), false))
        })
        .take(5)
        .map(|n| name_string(&n))
        .collect()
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

/// The theorems the elaboration added (in `after`, added on this branch after `before`'s last
/// constant), oldest first: auxiliary lemmas (`mkAuxTheorem`'s `_proof_i`, simp's `_simp_i_j`,
/// abel's `_abel_i`). Realized reserved names are left to the recorded realizations, which
/// make them again; any other kind of added declaration (an auxiliary definition, a matcher)
/// is not stored.
fn added_theorems(
    before: &lean_types::lean::environment::LeanEnvironment,
    after: &lean_types::lean::environment::LeanEnvironment,
) -> Result<Vec<Aux>, &'static str> {
    use lean_types::OptionApi as _;
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, TheoremValApi as _,
    };
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let _ = (before, after);
    let mut added: Vec<(u64, Name)> = slean_version::if_else_ge_4_36!({
        {
            use lean_containers::phash_map::PersistentHashMapExt as _;
            use lean_obj::Value as _;
            let base = before.const_gen().to_u64().unwrap_or(u64::MAX);
            let map = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Nat>::cast_ref(
                after.const_added_gens(),
            );
            map.foldl(Vec::new(), |mut acc, k, v| {
                let g = v.to_u64().unwrap_or(u64::MAX);
                if g > base {
                    acc.push((g, k.clone()));
                }
                acc
            })
        }
    } else {
        return Err("skip-version")
    });
    added.sort_by_key(|(g, _)| *g);
    let mut out = Vec::new();
    for (_, n) in added {
        if slean_env::resolve_name::is_reserved_name(after.clone(), n.clone()) {
            continue;
        }
        let info = slean_env::environment::find_q(after.clone(), n.clone(), true);
        let Some(info) = info.get() else {
            return Err("skip-aux-unknown");
        };
        match info.view() {
            ConstantInfoView::ThmInfo { val } => {
                let cv = val.to_constant_val();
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
    Ok(out)
}

/// The scratch kernel environment of [`Probe::kernel_precheck`]: `env`'s base plus the
/// constants the `roots` need (transitively, each after what it needs) that the base lacks.
fn scratch_kernel_env(
    env: &lean_types::lean::environment::LeanEnvironment,
    roots: &[&Expr],
    aux: &[Aux],
) -> Result<lean_types::lean::environment::KernelEnvironment, String> {
    use lean_types::lean::environment::{LeanEnvironmentApi as _, VisibilityMapApi as _};
    let mut s = Scratch {
        env,
        kenv: env.base().private().clone(),
        seen: std::collections::HashSet::new(),
    };
    for a in aux {
        if let Aux::Thm {
            name, lparams, ty, ..
        } = a
        {
            s.seen.insert(name_string(name));
            s.need_expr(ty)?;
            if !s.has(name) {
                s.add(&axiom_of(ConstantVal::mk(
                    name.clone(),
                    List::from_vec(lparams.clone()),
                    ty.clone(),
                )))?;
            }
        }
    }
    for r in roots {
        s.need_expr(r)?;
    }
    Ok(s.kenv)
}

fn axiom_of(cv: ConstantVal) -> Declaration {
    use lean_types::lean::declaration::{AxiomVal, AxiomValApi as _};
    Declaration::axiom_decl(AxiomVal::mk(cv, false))
}

/// A kernel environment being filled from an elaboration environment's view.
struct Scratch<'a> {
    env: &'a lean_types::lean::environment::LeanEnvironment,
    kenv: lean_types::lean::environment::KernelEnvironment,
    // Names added or being added (a mutual block, a definition naming itself through another).
    seen: std::collections::HashSet<String>,
}

impl Scratch<'_> {
    fn has(&self, n: &Name) -> bool {
        use lean_types::OptionApi as _;
        slean_env::environment::kernel_find_q(self.kenv.clone(), n.clone())
            .get()
            .is_some()
    }

    fn add(&mut self, d: &Declaration) -> Result<(), String> {
        use lean_types::init::prelude::ExceptView;
        let add = lean_calls::lean::environment::environment_add_decl_without_checking_; // lean-calls: the kernel's entry (`lean_add_decl_without_checking`)
        let r = add(self.kenv.clone(), d);
        match r.view() {
            ExceptView::Ok { a0 } => {
                self.kenv = a0.clone();
                Ok(())
            }
            ExceptView::Error { a0 } => Err(format!("reject-scratch({})", exception_summary(a0))),
        }
    }

    fn need_expr(&mut self, e: &Expr) -> Result<(), String> {
        let mut names = Vec::new();
        let mut local = std::collections::HashSet::new();
        constants_of(e, &mut names, &mut local);
        for n in names {
            self.need(&n)?;
        }
        Ok(())
    }

    /// `n` in the kernel environment, after everything its type (and value, for a definition)
    /// names.
    fn need(&mut self, n: &Name) -> Result<(), String> {
        use lean_types::OptionApi as _;
        use lean_types::lean::declaration::{
            AxiomValApi as _, ConstantInfoView, ConstantValApi as _, ConstructorValApi as _,
            DefinitionValApi as _, InductiveValApi as _, OpaqueValApi as _, RecursorValApi as _,
        };
        use lean_types::lean::environment::{
            AsyncConstApi as _, AsyncConstantInfoApi as _, ConstantKind,
        };
        if self.has(n) || !self.seen.insert(name_string(n)) {
            return Ok(());
        }
        // A theorem or axiom of this file: its statement, without waiting for its proof.
        let ac = slean_env::environment::find_async_const_q(self.env.clone(), n.clone(), true);
        if let Some(ac) = ac.get() {
            let info = ac.const_info();
            if matches!(info.kind(), ConstantKind::Thm | ConstantKind::Axiom) {
                let sig = info.sig().get().clone();
                self.need_expr(sig.r#type())?;
                return self.add(&axiom_of(sig));
            }
        }
        let info = slean_env::environment::find_q(self.env.clone(), n.clone(), false);
        let Some(info) = info.get() else {
            return Err(format!("reject-scratch-unknown({})", name_string(n)));
        };
        match info.view() {
            ConstantInfoView::DefnInfo { val } => {
                self.need_expr(val.to_constant_val().r#type())?;
                self.need_expr(val.value())?;
                self.add(&Declaration::defn_decl(val.clone()))
            }
            ConstantInfoView::OpaqueInfo { val } => {
                self.need_expr(val.to_constant_val().r#type())?;
                self.need_expr(val.value())?;
                self.add(&Declaration::opaque_decl(val.clone()))
            }
            ConstantInfoView::ThmInfo { val } => {
                let cv = val.to_constant_val().clone();
                self.need_expr(cv.r#type())?;
                self.add(&axiom_of(cv))
            }
            ConstantInfoView::AxiomInfo { val } => {
                self.need_expr(val.to_constant_val().r#type())?;
                self.add(&Declaration::axiom_decl(val.clone()))
            }
            // An inductive type of this file, or its constructor or recursor: its whole mutual
            // block, from which the kernel makes the recursors again.
            ConstantInfoView::InductInfo { val } => self.need_inductive(val.all()),
            ConstantInfoView::CtorInfo { val } => {
                let ind =
                    slean_env::environment::find_q(self.env.clone(), val.induct().clone(), false);
                match ind.get().map(|i| i.view()) {
                    Some(ConstantInfoView::InductInfo { val }) => self.need_inductive(val.all()),
                    _ => Err(format!("reject-scratch-kind({})", name_string(n))),
                }
            }
            ConstantInfoView::RecInfo { val } => self.need_inductive(val.all()),
            _ => Err(format!("reject-scratch-kind({})", name_string(n))),
        }
    }

    /// The mutual block `all` (its types, constructors and recursors), after what they name.
    fn need_inductive(&mut self, all: &List<Name>) -> Result<(), String> {
        use lean_types::OptionApi as _;
        use lean_types::lean::declaration::{
            ConstantInfoView, ConstantValApi as _, Constructor, ConstructorApi as _,
            ConstructorValApi as _, InductiveType, InductiveTypeApi as _, InductiveValApi as _,
        };
        if all.iter().next().is_some_and(|t| self.has(t)) {
            return Ok(());
        }
        let mut types = Vec::new();
        let mut needed = Vec::new();
        let mut header: Option<(List<Name>, Nat, bool)> = None;
        for t in all.iter() {
            self.seen.insert(name_string(t));
            let info = slean_env::environment::find_q(self.env.clone(), t.clone(), false);
            let Some(info) = info.get() else {
                return Err(format!("reject-scratch-unknown({})", name_string(t)));
            };
            let ConstantInfoView::InductInfo { val } = info.view() else {
                return Err(format!("reject-scratch-kind({})", name_string(t)));
            };
            let cv = val.to_constant_val();
            if header.is_none() {
                header = Some((
                    cv.level_params().clone(),
                    val.num_params().clone(),
                    val.is_unsafe(),
                ));
            }
            needed.push(cv.r#type().clone());
            let mut ctors = Vec::new();
            for c in val.ctors().iter() {
                self.seen.insert(name_string(c));
                let ci = slean_env::environment::find_q(self.env.clone(), c.clone(), false);
                let Some(ci) = ci.get() else {
                    return Err(format!("reject-scratch-unknown({})", name_string(c)));
                };
                let ConstantInfoView::CtorInfo { val: cval } = ci.view() else {
                    return Err(format!("reject-scratch-kind({})", name_string(c)));
                };
                let cty = cval.to_constant_val().r#type().clone();
                needed.push(cty.clone());
                ctors.push(Constructor::mk(c.clone(), cty));
            }
            types.push(InductiveType::mk(
                t.clone(),
                cv.r#type().clone(),
                List::from_vec(ctors),
            ));
            // The recursor too: the kernel makes it, under this name.
            self.seen.insert(format!("{}.rec", name_string(t)));
        }
        for e in &needed {
            self.need_expr(e)?;
        }
        let Some((lparams, nparams, is_unsafe)) = header else {
            return Err("reject-scratch-empty-inductive".to_string());
        };
        self.add(&Declaration::induct_decl(
            lparams,
            nparams,
            List::from_vec(types),
            is_unsafe,
        ))
    }
}

/// Whether `n` is a matcher's splitter or equation (`…match_i.splitter`, `…match_i.eq_j`): the
/// split tactic realizes those itself, and a replay through the reserved-name action does not
/// reproduce it (the splitter is a compiled definition), so a body that realized one is not
/// stored.
fn is_matcher_realization(n: &Name) -> bool {
    let NameView::Str { pre, str } = n.view() else {
        return false;
    };
    let last = str.as_str();
    if last == "splitter" {
        return true;
    }
    let NameView::Str { str: parent, .. } = pre.view() else {
        return false;
    };
    parent.as_str().starts_with("match_")
        && (last.starts_with("eq_") || last.starts_with("congr_eq_"))
}

// -------------------------------------------------------------------------------------------------
// The command's linters over cached bodies.

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct LineCol(u64, u64);

enum PendingKind {
    /// A body served from the cache: its tactics left no info trees, so what the linters log
    /// inside its declaration is theirs to drop.
    Hit,
    /// A stored body's entry, written only if the command logs nothing inside the body and its
    /// linters nothing inside the declaration.
    Store {
        key: [u8; 32],
        path: PathBuf,
        data: Vec<u8>,
    },
}

struct Pending {
    file: String,
    // The body's range.
    start: LineCol,
    stop: LineCol,
    // The declaration's range.
    decl_start: LineCol,
    decl_stop: LineCol,
    kind: PendingKind,
}

static PENDING: std::sync::Mutex<Vec<Pending>> = std::sync::Mutex::new(Vec::new());

fn line_col(p: &lean_types::lean::data::position::Position) -> LineCol {
    use lean_types::lean::data::position::PositionApi as _;
    LineCol(
        p.line().to_u64().unwrap_or(u64::MAX),
        p.column().to_u64().unwrap_or(u64::MAX),
    )
}

fn stx_range(
    file_map: &lean_types::lean::data::position::FileMap,
    stx: &Syntax,
) -> Option<(LineCol, LineCol)> {
    use lean_types::OptionApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let r = slean_data::vocab::syntax::get_range_q(stx, true);
    let r = r.get()?;
    let s = slean_data::data::position::to_position(file_map.clone(), r.start());
    let e = slean_data::data::position::to_position(file_map.clone(), r.stop());
    Some((line_col(&s), line_col(&e)))
}

fn register(m: &mut TermM<'_>, stx: &Syntax, decl_stx: &Syntax, kind: PendingKind) -> bool {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let cold = m.inner().inner().ctx().to_cold();
    let Some((start, stop)) = stx_range(cold.file_map(), stx) else {
        return false;
    };
    let Some((decl_start, decl_stop)) = stx_range(cold.file_map(), decl_stx) else {
        return false;
    };
    let file = cold.file_name().as_str().to_string();
    PENDING
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .push(Pending {
            file,
            start,
            stop,
            decl_start,
            decl_stop,
            kind,
        });
    true
}

/// The number of unreported messages before a command's linters run (what `after_linters`
/// counts from).
pub fn linters_mark(m: &mut lean_types::monad::CommandM<'_>) -> usize {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::message::MessageLogApi as _;
    if dir().is_none() {
        return 0;
    }
    m.with_state(|s| {
        slean_data::data::persistent_array::to_array(&PersistentArray::<Obj>::from_obj(
            s.messages().unreported().clone().into_obj(),
        ))
        .len()
    })
}

/// After the linters of the command `stx` ran (spec 038 FR6): the messages they logged from
/// `mark` on inside a declaration whose body was served from the cache are dropped (its body
/// left no info trees for them to read, e.g. the unused-variables linter with
/// `analyzeTactics`), and a stored body's entry is written only if the command logged nothing
/// inside the body and its linters nothing inside the declaration (the key covers the whole
/// declaration, so a hit's uncached run would log nothing there either).
pub fn after_linters(m: &mut lean_types::monad::CommandM<'_>, stx: &Syntax, mark: usize) {
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    use lean_types::lean::message::{BaseMessageApi as _, MessageLogApi as _};
    if dir().is_none() {
        return;
    }
    let mine: Vec<Pending> = {
        let mut pending = PENDING.lock().unwrap_or_else(|e| e.into_inner());
        if pending.is_empty() {
            return;
        }
        let ctx = m.ctx();
        let file = ctx.file_name().as_str().to_string();
        let Some((cs, ce)) = stx_range(ctx.file_map(), stx) else {
            return;
        };
        let (mine, rest): (Vec<Pending>, Vec<Pending>) = std::mem::take(&mut *pending)
            .into_iter()
            .partition(|p| p.file == file && cs <= p.decl_start && p.decl_stop <= ce);
        *pending = rest;
        mine
    };
    if mine.is_empty() {
        return;
    }
    let log = m.with_state(|s| s.messages().clone());
    let unreported = slean_data::data::persistent_array::to_array(
        &PersistentArray::<Obj>::from_obj(log.unreported().clone().into_obj()),
    );
    let at = |msg: &Obj| {
        let msg = lean_types::lean::message::BaseMessage::<lean_types::lean::message::MessageData>::from_obj(msg.clone());
        line_col(msg.pos())
    };
    let in_body = |msg: &Obj, p: &Pending| (p.start..=p.stop).contains(&at(msg));
    let in_decl = |msg: &Obj, p: &Pending| (p.decl_start..=p.decl_stop).contains(&at(msg));
    let mut dropped = false;
    let mut kept = slean_data::data::persistent_array::empty();
    for (i, msg) in unreported.iter().enumerate() {
        if i >= mark
            && mine
                .iter()
                .any(|p| matches!(p.kind, PendingKind::Hit) && in_decl(msg, p))
        {
            dropped = true;
            continue;
        }
        kept = slean_data::data::persistent_array::push(kept, msg.clone());
    }
    // Every message of the command (its elaboration's, reported before the linters ran, and
    // the linters'): a stored body with one inside it is not written.
    let all = slean_data::data::persistent_array::to_array(&PersistentArray::<Obj>::from_obj(
        slean_data::vocab::message::reported_plus_unreported(log.clone()).into_obj(),
    ));
    let mut written: Vec<([u8; 32], Vec<u8>)> = Vec::new();
    for p in &mine {
        if let PendingKind::Store { key, path, data } = &p.kind {
            if !all.iter().any(|msg| in_body(msg, p))
                && !unreported.iter().skip(mark).any(|msg| in_decl(msg, p))
            {
                write_entry(path, data);
                // The second tier: the module's `.slean` ships the entry (written with it).
                written.push((*key, file_bytes(data)));
            }
        }
    }
    if !written.is_empty() {
        use lean_types::lean::elab::command::StateApi as _;
        use lean_types::lean::environment::{
            EnvironmentHeaderApi as _, KernelEnvironmentApi as _, LeanEnvironmentApi as _,
            VisibilityMapApi as _,
        };
        let main = m.with_state(|s| name_string(s.env().base().private().header().main_module()));
        slean_env::native_slean::add_proof_entries(&main, written);
    }
    if dropped {
        let log = log.with_unreported(PersistentArray::from_obj(kept.into_obj()));
        m.state().update(|s| s.with_messages(log));
    }
}

/// The bytes of the elaboration scope that the key covers: the options, the current namespace
/// and the open declarations.
fn scope_bytes(
    opts: &lean_types::lean::data::options::Options,
    ns: &Name,
    open: &List<lean_types::lean::data::open_decl::OpenDecl>,
) -> Option<Vec<u8>> {
    use lean_types::lean::data::open_decl::OpenDeclView;
    let mut enc = Enc::new();
    // The options by content (a tree map: equal maps built in another order may differ, which
    // only costs a miss).
    let fp = lean_obj::graph::Walk::new(1 << 20).fingerprint(lean_obj::Value::as_obj(opts))?;
    enc.out.extend_from_slice(&fp.to_le_bytes());
    enc.name(ns);
    for d in open.iter() {
        match d.view() {
            OpenDeclView::Simple { ns, except } => {
                enc.out.push(1);
                enc.name(ns);
                for e in except.iter() {
                    enc.name(e);
                }
            }
            OpenDeclView::Explicit { id, decl_name } => {
                enc.out.push(2);
                enc.name(id);
                enc.name(decl_name);
            }
        }
    }
    Some(enc.out)
}

/// The `extraModUses` entries of `env`'s own module, newest first.
fn mod_uses(env: &lean_types::lean::environment::LeanEnvironment) -> List<Obj> {
    let ext = lean_calls::lean::extra_mod_uses::EXTRA_MOD_USES // lean-calls: the extension object
        .get()
        .clone();
    slean_env::env_extension::simple_get_entries(
        lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0)),
        &ext,
        env.clone(),
        &<lean_types::lean::environment::AsyncMode as lean_types::lean::environment::AsyncModeApi>::local(),
    )
}

/// The `extraModUses` entries `after` has that `before` lacks (`after` extends `before`), oldest
/// first.
fn new_mod_uses(
    before: &lean_types::lean::environment::LeanEnvironment,
    after: &lean_types::lean::environment::LeanEnvironment,
) -> Vec<Aux> {
    use lean_types::lean::extra_mod_uses::{ExtraModUse, ExtraModUseApi as _};
    let b = mod_uses(before).iter().count();
    let a: Vec<Obj> = mod_uses(after).iter().cloned().collect();
    let mut out: Vec<Aux> = a
        .iter()
        .take(a.len().saturating_sub(b))
        .map(|o| {
            let u = ExtraModUse::from_obj(o.clone());
            Aux::ModUse(u.module().clone(), u.is_exported(), u.is_meta())
        })
        .collect();
    out.reverse();
    out
}

/// Adds the `extraModUses` entry unless the module's set has it (`recordExtraModUseCore`'s
/// write, with the recorded visibility).
fn replay_mod_use(
    core: &mut lean_types::monad::CoreM<'_>,
    module: &Name,
    exported: bool,
    meta: bool,
) {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _, WriteLog,
        WriteLogApi as _,
    };
    use lean_types::lean::extra_mod_uses::{ExtraModUse, ExtraModUseApi as _};
    use slean_core::rt::CoreOps as _;
    let entry = ExtraModUse::mk(module.clone(), exported, meta);
    let ext = lean_calls::lean::extra_mod_uses::EXTRA_MOD_USES // lean-calls: the extension object
        .get()
        .clone();
    let env = core.env();
    let state = slean_env::env_extension::simple_get_state(
        lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0)),
        &ext,
        env.clone(),
        &<lean_types::lean::environment::AsyncMode as lean_types::lean::environment::AsyncModeApi>::local(),
        Name::anonymous(),
    );
    let hashable = lean_calls::lean::extra_mod_uses::INST_HASHABLE_EXTRA_MOD_USE // lean-calls: the derived `Hashable ExtraModUse` instance object
        .get()
        .clone();
    let contains = slean_data::data::persistent_hash_set::contains(
        lean_types::init::prelude::BEq::from_obj(
            slean_env::extra_mod_uses::INST_BEQ_EXTRA_MOD_USE
                .get()
                .clone()
                .into_obj(),
        ),
        lean_types::init::prelude::Hashable::from_obj(hashable.into_obj()),
        lean_types::lean::data::persistent_hash_set::PersistentHashSet::from_obj(state),
        entry.clone().into_obj(),
    );
    if contains {
        return;
    }
    let pext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext.clone());
    let mode = pext.to_env_extension().async_mode().clone();
    let env = slean_env::environment::add_entry(
        pext,
        env,
        entry.into_obj(),
        &mode,
        Name::anonymous(),
        WriteLog::missing(),
    );
    core.modify_env(|_| env);
}
