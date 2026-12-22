//! Reader for the lean4export NDJSON format (format 3.x, as written by Lean v4.36.0's
//! `leanexport`; its writer is `src/lean/LeanExport/Basic.lean` in the toolchain), with a
//! structural hash of every name, level and expression, and a per-declaration comparison of
//! two exports.
//!
//! This reader belongs to the oracle and deliberately shares no code with `slean-ndjson`, so
//! that the oracle does not inherit the bugs of what it checks.
//!
//! Two exports can number their names, levels and expressions differently (the numbering
//! follows the order in which the writer met them), so declarations are compared through
//! structural hashes: equal hashes mean equal terms, binder names, binder infos and
//! metadata included. A difference is located by walking both terms from the root to the
//! first node that differs.

use crate::hash::{H, NodeHasher};
use serde::Deserialize;
use serde_json::Value;
use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;

#[derive(Clone, Debug)]
pub enum NameNode {
    Anonymous,
    Str(u32, Box<str>),
    Num(u32, u64),
}

#[derive(Clone, Debug)]
pub enum LevelNode {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

#[derive(Clone, Debug)]
pub enum ExprNode {
    BVar(u64),
    Sort(u32),
    Const(u32, Box<[u32]>),
    App(u32, u32),
    Lam {
        name: u32,
        ty: u32,
        body: u32,
        bi: BinderInfo,
    },
    Pi {
        name: u32,
        ty: u32,
        body: u32,
        bi: BinderInfo,
    },
    Let {
        name: u32,
        ty: u32,
        val: u32,
        body: u32,
        nondep: bool,
    },
    NatLit(Box<str>),
    StrLit(Box<str>),
    Proj {
        type_name: u32,
        idx: u64,
        e: u32,
    },
    MData {
        data: Box<str>,
        e: u32,
    },
}

/// A recursor rule.
#[derive(Clone, Debug)]
pub struct RecRule {
    pub ctor: String,
    pub nfields: u64,
    pub rhs: u32,
}

/// One declaration: a top-level `axiom`, `def`, `opaque`, `thm` or `quot` record, or one
/// type, constructor or recursor of an `inductive` block.
#[derive(Clone, Debug)]
pub struct Decl {
    pub name: String,
    /// `axiom`, `def`, `opaque`, `thm`, `quot`, `inductive`, `ctor` or `rec`.
    pub kind: &'static str,
    pub level_params: Vec<String>,
    pub ty: u32,
    pub value: Option<u32>,
    pub rules: Vec<RecRule>,
    /// The remaining fields, names resolved to strings, as canonical JSON.
    pub fields: BTreeMap<String, String>,
    /// Structural hash of everything above.
    pub hash: H,
    /// Line of the export the declaration comes from (1-based).
    pub line: u64,
}

/// A parsed export.
#[derive(Default)]
pub struct Export {
    pub meta: Option<Value>,
    names: Vec<Option<NameNode>>,
    name_str: Vec<Box<str>>,
    name_hash: Vec<H>,
    levels: Vec<Option<LevelNode>>,
    level_hash: Vec<H>,
    exprs: Vec<Option<ExprNode>>,
    expr_hash: Vec<H>,
    pub decls: Vec<Decl>,
    by_name: HashMap<String, usize>,
    pub lines: u64,
}

// ---------------------------------------------------------------------------------------------
// Parsing
// ---------------------------------------------------------------------------------------------

#[derive(Deserialize)]
struct StrName<'a> {
    pre: u64,
    #[serde(borrow)]
    str: Cow<'a, str>,
}

#[derive(Deserialize)]
struct NumName {
    pre: u64,
    i: u64,
}

#[derive(Deserialize)]
struct ConstE {
    name: u64,
    us: Vec<u64>,
}

#[derive(Deserialize)]
struct AppE {
    #[serde(rename = "fn")]
    f: u64,
    arg: u64,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct BindE<'a> {
    name: u64,
    #[serde(rename = "type")]
    ty: u64,
    body: u64,
    #[serde(borrow)]
    binder_info: Cow<'a, str>,
}

#[derive(Deserialize)]
struct LetE {
    name: u64,
    #[serde(rename = "type")]
    ty: u64,
    value: u64,
    body: u64,
    nondep: bool,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ProjE {
    type_name: u64,
    idx: u64,
    #[serde(rename = "struct")]
    e: u64,
}

#[derive(Deserialize)]
struct MDataE {
    data: Value,
    expr: u64,
}

/// One line of an export: exactly one of the index keys (`in`, `il`, `ie`) with its node, a
/// declaration, or the metadata header.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Line<'a> {
    #[serde(rename = "in")]
    in_: Option<u64>,
    il: Option<u64>,
    ie: Option<u64>,
    #[serde(borrow)]
    str: Option<StrName<'a>>,
    num: Option<NumName>,
    succ: Option<u64>,
    max: Option<(u64, u64)>,
    imax: Option<(u64, u64)>,
    param: Option<u64>,
    bvar: Option<u64>,
    #[serde(rename = "natVal", borrow)]
    nat_val: Option<Cow<'a, str>>,
    #[serde(rename = "strVal", borrow)]
    str_val: Option<Cow<'a, str>>,
    sort: Option<u64>,
    #[serde(rename = "const")]
    const_: Option<ConstE>,
    app: Option<AppE>,
    #[serde(borrow)]
    lam: Option<BindE<'a>>,
    #[serde(rename = "forallE", borrow)]
    forall_e: Option<BindE<'a>>,
    #[serde(rename = "letE")]
    let_e: Option<LetE>,
    proj: Option<ProjE>,
    mdata: Option<MDataE>,
    meta: Option<Value>,
    axiom: Option<Value>,
    def: Option<Value>,
    opaque: Option<Value>,
    thm: Option<Value>,
    quot: Option<Value>,
    inductive: Option<Value>,
}

fn idx32(v: u64, what: &str) -> Result<u32, String> {
    u32::try_from(v).map_err(|_| format!("{what} index {v} is too large"))
}

fn binder_info(s: &str) -> Result<BinderInfo, String> {
    Ok(match s {
        "default" => BinderInfo::Default,
        "implicit" => BinderInfo::Implicit,
        "strictImplicit" => BinderInfo::StrictImplicit,
        "instImplicit" => BinderInfo::InstImplicit,
        _ => return Err(format!("unknown binder info {s:?}")),
    })
}

/// Places `node` at index `idx` of `vec`, which may leave gaps but never overwrites.
fn place<T>(vec: &mut Vec<Option<T>>, idx: usize, node: T, what: &str) -> Result<(), String> {
    if idx >= vec.len() {
        vec.resize_with(idx + 1, || None);
    }
    if vec[idx].is_some() {
        return Err(format!("{what} index {idx} is defined twice"));
    }
    vec[idx] = Some(node);
    Ok(())
}

fn escape_component(s: &str) -> Cow<'_, str> {
    let needs = s.is_empty()
        || s.starts_with(|c: char| c.is_ascii_digit())
        || s.contains(|c: char| c == '.' || c.is_whitespace() || c == '«' || c == '»');
    if needs {
        Cow::Owned(format!("«{s}»"))
    } else {
        Cow::Borrowed(s)
    }
}

impl Export {
    pub fn read(path: &Path) -> Result<Export, String> {
        let f = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        Export::from_reader(BufReader::with_capacity(1 << 20, f))
            .map_err(|e| format!("{}: {e}", path.display()))
    }

    pub fn parse(text: &str) -> Result<Export, String> {
        Export::from_reader(text.as_bytes())
    }

    pub fn from_reader(mut r: impl BufRead) -> Result<Export, String> {
        let mut x = Export::default();
        // Index 0 is the anonymous name and the zero level, implicitly.
        x.names.push(Some(NameNode::Anonymous));
        x.name_str.push("".into());
        let mut nh = NodeHasher::default();
        x.name_hash.push(nh.start(0).finish());
        x.levels.push(Some(LevelNode::Zero));
        x.level_hash.push(nh.start(0).finish());
        let mut buf = Vec::with_capacity(1 << 16);
        loop {
            buf.clear();
            let n = r.read_until(b'\n', &mut buf).map_err(|e| e.to_string())?;
            if n == 0 {
                break;
            }
            x.lines += 1;
            let line = buf.strip_suffix(b"\n").unwrap_or(&buf);
            if line.iter().all(|c| c.is_ascii_whitespace()) {
                continue;
            }
            x.line(line, &mut nh)
                .map_err(|e| format!("line {}: {e}", x.lines))?;
        }
        Ok(x)
    }

    fn line(&mut self, text: &[u8], nh: &mut NodeHasher) -> Result<(), String> {
        let l: Line = serde_json::from_slice(text).map_err(|e| e.to_string())?;
        if let Some(i) = l.in_ {
            let i = idx32(i, "name")? as usize;
            let (node, s, h) = if let Some(s) = l.str {
                let pre = self.name(s.pre)?;
                let full = if pre == 0 {
                    escape_component(&s.str).into_owned()
                } else {
                    format!(
                        "{}.{}",
                        self.name_str[pre as usize],
                        escape_component(&s.str)
                    )
                };
                let h = nh
                    .start(1)
                    .h(self.name_hash[pre as usize])
                    .str(&s.str)
                    .finish();
                (NameNode::Str(pre, s.str.into()), full, h)
            } else if let Some(n) = l.num {
                let pre = self.name(n.pre)?;
                let full = if pre == 0 {
                    n.i.to_string()
                } else {
                    format!("{}.{}", self.name_str[pre as usize], n.i)
                };
                let h = nh
                    .start(2)
                    .h(self.name_hash[pre as usize])
                    .u64(n.i)
                    .finish();
                (NameNode::Num(pre, n.i), full, h)
            } else {
                return Err("a name record without `str` or `num`".into());
            };
            place(&mut self.names, i, node, "name")?;
            if self.name_str.len() <= i {
                self.name_str.resize(i + 1, "".into());
                self.name_hash.resize(i + 1, H::default());
            }
            self.name_str[i] = s.into();
            self.name_hash[i] = h;
        } else if let Some(i) = l.il {
            let i = idx32(i, "level")? as usize;
            let (node, h) = if let Some(a) = l.succ {
                let a = self.level(a)?;
                (
                    LevelNode::Succ(a),
                    nh.start(1).h(self.level_hash[a as usize]).finish(),
                )
            } else if let Some((a, b)) = l.max {
                let (a, b) = (self.level(a)?, self.level(b)?);
                (
                    LevelNode::Max(a, b),
                    nh.start(2)
                        .h(self.level_hash[a as usize])
                        .h(self.level_hash[b as usize])
                        .finish(),
                )
            } else if let Some((a, b)) = l.imax {
                let (a, b) = (self.level(a)?, self.level(b)?);
                (
                    LevelNode::IMax(a, b),
                    nh.start(3)
                        .h(self.level_hash[a as usize])
                        .h(self.level_hash[b as usize])
                        .finish(),
                )
            } else if let Some(p) = l.param {
                let p = self.name(p)?;
                (
                    LevelNode::Param(p),
                    nh.start(4).h(self.name_hash[p as usize]).finish(),
                )
            } else {
                return Err("a level record without `succ`, `max`, `imax` or `param`".into());
            };
            place(&mut self.levels, i, node, "level")?;
            if self.level_hash.len() <= i {
                self.level_hash.resize(i + 1, H::default());
            }
            self.level_hash[i] = h;
        } else if let Some(i) = l.ie {
            let i = idx32(i, "expression")? as usize;
            let (node, h) = self.expr_node(l, nh)?;
            place(&mut self.exprs, i, node, "expression")?;
            if self.expr_hash.len() <= i {
                self.expr_hash.resize(i + 1, H::default());
            }
            self.expr_hash[i] = h;
        } else if let Some(m) = l.meta {
            self.meta = Some(m);
        } else {
            let line = self.lines;
            let (kind, v) = if let Some(v) = l.axiom {
                ("axiom", v)
            } else if let Some(v) = l.def {
                ("def", v)
            } else if let Some(v) = l.opaque {
                ("opaque", v)
            } else if let Some(v) = l.thm {
                ("thm", v)
            } else if let Some(v) = l.quot {
                ("quot", v)
            } else if let Some(v) = l.inductive {
                ("inductive", v)
            } else {
                return Err("a record that is neither a name, a level, an expression, a declaration nor the metadata".into());
            };
            if kind == "inductive" {
                let obj = v.as_object().ok_or("`inductive` is not an object")?;
                for k in obj.keys() {
                    if !["types", "ctors", "recs"].contains(&k.as_str()) {
                        return Err(format!("unknown field `{k}` of `inductive`"));
                    }
                }
                for (key, kind) in [("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")] {
                    let arr = obj
                        .get(key)
                        .and_then(Value::as_array)
                        .ok_or_else(|| format!("`inductive` has no array `{key}`"))?;
                    for d in arr {
                        self.add_decl(kind, d, line)?;
                    }
                }
            } else {
                self.add_decl(kind, &v, line)?;
            }
        }
        Ok(())
    }

    fn name(&self, i: u64) -> Result<u32, String> {
        let i32_ = idx32(i, "name")?;
        match self.names.get(i as usize) {
            Some(Some(_)) => Ok(i32_),
            _ => Err(format!("name {i} is used before it is defined")),
        }
    }

    fn level(&self, i: u64) -> Result<u32, String> {
        let i32_ = idx32(i, "level")?;
        match self.levels.get(i as usize) {
            Some(Some(_)) => Ok(i32_),
            _ => Err(format!("level {i} is used before it is defined")),
        }
    }

    fn expr(&self, i: u64) -> Result<u32, String> {
        let i32_ = idx32(i, "expression")?;
        match self.exprs.get(i as usize) {
            Some(Some(_)) => Ok(i32_),
            _ => Err(format!("expression {i} is used before it is defined")),
        }
    }

    fn eh(&self, e: u32) -> H {
        self.expr_hash[e as usize]
    }

    fn nh(&self, n: u32) -> H {
        self.name_hash[n as usize]
    }

    fn lh(&self, l: u32) -> H {
        self.level_hash[l as usize]
    }

    fn expr_node(&self, l: Line, nh: &mut NodeHasher) -> Result<(ExprNode, H), String> {
        fn bi_tag(bi: BinderInfo) -> u8 {
            match bi {
                BinderInfo::Default => 0,
                BinderInfo::Implicit => 1,
                BinderInfo::StrictImplicit => 2,
                BinderInfo::InstImplicit => 3,
            }
        }
        Ok(if let Some(i) = l.bvar {
            (ExprNode::BVar(i), nh.start(1).u64(i).finish())
        } else if let Some(s) = l.sort {
            let s = self.level(s)?;
            (ExprNode::Sort(s), nh.start(2).h(self.lh(s)).finish())
        } else if let Some(c) = l.const_ {
            let n = self.name(c.name)?;
            let us =
                c.us.iter()
                    .map(|&u| self.level(u))
                    .collect::<Result<Box<[u32]>, _>>()?;
            nh.start(3).h(self.nh(n)).u64(us.len() as u64);
            for &u in us.iter() {
                nh.h(self.lh(u));
            }
            (ExprNode::Const(n, us), nh.finish())
        } else if let Some(a) = l.app {
            let (f, x) = (self.expr(a.f)?, self.expr(a.arg)?);
            (
                ExprNode::App(f, x),
                nh.start(4).h(self.eh(f)).h(self.eh(x)).finish(),
            )
        } else if let Some(b) = l.lam {
            let (name, ty, body) = (self.name(b.name)?, self.expr(b.ty)?, self.expr(b.body)?);
            let bi = binder_info(&b.binder_info)?;
            let h = nh
                .start(5)
                .h(self.nh(name))
                .h(self.eh(ty))
                .h(self.eh(body))
                .u8(bi_tag(bi))
                .finish();
            (ExprNode::Lam { name, ty, body, bi }, h)
        } else if let Some(b) = l.forall_e {
            let (name, ty, body) = (self.name(b.name)?, self.expr(b.ty)?, self.expr(b.body)?);
            let bi = binder_info(&b.binder_info)?;
            let h = nh
                .start(6)
                .h(self.nh(name))
                .h(self.eh(ty))
                .h(self.eh(body))
                .u8(bi_tag(bi))
                .finish();
            (ExprNode::Pi { name, ty, body, bi }, h)
        } else if let Some(b) = l.let_e {
            let (name, ty, val, body) = (
                self.name(b.name)?,
                self.expr(b.ty)?,
                self.expr(b.value)?,
                self.expr(b.body)?,
            );
            let h = nh
                .start(7)
                .h(self.nh(name))
                .h(self.eh(ty))
                .h(self.eh(val))
                .h(self.eh(body))
                .u8(b.nondep as u8)
                .finish();
            (
                ExprNode::Let {
                    name,
                    ty,
                    val,
                    body,
                    nondep: b.nondep,
                },
                h,
            )
        } else if let Some(v) = l.nat_val {
            if v.is_empty() || !v.bytes().all(|c| c.is_ascii_digit()) {
                return Err(format!("natVal {v:?} is not a decimal number"));
            }
            let h = nh.start(8).str(&v).finish();
            (ExprNode::NatLit(v.into()), h)
        } else if let Some(v) = l.str_val {
            let h = nh.start(9).str(&v).finish();
            (ExprNode::StrLit(v.into()), h)
        } else if let Some(p) = l.proj {
            let (type_name, e) = (self.name(p.type_name)?, self.expr(p.e)?);
            let h = nh
                .start(10)
                .h(self.nh(type_name))
                .u64(p.idx)
                .h(self.eh(e))
                .finish();
            (
                ExprNode::Proj {
                    type_name,
                    idx: p.idx,
                    e,
                },
                h,
            )
        } else if let Some(m) = l.mdata {
            let e = self.expr(m.expr)?;
            let data = serde_json::to_string(&m.data).map_err(|e| e.to_string())?;
            let h = nh.start(11).str(&data).h(self.eh(e)).finish();
            (
                ExprNode::MData {
                    data: data.into(),
                    e,
                },
                h,
            )
        } else {
            return Err("an expression record of no known kind".into());
        })
    }

    fn add_decl(&mut self, kind: &'static str, v: &Value, line: u64) -> Result<(), String> {
        let obj = v
            .as_object()
            .ok_or_else(|| format!("`{kind}` is not an object"))?;
        let allowed: &[&str] = match kind {
            "axiom" => &["name", "levelParams", "type", "isUnsafe"],
            "def" => &[
                "name",
                "levelParams",
                "type",
                "value",
                "hints",
                "safety",
                "all",
            ],
            "opaque" => &["name", "levelParams", "type", "value", "all", "isUnsafe"],
            "thm" => &["name", "levelParams", "type", "value", "all"],
            "quot" => &["name", "levelParams", "type", "kind"],
            "inductive" => &[
                "name",
                "levelParams",
                "type",
                "numParams",
                "numIndices",
                "all",
                "ctors",
                "numNested",
                "isRec",
                "isReflexive",
                "isUnsafe",
            ],
            "ctor" => &[
                "name",
                "levelParams",
                "type",
                "induct",
                "cidx",
                "numParams",
                "numFields",
                "isUnsafe",
            ],
            "rec" => &[
                "name",
                "levelParams",
                "type",
                "all",
                "numParams",
                "numIndices",
                "numMotives",
                "numMinors",
                "rules",
                "k",
                "isUnsafe",
            ],
            _ => unreachable!(),
        };
        for k in obj.keys() {
            if !allowed.contains(&k.as_str()) {
                return Err(format!("unknown field `{k}` of a `{kind}` declaration"));
            }
        }
        let get_u64 = |k: &str| -> Result<u64, String> {
            obj.get(k)
                .and_then(Value::as_u64)
                .ok_or_else(|| format!("`{kind}` declaration without a numeric `{k}`"))
        };
        let name_idx = self.name(get_u64("name")?)?;
        let name = self.name_str[name_idx as usize].to_string();
        let ty = self.expr(get_u64("type")?)?;
        let value = match obj.get("value") {
            Some(v) => Some(self.expr(v.as_u64().ok_or("`value` is not an index")?)?),
            None => None,
        };
        let names_of = |x: &Export, k: &str| -> Result<Vec<String>, String> {
            match obj.get(k) {
                None => Ok(vec![]),
                Some(Value::Array(a)) => a
                    .iter()
                    .map(|v| {
                        let i = v
                            .as_u64()
                            .ok_or_else(|| format!("`{k}` holds a non-index"))?;
                        Ok(x.name_str[x.name(i)? as usize].to_string())
                    })
                    .collect(),
                Some(_) => Err(format!("`{k}` is not an array")),
            }
        };
        let level_params = names_of(self, "levelParams")?;
        let mut rules = vec![];
        if let Some(rs) = obj.get("rules") {
            for r in rs.as_array().ok_or("`rules` is not an array")? {
                let r = r.as_object().ok_or("a rule is not an object")?;
                for k in r.keys() {
                    if !["ctor", "nfields", "rhs"].contains(&k.as_str()) {
                        return Err(format!("unknown field `{k}` of a recursor rule"));
                    }
                }
                let num = |k: &str| {
                    r.get(k)
                        .and_then(Value::as_u64)
                        .ok_or_else(|| format!("recursor rule without a numeric `{k}`"))
                };
                rules.push(RecRule {
                    ctor: self.name_str[self.name(num("ctor")?)? as usize].to_string(),
                    nfields: num("nfields")?,
                    rhs: self.expr(num("rhs")?)?,
                });
            }
        }
        let mut fields = BTreeMap::new();
        for (k, v) in obj {
            let canonical = match k.as_str() {
                "name" | "levelParams" | "type" | "value" | "rules" => continue,
                "all" | "ctors" => serde_json::to_string(&names_of(self, k)?).unwrap(),
                "induct" => {
                    let i = v.as_u64().ok_or("`induct` is not an index")?;
                    serde_json::to_string(&*self.name_str[self.name(i)? as usize]).unwrap()
                }
                _ => serde_json::to_string(v).unwrap(),
            };
            fields.insert(k.clone(), canonical);
        }
        let mut nh = NodeHasher::default();
        nh.start(20)
            .str(kind)
            .str(&name)
            .u64(level_params.len() as u64);
        for p in &level_params {
            nh.str(p);
        }
        nh.h(self.eh(ty));
        match value {
            Some(v) => nh.u8(1).h(self.eh(v)),
            None => nh.u8(0),
        };
        nh.u64(rules.len() as u64);
        for r in &rules {
            nh.str(&r.ctor).u64(r.nfields).h(self.eh(r.rhs));
        }
        nh.u64(fields.len() as u64);
        for (k, v) in &fields {
            nh.str(k).str(v);
        }
        let hash = nh.finish();
        if self.by_name.contains_key(&name) {
            return Err(format!("declaration {name} appears twice"));
        }
        self.by_name.insert(name.clone(), self.decls.len());
        self.decls.push(Decl {
            name,
            kind,
            level_params,
            ty,
            value,
            rules,
            fields,
            hash,
            line,
        });
        Ok(())
    }

    pub fn decl(&self, name: &str) -> Option<&Decl> {
        self.by_name.get(name).map(|&i| &self.decls[i])
    }

    /// Number of declarations by kind.
    pub fn kinds(&self) -> BTreeMap<&'static str, usize> {
        let mut m = BTreeMap::new();
        for d in &self.decls {
            *m.entry(d.kind).or_insert(0) += 1;
        }
        m
    }

    pub fn num_exprs(&self) -> usize {
        self.exprs.iter().filter(|e| e.is_some()).count()
    }

    pub fn expr_hash(&self, e: u32) -> H {
        self.eh(e)
    }

    // -----------------------------------------------------------------------------------------
    // Rendering, for diffs
    // -----------------------------------------------------------------------------------------

    pub fn name_string(&self, n: u32) -> &str {
        &self.name_str[n as usize]
    }

    pub fn level_string(&self, l: u32) -> String {
        let mut k = 0;
        let mut l = l;
        while let Some(LevelNode::Succ(a)) = &self.levels[l as usize] {
            k += 1;
            l = *a;
        }
        let base = match self.levels[l as usize].as_ref().expect("defined level") {
            LevelNode::Zero => return k.to_string(),
            LevelNode::Succ(_) => unreachable!(),
            LevelNode::Max(a, b) => {
                format!("(max {} {})", self.level_string(*a), self.level_string(*b))
            }
            LevelNode::IMax(a, b) => {
                format!("(imax {} {})", self.level_string(*a), self.level_string(*b))
            }
            LevelNode::Param(n) => self.name_str[*n as usize].to_string(),
        };
        if k == 0 { base } else { format!("{base}+{k}") }
    }

    /// A compact rendering of an expression, `depth` levels deep, cut at about `max` bytes.
    pub fn render(&self, e: u32, depth: usize, max: usize) -> String {
        let mut out = String::new();
        self.render_into(e, depth, max, &mut out);
        if out.len() > max {
            let mut cut = max;
            while !out.is_char_boundary(cut) {
                cut -= 1;
            }
            out.truncate(cut);
            out.push('…');
        }
        out
    }

    fn render_into(&self, e: u32, depth: usize, max: usize, out: &mut String) {
        if out.len() > max {
            return;
        }
        if depth == 0 {
            out.push('…');
            return;
        }
        let d = depth - 1;
        let binder = |bi: BinderInfo| match bi {
            BinderInfo::Default => ("(", ")"),
            BinderInfo::Implicit => ("{", "}"),
            BinderInfo::StrictImplicit => ("⦃", "⦄"),
            BinderInfo::InstImplicit => ("[", "]"),
        };
        match self.exprs[e as usize].as_ref().expect("defined expression") {
            ExprNode::BVar(i) => {
                let _ = write!(out, "#{i}");
            }
            ExprNode::Sort(l) => {
                let _ = write!(out, "Sort {}", self.level_string(*l));
            }
            ExprNode::Const(n, us) => {
                out.push_str(&self.name_str[*n as usize]);
                if !us.is_empty() {
                    out.push_str(".{");
                    for (i, u) in us.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        out.push_str(&self.level_string(*u));
                    }
                    out.push('}');
                }
            }
            ExprNode::App(..) => {
                let mut args = vec![];
                let mut f = e;
                while let Some(ExprNode::App(g, a)) = &self.exprs[f as usize] {
                    args.push(*a);
                    f = *g;
                }
                out.push('(');
                self.render_into(f, d, max, out);
                for a in args.iter().rev() {
                    out.push(' ');
                    self.render_into(*a, d, max, out);
                }
                out.push(')');
            }
            ExprNode::Lam { name, ty, body, bi } => {
                let (l, r) = binder(*bi);
                let _ = write!(out, "(fun {l}{} : ", self.name_str[*name as usize]);
                self.render_into(*ty, d, max, out);
                let _ = write!(out, "{r} => ");
                self.render_into(*body, d, max, out);
                out.push(')');
            }
            ExprNode::Pi { name, ty, body, bi } => {
                let (l, r) = binder(*bi);
                let _ = write!(out, "(∀ {l}{} : ", self.name_str[*name as usize]);
                self.render_into(*ty, d, max, out);
                let _ = write!(out, "{r}, ");
                self.render_into(*body, d, max, out);
                out.push(')');
            }
            ExprNode::Let {
                name,
                ty,
                val,
                body,
                nondep,
            } => {
                let kw = if *nondep { "have" } else { "let" };
                let _ = write!(out, "({kw} {} : ", self.name_str[*name as usize]);
                self.render_into(*ty, d, max, out);
                out.push_str(" := ");
                self.render_into(*val, d, max, out);
                out.push_str("; ");
                self.render_into(*body, d, max, out);
                out.push(')');
            }
            ExprNode::NatLit(v) => out.push_str(v),
            ExprNode::StrLit(v) => out.push_str(&serde_json::to_string(&**v).unwrap()),
            ExprNode::Proj { type_name, idx, e } => {
                out.push('(');
                self.render_into(*e, d, max, out);
                let _ = write!(out, ").{}.{idx}", self.name_str[*type_name as usize]);
            }
            ExprNode::MData { data, e } => {
                let _ = write!(out, "[mdata {data}] ");
                self.render_into(*e, d, max, out);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Comparison
// ---------------------------------------------------------------------------------------------

/// The declarations of two exports, compared by name.
#[derive(Debug, Default)]
pub struct Comparison {
    pub same: usize,
    pub only_left: Vec<String>,
    pub only_right: Vec<String>,
    /// Declarations present in both, with an explanation of the first difference.
    pub different: Vec<(String, String)>,
    /// Theorems present in both that differ in their proof alone.
    pub other_proofs: Vec<String>,
}

impl Comparison {
    pub fn identical(&self) -> bool {
        self.same_but_proofs() && self.other_proofs.is_empty()
    }

    /// Whether the two hold the same declarations, a theorem's proof aside (spec 001 FR2, DEC-7).
    pub fn same_but_proofs(&self) -> bool {
        self.only_left.is_empty() && self.only_right.is_empty() && self.different.is_empty()
    }
}

/// Whether two declarations of one name are a theorem with two proofs.
fn differ_in_proof_alone(a: &Export, da: &Decl, b: &Export, db: &Decl) -> bool {
    da.kind == "thm"
        && db.kind == "thm"
        && da.level_params == db.level_params
        && da.fields == db.fields
        && a.eh(da.ty) == b.eh(db.ty)
}

/// The node-local part of an expression node (everything except its child expressions) is
/// equal in both exports.
fn shallow_eq(a: &Export, x: u32, b: &Export, y: u32) -> bool {
    let (ex, ey) = (
        a.exprs[x as usize].as_ref().unwrap(),
        b.exprs[y as usize].as_ref().unwrap(),
    );
    use ExprNode::*;
    match (ex, ey) {
        (BVar(i), BVar(j)) => i == j,
        (Sort(l), Sort(m)) => a.lh(*l) == b.lh(*m),
        (Const(n, us), Const(m, vs)) => {
            a.nh(*n) == b.nh(*m)
                && us.len() == vs.len()
                && us.iter().zip(vs.iter()).all(|(u, v)| a.lh(*u) == b.lh(*v))
        }
        (App(..), App(..)) => true,
        (
            Lam {
                name: n, bi: bx, ..
            },
            Lam {
                name: m, bi: by, ..
            },
        )
        | (
            Pi {
                name: n, bi: bx, ..
            },
            Pi {
                name: m, bi: by, ..
            },
        ) => a.nh(*n) == b.nh(*m) && bx == by,
        (
            Let {
                name: n, nondep: p, ..
            },
            Let {
                name: m, nondep: q, ..
            },
        ) => a.nh(*n) == b.nh(*m) && p == q,
        (NatLit(u), NatLit(v)) | (StrLit(u), StrLit(v)) => u == v,
        (
            Proj {
                type_name: n,
                idx: i,
                ..
            },
            Proj {
                type_name: m,
                idx: j,
                ..
            },
        ) => a.nh(*n) == b.nh(*m) && i == j,
        (MData { data: d, .. }, MData { data: e, .. }) => d == e,
        _ => false,
    }
}

fn children(x: &Export, e: u32) -> Vec<(&'static str, u32)> {
    use ExprNode::*;
    match x.exprs[e as usize].as_ref().unwrap() {
        BVar(_) | Sort(_) | Const(..) | NatLit(_) | StrLit(_) => vec![],
        App(f, a) => vec![("fn", *f), ("arg", *a)],
        Lam { ty, body, .. } | Pi { ty, body, .. } => vec![("type", *ty), ("body", *body)],
        Let { ty, val, body, .. } => vec![("type", *ty), ("value", *val), ("body", *body)],
        Proj { e, .. } | MData { e, .. } => vec![("struct", *e)],
    }
}

/// Explains where two expressions with different hashes first differ: the path from the
/// root and both subterms there.
pub fn expr_difference(a: &Export, x: u32, b: &Export, y: u32) -> String {
    let (mut x, mut y) = (x, y);
    let mut path: Vec<&str> = vec![];
    loop {
        if a.eh(x) == b.eh(y) {
            return "no difference".into();
        }
        if !shallow_eq(a, x, b, y) {
            break;
        }
        let (cx, cy) = (children(a, x), children(b, y));
        match cx
            .iter()
            .zip(cy.iter())
            .find(|((_, p), (_, q))| a.eh(*p) != b.eh(*q))
        {
            Some(((label, p), (_, q))) => {
                path.push(label);
                x = *p;
                y = *q;
            }
            None => break,
        }
    }
    let at = if path.is_empty() {
        "the root".to_string()
    } else {
        path.join(".")
    };
    format!(
        "at {at}: {}  vs  {}",
        a.render(x, 6, 400),
        b.render(y, 6, 400)
    )
}

fn decl_difference(a: &Export, da: &Decl, b: &Export, db: &Decl) -> String {
    let mut parts = vec![];
    if da.kind != db.kind {
        parts.push(format!("kind {} vs {}", da.kind, db.kind));
    }
    if da.level_params != db.level_params {
        parts.push(format!(
            "level parameters {:?} vs {:?}",
            da.level_params, db.level_params
        ));
    }
    for (k, v) in &da.fields {
        match db.fields.get(k) {
            Some(w) if w == v => {}
            Some(w) => parts.push(format!("{k} {v} vs {w}")),
            None => parts.push(format!("{k} {v} vs (absent)")),
        }
    }
    for (k, w) in &db.fields {
        if !da.fields.contains_key(k) {
            parts.push(format!("{k} (absent) vs {w}"));
        }
    }
    if a.eh(da.ty) != b.eh(db.ty) {
        parts.push(format!("type {}", expr_difference(a, da.ty, b, db.ty)));
    }
    match (da.value, db.value) {
        (Some(x), Some(y)) if a.eh(x) != b.eh(y) => {
            parts.push(format!("value {}", expr_difference(a, x, b, y)))
        }
        (Some(_), None) => parts.push("value present vs absent".into()),
        (None, Some(_)) => parts.push("value absent vs present".into()),
        _ => {}
    }
    if da.rules.len() != db.rules.len() {
        parts.push(format!(
            "{} recursor rules vs {}",
            da.rules.len(),
            db.rules.len()
        ));
    } else {
        for (i, (r, s)) in da.rules.iter().zip(db.rules.iter()).enumerate() {
            if r.ctor != s.ctor || r.nfields != s.nfields {
                parts.push(format!(
                    "rule {i}: {} ({} fields) vs {} ({} fields)",
                    r.ctor, r.nfields, s.ctor, s.nfields
                ));
            } else if a.eh(r.rhs) != b.eh(s.rhs) {
                parts.push(format!(
                    "rule {i} rhs {}",
                    expr_difference(a, r.rhs, b, s.rhs)
                ));
            }
        }
    }
    if parts.is_empty() {
        parts.push("different hashes but no visible difference (a bug in the oracle)".into());
    }
    parts.join("; ")
}

/// Compares the declarations of `left` (normally the reference) and `right` by name.
/// Differences are explained for at most `max_explained` declarations; the rest are listed
/// with an empty explanation.
pub fn compare(left: &Export, right: &Export, max_explained: usize) -> Comparison {
    let mut c = Comparison::default();
    for da in &left.decls {
        match right.decl(&da.name) {
            None => c.only_left.push(da.name.clone()),
            Some(db) if db.hash == da.hash => c.same += 1,
            Some(db) if differ_in_proof_alone(left, da, right, db) => {
                c.other_proofs.push(da.name.clone());
            }
            Some(db) => {
                let why = if c.different.len() < max_explained {
                    decl_difference(left, da, right, db)
                } else {
                    String::new()
                };
                c.different.push((da.name.clone(), why));
            }
        }
    }
    for db in &right.decls {
        if left.decl(&db.name).is_none() {
            c.only_right.push(db.name.clone());
        }
    }
    c
}

#[cfg(test)]
mod tests {
    use super::*;

    const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}"#;

    /// `def T : Type := Prop` with `T` and `Prop` written in a given order.
    fn small(swap: bool, value_sort: u64) -> String {
        let mut s = String::from(META);
        s.push('\n');
        if swap {
            // Same terms, numbered differently.
            s.push_str(r#"{"in":1,"str":{"pre":0,"str":"T"}}"#);
            s.push('\n');
            s.push_str(&format!(r#"{{"ie":0,"sort":{value_sort}}}"#));
            s.push('\n');
            s.push_str(r#"{"il":1,"succ":0}"#);
            s.push('\n');
            s.push_str(r#"{"ie":1,"sort":1}"#);
            s.push('\n');
            s.push_str(r#"{"def":{"name":1,"levelParams":[],"type":1,"value":0,"hints":"opaque","safety":"safe","all":[1]}}"#);
        } else {
            s.push_str(r#"{"il":1,"succ":0}"#);
            s.push('\n');
            s.push_str(r#"{"ie":0,"sort":1}"#);
            s.push('\n');
            s.push_str(&format!(r#"{{"ie":1,"sort":{value_sort}}}"#));
            s.push('\n');
            s.push_str(r#"{"in":1,"str":{"pre":0,"str":"T"}}"#);
            s.push('\n');
            s.push_str(r#"{"def":{"name":1,"levelParams":[],"type":0,"value":1,"hints":"opaque","safety":"safe","all":[1]}}"#);
        }
        s.push('\n');
        s
    }

    #[test]
    fn numbering_does_not_matter() {
        let a = Export::parse(&small(false, 0)).unwrap();
        let b = Export::parse(&small(true, 0)).unwrap();
        assert_eq!(a.decls.len(), 1);
        assert_eq!(a.decls[0].name, "T");
        let c = compare(&a, &b, 10);
        assert!(c.identical(), "{c:?}");
        assert_eq!(c.same, 1);
    }

    #[test]
    fn differences_are_located() {
        let a = Export::parse(&small(false, 0)).unwrap();
        // value `Sort 1` instead of `Prop`
        let b = Export::parse(&small(false, 1)).unwrap();
        let c = compare(&a, &b, 10);
        assert_eq!(c.different.len(), 1);
        let why = &c.different[0].1;
        assert!(
            why.contains("value at the root: Sort 0  vs  Sort 1"),
            "{why}"
        );
    }

    #[test]
    fn unknown_records_are_errors() {
        let e = Export::parse("{\"ie\":0,\"bogus\":1}\n").err().unwrap();
        assert!(e.contains("line 1"), "{e}");
        let e = Export::parse("{\"ie\":0,\"app\":{\"fn\":5,\"arg\":6}}\n")
            .err()
            .unwrap();
        assert!(e.contains("used before it is defined"), "{e}");
    }

    #[test]
    fn inductive_blocks_become_declarations() {
        // inductive U : Type | u : U, with its recursor (terms simplified).
        let text = [
            META,
            r#"{"in":1,"str":{"pre":0,"str":"U"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"u"}}"#,
            r#"{"in":3,"str":{"pre":1,"str":"rec"}}"#,
            r#"{"il":1,"succ":0}"#,
            r#"{"ie":0,"sort":1}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[2],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":2,"levelParams":[],"type":1,"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":3,"levelParams":[],"type":1,"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":2,"nfields":0,"rhs":1}],"k":false,"isUnsafe":false}]}}"#,
        ]
        .join("\n");
        let x = Export::parse(&text).unwrap();
        let kinds: Vec<_> = x.decls.iter().map(|d| (d.name.as_str(), d.kind)).collect();
        assert_eq!(
            kinds,
            vec![("U", "inductive"), ("U.u", "ctor"), ("U.rec", "rec")]
        );
        assert_eq!(x.decl("U.rec").unwrap().rules[0].ctor, "U.u");
        assert_eq!(x.decl("U").unwrap().fields["ctors"], r#"["U.u"]"#);
    }

    #[test]
    fn names_are_escaped_when_needed() {
        let text = [
            r#"{"in":1,"str":{"pre":0,"str":"a.b"}}"#,
            r#"{"in":2,"num":{"pre":1,"i":3}}"#,
        ]
        .join("\n");
        let x = Export::parse(&text).unwrap();
        assert_eq!(x.name_string(2), "«a.b».3");
    }
}
