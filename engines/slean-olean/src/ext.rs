//! Typed decoders for the extension entries that slean-db indexes: instances, default
//! instances and simp sets, with their discrimination-tree keys (Lean v4.36.0 layouts:
//! `Lean/ScopedEnvExtension.lean`, `Lean/Meta/Instances.lean`,
//! `Lean/Meta/DiscrTree/Types.lean`, `Lean/Meta/Tactic/Simp/SimpTheorems.lean`).
//!
//! Every decoder checks constructor tags, field counts and scalar sizes exactly, so that a
//! decoder applied to the wrong extension fails instead of misreading it (slean-db finds the
//! simp sets of a closure this way).

use crate::decode::{Decoder, Syntax, TermSink};
use crate::error::{Result, corrupt};
use crate::image::{Obj, Ptr};

/// `Lean.Literal`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Literal {
    Nat(crate::image::Nat),
    Str(String),
    ByteArray(Vec<u8>),
}

/// `Lean.Meta.DiscrTree.Key` (nullary constructors are boxed: `star` 0, `other` 1, `arrow` 5).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Key<N> {
    Star,
    Other,
    Lit(Literal),
    /// The free variable's name and the number of arguments.
    FVar(N, u32),
    /// The constant and the number of arguments.
    Const(N, u32),
    Arrow,
    /// Structure, field index, number of arguments.
    Proj(N, u32, u32),
}

impl<N> Key<N> {
    /// The constructor index (`Key.ctorIdx`, the fallback order of `Key.lt`).
    pub fn ctor_idx(&self) -> u8 {
        match self {
            Key::Star => 0,
            Key::Other => 1,
            Key::Lit(_) => 2,
            Key::FVar(..) => 3,
            Key::Const(..) => 4,
            Key::Arrow => 5,
            Key::Proj(..) => 6,
        }
    }
}

/// A scoped extension's entry (`ScopedEnvExtension.Entry`): global, or active only in a
/// namespace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Scoped<N, T> {
    Global(T),
    Scoped(N, T),
}

/// `Lean.Meta.InstanceEntry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstanceEntry<N, E> {
    pub keys: Vec<Key<N>>,
    pub val: E,
    pub priority: u64,
    pub global_name: Option<N>,
    pub synth_order: Vec<u64>,
    /// `AttributeKind`: 0 global, 1 local, 2 scoped.
    pub attr_kind: u8,
}

/// `Lean.Meta.DefaultInstanceEntry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefaultInstanceEntry<N> {
    pub class_name: N,
    pub instance_name: N,
    pub priority: u64,
}

/// `Lean.Meta.Origin`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Origin<N> {
    Decl { name: N, post: bool, inv: bool },
    FVar(N),
    Stx(N, Syntax<N>),
    Other(N),
}

/// `Lean.Meta.SimpTheorem`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimpTheorem<N, E> {
    pub keys: Vec<Key<N>>,
    pub level_params: Vec<N>,
    pub proof: E,
    pub priority: u64,
    pub post: bool,
    pub perm: bool,
    pub origin: Origin<N>,
    pub rfl: bool,
    pub backward_rfl: bool,
}

/// `Lean.Meta.SimpEntry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SimpEntry<N, E> {
    Thm(SimpTheorem<N, E>),
    ToUnfold(N),
    ToUnfoldThms(N, Vec<N>),
}

fn expect(o: &Obj<'_>, tag: u8, objs: usize, scalars: usize, what: &str) -> Result<()> {
    let size = 8 + 8 * objs + scalars;
    if o.tag() != tag || o.num_objs() != objs || o.aligned_size() != size.next_multiple_of(8) {
        return Err(corrupt(format!(
            "expected {what} (tag {tag}, {objs} fields, {scalars} scalar bytes), found tag {} with {} fields and {} bytes",
            o.tag(),
            o.num_objs(),
            o.aligned_size()
        )));
    }
    Ok(())
}

impl<S: TermSink> Decoder<'_, S> {
    fn small_nat_ptr(&self, p: Ptr, what: &str) -> Result<u64> {
        self.img
            .small_nat(p)
            .map_err(|e| corrupt(format!("{what}: {e}")))
    }

    fn u32_nat(&self, p: Ptr, what: &str) -> Result<u32> {
        let n = self.small_nat_ptr(p, what)?;
        u32::try_from(n).map_err(|_| corrupt(format!("{what} {n} exceeds 32 bits")))
    }

    /// A `DiscrTree.Key`.
    pub fn discr_key(&mut self, p: Ptr) -> Result<Key<S::Name>> {
        if let Some(n) = p.unbox() {
            return match n {
                0 => Ok(Key::Star),
                1 => Ok(Key::Other),
                5 => Ok(Key::Arrow),
                _ => Err(corrupt(format!("DiscrTree.Key box({n})"))),
            };
        }
        let o = self.img.ctor(p, "a DiscrTree.Key")?;
        Ok(match o.tag() {
            2 => {
                expect(&o, 2, 1, 0, "Key.lit")?;
                let l = self.img.ctor(o.field(0)?, "a Literal")?;
                Key::Lit(match l.tag() {
                    0 => {
                        expect(&l, 0, 1, 0, "Literal.natVal")?;
                        Literal::Nat(self.img.nat(l.field(0)?)?)
                    }
                    1 => {
                        expect(&l, 1, 1, 0, "Literal.strVal")?;
                        Literal::Str(self.img.str(l.field(0)?)?.to_owned())
                    }
                    2 => {
                        expect(&l, 2, 1, 0, "Literal.byteArrayVal")?;
                        Literal::ByteArray(self.img.byte_array(l.field(0)?)?.to_vec())
                    }
                    t => return Err(corrupt(format!("Literal tag {t}"))),
                })
            }
            3 => {
                expect(&o, 3, 2, 0, "Key.fvar")?;
                Key::FVar(
                    self.name(o.field(0)?)?,
                    self.u32_nat(o.field(1)?, "Key.fvar arity")?,
                )
            }
            4 => {
                expect(&o, 4, 2, 0, "Key.const")?;
                Key::Const(
                    self.name(o.field(0)?)?,
                    self.u32_nat(o.field(1)?, "Key.const arity")?,
                )
            }
            6 => {
                expect(&o, 6, 3, 0, "Key.proj")?;
                Key::Proj(
                    self.name(o.field(0)?)?,
                    self.u32_nat(o.field(1)?, "Key.proj index")?,
                    self.u32_nat(o.field(2)?, "Key.proj arity")?,
                )
            }
            t => return Err(corrupt(format!("DiscrTree.Key tag {t}"))),
        })
    }

    fn discr_keys(&mut self, p: Ptr) -> Result<Vec<Key<S::Name>>> {
        let ptrs: Vec<Ptr> = self.img.array(p)?.collect();
        ptrs.into_iter().map(|k| self.discr_key(k)).collect()
    }

    fn name_array(&mut self, p: Ptr) -> Result<Vec<S::Name>> {
        let ptrs: Vec<Ptr> = self.img.array(p)?.collect();
        ptrs.into_iter().map(|n| self.name(n)).collect()
    }

    /// A scoped extension's entry, with `f` decoding the payload.
    pub fn scoped_entry<T>(
        &mut self,
        p: Ptr,
        f: impl FnOnce(&mut Self, Ptr) -> Result<T>,
    ) -> Result<Scoped<S::Name, T>> {
        let o = self.img.ctor(p, "a ScopedEnvExtension.Entry")?;
        match o.tag() {
            0 => {
                expect(&o, 0, 1, 0, "Entry.global")?;
                Ok(Scoped::Global(f(self, o.field(0)?)?))
            }
            1 => {
                expect(&o, 1, 2, 0, "Entry.scoped")?;
                let ns = self.name(o.field(0)?)?;
                Ok(Scoped::Scoped(ns, f(self, o.field(1)?)?))
            }
            t => Err(corrupt(format!("ScopedEnvExtension.Entry tag {t}"))),
        }
    }

    /// An `InstanceEntry`.
    pub fn instance_entry(&mut self, p: Ptr) -> Result<InstanceEntry<S::Name, S::Expr>> {
        let o = self.img.ctor(p, "an InstanceEntry")?;
        expect(&o, 0, 5, 1, "InstanceEntry")?;
        let keys = self.discr_keys(o.field(0)?)?;
        let val = self.expr(o.field(1)?)?;
        let priority = self.small_nat_ptr(o.field(2)?, "InstanceEntry.priority")?;
        let g = o.field(3)?;
        let global_name = if g.unbox() == Some(0) {
            None
        } else {
            let s = self.img.ctor(g, "Option.some")?;
            expect(&s, 1, 1, 0, "Option.some")?;
            Some(self.name(s.field(0)?)?)
        };
        let synth_order = self
            .img
            .array(o.field(4)?)?
            .map(|x| self.small_nat_ptr(x, "synthOrder"))
            .collect::<Result<_>>()?;
        let attr_kind = o.scalar_u8(0)?;
        if attr_kind > 2 {
            return Err(corrupt(format!("AttributeKind {attr_kind}")));
        }
        Ok(InstanceEntry {
            keys,
            val,
            priority,
            global_name,
            synth_order,
            attr_kind,
        })
    }

    /// A `DefaultInstanceEntry`.
    pub fn default_instance_entry(&mut self, p: Ptr) -> Result<DefaultInstanceEntry<S::Name>> {
        let o = self.img.ctor(p, "a DefaultInstanceEntry")?;
        expect(&o, 0, 3, 0, "DefaultInstanceEntry")?;
        Ok(DefaultInstanceEntry {
            class_name: self.name(o.field(0)?)?,
            instance_name: self.name(o.field(1)?)?,
            priority: self.small_nat_ptr(o.field(2)?, "DefaultInstanceEntry.priority")?,
        })
    }

    fn origin(&mut self, p: Ptr) -> Result<Origin<S::Name>> {
        let o = self.img.ctor(p, "an Origin")?;
        Ok(match o.tag() {
            0 => {
                expect(&o, 0, 1, 2, "Origin.decl")?;
                Origin::Decl {
                    name: self.name(o.field(0)?)?,
                    post: o.scalar_bool(0)?,
                    inv: o.scalar_bool(1)?,
                }
            }
            1 => {
                expect(&o, 1, 1, 0, "Origin.fvar")?;
                Origin::FVar(self.name(o.field(0)?)?)
            }
            2 => {
                expect(&o, 2, 2, 0, "Origin.stx")?;
                let id = self.name(o.field(0)?)?;
                Origin::Stx(id, self.syntax(o.field(1)?, 0)?)
            }
            3 => {
                expect(&o, 3, 1, 0, "Origin.other")?;
                Origin::Other(self.name(o.field(0)?)?)
            }
            t => return Err(corrupt(format!("Origin tag {t}"))),
        })
    }

    /// A `SimpEntry`.
    pub fn simp_entry(&mut self, p: Ptr) -> Result<SimpEntry<S::Name, S::Expr>> {
        let o = self.img.ctor(p, "a SimpEntry")?;
        Ok(match o.tag() {
            0 => {
                expect(&o, 0, 1, 0, "SimpEntry.thm")?;
                let t = self.img.ctor(o.field(0)?, "a SimpTheorem")?;
                expect(&t, 0, 5, 4, "SimpTheorem")?;
                let keys = self.discr_keys(t.field(0)?)?;
                let level_params = self.name_array(t.field(1)?)?;
                let proof = self.expr(t.field(2)?)?;
                let priority = self.small_nat_ptr(t.field(3)?, "SimpTheorem.priority")?;
                let origin = self.origin(t.field(4)?)?;
                SimpEntry::Thm(SimpTheorem {
                    keys,
                    level_params,
                    proof,
                    priority,
                    post: t.scalar_bool(0)?,
                    perm: t.scalar_bool(1)?,
                    origin,
                    rfl: t.scalar_bool(2)?,
                    backward_rfl: t.scalar_bool(3)?,
                })
            }
            1 => {
                expect(&o, 1, 1, 0, "SimpEntry.toUnfold")?;
                SimpEntry::ToUnfold(self.name(o.field(0)?)?)
            }
            2 => {
                expect(&o, 2, 2, 0, "SimpEntry.toUnfoldThms")?;
                let n = self.name(o.field(0)?)?;
                SimpEntry::ToUnfoldThms(n, self.name_array(o.field(1)?)?)
            }
            t => return Err(corrupt(format!("SimpEntry tag {t}"))),
        })
    }
}
