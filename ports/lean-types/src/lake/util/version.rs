//! Lean module `Lake.Util.Version`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lake.ComparatorOp")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = crate::lake::util::version::ComparatorOp::Lt)]
pub enum ComparatorOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

#[lean_obj::lean_struct("Lake.SemVerCore")]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq, LeanOrd)]
#[lean(borrowed(Repr))]
#[lean(default = <SemVerCore as SemVerCoreApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct SemVerCore {
    major: lean_obj::Nat,
    minor: lean_obj::Nat,
    patch: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lake.StdVer")]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(default = <StdVer as StdVerApi>::mk(<SemVerCore as crate::derive::Inhabited>::default_value(), lean_obj::LString::new("")))]
#[lean(no_red(Repr))]
pub struct StdVer {
    to_sem_ver_core: SemVerCore,
    special_descr: lean_obj::LString,
}

#[lean_obj::lean_struct("Lake.VerComparator")]
#[derive(LeanRepr)]
pub struct VerComparator {
    ver: StdVer,
    #[lean(scalar = u8)]
    op: ComparatorOp,
    include_suffixes: bool,
}

#[lean_obj::lean_struct("Lake.VerRange")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <VerRange as VerRangeApi>::mk(lean_obj::LString::new(""), <lean_obj::LArray<lean_obj::LArray<VerComparator>>>::new()))]
pub struct VerRange {
    to_string: lean_obj::LString,
    clauses: lean_obj::LArray<lean_obj::LArray<VerComparator>>,
}

/// `instance : ToJson StdVer := ⟨(·.toString)⟩` (Lake/Util/Version.lean): `StdVer.toString`,
/// `major.minor.patch`, with `-specialDescr` when that is not empty.
impl crate::derive::ToJson for StdVer {
    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {
        use crate::lean::data::json::basic::JsonApi as _;
        let core = self.to_sem_ver_core();
        let mut s = format!("{}.{}.{}", core.major(), core.minor(), core.patch());
        if !self.special_descr().as_str().is_empty() {
            s.push('-');
            s.push_str(self.special_descr().as_str());
        }
        crate::lean::data::json::basic::Json::str(lean_obj::LString::new(&s))
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SemVerCore;
    pub struct StdVer;
    pub struct VerComparator;
    pub struct VerRange;
}
