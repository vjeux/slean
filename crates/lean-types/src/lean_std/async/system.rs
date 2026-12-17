//! Lean module `Std.Async.System`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Async.System.CPUInfo")]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(skip(Repr), skip(Inhabited), skip(DecidableEq))]
#[lean(default = <CPUInfo as CPUInfoApi>::mk(lean_obj::LString::new(""), lean_obj::Nat::from_u64(0), <CPUTimes as crate::derive::Inhabited>::default_value()))]
pub struct CPUInfo {
    model: lean_obj::LString,
    speed: lean_obj::Nat,
    times: CPUTimes,
}

#[lean_obj::lean_struct("Std.Async.System.CPUTimes")]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(skip(Repr), skip(Inhabited), skip(DecidableEq))]
#[lean(default = <CPUTimes as CPUTimesApi>::mk(<crate::lean_std::time::internal::unit_val::UnitVal as crate::lean_std::time::internal::unit_val::UnitValApi>::mk(lean_obj::Int::from_i64(0)), <crate::lean_std::time::internal::unit_val::UnitVal as crate::lean_std::time::internal::unit_val::UnitValApi>::mk(lean_obj::Int::from_i64(0)), <crate::lean_std::time::internal::unit_val::UnitVal as crate::lean_std::time::internal::unit_val::UnitValApi>::mk(lean_obj::Int::from_i64(0)), <crate::lean_std::time::internal::unit_val::UnitVal as crate::lean_std::time::internal::unit_val::UnitValApi>::mk(lean_obj::Int::from_i64(0)), <crate::lean_std::time::internal::unit_val::UnitVal as crate::lean_std::time::internal::unit_val::UnitValApi>::mk(lean_obj::Int::from_i64(0))))]
#[lean(reprfield = "userTime", get = user_time, inst = "Std.Time.Millisecond.instReprOffset")]
#[lean(reprfield = "niceTime", get = nice_time, inst = "Std.Time.Millisecond.instReprOffset")]
#[lean(reprfield = "systemTime", get = system_time, inst = "Std.Time.Millisecond.instReprOffset")]
#[lean(reprfield = "idleTime", get = idle_time, inst = "Std.Time.Millisecond.instReprOffset")]
#[lean(reprfield = "interruptTime", get = interrupt_time, inst = "Std.Time.Millisecond.instReprOffset")]
pub struct CPUTimes {
    user_time: crate::lean_std::time::internal::unit_val::UnitVal,
    nice_time: crate::lean_std::time::internal::unit_val::UnitVal,
    system_time: crate::lean_std::time::internal::unit_val::UnitVal,
    idle_time: crate::lean_std::time::internal::unit_val::UnitVal,
    interrupt_time: crate::lean_std::time::internal::unit_val::UnitVal,
}

#[lean_obj::lean_struct(
    "Std.Async.System.Environment",
    ctor = "_private.Std.Async.System.0.Std.Async.System.Environment.mk",
    trivial
)]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <Environment as EnvironmentApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<lean_obj::LString, lean_obj::LString> as crate::lean_std::data::hash_map::basic::HashMapApi<lean_obj::LString, lean_obj::LString>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<lean_obj::LString, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<lean_obj::LString, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::LString, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::LString, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::LString, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::LString, lean_obj::Obj>>::nil(); 16]))))))]
pub struct Environment {
    to_hash_map:
        crate::lean_std::data::hash_map::basic::HashMap<lean_obj::LString, lean_obj::LString>,
}

#[lean_obj::lean_struct("Std.Async.System.GroupId", trivial)]
#[derive(LeanInhabited, LeanDecidableEq, LeanOrd)]
#[lean(skip(Inhabited, DecidableEq, Ord))]
#[lean(default = <GroupId as GroupIdApi>::mk(lean_obj::Nat::from_u64(0)))]
pub struct GroupId {
    to_nat: lean_obj::Nat,
}

#[lean_obj::lean_struct("Std.Async.System.GroupInfo")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <GroupInfo as GroupInfoApi>::mk(lean_obj::LString::new(""), <GroupId as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<lean_obj::LString>>::new()))]
pub struct GroupInfo {
    group_name: lean_obj::LString,
    group_id: GroupId,
    members: lean_obj::LArray<lean_obj::LString>,
}

#[lean_obj::lean_struct("Std.Async.System.OSInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Repr), skip(Inhabited))]
#[lean(default = <OSInfo as OSInfoApi>::mk(lean_obj::LString::new(""), lean_obj::LString::new(""), lean_obj::LString::new(""), lean_obj::LString::new("")))]
pub struct OSInfo {
    name: lean_obj::LString,
    release: lean_obj::LString,
    version: lean_obj::LString,
    machine: lean_obj::LString,
}

#[lean_obj::lean_struct("Std.Async.System.SystemUser")]
#[derive(LeanInhabited, LeanDecidableEq)]
#[lean(skip(Inhabited), skip(DecidableEq))]
#[lean(default = <SystemUser as SystemUserApi>::mk(lean_obj::LString::new(""), <crate::Option<UserId> as crate::OptionApi<_>>::none(), <crate::Option<GroupId> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::system::file_path::FilePath> as crate::OptionApi<_>>::none()))]
pub struct SystemUser {
    username: lean_obj::LString,
    user_id: crate::Option<UserId>,
    group_id: crate::Option<GroupId>,
    shell: crate::Option<lean_obj::LString>,
    home_dir: crate::Option<crate::init::system::file_path::FilePath>,
}

#[lean_obj::lean_struct("Std.Async.System.UserId", trivial)]
#[derive(LeanInhabited, LeanDecidableEq, LeanOrd)]
#[lean(skip(Inhabited, DecidableEq, Ord))]
#[lean(default = <UserId as UserIdApi>::mk(lean_obj::Nat::from_u64(0)))]
pub struct UserId {
    to_nat: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CPUInfo;
    pub struct CPUTimes;
    pub struct Environment;
    pub struct GroupId;
    pub struct GroupInfo;
    pub struct OSInfo;
    pub struct SystemUser;
    pub struct UserId;
}
