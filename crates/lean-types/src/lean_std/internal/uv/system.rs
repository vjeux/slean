//! Lean module `Std.Internal.UV.System`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Internal.UV.System.CPUInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <CPUInfo as CPUInfoApi>::mk(lean_obj::LString::new(""), 0u64, <CPUTimes as crate::derive::Inhabited>::default_value()))]
pub struct CPUInfo {
    model: lean_obj::LString,
    speed: u64,
    times: CPUTimes,
}

#[lean_obj::lean_struct("Std.Internal.UV.System.CPUTimes")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr))]
#[lean(default = <CPUTimes as CPUTimesApi>::mk(0u64, 0u64, 0u64, 0u64, 0u64))]
pub struct CPUTimes {
    user: u64,
    nice: u64,
    sys: u64,
    idle: u64,
    irq: u64,
}

#[lean_obj::lean_struct("Std.Internal.UV.System.GroupInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <GroupInfo as GroupInfoApi>::mk(lean_obj::LString::new(""), 0u64, <lean_obj::LArray<lean_obj::LString>>::new()))]
pub struct GroupInfo {
    groupname: lean_obj::LString,
    gid: u64,
    members: lean_obj::LArray<lean_obj::LString>,
}

#[lean_obj::lean_struct("Std.Internal.UV.System.PasswdInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <PasswdInfo as PasswdInfoApi>::mk(lean_obj::LString::new(""), <crate::Option<crate::Boxed<u64>> as crate::OptionApi<_>>::none(), <crate::Option<crate::Boxed<u64>> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none()))]
pub struct PasswdInfo {
    username: lean_obj::LString,
    uid: crate::Option<crate::Boxed<u64>>,
    gid: crate::Option<crate::Boxed<u64>>,
    shell: crate::Option<lean_obj::LString>,
    homedir: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Std.Internal.UV.System.RUsage")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr))]
#[lean(default = <RUsage as RUsageApi>::mk(0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64))]
pub struct RUsage {
    user_time: u64,
    system_time: u64,
    #[lean("maxRSS")]
    max_rss: u64,
    #[lean("ixRSS")]
    ix_rss: u64,
    #[lean("idRSS")]
    id_rss: u64,
    #[lean("isRSS")]
    is_rss: u64,
    min_flt: u64,
    maj_flt: u64,
    n_swap: u64,
    in_block: u64,
    out_block: u64,
    msg_sent: u64,
    msg_recv: u64,
    signals: u64,
    #[lean("voluntaryCS")]
    voluntary_cs: u64,
    #[lean("involuntaryCS")]
    involuntary_cs: u64,
}

#[lean_obj::lean_struct("Std.Internal.UV.System.UnameInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <UnameInfo as UnameInfoApi>::mk(lean_obj::LString::new(""), lean_obj::LString::new(""), lean_obj::LString::new(""), lean_obj::LString::new("")))]
pub struct UnameInfo {
    sysname: lean_obj::LString,
    release: lean_obj::LString,
    version: lean_obj::LString,
    machine: lean_obj::LString,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CPUInfo;
    pub struct CPUTimes;
    pub struct GroupInfo;
    pub struct PasswdInfo;
    pub struct RUsage;
    pub struct UnameInfo;
}
