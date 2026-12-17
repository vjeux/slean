//! Lean module `Std.Net.Addr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Net.AddressFamily")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = crate::lean_std::net::addr::AddressFamily::Ipv4)]
pub enum AddressFamily {
    Ipv4,
    Ipv6,
}

#[lean_obj::lean_enum("Std.Net.IPAddr")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = <IPAddr as IPAddrApi>::v4(<IPv4Addr as crate::derive::Inhabited>::default_value()))]
pub enum IPAddr {
    V4 { addr: IPv4Addr },
    V6 { addr: IPv6Addr },
}

#[lean_obj::lean_struct("Std.Net.IPv4Addr", trivial)]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <IPv4Addr as IPv4AddrApi>::mk(<crate::init::data::vector::basic::Vector<crate::Boxed<u8>> as crate::init::data::vector::basic::VectorApi<crate::Boxed<u8>>>::mk(lean_obj::LArray::from_vec(vec![<crate::Boxed<u8> as crate::BoxedApi<_>>::new(0u8); 4]))))]
pub struct IPv4Addr {
    octets: crate::init::data::vector::basic::Vector<crate::Boxed<u8>>,
}

#[lean_obj::lean_struct("Std.Net.IPv6Addr", trivial)]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <IPv6Addr as IPv6AddrApi>::mk(<crate::init::data::vector::basic::Vector<crate::Boxed<u16>> as crate::init::data::vector::basic::VectorApi<crate::Boxed<u16>>>::mk(lean_obj::LArray::from_vec(vec![<crate::Boxed<u16> as crate::BoxedApi<_>>::new(0u16); 8]))))]
pub struct IPv6Addr {
    segments: crate::init::data::vector::basic::Vector<crate::Boxed<u16>>,
}

#[lean_obj::lean_struct("Std.Net.InterfaceAddress")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <InterfaceAddress as InterfaceAddressApi>::mk(lean_obj::LString::new(""), <MACAddr as crate::derive::Inhabited>::default_value(), false, <IPAddr as crate::derive::Inhabited>::default_value(), <IPAddr as crate::derive::Inhabited>::default_value()))]
pub struct InterfaceAddress {
    name: lean_obj::LString,
    physical_address: MACAddr,
    is_loopback: bool,
    address: IPAddr,
    net_mask: IPAddr,
}

#[lean_obj::lean_struct("Std.Net.MACAddr", trivial)]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <MACAddr as MACAddrApi>::mk(<crate::init::data::vector::basic::Vector<crate::Boxed<u8>> as crate::init::data::vector::basic::VectorApi<crate::Boxed<u8>>>::mk(lean_obj::LArray::from_vec(vec![<crate::Boxed<u8> as crate::BoxedApi<_>>::new(0u8); 6]))))]
pub struct MACAddr {
    octets: crate::init::data::vector::basic::Vector<crate::Boxed<u8>>,
}

#[lean_obj::lean_enum("Std.Net.SocketAddress")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = <SocketAddress as SocketAddressApi>::v4(<SocketAddressV4 as crate::derive::Inhabited>::default_value()))]
pub enum SocketAddress {
    V4 { addr: SocketAddressV4 },
    V6 { addr: SocketAddressV6 },
}

#[lean_obj::lean_struct("Std.Net.SocketAddressV4")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <SocketAddressV4 as SocketAddressV4Api>::mk(<IPv4Addr as crate::derive::Inhabited>::default_value(), 0u16))]
pub struct SocketAddressV4 {
    addr: IPv4Addr,
    port: u16,
}

#[lean_obj::lean_struct("Std.Net.SocketAddressV6")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <SocketAddressV6 as SocketAddressV6Api>::mk(<IPv6Addr as crate::derive::Inhabited>::default_value(), 0u16))]
pub struct SocketAddressV6 {
    addr: IPv6Addr,
    port: u16,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct IPAddr;
    pub struct IPv4Addr;
    pub struct IPv6Addr;
    pub struct InterfaceAddress;
    pub struct MACAddr;
    pub struct SocketAddress;
    pub struct SocketAddressV4;
    pub struct SocketAddressV6;
}
