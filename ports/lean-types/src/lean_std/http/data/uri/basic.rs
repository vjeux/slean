//! Lean module `Std.Http.Data.URI.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Std.Http.RequestTarget")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = <RequestTarget as RequestTargetApi>::origin_form(<Path as crate::derive::Inhabited>::default_value(), <crate::Option<lean_obj::LArray<crate::Prod<crate::lean_std::http::data::uri::encoding::EncodedQueryString, crate::Option<crate::lean_std::http::data::uri::encoding::EncodedQueryString>>>> as crate::OptionApi<_>>::none()))]
pub enum RequestTarget {
    OriginForm {
        path: Path,
        query: crate::Option<
            lean_obj::LArray<
                crate::Prod<
                    crate::lean_std::http::data::uri::encoding::EncodedQueryString,
                    crate::Option<crate::lean_std::http::data::uri::encoding::EncodedQueryString>,
                >,
            >,
        >,
    },
    AbsoluteForm {
        uri: URI,
    },
    AuthorityForm {
        authority: Authority,
    },
    AsteriskForm,
}

#[lean_obj::lean_struct("Std.Http.URI")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <URI as URIApi>::mk(<crate::init::prelude::Subtype<lean_obj::LString, lean_obj::Obj> as crate::init::prelude::SubtypeApi<lean_obj::LString, lean_obj::Obj>>::mk(lean_obj::LString::new("http")), <crate::Option<Authority> as crate::OptionApi<_>>::none(), <Path as crate::derive::Inhabited>::default_value(), <crate::Option<lean_obj::LArray<crate::Prod<crate::lean_std::http::data::uri::encoding::EncodedQueryString, crate::Option<crate::lean_std::http::data::uri::encoding::EncodedQueryString>>>> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none()))]
pub struct URI {
    scheme: crate::init::prelude::Subtype<lean_obj::LString, lean_obj::Obj>,
    authority: crate::Option<Authority>,
    path: Path,
    query: crate::Option<
        lean_obj::LArray<
            crate::Prod<
                crate::lean_std::http::data::uri::encoding::EncodedQueryString,
                crate::Option<crate::lean_std::http::data::uri::encoding::EncodedQueryString>,
            >,
        >,
    >,
    fragment: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Std.Http.URI.Authority")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Authority as AuthorityApi>::mk(<crate::Option<UserInfo> as crate::OptionApi<_>>::none(), <Host as crate::derive::Inhabited>::default_value(), <Port as PortApi>::omitted()))]
pub struct Authority {
    user_info: crate::Option<UserInfo>,
    host: Host,
    port: Port,
}

#[lean_obj::lean_struct("Std.Http.URI.Builder")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Builder as BuilderApi>::mk(<crate::Option<crate::init::prelude::Subtype<lean_obj::LString, lean_obj::Obj>> as crate::OptionApi<_>>::none(), <crate::Option<UserInfo> as crate::OptionApi<_>>::none(), <crate::Option<Host> as crate::OptionApi<_>>::none(), <Port as PortApi>::omitted(), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none()))]
pub struct Builder {
    scheme: crate::Option<crate::init::prelude::Subtype<lean_obj::LString, lean_obj::Obj>>,
    user_info: crate::Option<UserInfo>,
    host: crate::Option<Host>,
    port: Port,
    path_segments: lean_obj::LArray<lean_obj::LString>,
    query: lean_obj::LArray<crate::Prod<lean_obj::LString, crate::Option<lean_obj::LString>>>,
    fragment: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_enum("Std.Http.URI.Host")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = <Host as HostApi>::ipv4(<crate::lean_std::net::addr::IPv4Addr as crate::derive::Inhabited>::default_value()))]
pub enum Host {
    Name {
        name: crate::init::prelude::Subtype<lean_obj::LString, lean_obj::Obj>,
    },
    Ipv4 {
        ipv4: crate::lean_std::net::addr::IPv4Addr,
    },
    Ipv6 {
        ipv6: crate::lean_std::net::addr::IPv6Addr,
    },
    Empty,
}

#[lean_obj::lean_struct("Std.Http.URI.Origin")]
pub struct Origin {
    scheme: crate::init::prelude::Subtype<lean_obj::LString, lean_obj::Obj>,
    host: Host,
    port: u16,
}

#[lean_obj::lean_struct("Std.Http.URI.Path")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Path as PathApi>::mk(<lean_obj::LArray<crate::lean_std::http::data::uri::encoding::EncodedString>>::new(), false))]
pub struct Path {
    segments: lean_obj::LArray<crate::lean_std::http::data::uri::encoding::EncodedString>,
    absolute: bool,
}

#[lean_obj::lean_enum("Std.Http.URI.Port")]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(skip(Repr), skip(Inhabited), skip(DecidableEq), skip(Elim))]
#[lean(default = <Port as PortApi>::omitted())]
pub enum Port {
    Omitted,
    Empty,
    Value { port: u16 },
}

#[lean_obj::lean_struct("Std.Http.URI.RelativeRef")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <RelativeRef as RelativeRefApi>::mk(<crate::Option<Authority> as crate::OptionApi<_>>::none(), <Path as crate::derive::Inhabited>::default_value(), <crate::Option<lean_obj::LArray<crate::Prod<crate::lean_std::http::data::uri::encoding::EncodedQueryString, crate::Option<crate::lean_std::http::data::uri::encoding::EncodedQueryString>>>> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none()))]
pub struct RelativeRef {
    authority: crate::Option<Authority>,
    path: Path,
    query: crate::Option<
        lean_obj::LArray<
            crate::Prod<
                crate::lean_std::http::data::uri::encoding::EncodedQueryString,
                crate::Option<crate::lean_std::http::data::uri::encoding::EncodedQueryString>,
            >,
        >,
    >,
    fragment: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Std.Http.URI.UserInfo")]
pub struct UserInfo {
    username: crate::lean_std::http::data::uri::encoding::EncodedString,
    password: crate::Option<crate::lean_std::http::data::uri::encoding::EncodedString>,
}

#[lean_obj::lean_enum("Std.Http.URIReference")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = <URIReference as URIReferenceApi>::absolute(<URI as crate::derive::Inhabited>::default_value()))]
pub enum URIReference {
    Absolute { uri: URI },
    Relative { r#ref: RelativeRef },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RequestTarget;
    pub struct URI;
    pub struct Authority;
    pub struct Builder;
    pub struct Host;
    pub struct Origin;
    pub struct Path;
    pub struct Port;
    pub struct RelativeRef;
    pub struct UserInfo;
    pub struct URIReference;
}
