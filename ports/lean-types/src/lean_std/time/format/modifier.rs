//! Lean module `Std.Time.Format.Modifier`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Std.Time.DayPeriod")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::lean_std::time::format::modifier::DayPeriod::Am)]
pub enum DayPeriod {
    Am,
    Pm,
    Noon,
    Midnight,
}

#[lean_obj::lean_enum("Std.Time.ExtendedDayPeriod")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::lean_std::time::format::modifier::ExtendedDayPeriod::Midnight)]
pub enum ExtendedDayPeriod {
    Midnight,
    Night,
    Morning,
    Noon,
    Afternoon,
    Evening,
}

#[lean_obj::lean_enum("Std.Time.Fraction")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <Fraction as FractionApi>::nano())]
pub enum Fraction {
    Nano,
    Truncated { digits: lean_obj::Nat },
}

#[lean_obj::lean_enum("Std.Time.Modifier")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <Modifier as ModifierApi>::g(<Text as crate::derive::Inhabited>::default_value()))]
pub enum Modifier {
    #[lean("G")]
    G {
        #[lean(scalar = u8)]
        presentation: Text,
    },
    U {
        presentation: Year,
    },
    Y {
        presentation: Year,
    },
    #[lean("D")]
    D {
        presentation: Number,
    },
    #[lean("M")]
    M {
        presentation: crate::init::core::Sum<Number, crate::Boxed<Text>>,
    },
    #[lean("L")]
    L {
        presentation: crate::init::core::Sum<Number, crate::Boxed<Text>>,
    },
    #[lean("d", fn = d_6)]
    D6 {
        presentation: Number,
    },
    #[lean("Q")]
    Q {
        presentation: crate::init::core::Sum<Number, crate::Boxed<Text>>,
    },
    #[lean("q", fn = q_8)]
    Q8 {
        presentation: crate::init::core::Sum<Number, crate::Boxed<Text>>,
    },
    #[lean("Y", fn = y_9)]
    Y9 {
        presentation: Year,
    },
    W {
        presentation: Number,
    },
    #[lean("W", fn = w_11)]
    W11 {
        presentation: Number,
    },
    #[lean("E")]
    E {
        #[lean(scalar = u8)]
        presentation: Text,
    },
    #[lean("e", fn = e_13)]
    E13 {
        presentation: crate::init::core::Sum<Number, crate::Boxed<Text>>,
    },
    C {
        presentation: crate::init::core::Sum<Number, crate::Boxed<Text>>,
    },
    #[lean("F")]
    F {
        presentation: Number,
    },
    A {
        #[lean(scalar = u8)]
        presentation: Text,
    },
    B {
        #[lean(scalar = u8)]
        presentation: Text,
    },
    #[lean("B", fn = b_18)]
    B18 {
        #[lean(scalar = u8)]
        presentation: Text,
    },
    H {
        presentation: Number,
    },
    #[lean("K")]
    K {
        presentation: Number,
    },
    #[lean("k", fn = k_21)]
    K21 {
        presentation: Number,
    },
    #[lean("H", fn = h_22)]
    H22 {
        presentation: Number,
    },
    #[lean("m", fn = m_23)]
    M23 {
        presentation: Number,
    },
    S {
        presentation: Number,
    },
    #[lean("S", fn = s_25)]
    S25 {
        presentation: Fraction,
    },
    #[lean("A", fn = a_26)]
    A26 {
        presentation: Number,
    },
    N {
        presentation: Number,
    },
    #[lean("N", fn = n_28)]
    N28 {
        presentation: Number,
    },
    #[lean("V")]
    V {
        #[lean(scalar = u8)]
        presentation: ZoneId,
    },
    Z {
        #[lean(scalar = u8)]
        presentation: ZoneName,
    },
    #[lean("v", fn = v_31)]
    V31 {
        #[lean(scalar = u8)]
        presentation: ZoneName,
    },
    #[lean("O")]
    O {
        #[lean(scalar = u8)]
        presentation: OffsetO,
    },
    #[lean("X")]
    X {
        #[lean(scalar = u8)]
        presentation: OffsetX,
    },
    #[lean("x", fn = x_34)]
    X34 {
        #[lean(scalar = u8)]
        presentation: OffsetX,
    },
    #[lean("Z", fn = z_35)]
    Z35 {
        #[lean(scalar = u8)]
        presentation: OffsetZ,
    },
}

#[lean_obj::lean_struct("Std.Time.Number", trivial)]
#[derive(LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr))]
#[lean(default = <Number as NumberApi>::mk(lean_obj::Nat::from_u64(0)))]
pub struct Number {
    padding: lean_obj::Nat,
}

#[lean_obj::lean_enum("Std.Time.OffsetO")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::lean_std::time::format::modifier::OffsetO::Short)]
pub enum OffsetO {
    Short,
    Full,
}

#[lean_obj::lean_enum("Std.Time.OffsetX")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::lean_std::time::format::modifier::OffsetX::Hour)]
pub enum OffsetX {
    Hour,
    HourMinute,
    HourMinuteColon,
    HourMinuteSecond,
    HourMinuteSecondColon,
}

#[lean_obj::lean_enum("Std.Time.OffsetZ")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::lean_std::time::format::modifier::OffsetZ::HourMinute)]
pub enum OffsetZ {
    HourMinute,
    Full,
    HourMinuteSecondColon,
}

#[lean_obj::lean_enum("Std.Time.Text")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::lean_std::time::format::modifier::Text::Short)]
pub enum Text {
    Short,
    Full,
    Narrow,
    TwoLetterShort,
}

#[lean_obj::lean_enum("Std.Time.Year")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <Year as YearApi>::any())]
pub enum Year {
    Any,
    TwoDigit,
    FourDigit,
    Extended { num: lean_obj::Nat },
}

#[lean_obj::lean_enum("Std.Time.ZoneId")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::lean_std::time::format::modifier::ZoneId::Unknown)]
pub enum ZoneId {
    Unknown,
    Short,
    Full,
}

#[lean_obj::lean_enum("Std.Time.ZoneName")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::lean_std::time::format::modifier::ZoneName::Short)]
pub enum ZoneName {
    Short,
    Full,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Fraction;
    pub struct Modifier;
    pub struct Number;
    pub struct Year;
}
