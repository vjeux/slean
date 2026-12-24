//! Port of Lake's `Lake.Toml.Data.DateTime` (`src/lake/Lake/Toml/Data/DateTime.lean`): TOML times
//! and date-times, their parsers and printing. The derived instances are the original's. Lake
//! code is not under a heartbeat budget.
//!
//! A `Time` holds `hour`, `minute`, `second`, `fracExponent`, `fracMantissa`; `DateTime`:
//! 0 `offsetDateTime date time offset?` (`Option (Bool × Time)`), 1 `localDateTime date time`,
//! 2 `localDate date`, 3 `localTime time`.

#![forbid(unsafe_code)]

use crate::util::version::decimal_nat;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::{BoxedApi, OptionApi, ProdApi};
use lean_types::{Boxed, Prod};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor").field(i)
}

fn nat(o: &Obj) -> &Nat {
    Nat::cast_ref(o)
}

fn time_obj(h: Nat, m: Nat, s: Nat, fe: Nat, fm: Nat) -> Obj {
    let f = [h, m, s, fe, fm].map(Nat::into_obj);
    Obj::new_ctor(0, f, 0).finish()
}

/// `Lake.Toml.Time.zero`: midnight.
#[lean_obj::lean_export("Lake.Toml.Time.zero", module = "Lake.Toml.Data.DateTime")]
pub fn time_zero() -> Obj {
    let z = || Nat::from_u64(0);
    time_obj(z(), z(), z(), z(), z())
}

/// `Time.ofValid?` on parsed numbers: hour ≤ 23, minute ≤ 59, second ≤ 60.
fn valid(h: &Nat, m: &Nat, s: &Nat) -> bool {
    let le = |n: &Nat, max: u64| n.to_u64().is_some_and(|v| v <= max);
    le(h, 23) && le(m, 59) && le(s, 60)
}

fn of_valid(h: Nat, m: Nat, s: Nat) -> Option<Obj> {
    valid(&h, &m, &s).then(|| time_obj(h, m, s, Nat::from_u64(0), Nat::from_u64(0)))
}

/// `Lake.Toml.Time.ofValid?`.
#[lean_obj::lean_export("Lake.Toml.Time.ofValid?")]
pub fn time_of_valid_q(h: Nat, m: Nat, s: Nat) -> LOption<Obj> {
    LOption::from_option(of_valid(h, m, s))
}

/// `Time.ofString?` of a string slice.
fn time_of_str(t: &str) -> Option<Obj> {
    let n = |s: &str| decimal_nat(s.as_bytes());
    match t.split(':').collect::<Vec<_>>().as_slice() {
        [h, m, s] => match s.split('.').collect::<Vec<_>>().as_slice() {
            [s, f] => {
                let time = of_valid(n(h)?, n(m)?, n(s)?)?;
                let mantissa = n(f)?;
                let c = time.ctor().expect("a Time");
                let [hh, mm, ss] = [0, 1, 2].map(|i| nat(c.field(i)).clone());
                // `f.positions.length - 1`: the slice's positions before its end, one per
                // character (spec 031 FR113: slean had the count itself, one too many).
                let exponent = Nat::from_u64(f.chars().count().saturating_sub(1) as u64);
                Some(time_obj(hh, mm, ss, exponent, mantissa))
            }
            [s] => of_valid(n(h)?, n(m)?, n(s)?),
            _ => None,
        },
        [h, m] => of_valid(n(h)?, n(m)?, Nat::from_u64(0)),
        _ => None,
    }
}

/// `Lake.Toml.Time.ofString?`.
#[lean_obj::lean_export("Lake.Toml.Time.ofString?")]
pub fn time_of_string_q(t: LString) -> LOption<Obj> {
    LOption::from_option(time_of_str(t.as_str()))
}

/// `zpad n len`: the number's digits, zero-padded on the left to `len`.
fn zpad(n: &Nat, len: usize) -> String {
    let digits = n.to_string();
    "0".repeat(len.saturating_sub(digits.len())) + &digits
}

fn time_string(t: &Obj) -> String {
    let [h, m, s, fe, fm] = [0, 1, 2, 3, 4].map(|i| nat(field(t, i)));
    let base = format!("{}:{}:{}", zpad(h, 2), zpad(m, 2), zpad(s, 2));
    if fm.is_zero() {
        base
    } else {
        let width = fe.saturating_usize();
        // `rpadAscii (zpad mantissa exponent) '0' 3`.
        format!("{base}.{:0<3}", zpad(fm, width))
    }
}

/// `Lake.Toml.Time.toString`: `HH:MM:SS`, then the fraction (at least 3 digits) when non-zero.
#[lean_obj::lean_export("Lake.Toml.Time.toString")]
pub fn time_to_string(t: Obj) -> LString {
    LString::new(&time_string(&t))
}

fn date_of_str(s: &str) -> Option<Obj> {
    crate::util::date::of_string_q(LString::new(s))
        .get()
        .cloned()
}

fn date_string(d: &Obj) -> String {
    crate::util::date::to_string_port(d.clone())
        .as_str()
        .to_string()
}

fn dt(tag: u8, fields: Vec<Obj>) -> Obj {
    match fields.len() {
        1 => {
            let [a]: [Obj; 1] = fields.try_into().expect("one field");
            Obj::new_ctor(tag, [a], 0).finish()
        }
        2 => {
            let [a, b]: [Obj; 2] = fields.try_into().expect("two fields");
            Obj::new_ctor(tag, [a, b], 0).finish()
        }
        _ => {
            let [a, b, c]: [Obj; 3] = fields.try_into().expect("three fields");
            Obj::new_ctor(tag, [a, b, c], 0).finish()
        }
    }
}

fn offset(neg: bool, t: Obj) -> Obj {
    LOption::some(Prod::<Boxed<bool>, Obj>::new(Boxed::new(neg), t).into_obj()).into_obj()
}

fn date_time_of_str(s: &str) -> Option<Obj> {
    let parts: Vec<&str> = s.split(|c| c == 'T' || c == 't' || c == ' ').collect();
    match parts.as_slice() {
        [d, t] => {
            let d = date_of_str(d)?;
            if t.ends_with('Z') || t.ends_with('z') {
                let time = time_of_str(&t[..t.len() - 1])?;
                Some(dt(0, vec![d, time, LOption::<Obj>::none().into_obj()]))
            } else if let [t, o] = t.split('+').collect::<Vec<_>>().as_slice() {
                let (time, o) = (time_of_str(t)?, time_of_str(o)?);
                Some(dt(0, vec![d, time, offset(false, o)]))
            } else if let [t, o] = t.split('-').collect::<Vec<_>>().as_slice() {
                let (time, o) = (time_of_str(t)?, time_of_str(o)?);
                Some(dt(0, vec![d, time, offset(true, o)]))
            } else {
                Some(dt(1, vec![d, time_of_str(t)?]))
            }
        }
        [x] => {
            if x.contains(':') {
                Some(dt(3, vec![time_of_str(x)?]))
            } else {
                Some(dt(2, vec![date_of_str(x)?]))
            }
        }
        _ => None,
    }
}

/// `Lake.Toml.DateTime.ofString?`.
#[lean_obj::lean_export("Lake.Toml.DateTime.ofString?")]
pub fn date_time_of_string_q(s: LString) -> LOption<Obj> {
    LOption::from_option(date_time_of_str(s.as_str()))
}

/// `Lake.Toml.DateTime.toString`.
#[lean_obj::lean_export("Lake.Toml.DateTime.toString")]
pub fn date_time_to_string(d: Obj) -> LString {
    let c = d.ctor().expect("a DateTime");
    let s = match c.tag() {
        0 => {
            let (date, time) = (date_string(c.field(0)), time_string(c.field(1)));
            match LOption::<Obj>::cast_ref(c.field(2)).get() {
                Some(p) => {
                    let p = Prod::<Boxed<bool>, Obj>::cast_ref(p);
                    let o = p.snd();
                    let (h, m) = (zpad(nat(field(o, 0)), 2), zpad(nat(field(o, 1)), 2));
                    let sign = if p.fst().get() { '-' } else { '+' };
                    format!("{date}T{time}{sign}{h}:{m}")
                }
                None => format!("{date}T{time}Z"),
            }
        }
        1 => format!("{}T{}", date_string(c.field(0)), time_string(c.field(1))),
        2 => date_string(c.field(0)),
        _ => time_string(c.field(0)),
    };
    LString::new(&s)
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn date_time_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_DateTime_toString" / 1;
    pap fn time_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_Time_toString" / 1;
    pap fn coe_date_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_instCoeDateDateTime___lam__0" / 1;
    pap fn coe_time_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_instCoeTimeDateTime___lam__0" / 1;
}

/// `Lake.Toml.DateTime.instToString`: `⟨DateTime.toString⟩`.
#[lean_obj::lean_export("Lake.Toml.DateTime.instToString", module = "Lake.Toml.Data.DateTime")]
pub fn date_time_inst_to_string() -> Obj {
    date_time_to_string_pap().into_obj()
}

/// `Lake.Toml.Time.instToString`: `⟨Time.toString⟩`.
#[lean_obj::lean_export("Lake.Toml.Time.instToString", module = "Lake.Toml.Data.DateTime")]
pub fn time_inst_to_string() -> Obj {
    time_to_string_pap().into_obj()
}

/// `Lake.Toml.instCoeDateDateTime`: `⟨DateTime.localDate⟩`.
#[lean_obj::lean_export("Lake.Toml.instCoeDateDateTime", module = "Lake.Toml.Data.DateTime")]
pub fn inst_coe_date_date_time() -> Obj {
    coe_date_pap().into_obj()
}

/// `Lake.Toml.instCoeTimeDateTime`: `⟨DateTime.localTime⟩`.
#[lean_obj::lean_export("Lake.Toml.instCoeTimeDateTime", module = "Lake.Toml.Data.DateTime")]
pub fn inst_coe_time_date_time() -> Obj {
    coe_time_pap().into_obj()
}

/// `Lake.Toml.instInhabitedTime.default` and `Lake.Toml.instInhabitedTime`: the derived
/// `⟨0, 0, 0, 0, 0⟩`; also `Lake.Toml.Time.instOfNat` (`⟨Time.zero⟩`, the same time).
#[lean_obj::lean_export("Lake.Toml.Time.instOfNat", module = "Lake.Toml.Data.DateTime")]
pub fn inst_inhabited_time() -> Obj {
    time_zero()
}

/// `Lake.Toml.instInhabitedDateTime.default` and `Lake.Toml.instInhabitedDateTime`: the
/// derived `.offsetDateTime default default none`.
pub fn inst_inhabited_date_time() -> Obj {
    Obj::new_ctor(
        0,
        [
            crate::util::date::inst_inhabited_default(),
            time_zero(),
            Obj::boxed(0),
        ],
        0,
    )
    .finish()
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// `Lake.Toml.instCoeDateDateTime._lam_0`: `DateTime.localDate`.
#[lean_obj::lean_export("Lake.Toml.instCoeDateDateTime._lam_0")]
pub fn inst_coe_date_date_time_lam_0(d: Obj) -> Obj {
    Obj::new_ctor(2, [d], 0).finish()
}

/// `Lake.Toml.instCoeTimeDateTime._lam_0`: `DateTime.localTime`.
#[lean_obj::lean_export("Lake.Toml.instCoeTimeDateTime._lam_0")]
pub fn inst_coe_time_date_time_lam_0(t: Obj) -> Obj {
    Obj::new_ctor(3, [t], 0).finish()
}
