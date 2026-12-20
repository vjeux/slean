//! Lean's `Init` and `Std` in Rust (spec 002 FR29, DEC-14). vjeux, Dec 14: "build the full zero-C
//! compiler. This is the whole point of the project." slean links no Lean-generated C at the end:
//! `cargo build --release -p slean-cli` builds the whole toolchain, with no `libInit.a`, no
//! `libStd.a` and no `SLEAN_INTERNAL_LINK_ARGS`.
//!
//! # How a port plugs in
//!
//! As every other port: a declaration's Rust function carries `#[lean_obj::lean_export("D", ..)]`,
//! which defines its C entry (`l_…`), so the IR interpreter binds to the Rust function (spec 016
//! FR67). Each module the crate swaps has its initializer in the crate's `lean_module_init!` table
//! (`module_init.rs`, checked against the IR by `cargo xtask abi-verify`). Callers in Rust then
//! call the port directly, in the same batch.
//!
//! # Layout: one lane per module, disjoint files
//!
//! Five lanes port in parallel, each in its own module, so no two lanes touch one file:
//!
//! | Module | Lane | Lean modules |
//! |---|---|---|
//! | [`system`] | runtime | `Init.System.*`, `Init.Dynamic`, `Std.Internal.*`, `Std.Sync.*`, `Std.Time.*` |
//! | [`core_data`] | frontend | `Init.Prelude`, `Init.Core`, `Init.Meta.*`, Init's containers, strings and formatting, `Std.Data.*` |
//! | [`arith`] | perf-kernel | `Init.Data.{Nat,Int,Fin,UInt,SInt,BitVec,Rat,Float}.*` |
//! | [`tactics`] | tactics | `Init.Tactics`, `Init.Omega.*`, `Init.Grind.*`, `Init.Simproc*`, `Std.Tactic.Do.*` |
//! | [`sat`] | perf-sat | `Std.Sat.*`, `Std.Tactic.BVDecide.*` (but the two modules slean-sat-lean swaps) |
//! | [`builtins`] | elaborator core | builtin attributes' registrations, `initialize_Init`, `initialize_Std` |
//!
//! Inside a lane's module, one Rust file per Lean module at the path of its lean-types module
//! (`lean_types::lean_std::sat::aig::cnf` → `sat/lean_std/sat/aig/cnf.rs`), one function per
//! declaration, named as in Lean (snake case) and citing its Lean source. A module whose functions
//! two lanes need is ported by the lane its prefix names above; a module is swapped by one crate
//! only.
//!
//! # What not to port by hand
//!
//! - **Derived instances** (spec 016): a lean-types item's `#[derive(Lean..)]` defines them,
//!   and the crate instantiates them with a `derived ::lean_types::…` line of its `lean_ports!`
//!   table.
//! - **Instance closed terms and instance builders** (`instHashableName`, `Name.instBEq`, ...):
//!   never as a Rust closure (`Closure::from_fn`, an external object). Reachable from Init's
//!   environment, such an object keeps `lean` from saving its import image ("external objects
//!   cannot be compacted"), so every run imports again (the gate's startup check, +70% on
//!   frontend's first batch). The closed ones are their modules' `lean_consts` constants (spec 016
//!   FR70), partial applications of their lambdas' symbols. Check: `SLEAN_DEBUG=image-sync
//!   SLEAN_LOG=image=/tmp/img.log lean empty.lean` logs a save, then a hit on the next run.
//! - **No `.ir`** (spec 002 FR30, DEC-15): every Init and Std declaration Rust reaches is ported to
//!   Rust here; nothing of Lean's compiled `.ir` stands in for it, linked or resolved at run time.
//!
//! # Dependencies
//!
//! Only the layer below every crate that calls `Init` and `Std` (lean-obj, lean-types,
//! lean-containers, slean-rt, slean-leanobj, slean-hash): slean-data, slean-core,
//! slean-meta and the rest call slean-init, so it depends on none of them. A Rust twin of an Init
//! function living in one of those crates moves down here.

#![forbid(unsafe_code)]

pub mod derive_rt;

pub mod arith;
pub mod builtins;
pub mod core_data;
pub mod sat;
pub mod system;
pub mod tactics;

pub mod lean_globals;
pub mod module_init;
/// spec 002 FR29: the initializers of the modules pure Rust needs none of, each running its imports'
/// (generated with gen/noop-initializers.txt by `cargo xtask abi-gen --module-init`).
mod noop_chains;

/// The C entries of the ports: a reference from code the binary runs keeps them linked.
pub fn entry_points() -> Vec<*const ()> {
    module_init::entry_points()
}

// spec 016: the lines of this crate's port list that name no function of its own.
lean_obj::lean_ports! {
    module "Std.Internal.Order.Basic";
    module "Std.Internal.Order.FrameClosure";
    module "Std.Internal.Order.Heyting";
    module "Std.Internal.Parsec";
    module "Std.Internal.UV.System";
    module "Std.Sync.Basic";
    module "Std.Sync.CancellationToken";
    module "Std.Sync.Broadcast";
    module "Std.Time";
    module "Std.Time.Date.Unit.Basic";
    module "Std.Time.Date.Unit.Weekday";
    module "Std.Time.Date.ValidDate";
    module "Std.Time.Duration";
    module "Std.Time.Format.Modifier";
    module "Std.Time.Internal";
    module "Std.Time.Notation.Spec";
    module "Std.Time.Time";
    module "Std.Time.Zoned";
    module "Std.Time.Zoned.Database.Basic";
    module "Std.Time.Zoned.RecurringRule";
    module "Std.Time.Zoned.TimeZone";
    module "Std.Internal.Order.OfProp";
    module "Std.Internal.Order.PredTrans";
    module "Std.Internal.Order.PreservesSup";
    module "Std.Time.Date";
    module "Std.Time.DateTime";
    module "Std.Time.Format.DateFormat";
    module "Std.Time.Internal.Bounded";
    module "Std.Time.Internal.UnitVal";
    module "Std.Time.Notation";
    module "Std.Time.Time.Basic";
    module "Std.Time.Time.HourMarker";
    module "Std.Time.Time.PlainTime";
    module "Std.Time.Zoned.Database";
    module "Std.Time.Zoned.Database.PosixTz";
    module "Std.Time.Zoned.Database.TzIf";
    module "Std.Internal.Order.Lemmas";
    module "Std.Internal.Order.Product";
    module "Std.Time.DateTime.PlainDateTime";
    module "Std.Time.Time.Unit.Basic";
    module "Std.Time.Zoned.Database.TZdb";
    module "Std.Internal.Order.Prop";
    module "Init.Data.String.Length";
    module "Init.Notation";
    module "Init.GrindInstances.Ring.Int";
    module "Std.WP.Tactic";
    module "Init.NotationExtra";
    module "Init.Data.BitVec.Bootstrap";
    module "Init.Data.Float";
    module "Init.Data.Float.Model.Format.Valid";
    module "Init.Data.Float.Model.Unpacked.Operations";
    module "Init.Data.Float.Model.Unpacked.Pack.Lemmas";
    module "Init.Data.Int.DivMod";
    module "Init.Data.Int.DivMod.Bootstrap";
    module "Init.Data.Int.Lemmas";
    module "Init.Data.Int.LemmasAux";
    module "Init.Data.Int.Order";
    module "Init.Data.Int.Pow";
    module "Init.Data.Nat.Bitwise";
    module "Init.Data.Nat.Bitwise.Lemmas";
    module "Init.Data.Nat.Compare";
    module "Init.Data.Nat.Log2";
    module "Init.Data.Nat.Order";
    module "Init.Data.Nat.PowMod";
    module "Init.Data.Nat.Power2.Lemmas";
    module "Init.Data.Nat.Simproc";
    module "Init.Data.Rat";
    module "Init.Data.SInt.IntToBitVec";
    module "Init.Data.SInt.Lemmas";
    module "Init.Data.UInt.IntToBitVec";
    module "Init.Data.UInt.Lemmas";
    module "Init.Data.UInt.Log2";
    module "Init.Data.Fin.Bitwise";
    module "Init.Data.Float.Model";
    module "Init.Data.Int.DivMod.Pow";
    module "Init.Data.Nat.Div.Lemmas";
    module "Init.Data.Nat.MinMax";
    module "Init.Data.SInt.Bitwise";
    module "Init.Data.UInt.Bitwise";
    module "Init.Grind";
    module "Init.Grind.Annotated";
    module "Init.Grind.Attr";
    module "Init.Grind.Cases";
    module "Init.Grind.Config";
    module "Init.Grind.Ext";
    module "Init.Grind.FieldNormNum";
    module "Init.Grind.Homo";
    module "Init.Grind.Homo.BitVec";
    module "Init.Grind.Homo.Extra";
    module "Init.Grind.Homo.Fin";
    module "Init.Grind.Homo.ISize";
    module "Init.Grind.Homo.Int16";
    module "Init.Grind.Homo.Int32";
    module "Init.Grind.Homo.Int64";
    module "Init.Grind.Homo.Int8";
    module "Init.Grind.Homo.UInt16";
    module "Init.Grind.Homo.UInt32";
    module "Init.Grind.Homo.UInt64";
    module "Init.Grind.Homo.UInt8";
    module "Init.Grind.Homo.USize";
    module "Init.Grind.Injective";
    module "Init.Grind.Interactive";
    module "Init.Grind.Lemmas";
    module "Init.Grind.Lint";
    module "Init.Grind.Module";
    module "Init.Grind.Module.Basic";
    module "Init.Grind.Module.Envelope";
    module "Init.Grind.Module.OfNatModule";
    module "Init.Grind.Norm";
    module "Init.Grind.Order";
    module "Init.Grind.Ordered";
    module "Init.Grind.Ordered.Field";
    module "Init.Grind.Ordered.Int";
    module "Init.Grind.Ordered.Module";
    module "Init.Grind.Ordered.Order";
    module "Init.Grind.Ordered.Rat";
    module "Init.Grind.Ordered.Ring";
    module "Init.Grind.PP";
    module "Init.Grind.Propagator";
    module "Init.Grind.Ring";
    module "Init.Grind.Ring.Basic";
    module "Init.Grind.Ring.Envelope";
    module "Init.Grind.Ring.Field";
    module "Init.Grind.Ring.IntSolver";
    module "Init.Grind.Ring.OfScientific";
    module "Init.Grind.Tactics";
    module "Init.Grind.ToInt";
    module "Init.Grind.Util";
    module "Init.Omega";
    module "Init.Omega.Int";
    module "Init.Omega.Logic";
    module "Init.Conv";
    module "Init.Simproc";
    module "Init.Tactics";
    module "Init.TacticsExtra";
    module "Std.Tactic.Do";
    module "Std.Tactic.Do.ProofMode";
    module "Init";
    module "Std";
    owns "Init.Data.String.Hashable";
    owns "Init.GrindInstances.Ring.Int";
    owns "Std.WP.Tactic";
    owns "Init.Data.Float.Float";
    owns "Init.Data.Float.Float32";
    owns "Init.Conv";
    owns "Init.TacticsExtra";
    owns "Init.Data.Range.Polymorphic.SInt";
    owns "Init.Data.Range.Polymorphic.UInt";
    owns "Std.Tactic.BVDecide.LRAT.Internal.Assignment";
    derived ::lean_types::init::core::{"NonScalar", "PNonScalar"} in "Init.Core";
    derived ::lean_types::init::data::ac::{"Lean.Data.AC.Expr"} in "Init.Data.AC";
    derived ::lean_types::init::data::dyadic::basic::{"Dyadic"} in "Init.Data.Dyadic.Basic";
    derived ::lean_types::init::data::float::model::unpacked::sign::{"Float.Model.UnpackedFloat.Sign"} in "Init.Data.Float.Model.Unpacked.Sign";
    derived ::lean_types::init::data::format::basic::{"Std.Format", "Std.Format.FlattenAllowability", "Std.Format.FlattenBehavior", "_private.Init.Data.Format.Basic.0.Std.Format.SpaceResult"} in "Init.Data.Format.Basic";
    derived ::lean_types::init::data::int::linear::{"Int.Internal.Linear.Expr", "Int.Internal.Linear.Poly"} in "Init.Data.Int.Linear";
    derived ::lean_types::init::data::nat::extended_gcd::{"Nat.ExtendedGcdResult"} in "Init.Data.Nat.ExtendedGcd";
    derived ::lean_types::init::data::nat::internal::linear::{"Nat.Internal.Linear.Expr", "Nat.Internal.Linear.PolyCnstr"} in "Init.Data.Nat.Internal.Linear";
    derived ::lean_types::init::data::nat::internal::som::{"Nat.Internal.SOM.Expr"} in "Init.Data.Nat.Internal.SOM";
    derived ::lean_types::init::data::ord::basic::{"Ordering"} in "Init.Data.Ord.Basic";
    derived ::lean_types::init::data::rat::basic::{"Rat"} in "Init.Data.Rat.Basic";
    derived ::lean_types::init::data::string::iterate::{"String.Slice.ByteIterator", "String.Slice.PosIterator", "String.Slice.RevPosIterator"} in "Init.Data.String.Iterate";
    derived ::lean_types::init::grind::ac::{"Lean.Grind.AC.Expr", "Lean.Grind.AC.Seq"} in "Init.Grind.AC";
    derived ::lean_types::init::grind::config::{"Lean.Grind.Config"} in "Init.Grind.Config";
    derived ::lean_types::init::grind::ordered::linarith::{"Lean.Grind.Linarith.Expr", "Lean.Grind.Linarith.Poly"} in "Init.Grind.Ordered.Linarith";
    derived ::lean_types::init::grind::ring::comm_solver::{"Lean.Grind.CommRing.Expr", "Lean.Grind.CommRing.Mon", "Lean.Grind.CommRing.Poly", "Lean.Grind.CommRing.Power"} in "Init.Grind.Ring.CommSolver";
    derived ::lean_types::init::grind::ring::field_solver::{"Lean.Grind.CommRing.PolyQ"} in "Init.Grind.Ring.FieldSolver";
    derived ::lean_types::init::meta_types::{"Lean.Meta.DSimp.Config", "Lean.Meta.EtaStructMode", "Lean.Meta.Occurrences", "Lean.Meta.Simp.Config", "Lean.Meta.TransparencyMode", "Lean.NameGenerator"} in "Init.MetaTypes";
    derived ::lean_types::init::omega::constraint::{"Lean.Omega.Constraint"} in "Init.Omega.Constraint";
    derived ::lean_types::init::omega::linear_combo::{"Lean.Omega.LinearCombo"} in "Init.Omega.LinearCombo";
    derived ::lean_types::init::prelude::{"String.Pos.Raw"} in "Init.Data.String.Hashable";
    derived ::lean_types::init::prelude::{"Lean.TSyntax"} in "Init.Meta.Defs";
    derived ::lean_types::init::prelude::{"Bool", "Lean.Macro.State"} in "Init.Prelude";
    derived ::lean_types::init::r#try::{"Lean.Try.Config"} in "Init.Try";
    derived ::lean_types::init::system::file_path::{"System.FilePath"} in "Init.System.FilePath";
    derived ::lean_types::init::system::io::{"IO.FS.DirEntry", "IO.FS.FileType", "IO.FS.Metadata", "IO.FS.SystemTime", "IO.TaskState"} in "Init.System.IO";
    derived ::lean_types::lean_std::http::data::method::{"Std.Http.Method"} in "Std.Http.Data.Method";
    derived ::lean_types::lean_std::http::protocol::h1::input::{"Std.Http.Protocol.H1.LineKind", "Std.Http.Protocol.H1.LineScan", "Std.Http.Protocol.H1.LineScan.Phase"} in "Std.Http.Protocol.H1.Input";
    derived ::lean_types::lean_std::http::protocol::h1::writer::{"Std.Http.Protocol.H1.Writer.State", "Std.Http.Protocol.H1.Writer.BodyState", "Std.Http.Protocol.H1.Writer.Framing"} in "Std.Http.Protocol.H1.Writer";
    derived ::lean_types::lean_std::internal::parsec::basic::{"Std.Internal.Parsec.Error"} in "Std.Internal.Parsec.Basic";
    derived ::lean_types::lean_std::internal::uv::system::{"Std.Internal.UV.System.CPUInfo", "Std.Internal.UV.System.CPUTimes", "Std.Internal.UV.System.GroupInfo", "Std.Internal.UV.System.PasswdInfo", "Std.Internal.UV.System.RUsage", "Std.Internal.UV.System.UnameInfo"} in "Std.Internal.UV.System";
    derived ::lean_types::lean_std::internal::sat::aig::basic::{"Std.Internal.Sat.AIG.Decl", "Std.Internal.Sat.AIG.Fanin"} in "Std.Internal.Sat.AIG.Basic";
    derived ::lean_types::lean_std::sync::broadcast::{"Std.Broadcast.Error"} in "Std.Sync.Broadcast";
    derived ::lean_types::lean_std::sync::cancellation_token::{"Std.CancellationReason"} in "Std.Sync.CancellationToken";
    derived ::lean_types::lean_std::sync::channel::{"Std.CloseableChannel.Error"} in "Std.Sync.Channel";
    derived ::lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{"Std.Tactic.BVDecide.BVBinOp", "Std.Tactic.BVDecide.BVBinPred", "Std.Tactic.BVDecide.BVExpr.PackedBitVec", "Std.Tactic.BVDecide.BVUnOp"} in "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic";
    derived ::lean_types::lean_std::tactic::r#do::syntax::{"Lean.Parser.Tactic.MCasesPat", "Lean.Parser.Tactic.MRefinePat"} in "Std.Tactic.Do.Syntax";
    derived ::lean_types::lean_std::time::date::plain_date::{"Std.Time.PlainDate"} in "Std.Time.Date.PlainDate";
    derived ::lean_types::lean_std::time::date::unit::weekday::{"Std.Time.Weekday"} in "Std.Time.Date.Unit.Weekday";
    derived ::lean_types::lean_std::time::date::unit::year::{"Std.Time.Year.Era"} in "Std.Time.Date.Unit.Year";
    derived ::lean_types::lean_std::time::date_time::plain_date_time::{"Std.Time.PlainDateTime"} in "Std.Time.DateTime.PlainDateTime";
    derived ::lean_types::lean_std::time::date_time::timestamp::{"Std.Time.Timestamp"} in "Std.Time.DateTime.Timestamp";
    derived ::lean_types::lean_std::time::date_time::wall_time::{"Std.Time.WallTime"} in "Std.Time.DateTime.WallTime";
    derived ::lean_types::lean_std::time::duration::{"Std.Time.Duration"} in "Std.Time.Duration";
    derived ::lean_types::lean_std::time::format::basic::{"Std.Time.FormatPart"} in "Std.Time.Format.Basic";
    derived ::lean_types::lean_std::time::format::date_format::{"Std.Time.DayPeriodSymbols"} in "Std.Time.Format.DateFormat";
    derived ::lean_types::lean_std::time::format::modifier::{"Std.Time.DayPeriod", "Std.Time.ExtendedDayPeriod", "Std.Time.Fraction", "Std.Time.Modifier", "Std.Time.Number", "Std.Time.OffsetO", "Std.Time.OffsetX", "Std.Time.OffsetZ", "Std.Time.Text", "Std.Time.Year", "Std.Time.ZoneId", "Std.Time.ZoneName"} in "Std.Time.Format.Modifier";
    derived ::lean_types::lean_std::time::internal::unit_val::{"Std.Time.Internal.UnitVal"} in "Std.Time.Internal.UnitVal";
    derived ::lean_types::lean_std::time::time::hour_marker::{"Std.Time.HourMarker"} in "Std.Time.Time.HourMarker";
    derived ::lean_types::lean_std::time::time::plain_time::{"Std.Time.PlainTime"} in "Std.Time.Time.PlainTime";
    derived ::lean_types::lean_std::time::zoned::database::t_zdb::{"Std.Time.Database.TZdb.TZSpec"} in "Std.Time.Zoned.Database.TZdb";
    derived ::lean_types::lean_std::time::zoned::database::tz_if::{"Std.Time.TimeZone.TZif.Header", "Std.Time.TimeZone.TZif.LeapSecond", "Std.Time.TimeZone.TZif.LocalTimeType", "Std.Time.TimeZone.TZif.TZif", "Std.Time.TimeZone.TZif.TZifV1", "Std.Time.TimeZone.TZif.TZifV2"} in "Std.Time.Zoned.Database.TzIf";
    derived ::lean_types::lean_std::time::zoned::recurring_rule::{"Std.Time.TimeZone.DaylightSavingRule", "Std.Time.TimeZone.RecurringRule", "Std.Time.TimeZone.TransitionRule", "Std.Time.TimeZone.TransitionSpec"} in "Std.Time.Zoned.RecurringRule";
    derived ::lean_types::lean_std::time::zoned::time_zone::{"Std.Time.TimeZone", "Std.Time.TimeZone.Offset"} in "Std.Time.Zoned.TimeZone";
    derived ::lean_types::lean_std::time::zoned::zone_rules::{"Std.Time.TimeZone.LocalTimeType", "Std.Time.TimeZone.StdWall", "Std.Time.TimeZone.Transition", "Std.Time.TimeZone.UTLocal", "Std.Time.TimeZone.ZoneRules"} in "Std.Time.Zoned.ZoneRules";
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "derived.rs"]
pub mod derived;
