//! Port of Lean v4.36.0's `src/Lean/Language/Util.lean` (Copyright Lean FRO, Apache 2.0):
//! `SnapshotTree.trace`, the snapshot tree as nested trace nodes (`trace.Elab.snapshotTree`),
//! waiting synchronously on every child. Module handed to meta-match by frontend (Dec 11).

use crate::core::rt::message::{format_text, of_format, of_text_string};
use crate::core::rt::trace::{default_trace_result, trace, with_trace_node};
use lean_obj::{LString, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::lean::core_m::{ColdApi, ContextApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::language::basic::{
    DiagnosticsApi, ReportingRange, ReportingRangeApi, ReportingRangeView, SnapshotApi,
    SnapshotTaskApi, SnapshotTree, SnapshotTreeApi,
};
use lean_types::lean::syntax::RangeApi;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type CoreResult<T> = Result<T, Exception>;

static ELAB_SNAPSHOT_TREE: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| crate::elab::options::name_of(&["Elab", "snapshotTree"]));
static ELAB_INFO: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| crate::elab::options::name_of(&["Elab", "info"]));

fn text(s: &str) -> Format {
    format_text(LString::new(s))
}

fn append(a: Format, b: Format) -> Format {
    Format::append(a, b)
}

/// `format pos` (`Position.instToFormat`): `⟨line, column⟩`.
fn format_position(p: lean_types::lean::data::position::Position) -> Format {
    Format::from_obj(crate::data::data::position::insts::lambdas::to_format_lam_0(p.into_obj()))
}

/// `SnapshotTree.trace s`: `go .skip s`.
pub fn snapshot_tree_trace(m: &mut CoreM<'_>, s: SnapshotTree) -> CoreResult<()> {
    trace_go(m, <ReportingRange as ReportingRangeApi>::skip(), s)
}

/// `SnapshotTree.trace.go range? s`: the node's description (with its reporting range and its
/// messages) as a trace node around its children's, then its info tree under `Elab.info`.
pub fn trace_go(m: &mut CoreM<'_>, range: ReportingRange, s: SnapshotTree) -> CoreResult<()> {
    let file = m.ctx().to_cold().file_map().clone();
    let element = s.element().clone();
    let mut desc = text(element.desc().as_str());
    desc = match range.view() {
        ReportingRangeView::Some { range } => {
            crate::env::raw_fields::wrote_its_line();
            let start = crate::data::data::position::to_position(file.clone(), range.start());
            let stop = crate::data::data::position::to_position(file, range.stop());
            let r = append(
                append(
                    append(format_position(start), text("-")),
                    format_position(stop),
                ),
                text(" "),
            );
            append(desc, r)
        }
        ReportingRangeView::Inherit => append(desc, text("<range inherited> ")),
        _ => append(desc, text("<no range> ")),
    };
    let msgs: Vec<LString> = crate::data::vocab::message::to_list(element.diagnostics().msg_log())
        .iter()
        .map(|msg| crate::data::vocab::message_format::message_to_string_full(msg.clone(), false))
        .collect();
    let msgs = lean_types::List::from_vec(msgs);
    desc = append(
        desc,
        slean_init::core_data::init::data::format::basic::prefix_join(
            ::lean_obj::retype(
                slean_init::lean_globals::init::data::format::basic::INST_TO_FORMAT_STRING
                    .get()
                    .clone(),
            ),
            text("\n• "),
            ::lean_obj::retype(msgs),
        ),
    );
    let children = s.children().clone();
    with_trace_node(
        m,
        ELAB_SNAPSHOT_TREE.get(),
        default_trace_result,
        |_, _| Ok(of_format(desc)),
        |m| {
            for c in children.iter() {
                let r = c.reporting_range().clone();
                let t = SnapshotTree::from_obj(crate::elab::language::basic::get(Value::from_obj(
                    c.clone().into_obj(),
                )));
                trace_go(m, r, t)?;
            }
            if let Some(t) = element.info_tree_q().get() {
                // `trace[Elab.info] (← t.format)`: the format is computed whether or not the
                // class is traced (the `←` is lifted out of the `trace` macro).
                let f = match crate::elab::info_tree::main::info_tree_format(
                    t.clone(),
                    lean_types::Option::none(),
                ) {
                    Ok(f) => f,
                    Err(e) => {
                        // `MonadLift IO CoreM`: the error's string at the current reference.
                        let r = m.ctx().r#ref().clone();
                        let s = slean_init::system::init::system::io_error::to_string(e);
                        return Err(Exception::error(r, of_text_string(s)));
                    }
                };
                trace(m, ELAB_INFO.get(), || of_format(f))?;
            }
            Ok(())
        },
        true,
        "",
    )
}

/// The entries at their compiled signatures.
pub mod entries {
    use super::*;

    /// `SnapshotTree.trace s`.
    #[lean_obj::lean_export("Lean.Language.SnapshotTree.trace", boxed)]
    pub fn trace(m: &mut CoreM<'_>, s: SnapshotTree) -> CoreResult<()> {
        super::snapshot_tree_trace(m, s)
    }
    /// `SnapshotTree.trace.go range? s`.
    #[lean_obj::lean_export(
        "_private.Lean.Language.Util.0.Lean.Language.SnapshotTree.trace.go",
        boxed
    )]
    pub fn trace_go(m: &mut CoreM<'_>, range: ReportingRange, s: SnapshotTree) -> CoreResult<()> {
        super::trace_go(m, range, s)
    }
}
