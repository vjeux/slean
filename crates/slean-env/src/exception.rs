//! Lean/Exception.lean: `Exception.hasSyntheticSorry`.

use lean_types::lean::exception::{Exception, ExceptionView};

/// `Exception.hasSyntheticSorry ex`: an error whose message has a synthetic `sorry` (an error
/// already reported elsewhere).
pub fn has_synthetic_sorry(ex: Exception) -> bool {
    match ex.view() {
        ExceptionView::Error { msg, .. } => {
            slean_data::vocab::message::message_has_synthetic_sorry(msg.clone())
        }
        _ => false,
    }
}
