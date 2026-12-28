//! Lean/Data/Markdown/Parser.lean: the parser's entry points, over its submodules.

use lean_types::lean::data::markdown::block::BlockApi;
pub mod block;
pub mod block_zipper;
pub mod children;
pub mod cursor;
pub mod emphasis;
pub mod html;
pub mod inline;
pub mod link_syntax;
pub mod ref_def;

use lean_obj::{LArray, LString, Nat};
use lean_types::init::data::string::defs::Slice;
use lean_types::lean::data::markdown::block::{Block, Raw, RawView};
use lean_types::lean::data::markdown::inline::{ExternalRef, LinkLabel, RefTarget};
use lean_types::lean_std::data::hash_map::basic::HashMap;

/// `parseInlinesInBlock refs block extensions`: the inline content of a block of the first pass
/// parsed, `refs` the document's link reference definitions (CommonMark's second pass);
/// `extensions` is `Extensions`, represented by its field `latexMath`.
#[lean_obj::lean_export("Lean.Markdown.parseInlinesInBlock", boxed)]
pub fn parse_inlines_in_block(
    s: Slice,
    refs: HashMap<LinkLabel, RefTarget>,
    block: Raw,
    extensions: bool,
) -> Block {
    let inlines = |content: &lean_types::lean::data::markdown::inline_source::InlineSource| {
        inline::parse_inlines(
            s.clone(),
            refs.clone().into_obj(),
            content.clone(),
            extensions,
        )
    };
    let all = |blocks: &LArray<Raw>| {
        let v: Vec<Block> = blocks
            .iter()
            .map(|b| parse_inlines_in_block(s.clone(), refs.clone(), b.clone(), extensions))
            .collect();
        LArray::from_vec(v)
    };
    match block.view() {
        RawView::Paragraph { content } => Block::paragraph(inlines(content)),
        RawView::AtxHeading {
            level,
            hashes,
            content,
            close_hashes_q,
        } => Block::atx_heading(
            level.clone(),
            hashes.clone(),
            inlines(content),
            close_hashes_q.clone(),
        ),
        RawView::SetextHeading {
            level,
            content,
            underline,
        } => Block::setext_heading(level.clone(), inlines(content), underline.clone()),
        RawView::FencedCode {
            info,
            open_fence,
            close_fence_q,
            lines,
        } => Block::fenced_code(
            info.clone(),
            open_fence.clone(),
            close_fence_q.clone(),
            lines.clone(),
        ),
        RawView::IndentedCode { lines } => Block::indented_code(lines.clone()),
        RawView::Html { lines } => Block::html(lines.clone()),
        RawView::Blockquote { markers, children } => {
            Block::blockquote(markers.clone(), all(children))
        }
        RawView::List { kind, tight, items } => Block::list(kind.clone(), tight, all(items)),
        RawView::ListItem { marker, children } => Block::list_item(marker.clone(), all(children)),
        RawView::LinkRefDef { m } => Block::link_ref_def(m.clone()),
        RawView::ThematicBreak { line } => Block::thematic_break(line.clone()),
        RawView::_Phantom(never, _) => match never {},
    }
}

/// `parseDocument s indent extensions externalRefs`: `s` as a Markdown document, up to `indent`
/// leading spaces of each line skipped: its blocks, then their inline content against the
/// document's and `externalRefs`' reference definitions.
#[lean_obj::lean_export("Lean.Markdown.parseDocument", boxed)]
pub fn parse_document(
    s: Slice,
    indent: &Nat,
    extensions: bool,
    external_refs: &HashMap<LString, ExternalRef>,
) -> LArray<Block> {
    let blocks = block::parse_blocks(&s, indent);
    let refs = block::build_ref_table(&s, &blocks, external_refs);
    let v: Vec<Block> = blocks
        .iter()
        .map(|b| parse_inlines_in_block(s.clone(), refs.clone(), b.clone(), extensions))
        .collect();
    LArray::from_vec(v)
}
