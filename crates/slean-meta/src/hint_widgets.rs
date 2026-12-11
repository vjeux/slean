//! Port of Lean v4.36.0's `Lean.Meta.Hint` widget modules (`src/Lean/Meta/Hint.lean`, Copyright
//! (c) 2025 Lean FRO, LLC, Apache 2.0): `textInsertionWidget` and `tryThisDiffWidget`, each a
//! `Widget.Module` of its JavaScript and that text's hash (`javascriptHash := hash javascript`,
//! which Lean computes when compiling the module: the constants below are its compiled values).

#![forbid(unsafe_code)]

use lean_obj::{LString, LeanLazy, Obj};

/// `{ javascript, javascriptHash }` (one object field, the hash a `UInt64` scalar).
fn widget_module(javascript: &str, javascript_hash: u64) -> Obj {
    Obj::new_ctor(0, [lean_obj::Value::into_obj(LString::new(javascript))], 8)
        .u64(0, javascript_hash)
        .finish()
}

/// `Lean.Meta.Hint.textInsertionWidget`.
pub fn text_insertion_widget() -> Obj {
    static G: LeanLazy<Obj> =
        LeanLazy::new(|| widget_module(TEXT_INSERTION_JS, 0xC3B6_AFBC_0D80_7567));
    G.get().clone()
}

/// `Lean.Meta.Hint.tryThisDiffWidget`.
pub fn try_this_diff_widget() -> Obj {
    static G: LeanLazy<Obj> =
        LeanLazy::new(|| widget_module(TRY_THIS_DIFF_JS, 0x5DA0_43ED_7F67_C5B7));
    G.get().clone()
}

const TEXT_INSERTION_JS: &str = r#"
import * as React from 'react';
import { EditorContext, EnvPosContext } from '@leanprover/infoview';

const e = React.createElement;
export default function ({ range, suggestion, acceptSuggestionProps }) {
  const pos = React.useContext(EnvPosContext)
  const editorConnection = React.useContext(EditorContext)
  function onClick() {
    editorConnection.api.applyEdit({
      changes: { [pos.uri]: [{ range, newText: suggestion }] }
    })
  }

  if (acceptSuggestionProps.kind === 'text') {
    return e('span', {
        onClick,
        title: acceptSuggestionProps.hoverText,
        className: 'link pointer dim font-code',
        style: { color: 'var(--vscode-textLink-foreground)' }
      },
      acceptSuggestionProps.linkText)
  } else if (acceptSuggestionProps.kind === 'icon') {
    if (acceptSuggestionProps.gaps) {
      const icon = e('span', {
        className: `codicon codicon-${acceptSuggestionProps.codiconName}`,
        style: {
          verticalAlign: 'sub',
          fontSize: 'var(--vscode-editor-font-size)'
        }
      })
      return e('span', {
        onClick,
        title: acceptSuggestionProps.hoverText,
        className: `link pointer dim font-code`,
        style: { color: 'var(--vscode-textLink-foreground)' }
      }, ' ', icon, ' ')
    } else {
      return e('span', {
        onClick,
        title: acceptSuggestionProps.hoverText,
        className: `link pointer dim font-code codicon codicon-${acceptSuggestionProps.codiconName}`,
        style: {
          color: 'var(--vscode-textLink-foreground)',
          verticalAlign: 'sub',
          fontSize: 'var(--vscode-editor-font-size)'
        }
      })
    }

  }
  throw new Error('Unexpected `acceptSuggestionProps` kind: ' + acceptSuggestionProps.kind)
}"#;

const TRY_THIS_DIFF_JS: &str = r#"
import * as React from 'react';
import { EditorContext, EnvPosContext } from '@leanprover/infoview';

const e = React.createElement;
export default function ({ diff, range, suggestion }) {
  const pos = React.useContext(EnvPosContext)
  const editorConnection = React.useContext(EditorContext)
  const insStyle = {
    style: { color: 'var(--vscode-textLink-foreground)' }
  }
  const delStyle = {
    style: { color: 'var(--vscode-editorError-foreground)', textDecoration: 'line-through' }
  }
  const defStyle = {
    style: { color: 'var(--vscode-editor-foreground)' }
  }
  function onClick() {
    editorConnection.api.applyEdit({
      changes: { [pos.uri]: [{ range, newText: suggestion }] }
    })
  }

  const spans = diff.map (comp =>
    comp.type === 'deletion' ? e('span', delStyle, comp.text) :
    comp.type === 'insertion' ? e('span', insStyle, comp.text) :
      e('span', defStyle, comp.text)
  )
  const fullDiff = e('span',
    { onClick,
      title: 'Apply suggestion',
      className: 'link pointer dim font-code',
      style: { display: 'inline-block', verticalAlign: 'text-top' } },
    spans)
  return fullDiff
}"#;
