// Chapter plates. draw returns the marks inside the book's 480-unit-wide SVG.
// All labels, including code fragments, go through the parent's text helper.
{
  const mid = (p, x, y, str, style = 'small') => p.text(x, y, str, style, 'middle');
  function tile(p, x, y, w, h, str, face = 'shape', type = 'mono') {
    return p.rect(x, y, w, h, face) + mid(p, x + w / 2, y + h / 2 + 5, str, type);
  }

  // slean-term/node.rs: ExprNode::{d,hf}; slean-kernel/nbe/{eval,mod}.rs: trim.
  bookPlate('closure', {
    height: 210,
    modes: [
      { name: 'Trim the capture', steps: [
        ['Find the reads', 'Inside a + c, c is the nearest binder (slot 0) and a is two binders away (slot 2). Joining their bits gives the body mask 101 in binary.'],
        ['Cross the binder for c', 'The caller will supply c, so shift 101 one place right. The domain Nat needs no slots: the mask for the lambda is 10.'],
        ['Save a without saving b', 'The evaluator keeps a and puts a placeholder in b’s slot. Sliding a into slot 0 would change what the body reads.'],
        ['Apply the closure', 'Push the new argument c in front of the saved frame. Slots 0 and 2 now supply c and a; the body never asks for slot 1.']
      ] },
      { name: 'When the mask is unknown', steps: [
        ['Run out of inline bits', 'An inline mask has 32 bits, but only slots 0 through 30 fit. A read of slot 31 makes field d hold all ones for “unknown,” not a set of slots to keep.'],
        ['Look inside the term', 'The worker can recover support that fits through slot 62 by inspecting children and remembering the result. Here the wider mask has just bit 31 set.'],
        ['Meet an open let', 'A let needs its fourth payload field for its body ID, so it has no inline mask. The worker can still combine the type, value and shifted body masks rather than guessing.'],
        ['Keep what cannot be ruled out', 'For a term that needs slot 63, even the wider mask cannot answer. The closure keeps the original environment; unknown never licenses dropping an argument.']
      ] }
    ],
    draw(p, s, m) {
      let g = p.text(18, 21, 'ExprNode', 'mono') + p.text(462, 21, '24 bytes · six 4-byte words', 'small', 'end');
      const fields = ['header', 'a', 'b', 'c', m && s === 2 ? 'd: body ID' : 'd: mask', 'hash/flags'];
      fields.forEach((f, i) => { g += tile(p, 18 + i * 74, 30, 74, 31, f, i === 4 ? 'on' : 'shape', 'small'); });
      g += p.text(18, 80, 'header: kind (1 B), bits (1 B), loose range (2 B)', 'hint');
      if (m === 0) {
        const rows = [
          ['a + c', '100 OR 001 = 101', ['c', 'b', 'a'], [0, 2]],
          ['fun c => a + c', '101 >> 1 = 10', ['b', 'a'], [1]],
          ['saved frame', 'mask = 10', ['·', 'a'], [1]],
          ['body at c', 'reads = 101', ['c', '·', 'a'], [0, 2]]
        ];
        const [term, bits, names, active] = rows[s];
        g += p.text(18, 112, term, 'mono') + p.text(462, 112, bits, 'mono', 'end');
        names.forEach((v, i) => {
          const x = 18 + 108 * i;
          g += mid(p, x + 50, 141, 'slot ' + i, 'hint') + tile(p, x, 150, 100, 29, v, active.includes(i) ? 'on' : 'ghost');
        });
        return g + p.text(18, 201, ['Inside the body: nearest binder first.', 'Outside c: b and a have moved one slot nearer.', 'The dot occupies a slot but keeps no argument alive.', 'The index for a still lands on a.'][s], 'small');
      }
      const example = [
        ['reads #31', '0xffffffff', 'inline mask unknown'],
        ['reads #31', 'bit 31', 'worker’s wider mask'],
        ['open let', 'body ID', 'inspect its three children'],
        ['reads #63', 'unknown', 'keep the whole frame']
      ][s];
      g += p.text(18, 110, example[0], 'mono') + p.arrow(113, 106, 142, 106, 'accent') + tile(p, 148, 89, 105, 32, example[1], 'on') + p.text(267, 109, example[2], 'small');
      if (s === 2) {
        ['type', 'value', 'body >> 1'].forEach((v, i) => { g += tile(p, 18 + 151 * i, 144, 137, 30, v); });
        return g + p.text(18, 199, 'Combine the three sets of reads; the let binds one slot.', 'small');
      }
      const blocks = s === 3 ? ['0', '1', '…', '62', '63'] : ['0', '1', '…', '30', '31'];
      blocks.forEach((t, i) => { g += tile(p, 18 + 90 * i, 144, 84, 30, t, s === 3 || (i === 4 && s === 1) ? 'on' : 'ghost'); });
      return g + p.text(18, 199, ['Slot numbers, not a list of proven reads.', 'Keep slot 31; nearer unused slots become placeholders.', '', 'No slots are replaced when support is still unknown.'][s], 'small');
    }
  });

  // nbe_threads::nbe_backward_steal_forgets_later_constants. The safe mode
  // changes just the body of early; it is a comparison, not a second test run.
  bookPlate('workers', {
    height: 216,
    modes: [
      { name: 'Safe backward steal', steps: [
        ['Split the work', 'Worker A has the slow first slice; B has the quick second slice. They read the same frozen terms but keep separate values and type comparisons.'],
        ['Learn a type at 604', 'At 604, late is in scope, so B can remember its type. To limit misses in the processor’s L3 cache, B normally starts a fresh evaluation session once its values or local expressions exceed 262,144.'],
        ['Take work from A', 'B finishes its slice and takes the back half of A’s remaining work. In this comparison, change just the earlier theorem: early uses t, not late.'],
        ['Keep the session', 'At 602, both T and t come from earlier declarations. B is below its previous high-water mark, but nothing in this theorem requires discarding the session.'],
        ['Check with the earlier scope', 'B checks early against T and can accept this declaration. Keeping cached work does not bring late into scope at 602.']
      ] },
      { name: 'Forward reference', steps: [
        ['Split the same work', 'In the two-worker regression, A starts with declarations 0–602 and B with 603–1205. Scheduling can move work, not a name’s place in the file.'],
        ['Learn a legal fact', 'B checks use at 604, where late from 603 is visible. Its private session can now answer a type question about late without looking the name up again.'],
        ['Steal an earlier theorem', 'After finishing the quick slice, B steals work that includes early at 602. This time its body really does refer forward to late.'],
        ['Reset before checking', '602 is below B’s high-water mark and the body names declaration 603. B resets both its evaluation checker and its reference checker so neither can reuse the later answer.'],
        ['Look up late at 602', 'The fresh lookup cannot see declaration 603 from 602. B rejects early even though the same name was legal when B checked use.']
      ] }
    ],
    draw(p, s, m) {
      const active = s === 0 ? -1 : s === 1 ? 2 : 0;
      let g = p.text(18, 21, 'File order →', 'label') + p.text(460, 21, m ? 'early : T := late' : 'early : T := t', 'mono', 'end');
      ['602  early', '603  late', '604  use'].forEach((v, i) => { g += tile(p, 18 + 151 * i, 30, 140, 32, v, i === active ? 'on' : 'shape'); });
      if (s === 1) g += p.arrow(390, 69, 245, 69, 'accent');
      if (m && s >= 2) g += p.arrow(87, 69, 234, 69, s === 4 ? 'dash' : 'accent');
      g += p.text(18, 94, 'A', 'mono') + p.text(18, 127, 'B', 'mono');
      const lane = (y, w, text, on) => tile(p, 45, y, w, 27, text, on ? 'on' : 'shape', 'small');
      g += lane(75, s < 2 ? 202 : 159, s < 2 ? '0…602  ·  slow slice' : 'still checking its half', false);
      if (s >= 2) g += p.path('M211 88 H234 V117', 'dash') + p.arrow(234, 117, 256, 117, 'accent');
      g += lane(108, s < 2 ? 251 : 159, s === 0 ? '603…1205  ·  quick slice' : s === 1 ? 'at 604:  use : T := late' : 'finished quick slice', s === 1);
      if (s >= 2) g += tile(p, 262, 103, 199, 34, '602: early := ' + (m ? 'late' : 't'), 'on');
      g += p.line(18, 148, 462, 148) + p.text(18, 174, 'B’s session', 'small');
      const notes = s === 0 ? ['empty', 'The workers share terms, not private answers.'] : s === 1 ? ['late : T', 'Visible at 604; cache entry belongs to B.'] : s === 2 ? ['late : T', 'New task, same worker: the cache came along.'] : m ? [s === 3 ? 'RESET  →  empty' : 'late not found', s === 3 ? 'Both checkers forget facts learned under the later scope.' : '603 is outside the visibility limit. Reject early.'] : ['late : T  (unused)', s === 3 ? 'No forward name in early: no scope reset needed.' : 't is visible and has type T. Accept early.'];
      g += tile(p, 120, 153, 214, 32, notes[0], s >= 3 ? 'on' : 'shape');
      return g + p.text(18, 207, notes[1], 'small');
    }
  });

  // InferBorrow decides parameter ownership, not runtime exclusivity. The
  // heap below follows the nonempty bumpHead branch of chapter 7.
  bookPlate('borrow', {
    height: 212,
    modes: [
      { name: 'One owner', steps: [
        ['Read the head', 'bumpHead takes the first cell of [4, 9]. Borrow inference lets bump read its head without taking ownership of that head.'],
        ['Test the cell, not the head', 'The compiler spotted that another cons cell of the same layout is needed. At run time the reuse branch tests whether anyone else owns this input cell.'],
        ['Compute before writing', 'With just one owner, bump can read 4 and return 5. The old head is released; the tail already occupies the right field.'],
        ['Return the same cell', 'Install 5 in field 0 of the original cons. The result is [5, 9], with neither a new cons nor a rewrite of the tail field.']
      ] },
      { name: 'A live alias', steps: [
        ['Keep x as well', 'In (bumpHead x, x), both the call and x need the original cons. The borrow annotation on bump’s head parameter stays the same.'],
        ['Test finds a second owner', 'This time the cell is shared. Overwriting its head would change what the caller sees through x, so the in-place branch is unavailable.'],
        ['Keep the fields alive', 'The shared branch retains the projected head and tail before releasing the call’s reference to the cell. It borrows 4 for bump, gets 5, then releases that head reference.'],
        ['Return a different cell', 'A fresh cons holds 5 and the retained tail. The result and x share [9], but x still starts with 4.']
      ] }
    ],
    draw(p, s, m) {
      let g = p.text(18, 22, 'bumpHead [4, 9]', 'mono') + p.text(462, 22, 'bump reads a borrowed Nat', 'hint', 'end');
      const cons = (x, y, value, changed, name) => mid(p, x + 56, y - 8, name, 'small') + tile(p, x, y, 48, 33, value, changed ? 'on' : 'shape') + tile(p, x + 48, y, 64, 33, 'tail');
      g += cons(165, 63, s === 3 && !m ? '5' : '4', s === 3 && !m, 'original cons');
      g += tile(p, 367, 63, 93, 33, '[9]') + p.arrow(277, 80, 363, 80, 'wire');
      const owner = (label, y, toY, style) => p.text(18, y + 5, label, 'mono') + p.arrow(93, y, 160, toY, style);
      if (!m || s < 2) g += owner(!m && s === 3 ? 'result' : 'call', m ? 62 : 80, m ? 72 : 80, 'accent');
      if (m) g += owner('x', s < 2 ? 101 : 80, s < 2 ? 89 : 80, 'wire');
      if (s === 0) {
        g += p.arrow(188, 100, 188, 131, 'accent') + tile(p, 116, 137, 145, 31, 'bump @&head', 'on');
        return g + p.text(18, 198, 'A borrow permits a read, not an overwrite.', 'small');
      }
      if (s === 1) {
        g += p.line(165, 100, 165, 123) + tile(p, 110, 127, 216, 36, m ? 'shared: keep original' : 'exclusive: may reuse', 'on');
        return g + p.text(18, 198, m ? 'Both arrows must still be able to read [4, 9].' : 'No other owner can observe a change to this cons.', 'small');
      }
      if (s === 2) {
        g += tile(p, 18, 135, 104, 31, 'head = 4') + p.arrow(125, 150, 154, 150, 'accent') + tile(p, 160, 135, 100, 31, 'bump', 'on') + p.arrow(264, 150, 293, 150, 'accent') + tile(p, 298, 135, 104, 31, 'new = 5', 'on');
        return g + p.text(18, 198, m ? 'x keeps the old cons; the new result still needs a cell.' : 'The old field can now be replaced.', 'small');
      }
      if (m) {
        g += cons(165, 143, '5', true, 'new cons') + owner('result', 159, 159, 'accent') + p.path('M277 159 H326 V111 H413', 'accent') + p.arrow(413, 111, 413, 100, 'accent');
        return g + p.text(18, 201, 'Two heads, one tail: ([5, 9], [4, 9]).', 'small');
      }
      return g + p.arrow(189, 143, 189, 100, 'accent') + mid(p, 189, 164, 'only write: field 0', 'small') + p.text(18, 201, 'The result points to the original allocation.', 'small');
    }
  });

  // code::Compiler::slot, interp::jit_threshold, jit::{compile_hot,aot},
  // impure::emit_c::emit_c and the build planner's check_supported.
  bookPlate('backends', {
    height: 204,
    modes: [
      { name: 'Bytecode', steps: [
        ['Start with compiler IR', 'Suppose bump has no native implementation available. Stock Lean’s C++ interpreter executes compiler IR; slean first translates it to in-memory bytecode.'],
        ['Number the slots', 'slean turns variables x₁, x₂ and x₃ into frame slots 0, 1 and 2. For bump 0, the parameter slot holds zero and the literal instruction supplies one.'],
        ['Dispatch and return', 'The interpreter dispatches the addition and returns slot 2, which holds 1. An interpreted caller can call native code for an operation without compiling its own body.']
      ] },
      { name: 'Cranelift JIT', steps: [
        ['Run before compiling', 'Without a ready native entry, bump can start in the interpreter. Calls count toward a threshold, as do loop iterations implemented as self tail calls.'],
        ['Reach the threshold', 'Suppose repeated calls take bump from 4,095 interpreted runs to 4,096, the default threshold. Cranelift can now compile the eligible hot body and callees that have already run.'],
        ['Call the native body', 'Later calls in this process can enter the compiled code through a compatible entry point. Cold callees can still run in the interpreter; the result of bump 0 is still 1.']
      ] },
      { name: 'Cranelift AOT', steps: [
        ['Compile before the run', 'Cranelift turns the module’s compiler IR into an object file during the build. It does not need to wait for a single call of bump.'],
        ['Link a reusable library', 'The linker combines module objects into a shared library. A new process can use that machine code without paying to compile bump again.'],
        ['Match code to the import', 'The loader checks that the compiled code matches the imported IR. A matching overlay can supply an edit; without current code, the interpreter can run the IR instead.']
      ] },
      { name: 'C / clang plugin', steps: [
        ['Take the other branch', 'The C emitter reads impure LCNF directly and writes module C. It does not translate slean’s bytecode or ask Cranelift for C source.'],
        ['Link the foreign code', 'clang compiles the generated C, and the linker can include a library’s own foreign object files. Compiling a Lean caller alone would not supply those implementations.'],
        ['Load the plugin', 'The process loads the shared library and runs the required module initialization. The spec permits pure Lean precompilation without clang; the build planner does not yet cover every such library.']
      ] }
    ],
    draw(p, s, m) {
      let g = tile(p, 18, 14, 114, 31, 'impure LCNF', 'shape', 'small') + p.arrow(135, 29, 166, 29, 'accent') + tile(p, 172, 14, 116, 31, m === 3 ? 'C emitter' : 'compiler IR', 'on', 'small');
      const stage = (i) => s === i ? 'on' : 'shape';
      if (m === 0) {
        g += p.text(18, 77, 'bump 0', 'mono') + p.text(462, 77, 'one call frame', 'small', 'end');
        ['x₁  ·  slot 0', 'x₂  ·  slot 1', 'x₃  ·  slot 2'].forEach((v, i) => {
          const x = 18 + 151 * i;
          g += mid(p, x + 70, 105, v, 'small') + tile(p, x, 114, 140, 34, s === 0 ? '—' : i === 0 ? '0' : i === 1 || s === 2 ? '1' : '—', s === 1 && i < 2 || s === 2 && i === 2 ? 'on' : 'shape');
        });
        return g + p.text(18, 184, ['Compiler variables have not been assigned to a frame yet.', 'arg → slot 0; literal 1 → slot 1', 'slot 2 := Nat.add(slot 0, slot 1); return slot 2'][s], s === 2 ? 'mono' : 'small');
      }
      if (m === 1) {
        g += p.text(18, 76, 'Interpreted runs of bump', 'label') + p.line(27, 112, 317, 112) + p.line(317, 98, 317, 127, 'accent');
        const pos = s === 0 ? 34 : 317;
        g += p.circle(pos, 112, 6, 'on') + mid(p, 33, 151, 'first', 'hint') + mid(p, 317, 151, '4,096', 'mono');
        if (s > 0) g += p.arrow(328, 112, 358, 112, 'accent') + tile(p, 363, 95, 100, 33, s === 1 ? 'compile' : 'native', 'on');
        return g + p.text(18, 185, ['One evaluation need not pay for compilation.', 'The threshold counts executions, not source lines.', 'Compiled for this process, not saved as a module library.'][s], 'small');
      }
      if (m === 2) {
        g += p.text(18, 76, 'Build', 'label') + tile(p, 87, 55, 108, 32, 'Counter.o', stage(0)) + p.arrow(200, 71, 235, 71) + tile(p, 241, 55, 180, 32, 'package library', stage(1));
        g += p.line(18, 107, 462, 107, 'dash') + p.text(18, 144, 'Import', 'label') + tile(p, 87, 123, 162, 32, 'IR hash matches?', stage(2));
        if (s === 2) g += p.arrow(254, 139, 284, 139, 'accent') + tile(p, 290, 123, 148, 32, 'native call', 'on');
        return g + p.text(18, 185, ['One native object per compiled module.', 'The build and the eventual call may be in different processes.', 'Changed IR needs a matching overlay or a fallback to IR.'][s], 'small');
      }
      g += tile(p, 18, 80, 118, 32, 'Counter.c', stage(0)) + p.arrow(140, 96, 188, 96, s === 1 ? 'accent' : 'wire') + tile(p, 194, 80, 115, 32, 'Counter.o', stage(1));
      g += tile(p, 194, 126, 115, 29, 'foreign.o', s === 1 ? 'on' : 'ghost') + p.path('M309 141 H327 V96', 'wire') + p.arrow(311, 96, 347, 96, s === 2 ? 'accent' : 'wire') + tile(p, 352, 80, 110, 32, 'plugin.so', stage(2));
      return g + p.text(18, 185, ['C source is a sibling of the IR route, not its output.', 'Generated code and foreign code meet at link time.', 'A loadable plugin, not the stock IR interpreter.'][s], 'small');
    }
  });

  // slean-olean-abi::{reader,validate,valid_cache}; slean-db::{values,native};
  // slean-env/native_slean.rs. File identity validation is not proof checking.
  bookPlate('store', {
    height: 212,
    modes: [
      { name: 'CompactedRegion', steps: [
        ['Save a region', 'Stock .olean keeps objects together and stores pointer words at a chosen logical base. Two fields that share a child name the same place, not two copies.'],
        ['Map or relocate', 'At the preferred address the stored pointers already line up. If the region lands elsewhere, references must be fixed for the actual base of each target region.'],
        ['Check before use', 'Stock pointer-shaped input carries a trust assumption. For module data, slean’s compatibility reader checks layouts and allowed object starts before use rather than trusting a successful mapping.']
      ] },
      { name: 'Pointer-free store', steps: [
        ['Number the graph', 'The value store gives children numbers before their parents. Two parents can refer to child 0 even on machines that would place that child at different addresses.'],
        ['Send columns, not memory', 'Lengths and formulas, body bytes, and child references travel in separate columns; the module table locates the roots. The distribution profile compresses the non-reference columns, while refs have their own coding.'],
        ['Rebuild checked objects', 'The decoder checks lengths, reference ranges and fields it must derive from children before reconstructing module parts. A malformed store is refused; a valid layout does not certify a proof.']
      ] },
      { name: 'Local region cache', steps: [
        ['Miss on this machine', 'The native reader looks up the module by its content ID. On a miss it decodes the store; with caching disabled or unwritable it can load from memory instead.'],
        ['Keep a disposable copy', 'The reader can cache reconstructed region files locally, outside the project. The completion marker records a finished write; only a separate authenticated validation record can vouch for the file identity and policy.'],
        ['Map a warm entry', 'Later workers map the same local files, so the operating system can share clean pages. A changed file cannot reuse its old validation record.'],
        ['Evict without losing the module', 'Deleting the local entry costs another decode, not another build. This mapping is not the transport format, and native-only use across every tool is still a design goal.']
      ] }
    ],
    draw(p, s, m) {
      if (m === 0) {
        let g = p.text(18, 24, 'Region address space', 'label') + p.text(462, 24, 'schematic objects', 'hint', 'end');
        // Shift the whole allocation, not just the address printed on a field.
        const d = s === 1 ? 38 : 0;
        if (d) g += p.line(18, 50, 18, 115, 'dash') + p.arrow(22, 85, 50, 85, 'accent');
        g += p.rect(18 + d, 52, 399, 62, 'ghost');
        g += tile(p, 29 + d, 65, 88, 34, 'child', s === 2 ? 'on' : 'shape') + tile(p, 155 + d, 65, 94, 34, 'parent A') + tile(p, 310 + d, 65, 94, 34, 'parent B');
        g += p.path(`M${202+d} 101 V134 H${82+d}`, 'wire') + p.arrow(82 + d, 134, 82 + d, 101, 'wire') + p.path(`M${357+d} 101 V155 H${60+d}`, 'accent') + p.arrow(60 + d, 155, 60 + d, 101, 'accent');
        g += p.text(18 + d, 47, d ? 'actual base' : 'base', 'hint');
        return g + p.text(18, 193, ['Both pointer words stand for base + child offset.', 'Relocated: both words must still reach the same child.', 'Check each target as an object start before following it.'][s], 'small');
      }
      if (m === 1) {
        let g = p.text(18, 24, 'A graph that can travel', 'label');
        const pos = [24, 174, 324];
        ['#0  child', '#1  → #0', '#2  → #0'].forEach((v, i) => { g += tile(p, pos[i], 45, 132, 35, v, s === 0 ? 'on' : 'shape'); });
        g += p.line(18, 102, 462, 102, 'dash');
        ['lens', 'bodies', 'refs'].forEach((v, i) => {
          const x = pos[i];
          g += tile(p, x, 119, 132, 32, v, s === 1 ? 'on' : 'shape') + mid(p, x + 66, 172, ['length + formula', 'layout + data', 'ordered children'][i], 'small');
        });
        if (s === 2) g += p.arrow(390, 115, 390, 85, 'accent');
        return g + p.text(18, 201, ['An ID is not an address.', 'A separate module table says which objects are roots.', 'Check the columns together, then reconstruct the graph.'][s], 'small');
      }
      let g = p.text(18, 23, 'Portable artifact', 'small') + p.text(180, 23, 'This machine only', 'small') + p.line(154, 13, 154, 181, 'dash');
      g += tile(p, 18, 86, 118, 39, '.slean', s === 0 || s === 3 ? 'on' : 'shape');
      g += tile(p, 176, 81, 126, 48, s === 0 ? 'cache miss' : s === 3 ? 'evicted' : 'region files', s === 1 ? 'on' : s === 2 ? 'shape' : 'ghost', 'small');
      if (s !== 2) g += p.arrow(136, 105, 173, 105, s === 3 ? 'dash' : 'accent');
      if (s === 2) {
        g += tile(p, 360, 49, 101, 33, 'worker A', 'on', 'small') + tile(p, 360, 133, 101, 33, 'worker B', 'on', 'small');
        g += p.arrow(359, 67, 305, 95, 'accent') + p.arrow(359, 150, 305, 115, 'accent');
      } else {
        g += mid(p, 239, 154, ['decode on demand', 'key: module content ID', '', 'can rebuild'][s], 'hint');
      }
      return g + p.text(18, 201, ['Cold load: decode to local files or directly into memory.', 'A local region is not published with the module.', 'Two mappings can use one set of clean pages.', 'The portable artifact still contains the module.'][s], 'small');
    }
  });

  // Layout 2 (values.rs, refcode.rs): these are ordinary object edges, not
  // scalar words. Distinct scalar flags keep records 2, 3 and 5 distinct.
  bookPlate('refcode', {
    height: 218,
    modes: [
      { name: 'Explicit IDs (comparison)', steps: [
        ['Start with two leaves', 'Give two different childless objects IDs 0 and 1. Imagine writing each later record’s child IDs literally, just to see which graph must come back.'],
        ['Write record 2', 'Its first field names 0; its second names 1. The pair is ordered: exchanging the numbers would change the record.'],
        ['Repeat both edges', 'Record 3 has the same tag and child IDs as record 2 but a different scalar flag, so it is a distinct object. A literal encoding writes 0, 1 again.'],
        ['Reverse the fields', 'Record 4 has the same tag and children 1, 0. No new leaf is needed; the two IDs simply occur in the opposite order.'],
        ['Read the original order again', 'Record 5 carries another flag and refers to 0, 1. The literal list exposes every edge but takes no advantage of the repeated field patterns.']
      ] },
      { name: 'Segment codec', steps: [
        ['Start a prediction history', 'Objects 0 and 1 are fresh: made in this segment and not yet referenced. Encoder and decoder start with the same empty sibling and field histories.'],
        ['Use fresh positions', 'Record 2 names 0, then 1: one still-fresh object was made after 0, and none after 1. Coding fresh positions 1, 0 also teaches both sides the field targets.'],
        ['Predict both siblings', 'Record 3 repeats the tag and fields of record 2. The first field predicts 0 after “no sibling”; after 0, the second predicts 1, so both hit.'],
        ['Fall back to recency ranks', 'Record 4 reverses the targets: neither field finds its target by sibling, field cache or freshness. The move-to-front list gives ranks 1 then 2, moving each target to the front as it is read.'],
        ['Recover from a wrong prediction', 'At record 5 the first field predicts 1, but its eight-entry cache contains 0 at index 1. After that 0, the second field still predicts 1 correctly.']
      ] },
      { name: 'Package delta', steps: [
        ['Keep the base numbering', 'Suppose a base store already has objects 0 through 3. A package delta names that base’s content ID and object count; it does not inherit the base encoder’s prediction history.'],
        ['Append only what is new', 'The package adds record 4 with children 1 and 0. It ships the new record and its encoded references, not the old leaves’ bodies.'],
        ['Resolve against that base', 'With the matching base, the decoder rebuilds record 4 and follows its children to the old leaves. A different base ID or count is refused, even if a file has the expected name.']
      ] }
    ],
    draw(p, s, m) {
      if (m === 2) {
        let g = p.text(18, 25, 'Base store', 'label') + p.text(285, 25, 'Package delta', 'label') + p.line(261, 14, 261, 171, 'dash');
        ['0', '1', '2', '3'].forEach((v, i) => { g += tile(p, 18 + 59 * i, 46, 52, 34, v, s === 0 || s === 2 && i < 2 ? 'on' : 'shape'); });
        g += tile(p, 285, 46, 176, 34, 'base ID + count', s === 0 ? 'on' : 'shape');
        if (s > 0) g += tile(p, 285, 108, 176, 34, '#4   [1, 0]', 'on');
        if (s === 2) g += p.path('M285 117 H103', 'accent') + p.arrow(103, 117, 103, 84, 'accent') + p.path('M285 133 H44', 'accent') + p.arrow(44, 133, 44, 84, 'accent');
        return g + p.text(18, 193, ['Reuse is between packages, not between fields.', 'Only record 4 needs a new body in the store.', 'Old IDs keep their meanings; the delta extends the graph.'][s], 'small');
      }
      let g = p.text(18, 23, 'Object', 'small') + mid(p, 122, 23, 'field 0') + mid(p, 191, 23, 'field 1') + p.text(257, 23, m ? 'How the edges are coded' : 'Literal edge list', 'small');
      const children = [[0, 1], [0, 1], [1, 0], [0, 1]];
      for (let i = 0; i < 4; i++) {
        const current = s === i + 1, visible = s >= i + 1, y = 31 + i * 33;
        g += p.text(18, y + 20, '#' + (i + 2), current ? 'bright' : 'mono');
        children[i].forEach((n, j) => { g += tile(p, 93 + j * 69, y, 58, 27, visible ? String(n) : '·', current ? 'on' : visible ? 'shape' : 'ghost'); });
      }
      g += p.line(239, 30, 239, 165, 'dash');
      // The right-hand instrument shows the predictor in use, not a fictive
      // bit string: the real stream uses adaptive range coding.
      if (m && s === 3) {
        g += p.text(257, 48, 'Rank 0 is at the front', 'small');
        [[3, 1, 0, 2], [1, 3, 0, 2], [0, 1, 3, 2]].forEach((list, row) => {
          list.forEach((id, i) => { g += tile(p, 257 + 43 * i, 58 + row * 36, 38, 27, String(id), i === [1, 2, 0][row] ? 'on' : 'shape'); });
        });
        return g + p.text(18, 197, 'Read rank 1 (#1), move it to the front. Then read rank 2 (#0).', 'small');
      }
      if (m && s === 4) {
        g += p.text(257, 53, 'Field 0 predicted #1', 'small');
        [1, 0].forEach((id, i) => { const x = 257 + 94 * i; g += tile(p, x, 70, 85, 31, '#' + id, i === 1 ? 'on' : 'shape') + mid(p, x + 42, 120, 'index ' + i, 'hint'); });
        g += p.text(257, 152, 'Field 1: #0 predicts #1', 'small');
        return g + p.text(18, 197, 'Field 0 misses its sibling prediction but hits cache index 1.', 'small');
      }
      const panel = m ? [
        ['fresh: #0, #1', 'no predictions yet', ''],
        ['0 → fresh place 1', '1 → fresh place 0', 'remember both'],
        ['start predicts 0', '0 predicts 1', 'two sibling hits']
      ][s] : [
        ['#0 and #1', 'different leaves', ''],
        ['write: 0, 1', 'both point back', 'to existing leaves'],
        ['write: 0, 1', 'same edges,', 'different flag'],
        ['write: 1, 0', 'same leaves,', 'opposite order'],
        ['write: 0, 1', 'same edges again,', 'another flag']
      ][s];
      panel.forEach((v, i) => { if (v) g += p.text(257, 64 + i * 34, v, i === 0 ? 'mono' : 'small'); });
      return g + p.text(18, 197, m ? 'One segment here. The next starts with fresh prediction tables.' : 'IDs describe the graph; the real codec need not write them literally.', 'small');
    }
  });
}
