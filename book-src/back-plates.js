// Chapter plates. The parent supplies the SVG and the controls.
{
  const mid = (p, x, y, str, style = 'small') => p.text(x, y, str, style, 'middle');
  function tile(p, x, y, w, h, str, face = 'shape', type = 'mono') {
    return p.rect(x, y, w, h, face) + mid(p, x + w / 2, y + h / 2 + 5, str, type);
  }

  // slean-term/node.rs: ExprNode::{d,hf}; slean-kernel/nbe/{eval,mod}.rs: trim.
  bookPlate('closure', {
    height: 210,
    modes: [
      { name: 'Known support mask', steps: [
        ['Identify the two slots', 'The body a + c reads c from slot 0 and a from slot 2. The kernel combines these two bits to get the binary mask 101.'],
        ['Calculate the mask for the lambda', 'The lambda binds c, so the kernel shifts the body mask one bit to the right. The domain Nat uses no slots, so the result is 10.'],
        ['Save the value in slot 1', 'The kernel saves a in slot 1 and puts a placeholder in slot 0. The placeholder preserves the index of a without retaining b.'],
        ['Insert the argument', 'The kernel inserts the argument c before the two slots in the saved frame. The body now reads c from slot 0 and a from slot 2.']
      ] },
      { name: 'Unknown support mask', steps: [
        ['Check the inline limit', 'The expression node has a 32-bit mask for slots 0 through 30. For a reference to slot 31, the node stores all ones to indicate unknown support.'],
        ['Calculate a wider mask', 'The worker checks the child expressions and stores the calculated mask in its cache. The wider mask supports slots through 62 and has only bit 31 set here.'],
        ['Check an open let expression', 'A let expression uses field d for its body ID, so the node has no inline mask. The worker combines the type mask, the value mask and the shifted body mask.'],
        ['Retain the full environment', 'A reference to slot 63 exceeds the limit of the wider mask. When support remains unknown, the kernel retains the full environment for the closure.']
      ] }
    ],
    draw(p, s, m) {
      let g = p.text(18, 21, 'ExprNode', 'mono') + p.text(462, 21, '6 words of 4 bytes (24 bytes)', 'small', 'end');
      const fields = ['header', 'a', 'b', 'c', m && s === 2 ? 'd: body ID' : 'd: mask', 'hash/flags'];
      fields.forEach((f, i) => { g += tile(p, 18 + i * 74, 30, 74, 31, f, i === 4 ? 'on' : 'shape', 'small'); });
      g += p.text(18, 80, 'Header: kind (1 byte), bits (1 byte), loose variable range (2 bytes)', 'hint');
      if (m === 0) {
        const rows = [
          ['a + c', '100 OR 001 = 101', ['c', 'b', 'a'], [0, 2]],
          ['fun c => a + c', '101 >> 1 = 10', ['b', 'a'], [1]],
          ['closure frame', 'mask = 10', ['·', 'a'], [1]],
          ['lambda body', 'mask = 101', ['c', '·', 'a'], [0, 2]]
        ];
        const [term, bits, names, active] = rows[s];
        g += p.text(18, 112, term, 'mono') + p.text(462, 112, bits, 'mono', 'end');
        names.forEach((v, i) => {
          const x = 18 + 108 * i;
          g += mid(p, x + 50, 141, 'Slot ' + i, 'hint') + tile(p, x, 150, 100, 29, v, active.includes(i) ? 'on' : 'ghost');
        });
        return g + p.text(18, 201, ['Slot 0 refers to the nearest binder.', 'Outside the binder for c, slot 1 refers to a.', 'The dot indicates a placeholder in slot 0.', 'The placeholder is now in slot 1.'][s], 'small');
      }
      const example = [
        ['Slot 31', '0xffffffff', 'Unknown inline mask'],
        ['Slot 31', 'bit 31', 'Calculated mask'],
        ['Open let', 'body ID', 'Three child expressions'],
        ['Slot 63', 'unknown', 'Full environment']
      ][s];
      g += p.text(18, 110, example[0], 'mono') + p.arrow(113, 106, 142, 106, 'accent') + tile(p, 148, 89, 105, 32, example[1], 'on') + p.text(267, 109, example[2], 'small');
      if (s === 2) {
        ['type mask', 'value mask', 'body mask >> 1'].forEach((v, i) => { g += tile(p, 18 + 151 * i, 144, 137, 30, v); });
        return g + p.text(18, 199, 'The let expression binds one variable in its body.', 'small');
      }
      const blocks = s === 3 ? ['0', '1', '…', '62', '63'] : ['0', '1', '…', '30', '31'];
      blocks.forEach((t, i) => { g += tile(p, 18 + 90 * i, 144, 84, 30, t, s === 3 || (i === 4 && s === 1) ? 'on' : 'ghost'); });
      return g + p.text(18, 199, ['Each number identifies an environment slot.', 'Slots 0 through 30 contain placeholders.', '', 'The kernel retains all slots.'][s], 'small');
    }
  });

  // nbe_threads::nbe_backward_steal_forgets_later_constants. The comparison
  // changes just the proof term of early.
  bookPlate('workers', {
    height: 216,
    modes: [
      { name: 'Earlier reference', steps: [
        ['Assign the declarations', 'Worker A checks the first group of declarations while worker B checks the second group. Both workers read the same frozen terms, but each worker has a separate cache.'],
        ['Cache the type at 604', 'Worker B stores the type of late because declaration 604 can refer to declaration 603. To limit L3 cache misses, worker B normally resets its evaluation session above 262,144 values or local expressions.'],
        ['Assign earlier work to worker B', 'Worker B completes its group and takes the second half of the work that remains for worker A. In this example, the proof term at 602 is t.'],
        ['Retain the kernel sessions', '602 is below the highest declaration number that worker B checked in this session. Both T and t precede 602, so worker B retains its kernel sessions.'],
        ['Check declaration 602', 'Worker B checks the proof term t against T and accepts early. Declaration 603 remains outside the scope of declaration 602.']
      ] },
      { name: 'Later reference', steps: [
        ['Assign the declaration ranges', 'In the test, worker A starts with declarations 0 through 602 and worker B starts with 603 through 1205. Declaration numbers determine which names each declaration can use.'],
        ['Cache the type of late', 'Worker B checks use at 604, where the name late from 603 is in scope. The cache now contains the type of late.'],
        ['Assign the earlier theorem', 'Worker B completes its group and takes work that includes early at 602. This proof term refers to late at 603.'],
        ['Reset both kernel sessions', '602 is below the highest number in this session, and its proof term refers to a later declaration. Worker B resets its evaluation kernel and its reference kernel before it checks 602.'],
        ['Check the reference at 602', 'Worker B looks up late again with the scope for declaration 602. The kernel rejects early because declaration 603 is outside that scope.']
      ] }
    ],
    draw(p, s, m) {
      const active = s === 0 ? -1 : s === 1 ? 2 : 0;
      let g = p.text(18, 21, 'Declaration order', 'label') + p.text(460, 21, m ? 'early : T := late' : 'early : T := t', 'mono', 'end');
      ['602: early', '603: late', '604: use'].forEach((v, i) => { g += tile(p, 18 + 151 * i, 30, 140, 32, v, i === active ? 'on' : 'shape'); });
      if (s === 1) g += p.arrow(390, 69, 245, 69, 'accent');
      if (m && s >= 2) g += p.arrow(87, 69, 234, 69, s === 4 ? 'dash' : 'accent');
      g += p.text(18, 94, 'A', 'mono') + p.text(18, 127, 'B', 'mono');
      const lane = (y, w, text, on) => tile(p, 45, y, w, 27, text, on ? 'on' : 'shape', 'small');
      g += lane(75, s < 2 ? 202 : 159, s < 2 ? 'Declarations 0 to 602' : 'Remaining first half', false);
      if (s >= 2) g += p.path('M211 88 H234 V117', 'dash') + p.arrow(234, 117, 256, 117, 'accent');
      g += lane(108, s < 2 ? 251 : 159, s === 0 ? 'Declarations 603 to 1205' : s === 1 ? '604: use : T := late' : 'Initial group complete', s === 1);
      if (s >= 2) g += tile(p, 262, 103, 199, 34, '602: early := ' + (m ? 'late' : 't'), 'on');
      g += p.line(18, 148, 462, 148) + p.text(18, 174, 'Worker B cache', 'small');
      const notes = s === 0 ? ['Empty', 'Each worker starts with a separate cache.'] : s === 1 ? ['late : T', 'Worker B can use late at declaration 604.'] : s === 2 ? ['late : T', 'Worker B still has the cache entry from declaration 604.'] : m ? [s === 3 ? 'Reset: empty' : 'Lookup failure', s === 3 ? 'Worker B clears both kernel sessions.' : 'Declaration 603 is outside the scope of declaration 602.'] : ['late : T (unused)', s === 3 ? 'The proof term refers to t, which precedes 602.' : 'The kernel accepts the proof term t at type T.'];
      g += tile(p, 126, 153, 214, 32, notes[0], s >= 3 ? 'on' : 'shape');
      return g + p.text(18, 207, notes[1], 'small');
    }
  });

  // InferBorrow decides parameter ownership, not runtime exclusivity. The
  // cells below follow the nonempty bumpHead branch of chapter 7.
  bookPlate('borrow', {
    height: 212,
    modes: [
      { name: 'Exclusive cell', steps: [
        ['Read the head value', 'The function bumpHead reads the first cell of the list [4, 9]. Borrow inference marks the parameter of bump as borrowed, so bump can read the head without taking ownership.'],
        ['Check cell ownership', 'The compiler identifies a result cell with the same layout as the input cell. At run time, bumpHead tests whether the input cell has only one owner.'],
        ['Calculate the new head', 'The function bump reads the borrowed head value 4 and returns 5. The exclusive branch releases the old head and retains the tail in field 1.'],
        ['Update field 0', 'The exclusive branch writes 5 to field 0 of the original cell. The result is [5, 9], and field 1 still refers to the same tail.']
      ] },
      { name: 'Shared cell', steps: [
        ['Retain the input reference', 'In (bumpHead x, x), the call and the caller both retain a reference to the input cell. The parameter of bump still has the same borrow annotation.'],
        ['Check the second reference', 'The ownership test finds two references to the input cell and selects the shared branch. The caller still needs the head value 4 through x.'],
        ['Retain the head and tail', 'The shared branch retains both fields before it releases its reference to the input cell. It calls bump with the borrowed head and releases the head reference after the call.'],
        ['Allocate the result cell', 'The shared branch allocates a cell for the new head 5 and the retained tail. The result and x share the tail [9], and x retains the head 4.']
      ] }
    ],
    draw(p, s, m) {
      let g = p.text(18, 22, 'bumpHead [4, 9]', 'mono') + p.text(462, 22, 'Borrowed parameter: Nat', 'hint', 'end');
      const cons = (x, y, value, changed, name) => mid(p, x + 56, y - 8, name, 'small') + tile(p, x, y, 48, 33, value, changed ? 'on' : 'shape') + tile(p, x + 48, y, 64, 33, 'tail');
      g += cons(165, 63, s === 3 && !m ? '5' : '4', s === 3 && !m, 'Input cell');
      g += tile(p, 367, 63, 93, 33, '[9]') + p.arrow(277, 80, 363, 80, 'wire');
      const owner = (label, y, toY, style) => p.text(18, y + 5, label, 'mono') + p.arrow(93, y, 160, toY, style);
      if (!m || s < 2) g += owner(!m && s === 3 ? 'Result' : 'Call', m ? 62 : 80, m ? 72 : 80, 'accent');
      if (m) g += owner('x', s < 2 ? 101 : 80, s < 2 ? 89 : 80, 'wire');
      if (s === 0) {
        g += p.arrow(188, 100, 188, 131, 'accent') + tile(p, 116, 137, 145, 31, 'bump @&head', 'on');
        return g + p.text(18, 198, 'The borrow permits bump to read the head.', 'small');
      }
      if (s === 1) {
        g += p.line(165, 100, 165, 123) + tile(p, 110, 127, 216, 36, m ? 'Shared cell' : 'Exclusive cell', 'on');
        return g + p.text(18, 198, m ? 'The caller retains x for the second value in the pair.' : 'Only the call owns the input cell.', 'small');
      }
      if (s === 2) {
        g += tile(p, 18, 135, 104, 31, 'head = 4') + p.arrow(125, 150, 154, 150, 'accent') + tile(p, 160, 135, 100, 31, 'bump', 'on') + p.arrow(264, 150, 293, 150, 'accent') + tile(p, 298, 135, 104, 31, 'result = 5', 'on');
        return g + p.text(18, 198, m ? 'The reference x still points to the input cell.' : 'The new head value is ready for field 0.', 'small');
      }
      if (m) {
        g += cons(165, 143, '5', true, 'Result cell') + owner('Result', 159, 159, 'accent') + p.path('M277 159 H326 V111 H413', 'accent') + p.arrow(413, 111, 413, 100, 'accent');
        return g + p.text(18, 201, 'Result pair: ([5, 9], [4, 9])', 'small');
      }
      return g + p.arrow(189, 143, 189, 100, 'accent') + mid(p, 189, 164, 'Updated field: 0', 'small') + p.text(18, 201, 'The result uses the input cell.', 'small');
    }
  });

  // code::Compiler::slot, interp::jit_threshold, jit::{compile_hot,aot},
  // impure::emit_c::emit_c and the build planner's check_supported.
  bookPlate('backends', {
    height: 204,
    modes: [
      { name: 'Bytecode interpreter', steps: [
        ['Translate compiler IR', 'Stock Lean uses a C++ interpreter to execute compiler IR. For bump without a native entry, slean translates its IR to bytecode in memory.'],
        ['Assign the frame slots', 'The bytecode interpreter uses frame slots 0, 1 and 2 for variables x₁, x₂ and x₃. For bump 0, slot 0 contains zero and the literal instruction puts one in slot 1.'],
        ['Return the sum', 'The bytecode interpreter adds the two input values and returns the value 1 from slot 2. It can call a native implementation of an operation from an interpreted function.']
      ] },
      { name: 'Cranelift JIT', steps: [
        ['Count interpreted executions', 'The bytecode interpreter starts bump when no native entry is available. It counts calls and loop iterations that execute a self tail call.'],
        ['Check the execution count', 'The default threshold for Cranelift JIT compilation is 4,096 interpreted executions. At the threshold, Cranelift JIT can compile the eligible function and eligible callees that already ran.'],
        ['Use the compiled entry', 'Later calls in this process can use the native code through a compatible entry point. The bytecode interpreter can still execute other callees that lack native code.']
      ] },
      { name: 'Cranelift AOT', steps: [
        ['Compile the module', 'During the build, Cranelift AOT compiles the compiler IR for the module into an object file. The build can complete before the first call to bump.'],
        ['Link the module objects', 'The linker combines the module object files into a shared library. Another process can then use the compiled function on its first call.'],
        ['Check the imported IR', 'The loader checks the imported IR against the library and can select a matching library overlay. If neither library matches, the bytecode interpreter can execute the function.']
      ] },
      { name: 'C plugin with clang', steps: [
        ['Generate module C source', 'The C emitter reads impure LCNF and writes C source for the module. This separate compiler path uses neither interpreter bytecode nor Cranelift output.'],
        ['Link the external objects', 'The clang compiler compiles the generated C source into an object file. The linker can include external objects that supply the C functions the Lean code calls.'],
        ['Initialize the module', 'The process loads the plugin library and runs the required module initialization. The specification permits pure Lean builds without clang, but the build planner supports only some precompilation configurations.']
      ] }
    ],
    draw(p, s, m) {
      let g = tile(p, 18, 14, 114, 31, 'Impure LCNF', 'shape', 'small') + p.arrow(135, 29, 166, 29, 'accent') + tile(p, 172, 14, 116, 31, m === 3 ? 'C emitter' : 'Compiler IR', 'on', 'small');
      const stage = (i) => s === i ? 'on' : 'shape';
      if (m === 0) {
        g += p.text(18, 77, 'bump 0', 'mono') + p.text(462, 77, 'Call frame', 'small', 'end');
        ['x₁: slot 0', 'x₂: slot 1', 'x₃: slot 2'].forEach((v, i) => {
          const x = 18 + 151 * i;
          g += mid(p, x + 70, 105, v, 'small') + tile(p, x, 114, 140, 34, s === 0 ? 'empty' : i === 0 ? '0' : i === 1 || s === 2 ? '1' : 'empty', s === 1 && i < 2 || s === 2 && i === 2 ? 'on' : 'shape');
        });
        return g + p.text(18, 184, ['The frame has no input values yet.', 'Slot 0 contains the argument. Slot 1 contains the literal.', 'Nat.add(slot 0, slot 1) → slot 2'][s], s === 2 ? 'mono' : 'small');
      }
      if (m === 1) {
        g += p.text(18, 76, 'Execution count for bump', 'label') + p.line(27, 112, 317, 112) + p.line(317, 98, 317, 127, 'accent');
        const pos = s === 0 ? 34 : 317;
        g += p.circle(pos, 112, 6, 'on') + mid(p, 33, 151, '1', 'mono') + mid(p, 317, 151, '4,096', 'mono');
        if (s > 0) g += p.arrow(328, 112, 358, 112, 'accent') + tile(p, 363, 95, 100, 33, s === 1 ? 'Compile' : 'Native code', 'on');
        return g + p.text(18, 185, ['The first call uses the bytecode interpreter.', 'The execution count equals the default threshold.', 'The native code for this process returns 1 for bump 0.'][s], 'small');
      }
      if (m === 2) {
        g += p.text(18, 76, 'Build', 'label') + tile(p, 87, 55, 108, 32, 'Counter.o', stage(0)) + p.arrow(200, 71, 235, 71) + tile(p, 241, 55, 180, 32, 'Shared library', stage(1));
        g += p.line(18, 107, 462, 107, 'dash') + p.text(18, 144, 'Import', 'label') + tile(p, 87, 123, 162, 32, 'IR hash check', stage(2));
        if (s === 2) g += p.arrow(254, 139, 284, 139, 'accent') + tile(p, 290, 123, 148, 32, 'Native entry', 'on');
        return g + p.text(18, 185, ['Counter.o contains the native code for the module.', 'A later process can load the shared library.', 'The loader uses native code only for matching IR.'][s], 'small');
      }
      g += tile(p, 18, 80, 118, 32, 'Counter.c', stage(0)) + p.arrow(140, 96, 188, 96, s === 1 ? 'accent' : 'wire') + tile(p, 194, 80, 115, 32, 'Counter.o', stage(1));
      g += tile(p, 194, 126, 115, 29, 'foreign.o', s === 1 ? 'on' : 'ghost') + p.path('M309 141 H327 V96', 'wire') + p.arrow(311, 96, 347, 96, s === 2 ? 'accent' : 'wire') + tile(p, 352, 80, 110, 32, 'plugin.so', stage(2));
      return g + p.text(18, 185, ['Counter.c contains the C output from impure LCNF.', 'The linker combines Counter.o and foreign.o.', 'The plugin supplies native code for the process.'][s], 'small');
    }
  });

  // slean-olean-abi::{reader,validate,valid_cache}; slean-db::{values,native};
  // slean-env/native_slean.rs. File identity validation is not proof checking.
  bookPlate('store', {
    height: 212,
    modes: [
      { name: 'Stock .olean region', steps: [
        ['Store the pointer values', 'Stock Lean stores the objects in a CompactedRegion and calculates pointers from a logical base address. Two parent fields that refer to the same child contain the same pointer.'],
        ['Map the region', 'At the preferred base address, the reader can use the stored pointer values directly. At a different address, the reader adjusts each pointer for the actual base of its target region.'],
        ['Validate the module data', 'Stock Lean assumes that the file contains valid objects and pointers. The slean compatibility reader checks object layouts and reference targets before it uses module data.']
      ] },
      { name: 'Pointer-free .slean store', steps: [
        ['Assign object IDs', 'The value store assigns IDs to child objects before it assigns IDs to their parents. Both parents refer to child 0 regardless of its address in memory.'],
        ['Encode the columns', 'The distribution format compresses the length and formula column, the body column and the module table. A separate codec encodes the child references in field order.'],
        ['Check the decoded data', 'The decoder checks lengths, reference ranges and calculated fields, and rejects invalid data before it reconstructs module parts. A kernel must check the proof term to verify a theorem.']
      ] },
      { name: 'Machine-local region cache', steps: [
        ['Find the module content ID', 'The reader looks for a local cache entry with the module content ID. The reader decodes the store on a miss and can use memory if the cache is unavailable or disabled.'],
        ['Write the local region files', 'The reader writes the region files outside the project and adds a completion marker. A separate authenticated record identifies the file and policy for a previous validation.'],
        ['Map the cached files', 'Later processes map the same region files, so the operating system can share their clean pages. The reader must validate a changed file again.'],
        ['Remove the cache entry', 'After cache removal, the reader can reconstruct the region files from the distributed store. Support for direct store access across all tools remains a design requirement.']
      ] }
    ],
    draw(p, s, m) {
      if (m === 0) {
        let g = p.text(18, 24, 'CompactedRegion', 'label') + p.text(462, 24, 'Two parents and one child', 'hint', 'end');
        const d = s === 1 ? 38 : 0;
        if (d) g += p.line(18, 50, 18, 115, 'dash') + p.arrow(22, 85, 50, 85, 'accent');
        g += p.rect(18 + d, 52, 399, 62, 'ghost');
        g += tile(p, 29 + d, 65, 88, 34, 'Child', s === 2 ? 'on' : 'shape') + tile(p, 155 + d, 65, 94, 34, 'Parent A') + tile(p, 310 + d, 65, 94, 34, 'Parent B');
        g += p.path(`M${202+d} 101 V134 H${82+d}`, 'wire') + p.arrow(82 + d, 134, 82 + d, 101, 'wire') + p.path(`M${357+d} 101 V155 H${60+d}`, 'accent') + p.arrow(60 + d, 155, 60 + d, 101, 'accent');
        g += p.text(18 + d, 47, d ? 'Mapped base address' : 'Logical base address', 'hint');
        return g + p.text(18, 193, ['Stored pointer = logical base address + child offset', 'Both pointers now use the mapped base address.', 'The reader checks that each pointer refers to a valid object start.'][s], 'small');
      }
      if (m === 1) {
        let g = p.text(18, 24, 'Object references by ID', 'label');
        const pos = [24, 174, 324];
        ['Child 0', '1 → 0', '2 → 0'].forEach((v, i) => { g += tile(p, pos[i], 45, 132, 35, v, s === 0 ? 'on' : 'shape'); });
        g += p.line(18, 102, 462, 102, 'dash');
        ['lens', 'bodies', 'refs'].forEach((v, i) => {
          const x = pos[i];
          g += tile(p, x, 119, 132, 32, v, s === 1 ? 'on' : 'shape') + mid(p, x + 66, 172, ['Lengths, formulas', 'Body data', 'Child references'][i], 'small');
        });
        if (s === 2) g += p.arrow(390, 115, 390, 85, 'accent');
        return g + p.text(18, 201, ['Objects 1 and 2 both refer to object 0.', 'The module table identifies the root objects.', 'The decoder checks the columns before it reconstructs the graph.'][s], 'small');
      }
      let g = p.text(18, 23, 'Distribution file', 'small') + p.text(180, 23, 'Local cache', 'small') + p.line(154, 13, 154, 181, 'dash');
      g += tile(p, 18, 86, 118, 39, '.slean', s === 0 || s === 3 ? 'on' : 'shape');
      g += tile(p, 176, 81, 126, 48, s === 0 ? 'Cache miss' : s === 3 ? 'No entry' : 'Region files', s === 1 ? 'on' : s === 2 ? 'shape' : 'ghost', 'small');
      if (s !== 2) g += p.arrow(136, 105, 173, 105, s === 3 ? 'dash' : 'accent');
      if (s === 2) {
        g += tile(p, 360, 49, 101, 33, 'Process A', 'on', 'small') + tile(p, 360, 133, 101, 33, 'Process B', 'on', 'small');
        g += p.arrow(359, 67, 305, 95, 'accent') + p.arrow(359, 150, 305, 115, 'accent');
      } else {
        g += mid(p, 239, 154, ['First load', 'Key: module content ID', '', 'Next load'][s], 'hint');
      }
      return g + p.text(18, 201, ['The reader decodes the store for the first load.', 'The region files stay in the local cache.', 'Both processes use the same clean pages.', 'The distribution file still contains the module data.'][s], 'small');
    }
  });

  // Layout 2 (values.rs, refcode.rs). Distinct scalar flags keep records
  // 2, 3 and 5 distinct. Field values below are object IDs, not scalar words.
  bookPlate('refcode', {
    height: 218,
    modes: [
      { name: 'Literal child IDs (example)', steps: [
        ['Assign IDs to two leaves', 'Objects 0 and 1 are distinct leaves with no child references. This comparison lists each child ID directly instead of using the segment codec.'],
        ['List the fields of record 2', 'Field 0 of record 2 refers to object 0, and field 1 refers to object 1. The list gives the IDs in field order.'],
        ['List the fields of record 3', 'Records 2 and 3 have the same tag and child IDs but different scalar flags. Record 3 therefore has a separate ID and the same child list: 0, 1.'],
        ['List the fields of record 4', 'Record 4 uses the same tag and refers to the same two leaves. Its field order is different, so the list contains 1, 0.'],
        ['List the fields of record 5', 'Record 5 has a different scalar flag and refers to objects 0 and 1. The literal list repeats the child IDs in that order.']
      ] },
      { name: 'Segment reference codec', steps: [
        ['Initialize the segment', 'Objects 0 and 1 are fresh because this segment contains both objects and has no references to them yet. The encoder and decoder start with empty prediction tables.'],
        ['Encode the fresh positions', 'For record 2, one fresh object follows object 0, and no fresh object follows object 1. The encoder writes fresh positions 1 and 0 and records both field targets.'],
        ['Use the sibling predictions', 'Record 3 repeats the tag and fields of record 2, so the codec can use both sibling predictions. At the first field it predicts 0, then after 0 it predicts 1.'],
        ['Encode the recency ranks', 'For record 4, the sibling predictions, field caches and fresh positions do not supply the reversed targets. The codec uses ranks 1 and 2 and moves each target to the front after use.'],
        ['Use the field cache', 'At record 5, field 0 predicts object 1, but its eight-entry cache contains object 0 at index 1. After object 0, the sibling prediction for field 1 gives object 1.']
      ] },
      { name: 'Delta against a base store', steps: [
        ['Identify the base store', 'The base store contains objects 0 through 3, and the delta specifies its content ID and object count. The delta starts its own prediction tables.'],
        ['Add the new record', 'The delta adds record 4 with references to objects 1 and 0 in the base store. The base store supplies the bodies of those two objects.'],
        ['Check the base identity', 'The decoder uses the matching base to resolve the child references for record 4. The decoder rejects a base with a different content ID or object count.']
      ] }
    ],
    draw(p, s, m) {
      if (m === 2) {
        let g = p.text(18, 25, 'Base objects', 'label') + p.text(285, 25, 'Package delta', 'label') + p.line(261, 14, 261, 171, 'dash');
        ['0', '1', '2', '3'].forEach((v, i) => { g += tile(p, 18 + 59 * i, 46, 52, 34, v, s === 0 || s === 2 && i < 2 ? 'on' : 'shape'); });
        g += tile(p, 285, 46, 176, 34, 'Base ID and count', s === 0 ? 'on' : 'shape');
        if (s > 0) g += tile(p, 285, 108, 176, 34, '4: [1, 0]', 'on');
        if (s === 2) g += p.path('M285 117 H103', 'accent') + p.arrow(103, 117, 103, 84, 'accent') + p.path('M285 133 H44', 'accent') + p.arrow(44, 133, 44, 84, 'accent');
        return g + p.text(18, 193, ['The delta identifies the base store for this package.', 'The delta contains only one new object body.', 'The decoder preserves the IDs of the base objects.'][s], 'small');
      }
      let g = p.text(18, 23, 'Record ID', 'small') + mid(p, 122, 23, 'Field 0') + mid(p, 191, 23, 'Field 1') + p.text(257, 23, m ? 'Reference encoding' : 'Literal child IDs', 'small');
      const children = [[0, 1], [0, 1], [1, 0], [0, 1]];
      for (let i = 0; i < 4; i++) {
        const current = s === i + 1, visible = s >= i + 1, y = 31 + i * 33;
        g += p.text(18, y + 20, String(i + 2), current ? 'bright' : 'mono');
        children[i].forEach((n, j) => { g += tile(p, 93 + j * 69, y, 58, 27, visible ? String(n) : '·', current ? 'on' : visible ? 'shape' : 'ghost'); });
      }
      g += p.line(239, 30, 239, 165, 'dash');
      if (m && s === 3) {
        g += p.text(257, 48, 'Front of list: rank 0', 'small');
        [[3, 1, 0, 2], [1, 3, 0, 2], [0, 1, 3, 2]].forEach((list, row) => {
          list.forEach((id, i) => { g += tile(p, 257 + 43 * i, 58 + row * 36, 38, 27, String(id), i === [1, 2, 0][row] ? 'on' : 'shape'); });
        });
        return g + p.text(18, 197, 'Move object 1 to the front. Then read object 0 at rank 2.', 'small');
      }
      if (m && s === 4) {
        g += p.text(257, 53, 'Field 0 prediction: object 1', 'small');
        [1, 0].forEach((id, i) => { const x = 257 + 94 * i; g += tile(p, x, 70, 85, 31, String(id), i === 1 ? 'on' : 'shape') + mid(p, x + 42, 120, 'Index ' + i, 'hint'); });
        g += p.text(257, 152, 'Field 1 prediction: 0 → 1', 'small');
        return g + p.text(18, 197, 'Index 1 in the field cache supplies object 0.', 'small');
      }
      const panel = m ? [
        ['Fresh IDs: 0, 1', 'Empty prediction tables', ''],
        ['ID 0: position 1', 'ID 1: position 0', 'New field targets: 0, 1'],
        ['No sibling → 0', 'Previous sibling 0 → 1', 'Two prediction hits']
      ][s] : [
        ['IDs 0 and 1', 'Two distinct leaves', ''],
        ['IDs: 0, 1', 'First target: object 0', 'Second target: object 1'],
        ['IDs: 0, 1', 'Same child IDs as record 2', 'Different scalar flag'],
        ['IDs: 1, 0', 'First target: object 1', 'Second target: object 0'],
        ['IDs: 0, 1', 'Same child IDs as record 3', 'Different scalar flag']
      ][s];
      panel.forEach((v, i) => { if (v) g += p.text(257, 64 + i * 34, v, i === 0 ? 'mono' : 'small'); });
      return g + p.text(18, 197, m ? 'Each segment starts with new prediction tables.' : 'The literal list identifies the target of each field.', 'small');
    }
  });
}
