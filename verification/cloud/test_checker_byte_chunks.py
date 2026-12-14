"""Finite checks of byte witness generation. No Rocq or native execution."""
import json
import os
from pathlib import Path
import re
import struct
import tempfile
import unittest
from unittest.mock import patch

import checker_byte_chunks as chunks
import inspect_x64_checker_layout as layout


LAYOUT = Path(os.environ.get('X64_CHECKER_LAYOUT', chunks.DEFAULT_LAYOUT))


class Rendering(unittest.TestCase):
    def test_empty_code(self):
        fragment = chunks.Chunk(452, 30, 226191, 1132694, (), (), ())
        text = chunks.render(fragment).decode()
        self.assertIn('Definition rows : list (list byte) := [].', text)
        self.assertIn('Definition targetOffsets : list (string * Z) := [].', text)
        self.assertIn('| None => W (-1)', text)
        self.assertNotIn('X64ImageBlock', text)

    def test_range(self):
        for first, last in [(-1, 0), (3, 2), (452, 453)]:
            with self.assertRaisesRegex(ValueError, 'invalid inclusive chunk range'):
                chunks.generate(None, first=first, last=last)

    def test_semantic_rejections_even_without_digest_guard(self):
        text = ['ca_test:', 'jmp .Lca_alias', '.Lca_a:', '.Lca_alias:', 'ret']
        raw = bytes.fromhex('eb00c3')
        rows = iter([(layout.TEXT, raw[:2], ['jmp', f'{layout.TEXT + 2:x}', '<ca_test+0x2>']),
                     (layout.TEXT + 2, raw[2:], ['retq'])])
        plan, tables = layout.layout(text, raw, rows, {'ca_test': layout.TEXT})
        plan['text_bytes'] = len(raw)
        pieces = [(layout.PREAMBLE + text, 'Text', 'Text')]
        blocks, _ = chunks.assemble(plan, tables, pieces)
        self.assertEqual(blocks[0].target_offsets, (('.Lca_alias', 2),))
        self.assertEqual(blocks[0].label_offsets[-2:], (('.Lca_a', 2), ('.Lca_alias', 2)))
        for file, bad in [
            ('widths.u8', bytes([1, 1, 0, 0, 1])),
            ('offsets.u32le', struct.pack('<6I', 0, 0, 2, 2, 2, 2)),
            ('offsets.u32le', struct.pack('<6I', 0, 0, 3, 2, 2, 3)),
            ('instructions.tsv', tables['instructions.tsv'] + b'junk'),
            ('labels.tsv', tables['labels.tsv'].replace(b'.Lca_alias', b'.Lca_a')),
            ('transfers.tsv', tables['transfers.tsv'].replace(b'.Lca_alias', b'.Lca_a')),
            ('text.bin', bytes.fromhex('eb01c3')),
        ]:
            with self.subTest(file=file), self.assertRaises(ValueError):
                chunks.assemble(plan, {**tables, file: bad}, pieces)


@unittest.skipUnless(LAYOUT.is_dir(), 'set X64_CHECKER_LAYOUT to the pinned table directory')
class Checker(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.info, cls.blocks = chunks.prepare(LAYOUT)
        cls.source = layout.ASSEMBLY.read_bytes().decode('ascii').split('\n')

    def test_all_boundaries(self):
        self.assertEqual(len(self.blocks), 453)
        self.assertEqual(self.blocks[0].start_address, 0x16E53C)
        self.assertEqual([len(c.rows) for c in self.blocks], [493] + [500] * 451 + [198])
        self.assertEqual([c.source_lines for c in self.blocks], [500] * 452 + [228])
        self.assertEqual(self.source[226198], '.section .rodata')
        self.assertEqual(self.source[-1], '')
        self.assertEqual(sum(not c.rows[-1] for c in self.blocks), 38)
        code, widths = bytearray(), bytearray()
        for c in self.blocks:
            self.assertEqual(c.offset, len(code))
            self.assertEqual(c.first_k, len(widths))
            code.extend(b''.join(c.rows))
            widths.extend(map(len, c.rows))
        self.assertEqual(code, (LAYOUT / 'text.bin').read_bytes())
        self.assertEqual(widths, (LAYOUT / 'widths.u8').read_bytes())
        self.assertEqual(self.blocks[-1].start_address + self.blocks[-1].byte_count, 0x282DD2)
        self.assertFalse(self.info['proof_acceptance'] or self.info['full_port_complete'])

    def test_targets(self):
        definitions = {name: (c.number, offset) for c in self.blocks for name, offset in c.label_offsets}
        self.assertEqual(len(definitions), 19297)
        self.assertEqual(len({offset for _, offset in definitions.values()}), 14263)
        references = cross = 0
        for c in self.blocks:
            used, defined = {}, []
            offset = c.offset
            for k, raw in enumerate(c.rows, c.first_k):
                line = self.source[k + 7]
                if not raw:
                    self.assertTrue(line.endswith(':'))
                    defined.append((line[:-1], offset))
                    continue
                offset += len(raw)
                kind, _, label = line.partition(' ')
                if kind.startswith('j') or kind == 'call':
                    owner, target = definitions[label]
                    size = 1 if len(raw) == 2 else 4
                    self.assertEqual(offset + int.from_bytes(raw[-size:], 'little', signed=True), target)
                    used[label] = target
                    references += 1
                    cross += owner != c.number
            self.assertEqual(list(c.label_offsets), defined)
            self.assertEqual(list(c.target_offsets), list(used.items()))
        self.assertEqual((references, cross), (39698, 20672))
        self.assertEqual(cross, self.info['cross_chunk_label_references'])

    def test_all_rendered_rows_and_names(self):
        for c in self.blocks:
            text = chunks.render(c, with_proof=True).decode('ascii')
            self.assertIn(f'X64Artifact{c.number // 10:03d}.', text)
            self.assertIn(f'code (chunkFile chunk{c.number:04d}).', text)
            self.assertIn(f'Definition startAddress : Z := {c.start_address}.', text)
            self.assertIn('Definition widths : list nat := map (@List.length byte) rows.', text)
            self.assertIn(f'Lemma bytes_checked_{c.number:04d} : '
                          'X64ImageBlock.validBlock targets startAddress parsed rows = true.', text)
            self.assertIn('Proof. vm_compute. reflexivity. Qed.', text)
            literals = re.findall(r'^    (?:map B )?\[([0-9;]*)\];?$', text, re.M)
            self.assertEqual(tuple(bytes(map(int, s.split(';'))) if s else b'' for s in literals), c.rows)
            pairs = re.findall(r'^    \("([^"]+)", ([0-9]+)\);?$', text, re.M)
            self.assertEqual(tuple((name, int(offset)) for name, offset in pairs),
                             c.label_offsets + c.target_offsets)
            for group in re.findall(r'^  \[\n(.*?)\n  \]', text, re.M | re.S):
                self.assertLessEqual(len(group.splitlines()), 64)

    def test_all_pins(self):
        original = Path.read_bytes
        for bad in [chunks.LAYOUT, chunks.ARTIFACT, layout.ASSEMBLY,
                    *(LAYOUT / name for name in layout.TABLE_SHA)]:
            def read(path):
                return b'changed' if path == bad else original(path)
            with self.subTest(path=bad), patch.object(Path, 'read_bytes', read):
                with self.assertRaisesRegex(ValueError, 'changed pinned input'):
                    chunks.prepare(LAYOUT)

    def test_preserves_final_newline_and_module_order(self):
        modules = json.loads(chunks.ARTIFACT.read_bytes())['modules']
        with self.assertRaisesRegex(ValueError, 'incorrect source embedding for X64Artifact045'):
            chunks.check_embedding(self.source[:-1], modules, layout.ASM_SHA)
        modules['X64Artifact']['sha256'] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'wrong checkerChunks order'):
            chunks.check_embedding(self.source, modules, layout.ASM_SHA)

    def test_emits_only_selected_range_to_fresh_directory(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / 'generated'
            with patch.object(chunks, 'prepare', return_value=(self.info, self.blocks)):
                manifest = chunks.generate(output, first=451, last=452, with_proof=True)
                self.assertEqual(json.loads((output / 'manifest.json').read_text()), manifest)
                self.assertEqual(sorted(p.name for p in output.iterdir()),
                                 ['X64CheckerBytes0451.v', 'X64CheckerBytes0452.v', 'manifest.json'])
                for item in manifest['modules']:
                    self.assertEqual(layout.sha((output / item['file']).read_bytes()), item['sha256'])
                with self.assertRaises(FileExistsError):
                    chunks.generate(output, first=0, last=0)


if __name__ == '__main__':
    unittest.main()
