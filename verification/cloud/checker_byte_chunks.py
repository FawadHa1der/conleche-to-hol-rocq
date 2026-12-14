#!/usr/bin/env python3
"""Generate bounded Rocq byte witnesses for the 453 X64Artifact chunks.

Validate the complete pinned source and layout before selecting any output.
With no --output, perform the finite checks only. Use --with-proof to emit
the validBlock computation in each selected file. This script does not run
Rocq or grant proof credit. Offsets in both name tables are relative to the
start of the whole checker text, including references to other chunks.
"""
import argparse
from dataclasses import dataclass
from io import BytesIO
import json
from pathlib import Path
import struct

import inspect_x64_checker_layout as layout_source
from inspect_x64_decline_image import require, sha


CLOUD = Path(__file__).resolve().parent
DEFAULT_LAYOUT = CLOUD.parents[2] / '.proof-native/x64-whole-layout-v1'
LAYOUT = CLOUD / 'evidence/x64-whole-layout-v1/layout.json'
LAYOUT_SHA = '46e6a472d87d75571260418841faae783fdea9d8ab85101c6ba00c7346cf2314'
ARTIFACT = CLOUD / 'evidence/x64artifact-linux-plan.json'
ARTIFACT_SHA = '7627d05943a32e19a1464bd8e5b8a2e742360b88a93af3f5504985fb90518945'
LINE_COUNT, GROUP, CHUNKS = 500, 10, 453
TEXT = layout_source.TEXT
SKIP = layout_source.TEXT_START_LINE - 1


def read(path, digest):
    raw = path.read_bytes()
    require(sha(raw) == digest, 'changed pinned input ' + str(path))
    return raw


def artifact_name(index):
    return f'X64Artifact{index // GROUP:03d}'


def check_embedding(lines, modules, source_sha):
    """Reconstruct the exact split used in verification/x64/embed_artifact.py.

    Hash the in-memory parser sources against the Linux plan. This covers the
    quotation escaping, all boundaries and certificate names, and the order
    of checkerChunks, without depending on the original build directory.
    """
    header = ('From Stdlib Require Import Lists.List Strings.String.\n'
              'From ConLeche Require Import X64Words X64 X64Parse.\n'
              'Import ListNotations X64Parse.\nOpen Scope string_scope.\n')
    sections = {'.text': 'Text', '.section .rodata': 'Rodata',
                '.section .note.GNU-stack,"",@progbits': 'Note'}
    pieces, units, names = [], [], []
    section = 'Text'
    for start in range(0, len(lines), LINE_COUNT * GROUP):
        unit = artifact_name(len(pieces))
        units.append(unit)
        body = [header, f'(** Unmodified artifact SHA-256: {source_sha}. *)\n']
        for i in range(start, min(len(lines), start + LINE_COUNT * GROUP), LINE_COUNT):
            part = lines[i:i + LINE_COUNT]
            begin = section
            for line in part:
                section = sections.get(line, section)
            name = f'chunk{len(pieces):04d}'
            names.append(name)
            pieces.append((part, begin, section))
            literal = ';\n'.join('  "' + s.replace('"', '""') + '"' for s in part)
            body.extend([
                f'Definition {name}_source : list string := [\n{literal}].\n',
                f'Lemma {name}_valid : chunkValid {begin} {section} {name}_source = true.\n',
                'Proof. vm_compute; reflexivity. Qed.\n',
                f'Definition {name} : certifiedChunk :=\n',
                f'  @CertifiedChunk {begin} {section} {name}_source (decoded {begin} {name}_source)\n',
                f'    (@chunkValid_spec {begin} {section} {name}_source {name}_valid).\n',
            ])
        require(sha(''.join(body).encode('ascii')) == modules[unit]['sha256'],
                'incorrect source embedding for ' + unit)
    order = (header + 'From ConLeche Require Import ' + ' '.join(units) + '.\n'
             'Definition checkerChunks : list certifiedChunk := [' + ';'.join(names) + '].\n'
             'Definition checkerSource := joinsSource checkerChunks.\n'
             'Definition checkerFile := joinsFile checkerChunks.\n'
             'Theorem checkerFile_parsed : parseLines Text checkerSource = Some (Rodata,checkerFile).\n'
             'Proof. apply certifiedChunks_parse. vm_compute; reflexivity. Qed.\n'
             'Print Assumptions checkerFile_parsed.\n')
    require(len(pieces) == CHUNKS and section == 'Rodata'
            and sha(order.encode('ascii')) == modules['X64Artifact']['sha256'],
            'wrong checkerChunks order')
    return pieces


def table(raw, header):
    rows = BytesIO(raw)
    require(rows.readline() == ('\t'.join(header.split()) + '\n').encode('ascii'), 'wrong table header')
    return rows


def expect(rows, *fields):
    wanted = ('\t'.join(map(str, fields)) + '\n').encode('ascii')
    require(rows.readline() == wanted, f'table mismatch for directive {fields[0]}')


@dataclass(frozen=True)
class Chunk:
    number: int
    source_lines: int
    first_k: int
    offset: int
    rows: tuple[bytes, ...]
    label_offsets: tuple[tuple[str, int], ...]
    target_offsets: tuple[tuple[str, int], ...]

    @property
    def module(self):
        return f'X64CheckerBytes{self.number:04d}'

    @property
    def start_address(self):
        return TEXT + self.offset

    @property
    def byte_count(self):
        return sum(map(len, self.rows))


def assemble(plan, tables, pieces):
    """Match text rows, zero-width label aliases and edges to the global tables."""
    code, widths = tables['text.bin'], tables['widths.u8']
    n = plan['directives']
    require(len(widths) == n and len(code) == plan['text_bytes'] and TEXT + len(code) < 2**64,
            'wrong checker size')
    require(len(tables['offsets.u32le']) == (n + 1) * 4, 'missing end sentinel')
    offsets = struct.unpack(f'<{n + 1}I', tables['offsets.u32le'])
    require(offsets[0] == 0 and offsets[-1] == len(code), 'wrong checker bounds')
    instructions = table(tables['instructions.tsv'], 'k line instruction offset next_offset bytes_hex assembly')
    labels = table(tables['labels.tsv'], 'k line instruction offset label')
    edges = table(tables['transfers.tsv'], 'k offset kind label displacement label_k instruction_k target_offset')
    names, starts, pending, chunks = {}, {}, [], []
    k = index = 0
    for number, (part, begin, end) in enumerate(pieces):
        first = k
        rows, defined, references = [], [], {}
        for pos, source in enumerate(part):
            line = number * LINE_COUNT + pos + 1
            if line <= SKIP or line >= layout_source.DATA_LINE:
                continue
            require(k < n and line == SKIP + k + 1, 'wrong directive index')
            lo, hi = offsets[k:k + 2]
            require(lo <= hi <= len(code) and hi - lo == widths[k] <= 15, f'bad width at {line}')
            raw = code[lo:hi]
            if source.endswith(':'):
                name = source[:-1]
                require(not raw and layout_source.LABEL.fullmatch(name) and name not in names,
                        f'bad label at {line}')
                expect(labels, k, line, index, lo, name)
                names[name] = (k, lo, number)
                defined.append((name, lo))
            else:
                require(raw, f'empty instruction at {line}')
                expect(instructions, k, line, index, lo, hi, raw.hex(), source)
                starts[lo] = k
                kind, _, arg = source.partition(' ')
                if kind in layout_source.BRANCHES:
                    prefix = raw[:2] if raw[0] == 15 else raw[:1]
                    size = len(raw) - len(prefix)
                    require(layout_source.TRANSFERS.get(prefix) == (kind, size), f'wrong opcode at {line}')
                    disp = int.from_bytes(raw[-size:], 'little', signed=True)
                    dest = hi + disp
                    require(0 <= dest < len(code) and references.setdefault(arg, dest) == dest,
                            f'wrong relative target at {line}')
                    pending.append((k, lo, kind, arg, disp, dest, number))
                index += 1
            rows.append(raw)
            k += 1
        chunk = Chunk(number, len(part), first, offsets[first], tuple(rows), tuple(defined),
                      tuple(references.items()))
        require(chunk.byte_count == offsets[k] - offsets[first], 'wrong chunk extent')
        chunks.append(chunk)
    require(k == n and index == plan['instructions'] and len(names) == plan['labels']
            and len(pending) == plan['transfers'] and all(off in starts for _, off, _ in names.values()),
            'incomplete code or transfer census')
    cross = 0
    for k, lo, kind, arg, disp, dest, owner in pending:
        require(arg in names and names[arg][1] == dest and dest in starts,
                f'wrong label destination for directive {k}')
        label_k, _, target_chunk = names[arg]
        expect(edges, k, lo, kind, arg, disp, label_k, starts[dest], dest)
        cross += owner != target_chunk
    require(not any(rows.read(1) for rows in (instructions, labels, edges)), 'extra table rows')
    return chunks, cross


def prepare(layout=DEFAULT_LAYOUT, assembly=layout_source.ASSEMBLY):
    plan = json.loads(read(LAYOUT, LAYOUT_SHA))
    modules = json.loads(read(ARTIFACT, ARTIFACT_SHA))['modules']
    require(plan['tables_sha256'] == layout_source.TABLE_SHA and plan['text_virtual_address'] == TEXT,
            'unexpected layout pins')
    read(Path(layout_source.__file__), plan['extractor_sha256'])
    tables = {name: read(layout / name, digest) for name, digest in plan['tables_sha256'].items()}
    source = read(assembly, plan['assembly_sha256'])
    lines = source.decode('ascii').split('\n')
    require(lines[-1] == '' and lines[:SKIP] == layout_source.PREAMBLE, 'wrong source framing')
    pieces = check_embedding(lines, modules, plan['assembly_sha256'])
    data = tables['rodata.bin']
    symbols, records = layout_source.read_data(lines[layout_source.DATA_LINE - 1:-1], data)
    require(len(data) == plan['rodata_bytes'] and len(symbols) == plan['rodata_symbols']
            and records == tables['rodata.tsv'], 'wrong read-only data')
    chunks, cross = assemble(plan, tables, pieces)
    summary = dict(layout_sha256=LAYOUT_SHA, artifact_plan_sha256=ARTIFACT_SHA,
                   assembly_sha256=plan['assembly_sha256'], elf_sha256=plan['elf_sha256'],
                   tables_sha256=plan['tables_sha256'], source_entries=len(lines),
                   chunk_count=len(chunks), text_virtual_address=TEXT, text_bytes=plan['text_bytes'],
                   directives=plan['directives'], labels=plan['labels'], transfers=plan['transfers'],
                   cross_chunk_label_references=cross, instructions=plan['instructions'],
                   generator_sha256=sha(Path(__file__).read_bytes()), proof_acceptance=False,
                   full_port_complete=False)
    return summary, chunks


def grouped(items):
    """Bound the nesting of each list literal for the Rocq parser."""
    if not items:
        return '[]'
    groups = ['[\n    ' + ';\n    '.join(items[i:i + 64]) + '\n  ]'
              for i in range(0, len(items), 64)]
    require(len(groups) <= 64, 'oversized chunk')
    return 'List.concat [\n  ' + ';\n  '.join(groups) + '\n]'


def render(chunk, with_proof=False):
    def pairs(entries):
        return grouped([f'("{name}", {offset})' for name, offset in entries])

    rows = grouped(['map B [' + ';'.join(map(str, raw)) + ']' if raw else '[]' for raw in chunk.rows])
    number = f'{chunk.number:04d}'
    imported = 'From ConLeche Require Import X64ImageBlock.\n' if with_proof else ''
    text = f"""From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse {artifact_name(chunk.number)}.
{imported}Import ListNotations X64Words X64 X64Parse.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition parsed : list directive := code (chunkFile chunk{number}).
Definition startAddress : Z := {chunk.start_address}.
Definition startPC : word := W startAddress.
Definition rows : list (list byte) := {rows}.
Definition widths : list nat := map (@List.length byte) rows.
Definition labelOffsets : list (string * Z) := {pairs(chunk.label_offsets)}.
Definition targetOffsets : list (string * Z) := {pairs(chunk.target_offsets)}.
Definition targets (name : string) : word :=
  match List.find (fun p => String.eqb (fst p) name) targetOffsets with
  | Some (_,z) => W ({TEXT} + z)
  | None => W (-1)
  end.
"""
    if with_proof:
        text += f"""
Lemma bytes_checked_{number} : X64ImageBlock.validBlock targets startAddress parsed rows = true.
Proof. vm_compute. reflexivity. Qed.
"""
    return text.encode('ascii')


def generate(output, *, layout=DEFAULT_LAYOUT, assembly=layout_source.ASSEMBLY,
             first=0, last=CHUNKS - 1, with_proof=False):
    require(0 <= first <= last < CHUNKS, 'invalid inclusive chunk range')
    summary, chunks = prepare(layout, assembly)
    if output is not None:
        output.mkdir(parents=True, exist_ok=False)
    modules = []
    for chunk in chunks[first:last + 1]:
        data = render(chunk, with_proof)
        filename = chunk.module + '.v'
        if output is not None:
            with (output / filename).open('xb') as stream:
                stream.write(data)
        modules.append(dict(number=chunk.number, file=filename, sha256=sha(data),
                            artifact=artifact_name(chunk.number), first_k=chunk.first_k,
                            first_line=chunk.number * LINE_COUNT + 1, source_entries=chunk.source_lines,
                            start_address=chunk.start_address, byte_count=chunk.byte_count,
                            directives=len(chunk.rows), labels=len(chunk.label_offsets),
                            target_names=len(chunk.target_offsets)))
    manifest = dict(summary, first=first, last=last, with_proof=with_proof, modules=modules)
    if output is not None:
        with (output / 'manifest.json').open('x', encoding='ascii') as stream:
            json.dump(manifest, stream, sort_keys=True, indent=2)
            stream.write('\n')
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--layout', type=Path, default=DEFAULT_LAYOUT, help='directory of eight pinned tables')
    parser.add_argument('--assembly', type=Path, default=layout_source.ASSEMBLY)
    parser.add_argument('--first', type=int, default=0)
    parser.add_argument('--last', type=int, default=CHUNKS - 1)
    parser.add_argument('--with-proof', action='store_true', help='emit the validBlock lemma for each chunk')
    parser.add_argument('--output', type=Path, help='new directory for the selected modules and manifest')
    args = parser.parse_args()
    manifest = generate(args.output, layout=args.layout, assembly=args.assembly, first=args.first,
                        last=args.last, with_proof=args.with_proof)
    print(json.dumps({k: manifest[k] for k in ('chunk_count', 'directives', 'text_bytes',
                                               'cross_chunk_label_references', 'first', 'last',
                                               'with_proof', 'proof_acceptance', 'full_port_complete')},
                     indent=2))


if __name__ == '__main__':
    main()
