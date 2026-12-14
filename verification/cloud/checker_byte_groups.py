#!/usr/bin/env python3
"""Group the exact 453 checker byte witnesses by parsed artifact module.

Validate all source and layout pins, then authenticate each standalone
with-proof source before moving its imports to the group header. No Rocq
jobs are run. Without --output, generate and check entirely in memory.
"""
import argparse
import json
from pathlib import Path
import re

import checker_byte_chunks as chunks
from inspect_x64_decline_image import require, sha


CHUNK_PLAN = chunks.CLOUD / 'evidence/x64-checker-chunks-v1/manifest.json'
CHUNK_PLAN_SHA = '6d654859872e0b1494aa88593acf680f403f2adaf90f23db5db3d88be0181c34'
GROUP_COUNT = 46
HEADER = """From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse {artifact}.
From ConLeche Require Import X64ImageBlock.
{linked}Import ListNotations X64Words X64 X64Parse.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

"""
LINKED = 'From ConLeche Require Import X64LinkedBlocks.\n'


def render(number, members, records):
    """Return the grouped source and its ordered module metadata."""
    first = number * chunks.GROUP
    stop = min(first + chunks.GROUP, chunks.CHUNKS)
    require(0 <= number < GROUP_COUNT and len(members) == len(records) == stop - first,
            'incomplete checker group')
    artifact = chunks.artifact_name(first)
    header = HEADER.format(artifact=artifact, linked='')
    parts = [HEADER.format(artifact=artifact, linked=LINKED)]
    names = []
    for i, member, record in zip(range(first, stop), members, records, strict=True):
        name, chunk = f'X64CheckerBytes{i:04d}', f'chunk{i:04d}'
        raw = chunks.render(member, with_proof=True)
        require(member.number == record['number'] == i and member.module == name
                and record['file'] == name + '.v' and record['artifact'] == artifact
                and record['sha256'] == sha(raw), 'changed standalone source ' + name)
        source = raw.decode('ascii')
        require(source.startswith(header), 'unexpected imports for ' + name)
        body = source[len(header):]
        require(body.startswith(f'Definition parsed : list directive := code (chunkFile {chunk}).\n')
                and body.endswith(f'Lemma bytes_checked_{i:04d} : '
                                  'X64ImageBlock.validBlock targets startAddress parsed rows = true.\n'
                                  'Proof. vm_compute. reflexivity. Qed.\n'),
                'unexpected parsed source or proof for ' + name)
        names.append(name)
        parts.append(f'Module {name}.\n{body}\n'
                     f'Definition linkedBlock := X64LinkedBlocks.Block {chunk} targets rows.\n'
                     f'End {name}.\n\n')
    blocks = f'blocks{number:03d}'
    parts.append(f'Definition {blocks} : list X64LinkedBlocks.block := [\n  '
                 + ';\n  '.join(name + '.linkedBlock' for name in names) + '\n].\n')
    text = ''.join(parts)
    require(re.findall(r'^Module (\w+)\.$', text, re.M) == names
            and re.findall(r'^End (\w+)\.$', text, re.M) == names
            and re.findall(r'^  (\w+)\.linkedBlock;?$', text, re.M) == names,
            'wrong linked block declarations')
    raw = text.encode('ascii')
    return raw, dict(number=number, file=f'X64CheckerGroup{number:03d}.v', sha256=sha(raw),
                     artifact=artifact, blocks=blocks, members=names, first=first, last=stop - 1,
                     start_address=members[0].start_address, byte_count=sum(c.byte_count for c in members),
                     directives=sum(len(c.rows) for c in members))


def generate(output=None, *, layout=chunks.DEFAULT_LAYOUT, assembly=chunks.layout_source.ASSEMBLY):
    plan = json.loads(chunks.read(CHUNK_PLAN, CHUNK_PLAN_SHA))
    base, members = chunks.prepare(layout, assembly)
    records = plan['modules']
    require(plan == dict(base, first=0, last=452, with_proof=True, modules=records)
            and len(members) == len(records) == 453, 'standalone checker plan mismatch')
    groups = []
    for number in range(GROUP_COUNT):
        start = number * chunks.GROUP
        span = slice(start, start + chunks.GROUP)
        groups.append(render(number, members[span], records[span]))
    info = dict(base, schema='x64-checker-byte-groups-v1', chunk_manifest_sha256=CHUNK_PLAN_SHA,
                chunk_generator_sha256=base['generator_sha256'], generator_sha256=sha(Path(__file__).read_bytes()),
                group_count=GROUP_COUNT, with_proof=True, modules=[item for _, item in groups])
    if output is not None:
        output.mkdir(parents=True, exist_ok=False)
        for raw, item in groups:
            with (output / item['file']).open('xb') as stream:
                stream.write(raw)
        with (output / 'manifest.json').open('x', encoding='ascii') as stream:
            json.dump(info, stream, indent=2, sort_keys=True)
            stream.write('\n')
    return info


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--layout', type=Path, default=chunks.DEFAULT_LAYOUT)
    parser.add_argument('--assembly', type=Path, default=chunks.layout_source.ASSEMBLY)
    parser.add_argument('--output', type=Path, help='new directory for all 46 groups and manifest.json')
    report = generate(**vars(parser.parse_args()))
    print(json.dumps({key: report[key] for key in ('schema', 'group_count', 'chunk_count', 'text_bytes',
                                                   'proof_acceptance', 'full_port_complete')}, indent=2))
