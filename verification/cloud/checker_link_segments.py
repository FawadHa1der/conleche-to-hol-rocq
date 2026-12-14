#!/usr/bin/env python3
"""Generate 46 Rocq summaries and one whole-program checker link proof.

Each summary imports its group of byte witnesses. Only label definitions
and reference lists are evaluated by the global computation. Run without
--output for finite checks only. This generator never starts a proof job.
"""
import argparse
import json
from pathlib import Path

import checker_byte_groups as groups
from checker_byte_chunks import DEFAULT_LAYOUT, TEXT, layout_source, read
from inspect_x64_decline_image import require, sha


GROUP_PLAN = groups.CHUNK_PLAN.with_name('group-manifest.json')
GROUP_SHA = '2f0220e840c93c6039af479f1ba8a33b8835eaeb91a6e5ba2b6069bdea695b7e'
ENTRY_OFFSET = 174586
HEADER = """From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64SizedHost X64LinkedBlocks
  X64LabelIndex X64IndexedSymbols X64IndexedBlocks X64LinkSegments.
Import ListNotations X64Words X64 X64Parse X64SizedHost X64LinkedBlocks
  X64LabelIndex X64IndexedSymbols X64IndexedBlocks X64LinkSegments.
Open Scope Z_scope.
Open Scope list_scope.
"""


def join(terms):
    proof = terms[-1]
    for term in reversed(terms[:-1]):
        proof = f'(segment_app {term}\n    {proof})'
    return proof


def chain(items):
    return ' ++\n  '.join(items)


def segment(group, leaves):
    idx = f"{group['number']:03d}"
    names = [f"X64CheckerBytes{leaf['number']:04d}" for leaf in leaves]
    require(names == group['members'] and group['blocks'] == 'blocks' + idx
            and group['file'] == 'X64CheckerGroup' + idx + '.v', 'wrong group members')
    pos = group['start_address']
    body = [HEADER, f'From ConLeche Require Import X64CheckerGroup{idx}.\n']
    proofs = []
    for name, leaf in zip(names, leaves, strict=True):
        tag = f"{leaf['number']:04d}"
        end = pos + leaf['byte_count']
        require(leaf['start_address'] == pos and leaf['file'] == name + '.v'
                and pos <= end, 'noncontiguous chunk ' + tag)
        body.append(f"""
Lemma one{tag} : Segment {TEXT} {pos} {end} [{name}.linkedBlock]
  {name}.labelOffsets [{name}.targetOffsets].
Proof.
  refine (segment_literal {TEXT} {pos} {end} {name}.linkedBlock
    {name}.labelOffsets {name}.targetOffsets
    {name}.targets {name}.startAddress {name}.parsed {name}.rows
    {name}.bytes_checked_{tag} eq_refl eq_refl _ eq_refl _ _ _).
  all: vm_compute; reflexivity.
Qed.
""")
        proofs.append('one' + tag)
        pos = end
    require(pos == group['start_address'] + group['byte_count'], 'wrong group end')
    defs = chain(name + '.labelOffsets' for name in names)
    refs = ';\n  '.join(name + '.targetOffsets' for name in names)
    body.append(f"""
Definition defs{idx} : offsets :=
  {defs}.
Definition refs{idx} : list offsets := [
  {refs}
].
Theorem group{idx} : Segment {TEXT} {group['start_address']} {pos}
    blocks{idx} defs{idx} refs{idx}.
Proof.
  exact {join(proofs)}.
Qed.
""")
    return ''.join(body).encode('ascii')


def whole(records, end):
    ids = [f"{row['number']:03d}" for row in records]
    requires = '\n'.join(f'From ConLeche Require Import X64CheckerGroup{i} X64CheckerSegment{i}.'
                         for i in ids)
    return (HEADER + f"""From ConLeche Require Import X64Artifact.
{requires}

Definition checkerBlocks : list block :=
  {chain('blocks' + i for i in ids)}.
Definition checkerDefinitions : offsets :=
  {chain('defs' + i for i in ids)}.
Definition checkerReferences : list offsets :=
  {chain('refs' + i for i in ids)}.

Theorem checker_segment : Segment {TEXT} {TEXT} {end}
    checkerBlocks checkerDefinitions checkerReferences.
Proof.
  exact {join(['group' + i for i in ids])}.
Qed.

Lemma checker_references : linked checkerDefinitions checkerReferences = true.
Proof. vm_compute. reflexivity. Qed.

Theorem checker_index :
  (exists t, build (entries 0 (sizedProgram checkerBlocks)) = Some t /\\
    VerifiedBlocks {TEXT} t {TEXT} checkerBlocks) /\\
  {TEXT} + Z.of_nat (List.length (imageBytes checkerBlocks)) = {end}.
Proof. exact (segment_index _ _ _ _ _ checker_segment checker_references). Qed.

Theorem checker_entry :
  sizedLabels {TEXT} (sizedProgram checkerBlocks) "ca_start"%string = W {TEXT + ENTRY_OFFSET}.
Proof.
  refine (segment_label _ _ _ _ _ "ca_start"%string {ENTRY_OFFSET} checker_segment (proj1 checker_index) _).
  vm_compute. reflexivity.
Qed.

Theorem checker_parsed : map parsedChunk checkerBlocks = checkerChunks.
Proof. reflexivity. Qed.

Print Assumptions checker_index.
Print Assumptions checker_entry.
Print Assumptions checker_parsed.
""").encode('ascii')


def generate(output=None, *, layout=DEFAULT_LAYOUT, assembly=layout_source.ASSEMBLY):
    plan = json.loads(read(GROUP_PLAN, GROUP_SHA))
    require(groups.generate(layout=layout, assembly=assembly) == plan, 'changed witness groups')
    leaves = json.loads(read(groups.CHUNK_PLAN, groups.CHUNK_PLAN_SHA))['modules']
    records, files, first, pos = plan['modules'], {}, 0, TEXT
    for i, group in enumerate(records):
        stop = group['last'] + 1
        require(i == group['number'] and first == group['first'] < stop <= len(leaves)
                and pos == group['start_address'], 'wrong group order or position')
        files[f'X64CheckerSegment{i:03d}.v'] = segment(group, leaves[first:stop])
        first, pos = stop, pos + group['byte_count']
    require(first == len(leaves) and pos == TEXT + plan['text_bytes'], 'incomplete checker')
    labels = read(layout / 'labels.tsv', plan['tables_sha256']['labels.tsv']).decode('ascii')
    require([int(line.split('\t')[3]) for line in labels.splitlines() if line.endswith('\tca_start')]
            == [ENTRY_OFFSET], 'wrong ca_start')
    files['X64CheckerLink.v'] = whole(records, pos)
    report = dict(schema='x64-checker-link-segments-v1', group_manifest_sha256=GROUP_SHA,
                  generator_sha256=sha(Path(__file__).read_bytes()), start=TEXT, end=pos,
                  entry=TEXT + ENTRY_OFFSET, text_sha256=plan['tables_sha256']['text.bin'],
                  modules={file: sha(raw) for file, raw in files.items()},
                  proof_acceptance=False, full_port_complete=False)
    if output is not None:
        output.mkdir(parents=True, exist_ok=False)
        for file, raw in files.items():
            with (output / file).open('xb') as stream:
                stream.write(raw)
        with (output / 'manifest.json').open('x', encoding='ascii') as stream:
            json.dump(report, stream, indent=2, sort_keys=True)
            stream.write('\n')
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--layout', type=Path, default=DEFAULT_LAYOUT)
    parser.add_argument('--assembly', type=Path, default=layout_source.ASSEMBLY)
    parser.add_argument('--output', type=Path, help='new directory for all 47 modules')
    report = generate(**vars(parser.parse_args()))
    print(json.dumps({k: v for k, v in report.items() if k != 'modules'}, indent=2))
