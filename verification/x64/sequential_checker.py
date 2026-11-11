#!/usr/bin/env python3
"""Generate exact ca_check_seq interval and parameter proof obligations."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location('artifact_link', Path(__file__).with_name('link_checker_artifact.py'))
LINK = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(LINK)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    artifact = (ROOT / 'con-agua-hol-light/artifact/checker.s').read_bytes()
    if hashlib.sha256(artifact).hexdigest() != LINK.SHA:
        raise ValueError('pinned assembly changed')
    lines = artifact.decode('ascii').split('\n')
    start, stop = (lines.index(label + ':') for label in ('ca_check_seq', 'ca_start'))
    total = (len(lines) + 499) // 500
    first, last = start // 500, (stop + 499) // 500
    if not 0 <= start < stop < len(lines):
        raise ValueError('invalid sequential entry interval')
    header = '''From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64ChunkComposition AguaLTable
  AguaLAbiLayout AguaLAbiSequential AguaLAbiSequentialExecute AguaLAbiSequentialBinaryCode AguaCheckerTable.
Import ListNotations X64Words X64 X64Parse X64Layout X64ChunkComposition AguaLTable
  AguaLAbiLayout AguaLAbiSequential AguaLAbiSequentialExecute AguaLAbiSequentialBinaryCode.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
'''
    text = header + '''(** IDs and header length are pinned by ConAgua/Layout.lean
    and Checker/AsmStubEq.lean; the guard and instructions are kernel checked. *)
Theorem checker_sequential_parameters : seqParamsOk checkerTable 240 241 242 132=true.
Proof.
  assert (Words:Nat.leb 132 abiWords=true).
  { apply Nat.leb_le; pose proof abi_words_value; lia. }
  unfold seqParamsOk; rewrite Words; vm_compute; reflexivity.
Qed.
Theorem checker_sequential_globals : (8<ng checkerTable /\\ 9<ng checkerTable /\\ 11<ng checkerTable)%nat.
Proof. vm_compute; repeat constructor. Qed.
'''
    text += LINK.emit_partial('checkerSeq', lines[start:stop], 'Text', 'Text')
    text += '''Theorem checkerSeq_compiled base :
  seqEntryCode checkerTable base 8 9 11 240 241 242 132=code (chunkFile checkerSeq).
Proof. rewrite <-seq_entry_binary; vm_compute; reflexivity. Qed.
Print Assumptions checker_sequential_parameters.
Print Assumptions checkerSeq_compiled.
'''
    (args.output / 'AguaCheckerSequentialCode.v').write_text(text)
    text = header + 'From ConLeche Require Import X64Artifact AguaCheckerSequentialCode ' + ' '.join(
        f'X64Artifact{i:03d}' for i in range((total + 9) // 10)) + '.\nLocal Opaque decoded.\n'
    text += LINK.emit_partial('checkerSeqBefore', lines[first * 500:start], 'Text', 'Text')
    text += LINK.emit_partial('checkerSeqAfter', lines[stop:last * 500], 'Text', 'Text')
    text += f'''Definition checkerSeqRepartitioned := [checkerSeqBefore;checkerSeq;checkerSeqAfter].
Lemma checker_seq_repartitioned : joinsFile {LINK.chunk_list(first,last)}=joinsFile checkerSeqRepartitioned.
Proof. eapply certified_repartition with (s:=Text) (t:=Text) (u:=Text); reflexivity. Qed.
Lemma checker_seq_covered : Contains (code (joinsFile checkerSeqRepartitioned)) (code checkerFile).
Proof. rewrite <-checker_seq_repartitioned; unfold checkerFile,checkerChunks.
  change (Contains (code (joinsFile {LINK.chunk_list(first,last)}))
    (code (joinsFile ({LINK.chunk_list(0,first)}++{LINK.chunk_list(first,last)}++{LINK.chunk_list(last,total)})))).
  apply chunks_middle_contains.
Qed.
Theorem checkerSeq_segment base : exists k,Segment (code checkerFile) k
  (seqEntryCode checkerTable base 8 9 11 240 241 242 132).
Proof. rewrite checkerSeq_compiled; apply contains_segment.
  eapply contains_transitive; [|exact checker_seq_covered].
  replace (code (chunkFile checkerSeq)) with (code (joinsFile [checkerSeq]))
    by (cbn [joinsFile appendFile emptyFile code]; rewrite app_nil_r; reflexivity).
  change (Contains (code (joinsFile [checkerSeq]))
    (code (joinsFile ([checkerSeqBefore]++[checkerSeq]++[checkerSeqAfter])))).
  apply chunks_middle_contains.
Qed.
Print Assumptions checkerSeq_segment.
'''
    (args.output / 'AguaCheckerSequentialLink.v').write_text(text)
    (args.output / 'sequential-comparisons.json').write_text(json.dumps({
        'artifact_sha256': LINK.SHA, 'source_start': start, 'source_end': stop,
        'first_chunk': first, 'after_chunk': last,
        'mode': 8, 'plo': 9, 'phi': 11, 'out': 240, 'hdrf': 241, 'ctlf': 242, 'header_words': 132,
        'modules': ['AguaCheckerSequentialCode', 'AguaCheckerSequentialLink'],
        'scope': 'Generated obligations for exact sequential ABI parameters and actual ca_check_seq instruction interval. Proof compilation and independent checking are separate.'
    }, indent=2) + '\n')
    print('Generated exact ca_check_seq parameter, instruction and artifact-interval obligations.')


if __name__ == '__main__':
    main()
