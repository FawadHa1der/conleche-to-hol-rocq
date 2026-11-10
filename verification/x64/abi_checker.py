#!/usr/bin/env python3
"""Emit the finite ABI check and initial-layout specialization for checkerTab."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location('artifact_link', Path(__file__).with_name('link_checker_artifact.py'))
LINK = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(LINK)


def artifact_obligations(output):
    artifact = (ROOT / 'con-agua-hol-light/artifact/checker.s').read_bytes()
    if hashlib.sha256(artifact).hexdigest() != LINK.SHA:
        raise ValueError('pinned assembly changed')
    lines = artifact.decode('ascii').split('\n')
    start, end = lines.index('ca_setup:'), lines.index('ca_enter:')
    low, high = start // 500, (end + 499) // 500
    total = (len(lines) + 499) // 500
    header = '''From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Parse X64Layout X64ChunkComposition AguaLAbiStub AguaLAbiBinaryCode AguaCheckerTable.
Import ListNotations X64 X64Parse X64Layout X64ChunkComposition AguaLAbiStub AguaLAbiBinaryCode.
Open Scope string_scope.
Open Scope list_scope.
'''
    code = header + LINK.emit_partial('checkerSetup', lines[start:end], 'Text', 'Text')
    code += '''Theorem checker_setup_compiled : abiStub checkerTable=code (chunkFile checkerSetup).
Proof. change (abiStub checkerTable=code (decoded Text checkerSetupSource)).
  rewrite <-abi_stub_binary; vm_compute; reflexivity. Qed.
Print Assumptions checker_setup_compiled.
'''
    (output / 'AguaCheckerAbiCode.v').write_text(code)
    text = header + 'From ConLeche Require Import X64Artifact AguaCheckerAbiCode ' + ' '.join(f'X64Artifact{i:03d}' for i in range((total + 9) // 10)) + '.\n'
    text += 'Local Opaque decoded.\n'
    text += LINK.emit_partial('checkerBeforeSetup', lines[low * 500:start], 'Text', 'Text')
    text += LINK.emit_partial('checkerAfterSetup', lines[end:high * 500], 'Text', 'Text')
    text += f'Definition checkerSetupCovered : list certifiedChunk := {LINK.chunk_list(low, high)}.\n'
    text += 'Definition checkerSetupRepartitioned := [checkerBeforeSetup;checkerSetup;checkerAfterSetup].\n'
    text += '''Lemma checker_setup_covered_valid : joinsValid Text Text checkerSetupCovered=true.
Proof. reflexivity. Qed.
Lemma checker_setup_repartitioned_valid : joinsValid Text Text checkerSetupRepartitioned=true.
Proof. reflexivity. Qed.
Theorem checker_setup_source_interval : joinsSource checkerSetupCovered=joinsSource checkerSetupRepartitioned.
Proof. reflexivity. Qed.
Lemma checker_setup_repartitioned_file : joinsFile checkerSetupCovered=joinsFile checkerSetupRepartitioned.
Proof. eapply certified_repartition; [exact checker_setup_covered_valid|exact checker_setup_repartitioned_valid|exact checker_setup_source_interval]. Qed.
Theorem checker_setup_segment : exists k,Segment (code checkerFile) k (abiStub checkerTable).
Proof.
  rewrite checker_setup_compiled; apply contains_segment.
  eapply contains_transitive with (b:=code (joinsFile checkerSetupCovered)).
  - rewrite checker_setup_repartitioned_file.
    replace (code (chunkFile checkerSetup)) with (code (joinsFile [checkerSetup]))
      by (cbn [joinsFile appendFile emptyFile code]; rewrite app_nil_r; reflexivity).
    change (Contains (code (joinsFile [checkerSetup]))
      (code (joinsFile ([checkerBeforeSetup]++[checkerSetup]++[checkerAfterSetup])))).
    apply chunks_middle_contains.
  - unfold checkerFile,checkerChunks.
'''
    text += f'''    change (Contains (code (joinsFile checkerSetupCovered))
      (code (joinsFile ({LINK.chunk_list(0,low)}++checkerSetupCovered++{LINK.chunk_list(high,total)})))).
    apply chunks_middle_contains.
Qed.
Print Assumptions checker_setup_segment.
'''
    (output / 'AguaCheckerAbiLink.v').write_text(text)
    (output / 'abi-comparisons.json').write_text(json.dumps({
        'artifact_sha256': LINK.SHA, 'source_start': start, 'source_end': end,
        'covered_chunks_first': low, 'covered_chunks_end': high,
        'modules': ['AguaCheckerAbi', 'AguaCheckerAbiCode', 'AguaCheckerAbiLink', 'AguaCheckerAbiExecution'],
        'scope': 'Finite table/input checks, exact ca_setup instruction equality and uninterrupted source interval in pinned checker.s; driver execution remains separate.'
    }, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    text = '''From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import AguaLPhysicalLayout AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiBinaryCheck AguaLAbiInitialHeap AguaCheckerTable.
Import AguaLPhysicalLayout AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiBinaryCheck AguaLAbiInitialHeap.
Theorem checker_abi_table_valid : abiTabOk checkerTable=true.
Proof. rewrite <- abi_table_binary; vm_compute; reflexivity. Qed.
Theorem checker_abi_io_valid : abiIO checkerTable=true.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_abi_layout_valid base regionLength input inputLength pins pinLength :
  AbiGeom checkerTable base regionLength input inputLength pins pinLength ->
  LayoutOk (abiLayout checkerTable base input inputLength pins pinLength).
Proof. apply abi_layout_correct; exact checker_abi_table_valid. Qed.
Print Assumptions checker_abi_table_valid.
Print Assumptions checker_abi_io_valid.
Print Assumptions checker_abi_layout_valid.
'''
    (args.output / 'AguaCheckerAbi.v').write_text(text)
    artifact_obligations(args.output)
    execution = '''(** Real setup entry in pinned checker.s. Successful resource guards,
    concrete stores and the final jump establish the physical source heap. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiStub AguaLAbiHead AguaLAbiSetup AguaLAbiEntry
  AguaLAbiDescriptorValues AguaLAbiMemoryFrame
  X64Artifact AguaCheckerTable AguaCheckerAbi AguaCheckerAbiLink.
Import ListNotations X64Words X64 X64Parse X64Layout
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiStub AguaLAbiHead AguaLAbiSetup AguaLAbiEntry
  AguaLAbiDescriptorValues AguaLAbiMemoryFrame.
Open Scope string_scope.
Set Implicit Arguments.
Theorem checker_setup_execution (h:Host (code checkerFile)) original base size inputPointer pinPointer input pins K :
  SetupFits checkerTable original ->
  AbiGeom checkerTable base size inputPointer (List.length input) pinPointer (List.length pins) ->
  SetupRegisters (regs original) base inputPointer (List.length input) pinPointer (List.length pins) ->
  ZeroRegion (dmem original) base size ->
  (forall i b,nth_error input i=Some b -> dmem original (address (inputPointer+i))=Some b) ->
  (forall i b,nth_error pins i=Some b -> dmem original (address (pinPointer+i))=Some b) ->
  (forall ready,SetupEntered checkerTable base inputPointer pinPointer input pins original ready ->
    Eventually (hostExecutable h) K (State ready (labels (hostExecutable h) "ca_enter"))) ->
  Eventually (hostExecutable h) K (State original (labels (hostExecutable h) "ca_setup")).
Proof.
  intros Fits Geometry Registers Zero Input Pins Next.
  destruct checker_setup_segment as [k Code].
  eapply abi_setup_at_label; try eassumption; [exact checker_abi_table_valid|exact checker_abi_io_valid].
Qed.
Print Assumptions checker_setup_execution.
'''
    (args.output / 'AguaCheckerAbiExecution.v').write_text(execution)
    print('Generated exact ABI table/input/layout checks and ca_setup artifact linkage obligations.')


if __name__ == '__main__':
    main()
