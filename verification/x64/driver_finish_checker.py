#!/usr/bin/env python3
"""Link the proved driver return suffix to its exact checker.s interval."""
import argparse
import hashlib
import importlib.util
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
    raw = (ROOT / 'con-agua-hol-light/artifact/checker.s').read_bytes()
    if hashlib.sha256(raw).hexdigest() != LINK.SHA:
        raise ValueError('pinned assembly changed')
    lines = raw.decode('ascii').split('\n')
    start, stop = (lines.index(name + ':') for name in ('ca_drv_done', 'ca_drv_decline'))
    first, last = start // 500, (stop + 499) // 500
    total = (len(lines) + 499) // 500
    text = '''(** The actual driver epilogue, decoded and located in the pinned
    artifact. Its PUSH/RET and full returned outcome are instruction proofs. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64ChunkComposition X64Frames X64CallHoare
  AguaL AguaLPhysicalLayout AguaLCompilerOutcome AguaLTrampolineExit AguaLExternalMemoryFrame
  AguaLAbiLayout AguaLDriverRestore AguaLDriverFinish AguaLDriverFinishRun AguaLDriverSavedWords
  X64Artifact AguaCheckerTable AguaCheckerModeCode.
Import ListNotations X64Words X64 X64Parse X64Layout X64ChunkComposition X64Frames X64CallHoare
  AguaLPhysicalLayout AguaLCompilerOutcome AguaLTrampolineExit AguaLExternalMemoryFrame
  AguaLAbiLayout AguaLDriverRestore AguaLDriverFinish AguaLDriverFinishRun AguaLDriverSavedWords.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
'''
    text += 'From ConLeche Require Import ' + ' '.join(f'X64Artifact{i:03d}' for i in range((total + 9) // 10)) + '.\n'
    text += LINK.emit_partial('checkerDriverDone', lines[start:stop], 'Text', 'Text')
    text += '''Theorem checker_driver_done_compiled :
  Label "ca_drv_done"::driverFinishCode (address (abiNeed checkerTable))=code (chunkFile checkerDriverDone).
Proof. unfold address; rewrite checker_mode_need; vm_compute; reflexivity. Qed.
Local Opaque decoded.
'''
    text += LINK.emit_partial('checkerDriverDoneBefore', lines[first * 500:start], 'Text', 'Text')
    text += LINK.emit_partial('checkerDriverDoneAfter', lines[stop:last * 500], 'Text', 'Text')
    text += f'''Definition checkerDriverDoneParts := [checkerDriverDoneBefore;checkerDriverDone;checkerDriverDoneAfter].
Lemma checker_driver_done_partition : joinsFile {LINK.chunk_list(first,last)}=joinsFile checkerDriverDoneParts.
Proof. eapply certified_repartition with (s:=Text) (t:=Text) (u:=Text); reflexivity. Qed.
Lemma checker_driver_done_covered : Contains (code (joinsFile checkerDriverDoneParts)) (code checkerFile).
Proof. rewrite <-checker_driver_done_partition; unfold checkerFile,checkerChunks.
  change (Contains (code (joinsFile {LINK.chunk_list(first,last)}))
    (code (joinsFile ({LINK.chunk_list(0,first)}++{LINK.chunk_list(first,last)}++{LINK.chunk_list(last,total)})))).
  apply chunks_middle_contains.
Qed.
Theorem checker_driver_done_segment : exists k,Segment (code checkerFile) k
  (Label "ca_drv_done"::driverFinishCode (address (abiNeed checkerTable))).
Proof. rewrite checker_driver_done_compiled; apply contains_segment.
  eapply contains_transitive; [|exact checker_driver_done_covered].
  replace (code (chunkFile checkerDriverDone)) with (code (joinsFile [checkerDriverDone]))
    by (cbn [joinsFile appendFile emptyFile code]; rewrite app_nil_r; reflexivity).
  change (Contains (code (joinsFile [checkerDriverDone]))
    (code (joinsFile ([checkerDriverDoneBefore]++[checkerDriverDone]++[checkerDriverDoneAfter])))).
  apply chunks_middle_contains.
Qed.
Theorem checker_driver_done_execution (h:Host (code checkerFile)) G base sp original d target r :
  LayoutOk G -> DriverWords checkerTable base (regs original R15) target (dmem d) ->
  regs d R15=address base -> (exists old,load 8 (dmem d) (callSP d)=Some old) ->
  HeapDisjointAddresses G (region (callSP d) 8) -> regs d RSP=address (sp+8) ->
  regs d RBX=regs original RBX -> regs d R12=regs original R12 ->
  regs d R13=regs original R13 -> regs d R14=regs original R14 -> regs d RBP=regs original RBP ->
  ProgramOutcome G r d ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target r)
    (State d (labels (hostExecutable h) "ca_drv_done")).
Proof.
  intros Layout Saved Base Owned Safe Stack BX V12 V13 V14 BP Outcome.
  destruct checker_driver_done_segment as [site Code].
  rewrite (@segment_label (code checkerFile) h site "ca_drv_done" _ Code).
  destruct (@driver_located_reads checkerTable base (regs original R15) target d Base Saved) as [Target R15].
  eapply (@driver_finish_run (code checkerFile) h G sp original d
    (address (abiNeed checkerTable)) target (Datatypes.S site) r).
  - exact Layout.
  - exact Target.
  - exact R15.
  - exact Owned.
  - exact Safe.
  - exact Stack.
  - exact BX.
  - exact V12.
  - exact V13.
  - exact V14.
  - exact BP.
  - exact Outcome.
  - eapply segment_tail; exact Code.
Qed.
'''
    (args.output / 'AguaCheckerDriverFinish.v').write_text(text)
    print(f'Generated exact driver return suffix and execution link: lines {start + 1}..{stop}.')


if __name__ == '__main__':
    main()
