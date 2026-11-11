#!/usr/bin/env python3
"""Link the complete proved sequential driver to its pinned checker.s interval."""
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
    start, stop = (lines.index(x + ':') for x in ('ca_start', 'ca_check_b'))
    if stop - start != 35:
        raise ValueError('driver interval changed')
    first, last, total = start // 500, (stop + 499) // 500, (len(lines) + 499) // 500
    header = '''From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64ChunkComposition
  AguaLPhysicalLayout AguaLAbiLayout AguaLDriverGuard AguaLDriverEntry AguaLDriverBranches
  AguaLDriverNextState AguaLDriverFinish AguaLDriverDecline AguaCheckerTable AguaCheckerModeCode.
Import ListNotations X64Words X64 X64Parse X64Layout X64ChunkComposition
  AguaLPhysicalLayout AguaLAbiLayout AguaLDriverGuard AguaLDriverEntry AguaLDriverBranches
  AguaLDriverNextState AguaLDriverFinish AguaLDriverDecline.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
'''
    code = header + '''(** All 35 actual driver directives, including both CALLs,
    every branch, both finish labels and the real decline RET. *)
Definition checkerDriverInstructions := [Label "ca_start"]++
  driverGuardCode (address (drvNeed checkerTable)) "ca_drv_decline"++
  driverEntryCode (address (abiNeed checkerTable))++[Instruction (Call "ca_start_a0")]++
  driverStatusCode "ca_drv_done"++driverMarkerCode "ca_drv_done"++driverNextCode++
  [Instruction (Call "ca_check_seq");Label "ca_drv_done"]++
  driverFinishCode (address (abiNeed checkerTable))++[Label "ca_drv_decline"]++driverDeclineCode.
Lemma checker_driver_need : W (Z.of_nat (drvNeed checkerTable))=W 6253472382992%Z.
Proof. unfold drvNeed,abiNeed; rewrite Nat2Z.inj_add,Nat2Z.inj_mul,abi_slot_value; vm_compute; reflexivity. Qed.
'''
    code += LINK.emit_partial('checkerCompleteDriver', lines[start:stop], 'Text', 'Text')
    code += '''Theorem checker_driver_compiled : checkerDriverInstructions=code (chunkFile checkerCompleteDriver).
Proof. unfold checkerDriverInstructions,address; rewrite checker_driver_need,checker_mode_need; vm_compute; reflexivity. Qed.
'''
    windows = [
        ('guard', 1, 3, 'driverGuardCode (address (drvNeed checkerTable)) "ca_drv_decline"'),
        ('entry', 4, 7, 'driverEntryCode (address (abiNeed checkerTable))'),
        ('first_call', 11, 1, '[Instruction (Call "ca_start_a0")]'),
        ('status', 12, 2, 'driverStatusCode "ca_drv_done"'),
        ('marker', 14, 3, 'driverMarkerCode "ca_drv_done"'),
        ('next', 17, 4, 'driverNextCode'),
        ('second_call', 21, 1, '[Instruction (Call "ca_check_seq")]'),
        ('finish', 23, 8, 'driverFinishCode (address (abiNeed checkerTable))'),
        ('decline', 32, 3, 'driverDeclineCode')]
    for name, offset, length, block in windows:
        code += f'''Lemma checker_driver_{name}_window : firstn {length} (skipn {offset} checkerDriverInstructions)={block}.
Proof. reflexivity. Qed.
'''
    for name, offset, label in [('start', 0, 'ca_start'), ('done', 22, 'ca_drv_done'), ('decline', 31, 'ca_drv_decline')]:
        code += f'''Lemma checker_driver_{name}_label : nth_error checkerDriverInstructions {offset}=Some (Label "{label}").
Proof. reflexivity. Qed.
'''
    (args.output / 'AguaCheckerCompleteDriverCode.v').write_text(code)
    link = header + 'From ConLeche Require Import AguaCheckerCompleteDriverCode X64Artifact ' + ' '.join(
        f'X64Artifact{i:03d}' for i in range((total + 9) // 10)) + '.\nLocal Opaque decoded.\n'
    link += LINK.emit_partial('checkerCompleteDriverBefore', lines[first * 500:start], 'Text', 'Text')
    link += LINK.emit_partial('checkerCompleteDriverAfter', lines[stop:last * 500], 'Text', 'Text')
    link += f'''Definition checkerCompleteDriverParts := [checkerCompleteDriverBefore;checkerCompleteDriver;checkerCompleteDriverAfter].
Lemma checker_complete_driver_partition : joinsFile {LINK.chunk_list(first,last)}=joinsFile checkerCompleteDriverParts.
Proof. eapply certified_repartition with (s:=Text) (t:=Text) (u:=Text); reflexivity. Qed.
Lemma checker_complete_driver_covered : Contains (code (joinsFile checkerCompleteDriverParts)) (code checkerFile).
Proof. rewrite <-checker_complete_driver_partition; unfold checkerFile,checkerChunks.
  change (Contains (code (joinsFile {LINK.chunk_list(first,last)}))
    (code (joinsFile ({LINK.chunk_list(0,first)}++{LINK.chunk_list(first,last)}++{LINK.chunk_list(last,total)})))).
  apply chunks_middle_contains.
Qed.
Theorem checker_complete_driver_segment : exists k,Segment (code checkerFile) k checkerDriverInstructions.
Proof. rewrite checker_driver_compiled; apply contains_segment.
  eapply contains_transitive; [|exact checker_complete_driver_covered].
  replace (code (chunkFile checkerCompleteDriver)) with (code (joinsFile [checkerCompleteDriver]))
    by (cbn [joinsFile appendFile emptyFile code]; rewrite app_nil_r; reflexivity).
  change (Contains (code (joinsFile [checkerCompleteDriver]))
    (code (joinsFile ([checkerCompleteDriverBefore]++[checkerCompleteDriver]++[checkerCompleteDriverAfter])))).
  apply chunks_middle_contains.
Qed.
Lemma driver_firstn_lookup A n (xs:list A) j value : nth_error (firstn n xs) j=Some value -> nth_error xs j=Some value.
Proof.
  revert xs j; induction n; intros xs j At.
  - destruct j; discriminate.
  - destruct xs as [|x xs]; [destruct j; discriminate|].
    destruct j; [exact At|exact (IHn xs j At)].
Qed.
Lemma driver_skipn_lookup A n (xs:list A) j : nth_error (skipn n xs) j=nth_error xs (n+j).
Proof.
  revert xs; induction n; intros xs; [reflexivity|].
  destruct xs as [|x xs]; [destruct j; reflexivity|]; exact (IHn xs).
Qed.
Lemma checker_driver_window program k off n block : Segment program k checkerDriverInstructions ->
  firstn n (skipn off checkerDriverInstructions)=block -> Segment program (k+off) block.
Proof.
  intros Whole Window j value At; rewrite <-Window in At.
  apply driver_firstn_lookup in At; rewrite driver_skipn_lookup in At.
  replace (k+off+j)%nat with (k+(off+j))%nat by lia; apply Whole,At.
Qed.
'''
    for name, offset, length, block in windows:
        link += f'''Theorem checker_driver_{name}_segment program k : Segment program k checkerDriverInstructions ->
  Segment program (k+{offset}) ({block}).
Proof. intro Whole; eapply checker_driver_window; [exact Whole|exact checker_driver_{name}_window]. Qed.
'''
    (args.output / 'AguaCheckerCompleteDriverLink.v').write_text(link)
    print(f'Generated complete driver code and interval link: {start}..{stop}, 35 directives.')


if __name__ == '__main__':
    main()
