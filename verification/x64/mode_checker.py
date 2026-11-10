#!/usr/bin/env python3
"""Link the actual stage-A mode prefixes and source dispatcher to checker.s."""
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
    first, middle, end = (lines.index(label + ':') for label in ('ca_start_a', 'ca_start_a0', 'ca_check_b_go'))
    total = (len(lines) + 499) // 500
    if not 0 <= first < middle < end <= 500:
        raise ValueError('stage-A prefix moved outside first certified chunk')
    header = '''From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64ChunkComposition AguaL AguaLTable
  AguaLAbiLayout AguaLAbiModeCode AguaLAbiGlobalCell AguaCheckerTable.
Import ListNotations X64Words X64 X64Parse X64Layout X64ChunkComposition AguaLTable
  AguaLAbiLayout AguaLAbiModeCode AguaLAbiGlobalCell.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
'''
    text = header + 'From ConLeche Require Import AguaCheckerSourcePart005.\n'
    text += '''Definition checkerMode : nat := 8.
Lemma checker_mode_in_range : (checkerMode<ng checkerTable)%nat.
Proof. apply Nat.ltb_lt; vm_compute; reflexivity. Qed.
Lemma checker_mode_offset : globOff checkerTable checkerMode=42976%Z.
Proof. vm_compute; reflexivity. Qed.
Lemma checker_mode_need : W (Z.of_nat (abiNeed checkerTable))=W 6253472382976%Z.
Proof. unfold abiNeed; rewrite Nat2Z.inj_mul,abi_slot_value; vm_compute; reflexivity. Qed.
Definition checkerModeBranch value callee args :=
  AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Glob checkerMode) (AguaL.Const (W value)))
    (AguaL.Seq (AguaL.Call [0%nat] callee args) (AguaL.Return [AguaL.Var 0])) AguaL.Skip.
Theorem checker_source_mode_dispatch : AguaL.body AguaCheckerSourceFn0173 =
  AguaL.Seq (checkerModeBranch 1 "check_a" [AguaL.Const (W 1)])
    (AguaL.Seq (checkerModeBranch 3 "check_a" [AguaL.Const (W 0)])
      (AguaL.Seq (checkerModeBranch 2 "check_b" []) (AguaL.Stop (AguaL.Const (W 0))))).
Proof. reflexivity. Qed.
'''
    for ident, label, value, start, stop in (
            ('checkerStartA', 'ca_start_a', 1, first, middle),
            ('checkerStartA0', 'ca_start_a0', 3, middle, end)):
        text += LINK.emit_partial(ident, lines[start:stop], 'Text', 'Text')
        text += f'''Theorem {ident}_compiled :
  modeCode "{label}" (W (Z.of_nat (abiNeed checkerTable))) (abiGlobalOffset checkerTable checkerMode) (W {value})=
  code (chunkFile {ident}).
Proof. rewrite checker_mode_need; vm_compute; reflexivity. Qed.
Print Assumptions {ident}_compiled.
'''
    (args.output / 'AguaCheckerModeCode.v').write_text(text)
    text = header + 'From ConLeche Require Import X64Artifact AguaCheckerModeCode ' + ' '.join(f'X64Artifact{i:03d}' for i in range((total + 9) // 10)) + '.\nLocal Opaque decoded.\n'
    text += LINK.emit_partial('checkerBeforeModes', lines[:first], 'Text', 'Text')
    text += LINK.emit_partial('checkerAfterModes', lines[end:500], 'Text', 'Text')
    text += '''Definition checkerModesRepartitioned := [checkerBeforeModes;checkerStartA;checkerStartA0;checkerAfterModes].
Lemma checker_modes_repartitioned : joinsFile [chunk0000]=joinsFile checkerModesRepartitioned.
Proof. eapply certified_repartition with (s:=Text) (t:=Text) (u:=Text); reflexivity. Qed.
Lemma checker_modes_covered : Contains (code (joinsFile checkerModesRepartitioned)) (code checkerFile).
Proof. rewrite <-checker_modes_repartitioned; unfold checkerFile,checkerChunks.
'''
    text += f'''  change (Contains (code (joinsFile [chunk0000]))
    (code (joinsFile ([]++[chunk0000]++{LINK.chunk_list(1,total)})))).
  apply chunks_middle_contains.
Qed.
'''
    for ident, label, value, before, after in (
            ('checkerStartA', 'ca_start_a', 1, '[checkerBeforeModes]', '[checkerStartA0;checkerAfterModes]'),
            ('checkerStartA0', 'ca_start_a0', 3, '[checkerBeforeModes;checkerStartA]', '[checkerAfterModes]')):
        text += f'''Theorem {ident}_segment : exists k,Segment (code checkerFile) k
  (modeCode "{label}" (W (Z.of_nat (abiNeed checkerTable))) (abiGlobalOffset checkerTable checkerMode) (W {value})).
Proof. rewrite {ident}_compiled; apply contains_segment.
  eapply contains_transitive; [|exact checker_modes_covered].
  replace (code (chunkFile {ident})) with (code (joinsFile [{ident}]))
    by (cbn [joinsFile appendFile emptyFile code]; rewrite app_nil_r; reflexivity).
  change (Contains (code (joinsFile [{ident}]))
    (code (joinsFile ({before}++[{ident}]++{after})))).
  apply chunks_middle_contains.
Qed.
Print Assumptions {ident}_segment.
'''
    (args.output / 'AguaCheckerModeLink.v').write_text(text)
    source = '''(** The literal original source dispatches to the exact stage
    functions with one recursive-call fuel decrement. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLModeDispatch AguaCheckerSourceProgram AguaCheckerSourcePart005 AguaCheckerModeCode.
Import ListNotations X64Words AguaLModeDispatch.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_source_dispatch_lookup : AguaL.lookup AguaCheckerSourceProgram "check"=
  Some (AguaL.FunDecl 0 1 (modeDispatch checkerMode)).
Proof. reflexivity. Qed.
'''
    for value, callee, args_text in ((1, 'check_a', '[W 1]'), (3, 'check_a', '[W 0]'), (2, 'check_b', '[]')):
        source += f'''Theorem checker_mode{value}_dispatch fuel m :
  AguaL.run AguaCheckerSourceProgram (Datatypes.S fuel) "check" [] (AguaL.setGlobal m checkerMode (W {value}))=
  AguaL.mapResult firstResult (AguaL.run AguaCheckerSourceProgram fuel "{callee}" {args_text}
    (AguaL.setGlobal m checkerMode (W {value}))).
Proof. apply run_mode{value},checker_source_dispatch_lookup. Qed.
Print Assumptions checker_mode{value}_dispatch.
'''
    (args.output / 'AguaCheckerModeSource.v').write_text(source)
    (args.output / 'mode-comparisons.json').write_text(json.dumps({
        'artifact_sha256': LINK.SHA, 'source_start': first, 'source_middle': middle, 'source_end': end,
        'global_index': 8, 'modules': ['AguaCheckerModeCode', 'AguaCheckerModeLink', 'AguaCheckerModeSource'],
        'scope': 'Exact ca_start_a and ca_start_a0 instruction intervals and original check dispatcher mode global.'
    }, indent=2) + '\n')
    print('Generated exact stage-A mode prefixes, source dispatcher and artifact interval obligations.')


if __name__ == '__main__':
    main()
