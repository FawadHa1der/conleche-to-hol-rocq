#!/usr/bin/env python3
"""Check the pinned string-name append function including its actual growth body."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    i = next(i for i, f in enumerate(functions) if f[0] == 'nstr_push')
    text = fr'''(** Exact original string-name push, retaining fingerprint growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringSemanticPost AguaLArenaStringCallDenotation AguaLArenaHandle
  AguaCheckerSourceProgram AguaCheckerSourcePart{i//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringSemanticPost AguaLArenaStringCallDenotation AguaLArenaHandle.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_nstr_push_definition : AguaCheckerSourceFn{i:04d}=completeStringPush.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_nstr_push_lookup : lookup AguaCheckerSourceProgram "nstr_push"=Some completeStringPush.
Proof. rewrite <-checker_nstr_push_definition; vm_compute; reflexivity. Qed.
Print Assumptions checker_nstr_push_lookup.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_nstr_push_persistent graph parent fuel state pre o l h j d values final :
  NameObserved graph (heap state) -> NameDenotes graph pre parent ->
  NameStringStore (heap state) false (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  h=nameStringHash pre (namePoolBytes (heap state) o l) ->
  nameStringProbe (heap state) (W 0) pre o l=[W 0;W 0;j;d] ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "nstr_push" [W 0;pre;o;l;h;j] state=Ok (values,final) ->
  values=[count (constructorSchema CStr) (heap state) (W 0)] /\ locals final=locals state /\
    StringPost graph parent (namePoolBytes (heap state) o l) (makeHandle (constructorSchema CStr) (W 0) (count (constructorSchema CStr) (heap state) (W 0))) (heap final).
Proof.
  intros Obs Parent Store Hash Probe Run; eapply string_call_denotes_persistent;
    [exact Obs|exact Parent|exact Store|exact Hash|exact Probe|exact checker_nstr_push_lookup|exact Run].
Qed.
Theorem checker_nstr_push_scratch graph parent fuel state pre o l h j d values final :
  NameObserved graph (heap state) -> NameDenotes graph pre parent ->
  NameStringStore (heap state) true (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  h=nameStringHash pre (namePoolBytes (heap state) o l) ->
  nameStringProbe (heap state) (W 1) pre o l=[W 0;W 0;j;d] ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "nstr_push" [W 1;pre;o;l;h;j] state=Ok (values,final) ->
  values=[count (constructorSchema CStr) (heap state) (W 1)] /\ locals final=locals state /\
    StringPost graph parent (namePoolBytes (heap state) o l) (makeHandle (constructorSchema CStr) (W 1) (count (constructorSchema CStr) (heap state) (W 1))) (heap final).
Proof.
  intros Obs Parent Store Hash Probe Run; eapply string_call_denotes_scratch;
    [exact Obs|exact Parent|exact Store|exact Hash|exact Probe|exact checker_nstr_push_lookup|exact Run].
Qed.
Print Assumptions checker_nstr_push_persistent.
Print Assumptions checker_nstr_push_scratch.
''' 
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerStringPush.v').write_text(text)
    print('Generated exact string-name push equation.')


if __name__ == '__main__':
    main()
